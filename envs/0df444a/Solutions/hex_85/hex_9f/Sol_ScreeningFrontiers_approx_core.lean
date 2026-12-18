-- Prove2me | solution 1 for ScreeningFrontiers.approx_core
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:59:50.290551+00:00
-- url     : https://prove2.me/submissions/671d0e0e-a9f0-4271-92f5-db9d490dd680

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier
import Definitions.hex_30.hex_27.Def_ScreeningFrontiers_AdjLottery
import Theorems.hex_0e.hex_de.Thm_ScreeningFrontiers_finite_stage
import Theorems.hex_b5.hex_07.Thm_ScreeningFrontiers_grid_representatives
import Theorems.hex_50.hex_52.Thm_ScreeningFrontiers_mp_extension

open MeasureTheory Set ScreeningFrontiers

lemma acx_mass_le {μ : Measure ℝ} [IsFiniteMeasure μ] (T : Set ℝ) (hT : ∀ᵐ t ∂μ, t ∈ T)
    (n : ℕ) (cell : ℝ → ℕ) (hcell : Measurable cell) (hcT : ∀ t ∈ T, cell t < n)
    (c : ℕ → ℝ) (f : ℝ → ℝ) (hf : Integrable f μ) (hcf : ∀ t ∈ T, c (cell t) ≤ f t) :
    ∑ i ∈ Finset.range n, (μ {t | cell t = i}).toReal * c i ≤ ∫ t, f t ∂μ := by
  have hmeas : ∀ i, MeasurableSet {t | cell t = i} := fun i => hcell (measurableSet_singleton i)
  have hU : ∫ t in ⋃ i ∈ Finset.range n, {t | cell t = i}, f t ∂μ =
      ∑ i ∈ Finset.range n, ∫ t in {t | cell t = i}, f t ∂μ := by
    refine integral_biUnion_finset _ (fun i _ => hmeas i) ?_ (fun i _ => hf.integrableOn)
    intro i _ j _ hij
    exact Set.disjoint_left.2 fun t h1 h2 => hij ((show cell t = i from h1).symm.trans h2)
  have hres : μ.restrict (⋃ i ∈ Finset.range n, {t | cell t = i}) = μ := by
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [hT] with t ht
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_range]
    exact ⟨cell t, hcT t ht, rfl⟩
  rw [hres] at hU
  rw [hU]
  apply Finset.sum_le_sum
  intro i _
  have : (μ {t | cell t = i}).toReal * c i = ∫ t in {t | cell t = i}, c i ∂μ := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def]
  rw [this]
  apply integral_mono_ae (integrable_const _) hf.integrableOn
  filter_upwards [ae_restrict_mem (hmeas i), ae_restrict_of_ae hT] with t h1 h2
  have h1' : cell t = i := h1
  rw [← h1']; exact hcf t h2

lemma acx_param (ε K L η : ℝ) (hε : 0 < ε) (hK : 0 ≤ K) (hL : 0 ≤ L) (hη : 0 < η)
    (hη1 : η ≤ 1) (hηK : η * (10 * (K + 1)) ≤ ε) :
    ε / (5 * (K + L + 1)) * L + (ε / (5 * (K + L + 1)) * K + 2 * η * K + ε * η / 15 +
      2 * (ε * η / 15) / η) ≤ 4 * ε / 5 := by
  have hD : 0 < 5 * (K + L + 1) := by positivity
  have hw : ε / (5 * (K + L + 1)) * (5 * (K + L + 1)) = ε := div_mul_cancel₀ _ hD.ne'
  have hw0 : 0 ≤ ε / (5 * (K + L + 1)) := by positivity
  have h1 : ε / (5 * (K + L + 1)) * L + ε / (5 * (K + L + 1)) * K ≤ ε / 5 := by
    have : ε / (5 * (K + L + 1)) * L + ε / (5 * (K + L + 1)) * K + ε / (5 * (K + L + 1)) =
        ε / 5 := by
      field_simp
      ring
    linarith
  have h2 : 2 * η * K ≤ ε / 5 := by
    have : η * (10 * (K + 1)) = 10 * (η * K) + 10 * η := by ring
    have : 2 * η * K = 2 * (η * K) := by ring
    linarith
  have h3 : ε * η / 15 ≤ ε / 15 := by
    have := mul_le_of_le_one_right hε.le hη1
    linarith
  have h4 : 2 * (ε * η / 15) / η = 2 * ε / 15 := by
    field_simp
  linarith

theorem solution {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (tl th : ℝ) (htl : tl < th) (v : X → ℝ → ℝ)
    (hv : ContinuousOn (fun z : X × ℝ => v z.1 z.2) (univ ×ˢ Icc tl th))
    (hvmono : ∀ x, MonotoneOn (v x) (Icc tl th))
    (Y : Set X) (hY : IsCompact Y) (hYne : Y.Nonempty) (r : X → X → Prop) (hr : IsTotalOn r Y)
    (hsid : ∀ x ∈ Y, ∀ y ∈ Y, r x y → x ≠ y → StrictMonoOn (fun t => v y t - v x t) (Icc tl th))
    (A : Set (Measure X)) (hA : ∀ a ∈ A, IsLotteryOn Y a)
    (hAtot : ∀ a ∈ A, ∀ b ∈ A, stLE r Y a b ∨ stLE r Y b a)
    (T0 : Set ℝ) (hT0 : T0 ⊆ Icc tl th) (hT0d : ∀ t ∈ Icc tl th, ∀ ε > 0, ∃ s ∈ T0, |s - t| < ε)
    (C : Set (Measure X))
    (hcov : ∀ c ∈ C, ∀ t ∈ T0, ∃ a ∈ A, lotteryValue v a t = lotteryValue v c t ∧
      ∀ s ∈ Icc tl th, t ≤ s → lotteryValue v a s ≤ lotteryValue v c s)
    (μ : Measure ℝ) (hμ : IsTypeDistribution (Icc tl th) μ) (hμ0 : μ (Icc tl th \ T0) = 0)
    (lam : ℝ → ℝ) (hlam : IsRedistributive (Icc tl th) μ lam)
    (m' : Mech (Measure X)) (hm' : StochFeasible v (Icc tl th) univ μ m')
    (hC : ∀ t ∈ Icc tl th, m'.alloc t ∈ C) (ε : ℝ) (hε : 0 < ε) :
    ∃ m : Mech X, Feasible v (Icc tl th) Y μ m ∧
      objective (lotteryValue v) μ lam m' - ε ≤ objective v μ lam m := by
  have htlI : tl ∈ Icc tl th := ⟨le_rfl, htl.le⟩
  have hthI : th ∈ Icc tl th := ⟨htl.le, le_rfl⟩
  haveI : IsProbabilityMeasure μ := hμ.1
  have hTae : ∀ᵐ t ∂μ, t ∈ Icc tl th := ae_iff.2 hμ.2
  have hresT : μ.restrict (Icc tl th) = μ := Measure.restrict_eq_self_of_ae_mem hTae
  obtain ⟨hma, hmp, hmi, hmpi⟩ := hm'.1
  have hcx : ∀ s ∈ Icc tl th, Continuous (fun x => v x s) := by
    intro s hs
    rw [← continuousOn_univ]
    exact hv.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x _ => ⟨Set.mem_univ _, hs⟩)
  have hct : ∀ x, ContinuousOn (v x) (Icc tl th) := fun x =>
    hv.comp (continuous_const.prodMk continuous_id).continuousOn (fun s hs => ⟨Set.mem_univ _, hs⟩)
  -- bound on v
  obtain ⟨C0, hC0⟩ := (isCompact_univ.prod (isCompact_Icc (a := tl) (b := th))).exists_bound_of_continuousOn hv
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = max C0 0 := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := hVdef ▸ le_max_right _ _
  have hVb : ∀ x, ∀ s ∈ Icc tl th, |v x s| ≤ V := by
    intro x s hs
    have := hC0 (x, s) ⟨Set.mem_univ _, hs⟩
    rw [Real.norm_eq_abs] at this
    rw [hVdef]; exact this.trans (le_max_left _ _)
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 3 * V := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hKdef]; linarith
  -- λ
  obtain ⟨Λ, hΛ⟩ := (isCompact_Icc (a := tl) (b := th)).exists_bound_of_continuousOn hlam.1
  have hlamM : AEStronglyMeasurable lam μ := by
    rw [← hresT]; exact hlam.1.aestronglyMeasurable measurableSet_Icc
  have hlbd : ∀ᵐ t ∂μ, ‖lam t‖ ≤ Λ := by
    filter_upwards [hTae] with t ht; exact hΛ t ht
  have hlamI : Integrable lam μ := Integrable.of_bound hlamM Λ hlbd
  have hFi : Integrable (fun t => lam t * (lotteryValue v (m'.alloc t) t - m'.pay t)) μ :=
    (hmi.sub hmpi).bdd_mul hlamM hlbd
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = |∫ t, lam t * (lotteryValue v (m'.alloc t) t - m'.pay t) ∂μ| :=
    ⟨_, rfl⟩
  have hL0 : 0 ≤ L := hLdef ▸ abs_nonneg _
  -- parameters
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min 1 (ε / (10 * (K + 1))) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; exact lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := hηdef ▸ min_le_left _ _
  have hηK : η * (10 * (K + 1)) ≤ ε := by
    have : η ≤ ε / (10 * (K + 1)) := hηdef ▸ min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  obtain ⟨ω0, hω0def⟩ : ∃ ω0 : ℝ, ω0 = ε * η / 15 := ⟨_, rfl⟩
  have hω0 : 0 < ω0 := by rw [hω0def]; positivity
  obtain ⟨ωl0, hωl0def⟩ : ∃ ωl0 : ℝ, ωl0 = ε / (5 * (K + L + 1)) := ⟨_, rfl⟩
  have hωl0 : 0 < ωl0 := by rw [hωl0def]; positivity
  -- uniform continuity
  letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have huc := (isCompact_univ.prod (isCompact_Icc (a := tl) (b := th))).uniformContinuousOn_of_continuous hv
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ1, hδ1, hδ1'⟩ := huc ω0 hω0
  have hucl := (isCompact_Icc (a := tl) (b := th)).uniformContinuousOn_of_continuous hlam.1
  rw [Metric.uniformContinuousOn_iff] at hucl
  obtain ⟨δ2, hδ2, hδ2'⟩ := hucl ωl0 hωl0
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min δ1 δ2 / 2 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; exact half_pos (lt_min hδ1 hδ2)
  have hδ1l : δ < δ1 := by
    rw [hδdef]; have := min_le_left δ1 δ2; have := lt_min hδ1 hδ2; linarith
  have hδ2l : δ < δ2 := by
    rw [hδdef]; have := min_le_right δ1 δ2; have := lt_min hδ1 hδ2; linarith
  have hvmod : ∀ x, ∀ s ∈ Icc tl th, ∀ t ∈ Icc tl th, |s - t| ≤ δ → |v x s - v x t| ≤ ω0 := by
    intro x s hs t ht hst
    have := hδ1' (x, s) ⟨Set.mem_univ _, hs⟩ (x, t) ⟨Set.mem_univ _, ht⟩
      (by rw [Prod.dist_eq, dist_self, Real.dist_eq]; exact max_lt hδ1 (by linarith))
    rw [Real.dist_eq] at this; exact this.le
  have hlmod : ∀ s ∈ Icc tl th, ∀ t ∈ Icc tl th, |s - t| ≤ δ → |lam s - lam t| ≤ ωl0 := by
    intro s hs t ht hst
    have := hδ2' s hs t ht (by rw [Real.dist_eq]; linarith)
    rw [Real.dist_eq] at this; exact this.le
  -- θ and g
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = 1 / (1 + ωl0) := ⟨_, rfl⟩
  have hθ : θ * (1 + ωl0) = 1 := by rw [hθdef]; field_simp
  have hθ0 : 0 ≤ θ := by rw [hθdef]; positivity
  have hθ' : θ + θ * ωl0 = 1 := by linear_combination hθ
  have hθω : 0 ≤ θ * ωl0 := mul_nonneg hθ0 hωl0.le
  have hθ1 : θ ≤ 1 := by linarith
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ → ℝ, g = fun t =>
      θ * (lam t * (lotteryValue v (m'.alloc t) t - m'.pay t)) + m'.pay t := ⟨_, rfl⟩
  have hgi : Integrable g μ := by rw [hgdef]; exact (hFi.const_mul θ).add hmpi
  -- representatives
  obtain ⟨n, rr, cell, hn, hrr, hrrT, hcellm, hcellT, hMsum, hgle⟩ :=
    grid_representatives (Icc tl th) isCompact_Icc ⟨tl, htlI⟩ μ hμ (Icc tl th \ T0) hμ0
      (fun t ht ε' hε' => by
        obtain ⟨s, hs, hst⟩ := hT0d t ht ε' hε'
        exact ⟨s, hT0 hs, fun h => h.2 hs, hst⟩) g hgi δ hδ
  have hrrmono : ∀ i j, i ≤ j → j < n → rr i ≤ rr j := by
    intro i j hij hj
    rcases eq_or_lt_of_le hij with h | h
    · rw [h]
    · exact (hrr i j h hj).le
  have hcovr : ∀ i, i < n → ∃ a, a ∈ A ∧
      lotteryValue v a (rr i) = lotteryValue v (m'.alloc (rr i)) (rr i) ∧
      ∀ s ∈ Icc tl th, rr i ≤ s → lotteryValue v a s ≤ lotteryValue v (m'.alloc (rr i)) s := by
    intro i hi
    obtain ⟨hT, hN⟩ := hrrT i hi
    have hT0i : rr i ∈ T0 := by
      by_contra h; exact hN ⟨hT, h⟩
    obtain ⟨a, ha, h1, h2⟩ := hcov _ (hC _ hT) _ hT0i
    exact ⟨a, ha, h1, h2⟩
  choose! β hβA hβ1 hβ2 using hcovr
  -- finite stage
  have hsuml : ∑ i ∈ Finset.range n, (μ {t | cell t = i}).toReal * lam (rr i) ≤
      ∫ t, (lam t + ωl0) ∂μ := by
    refine acx_mass_le (Icc tl th) hTae n cell hcellm (fun t ht => (hcellT t ht).1)
      (fun i => lam (rr i)) _ (hlamI.add (integrable_const _)) ?_
    intro t ht
    have h1 := hlmod (rr (cell t)) (hrrT _ (hcellT t ht).1).1 t ht
      (by rw [abs_sub_comm]; exact (hcellT t ht).2)
    have := (abs_le.1 h1).2
    linarith
  have hintl : ∫ t, (lam t + ωl0) ∂μ = ∫ t, lam t ∂μ + ωl0 := by
    rw [integral_add hlamI (integrable_const _), integral_const]; simp
  have hsum : ∑ i ∈ Finset.range n, (μ {t | cell t = i}).toReal * (θ * lam (rr i)) ≤
      ∑ i ∈ Finset.range n, (μ {t | cell t = i}).toReal := by
    rw [hMsum]
    have e : ∑ i ∈ Finset.range n, (μ {t | cell t = i}).toReal * (θ * lam (rr i)) =
        θ * ∑ i ∈ Finset.range n, (μ {t | cell t = i}).toReal * lam (rr i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    have h1 := hlam.2.2.2
    have h2 : ∑ i ∈ Finset.range n, (μ {t | cell t = i}).toReal * lam (rr i) ≤ 1 + ωl0 := by
      linarith
    calc θ * ∑ i ∈ Finset.range n, (μ {t | cell t = i}).toReal * lam (rr i)
        ≤ θ * (1 + ωl0) := mul_le_mul_of_nonneg_left h2 hθ0
      _ = 1 := hθ
  have hψm : Measurable (fun x => v x th - v x tl) := ((hcx th hthI).sub (hcx tl htlI)).measurable
  obtain ⟨y, q, hyY, hIC, hIR, hU2, hq3, hfs⟩ := finite_stage n rr
    (fun i => (μ {t | cell t = i}).toReal) (fun i => θ * lam (rr i)) hrr
    (fun i _ => ENNReal.toReal_nonneg)
    (fun i hi => mul_nonneg hθ0 (hlam.2.1 _ (hrrT i hi).1))
    (fun i j hij hj => mul_le_mul_of_nonneg_left
      (hlam.2.2.1 (hrrT i (lt_of_le_of_lt hij hj)).1 (hrrT j hj).1 (hrrmono i j hij hj)) hθ0)
    hsum v Y hYne r hr V (fun x i hi => hVb x _ (hrrT i hi).1)
    (fun i hi => (hcx _ (hrrT i hi).1).measurable)
    (fun y _ i j hij hj => hvmono y (hrrT i (lt_of_le_of_lt hij hj)).1 (hrrT j hj).1
      (hrrmono i j hij hj))
    (by
      intro y hy y' hy' hyr i j hij hj
      by_cases hyy : y = y'
      · subst hyy; simp
      exact (hsid y hy y' hy' hyr hyy).monotoneOn (hrrT i (lt_of_le_of_lt hij hj)).1
        (hrrT j hj).1 (hrrmono i j hij hj))
    (fun x => v x th - v x tl) hψm
    (by
      intro y hy y' hy' hle
      have hle' : v y th - v y tl ≤ v y' th - v y' tl := hle
      rcases hr.2.2.2 y hy y' hy' with h | h
      · exact h
      by_cases hyy : y = y'
      · subst hyy; exact h
      have := hsid y' hy' y hy h (Ne.symm hyy) htlI hthI htl
      exfalso; simp only at this; linarith)
    (by
      intro y hy y' hy' h
      show v y th - v y tl ≤ v y' th - v y' tl
      by_cases hyy : y = y'
      · subst hyy; exact le_rfl
      have := hsid y hy y' hy' h hyy htlI hthI htl
      simp only at this; linarith)
    β (fun i hi => hA _ (hβA i hi)) (fun i hi j hj => hAtot _ (hβA i hi) _ (hβA j hj))
    (fun i => m'.pay (rr i))
    (by
      intro i hi j hj
      have hji := hrr j i hj hi
      have h1 := hβ2 j (lt_trans hj hi) (rr i) (hrrT i hi).1 hji.le
      have h2 := hm'.2.2.1 (rr i) (hrrT i hi).1 (rr j) (hrrT j (lt_trans hj hi)).1
      rw [hβ1 i hi]; linarith)
    (by
      intro i hi
      rw [hβ1 i hi]; exact hm'.2.2.2 _ (hrrT i hi).1)
    (ε / 5) (by positivity)
  -- extension
  obtain ⟨mm, hreg, hran, hICm, hIRm, hobj⟩ := mp_extension (Icc tl th) isCompact_Icc μ hμ lam
    hlam.1 hlam.2.1 v n hn rr y q (fun i => θ * lam (rr i)) (fun i hi => (hrrT i hi).1)
    (fun i _ => hct (y i)) hIC hIR K (fun i hi => by rw [hKdef]; exact hq3 i hi)
    (fun i hi => by rw [hKdef]; linarith [hU2 i hi]) cell hcellm (fun t ht => (hcellT t ht).1)
    ω0 ωl0 η hωl0.le hη hη1
    (fun t ht j _ => hvmod (y j) t ht (rr (cell t)) (hrrT _ (hcellT t ht).1).1 (hcellT t ht).2)
    (by
      intro t ht
      show θ * lam (rr (cell t)) ≤ lam t + ωl0
      have hrc := (hrrT _ (hcellT t ht).1).1
      have h1 := hlmod (rr (cell t)) hrc t ht (by rw [abs_sub_comm]; exact (hcellT t ht).2)
      have h2 := (abs_le.1 h1).2
      have h3 : θ * lam (rr (cell t)) ≤ lam (rr (cell t)) :=
        mul_le_of_le_one_left (hlam.2.1 _ hrc) hθ1
      linarith)
  refine ⟨mm, ⟨hreg, fun t ht => ?_, hICm, hIRm⟩, ?_⟩
  · obtain ⟨i, hi, hit⟩ := hran t ht
    rw [← hit]; exact hyY i hi
  -- the estimate
  have hO : objective (lotteryValue v) μ lam m' = ∫ t, g t ∂μ +
      (1 - θ) * ∫ t, lam t * (lotteryValue v (m'.alloc t) t - m'.pay t) ∂μ := by
    unfold objective
    have e1 : ∫ t, g t ∂μ = θ * ∫ t, lam t * (lotteryValue v (m'.alloc t) t - m'.pay t) ∂μ +
        ∫ t, m'.pay t ∂μ := by
      rw [hgdef, integral_add (hFi.const_mul θ) hmpi, integral_const_mul]
    rw [integral_add hFi hmpi, e1]; ring
  have hgr : ∑ i ∈ Finset.range n, (μ {t | cell t = i}).toReal * g (rr i) =
      ∑ i ∈ Finset.range n, (μ {t | cell t = i}).toReal *
        (θ * lam (rr i) * (lotteryValue v (β i) (rr i) - m'.pay (rr i)) + m'.pay (rr i)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hgdef, hβ1 i (Finset.mem_range.1 hi)]; ring
  have h1θ : (1 - θ) * ∫ t, lam t * (lotteryValue v (m'.alloc t) t - m'.pay t) ∂μ ≤ ωl0 * L := by
    have ha : 0 ≤ 1 - θ := by linarith
    have hb : 1 - θ ≤ ωl0 := by
      have := mul_le_of_le_one_left hωl0.le hθ1
      linarith
    calc (1 - θ) * ∫ t, lam t * (lotteryValue v (m'.alloc t) t - m'.pay t) ∂μ
        ≤ (1 - θ) * L := mul_le_mul_of_nonneg_left (hLdef ▸ le_abs_self _) ha
      _ ≤ ωl0 * L := mul_le_mul_of_nonneg_right hb hL0
  have hpar := acx_param ε K L η hε hK0 hL0 hη hη1 hηK
  rw [← hωl0def, ← hω0def] at hpar
  beta_reduce at hfs hobj
  rw [hgr] at hgle
  linarith
