-- Prove2me | solution 1 for ScreeningFrontiers.downward_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:58:41.091527+00:00
-- url     : https://prove2.me/submissions/7c0fb2ff-3a40-4cd6-b25c-f7847442d13e

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier
import Definitions.hex_30.hex_27.Def_ScreeningFrontiers_AdjLottery
import Theorems.hex_9b.hex_2a.Thm_ScreeningFrontiers_fin_downward_sufficiency
import Theorems.hex_83.hex_a1.Thm_ScreeningFrontiers_loc_binding_ic
import Theorems.hex_b5.hex_07.Thm_ScreeningFrontiers_grid_representatives
import Theorems.hex_50.hex_52.Thm_ScreeningFrontiers_mp_extension

open MeasureTheory Set ScreeningFrontiers

lemma downward_approx_cell (μ : Measure ℝ) [IsFiniteMeasure μ] (cell : ℝ → ℕ)
    (hcell : Measurable cell) (n : ℕ) (hae : ∀ᵐ t ∂μ, cell t < n) (c : ℕ → ℝ) :
    Integrable (fun t => c (cell t)) μ ∧
    ∫ t, c (cell t) ∂μ = ∑ k ∈ Finset.range n, (μ {t | cell t = k}).toReal * c k := by
  have hms : ∀ k : ℕ, MeasurableSet {t | cell t = k} := fun k => hcell (measurableSet_singleton k)
  have hae' : (fun t => c (cell t)) =ᵐ[μ]
      fun t => ∑ k ∈ Finset.range n, ({t | cell t = k}).indicator (fun _ => c k) t := by
    filter_upwards [hae] with t ht
    rw [Finset.sum_eq_single (cell t)]
    · simp [Set.indicator]
    · intro b _ hb
      simp [Set.indicator, Ne.symm hb]
    · intro h
      exact absurd (Finset.mem_range.2 ht) h
  have hint : ∀ k ∈ Finset.range n,
      Integrable (fun t => ({t | cell t = k}).indicator (fun _ => c k) t) μ :=
    fun k _ => (integrable_const (c k)).indicator (hms k)
  refine ⟨(integrable_finsetSum _ hint).congr hae'.symm, ?_⟩
  rw [integral_congr_ae hae', integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_indicator_const _ (hms k)]
  simp [Measure.real, smul_eq_mul]

lemma downward_approx_wid (A T : Set ℝ) (v : ℝ → ℝ → ℝ)
    (hsid : ∀ a ∈ A, ∀ a' ∈ A, a < a' → ∀ t ∈ T, ∀ t' ∈ T, t < t' →
      v a' t - v a t < v a' t' - v a t')
    (x y : ℝ) (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≤ y) (s t : ℝ) (hs : s ∈ T) (ht : t ∈ T)
    (hst : s ≤ t) : v y s - v x s ≤ v y t - v x t := by
  rcases hxy.lt_or_eq with h | h
  · rcases hst.lt_or_eq with h' | h'
    · exact (hsid x hx y hy h s hs t ht h').le
    · subst h'
      exact le_rfl
  · subst h
    simp

theorem downward_approx_main (A T : Set ℝ) (hA : IsCompact A) (hT : IsCompact T) (v : ℝ → ℝ → ℝ)
    (hcont : ContinuousOn (fun z : ℝ × ℝ => v z.1 z.2) (A ×ˢ T))
    (hmono : ∀ a ∈ A, MonotoneOn (v a) T)
    (hsid : ∀ a ∈ A, ∀ a' ∈ A, a < a' → ∀ t ∈ T, ∀ t' ∈ T, t < t' →
      v a' t - v a t < v a' t' - v a t')
    (μ : Measure ℝ) (hμ : IsTypeDistribution T μ)
    (lam : ℝ → ℝ) (hlam : IsRedistributive T μ lam)
    (m : Mech ℝ) (hreg : Regular v μ m) (hran : RangeIn T A m)
    (hdic : DownwardIC v T m) (hir : IR v T m) (ε : ℝ) (hε : 0 < ε) :
    ∃ m' : Mech ℝ, Feasible v T A μ m' ∧ objective v μ lam m - ε ≤ objective v μ lam m' := by
  classical
  have : IsProbabilityMeasure μ := hμ.1
  have hTae : ∀ᵐ t ∂μ, t ∈ T := ae_iff.2 hμ.2
  have hTne : T.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h2 := hμ.2
    rw [h, Set.compl_empty, measure_univ] at h2
    exact one_ne_zero h2
  -- bounds
  obtain ⟨V0, hV0⟩ := (hA.prod hT).exists_bound_of_continuousOn hcont
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = max V0 0 := ⟨_, rfl⟩
  have hVnn : 0 ≤ V := by rw [hVdef]; exact le_max_right _ _
  have hV : ∀ a ∈ A, ∀ t ∈ T, |v a t| ≤ V := by
    intro a ha t ht
    have h1 := hV0 (a, t) ⟨ha, ht⟩
    rw [Real.norm_eq_abs] at h1
    rw [hVdef]
    exact h1.trans (le_max_left _ _)
  obtain ⟨L0, hL0⟩ := hT.exists_bound_of_continuousOn hlam.1
  have hlam_aesm : AEStronglyMeasurable lam μ := by
    have h1 := hlam.1.aestronglyMeasurable (μ := μ) hT.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem hTae] at h1
  have hlami : Integrable lam μ :=
    Integrable.of_bound hlam_aesm L0 (by filter_upwards [hTae] with t ht; exact hL0 t ht)
  have hUi : Integrable (fun t => v (m.alloc t) t - m.pay t) μ := hreg.2.2.1.sub hreg.2.2.2
  have hLUi : Integrable (fun t => lam t * (v (m.alloc t) t - m.pay t)) μ :=
    hUi.bdd_mul hlam_aesm (c := L0) (by filter_upwards [hTae] with t ht; exact hL0 t ht)
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = ∫ t, lam t * (v (m.alloc t) t - m.pay t) ∂μ := ⟨_, rfl⟩
  -- constants
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min 1 (ε / (24 * (V + 1))) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hηdef]; exact lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := by rw [hηdef]; exact min_le_left _ _
  have hη2 : η * (24 * (V + 1)) ≤ ε := by
    have h1 : η ≤ ε / (24 * (V + 1)) := by rw [hηdef]; exact min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at h1
  obtain ⟨ω, hωdef⟩ : ∃ ω : ℝ, ω = ε * η / 12 := ⟨_, rfl⟩
  have hω0 : 0 < ω := by rw [hωdef]; positivity
  obtain ⟨ωl, hωldef⟩ : ∃ ωl : ℝ, ωl = ε / (4 * (3 * V + |C| + 1)) := ⟨_, rfl⟩
  have hωl0 : 0 < ωl := by rw [hωldef]; positivity
  have hωl1 : ωl * (3 * V + |C| + 1) = ε / 4 := by
    rw [hωldef]; field_simp
  -- uniform continuity
  obtain ⟨δv, hδv, hvuc⟩ := Metric.uniformContinuousOn_iff.1
    ((hA.prod hT).uniformContinuousOn_of_continuous hcont) ω hω0
  obtain ⟨δl, hδl, hluc⟩ := Metric.uniformContinuousOn_iff.1
    (hT.uniformContinuousOn_of_continuous hlam.1) ωl hωl0
  have hv_close : ∀ a ∈ A, ∀ t ∈ T, ∀ s ∈ T, |t - s| < δv → |v a t - v a s| < ω := by
    intro a ha t ht s hs hts
    have h1 := hvuc (a, t) ⟨ha, ht⟩ (a, s) ⟨ha, hs⟩
      (by rw [Prod.dist_eq, dist_self, Real.dist_eq]; exact max_lt hδv hts)
    rwa [Real.dist_eq] at h1
  have hl_close : ∀ t ∈ T, ∀ s ∈ T, |t - s| < δl → |lam t - lam s| < ωl := by
    intro t ht s hs hts
    have h1 := hluc t ht s hs (by rwa [Real.dist_eq])
    rwa [Real.dist_eq] at h1
  -- θ
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = 1 / (1 + ωl) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθdef]; positivity
  have hθm : θ * (1 + ωl) = 1 := by rw [hθdef]; field_simp
  have hθ1 : θ ≤ 1 := by nlinarith
  -- g
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ → ℝ,
      g = fun t => θ * (lam t * (v (m.alloc t) t - m.pay t)) + m.pay t := ⟨_, rfl⟩
  have hgi : Integrable g μ := by rw [hgdef]; exact (hLUi.const_mul θ).add hreg.2.2.2
  have hsplit : objective v μ lam m = ∫ t, g t ∂μ + (1 - θ) * C := by
    unfold objective
    rw [hCdef, ← integral_const_mul, ← integral_add hgi (hLUi.const_mul _)]
    congr 1
    ext t
    rw [hgdef]
    ring
  -- grid
  have hδ : 0 < min δv δl / 2 := by positivity
  obtain ⟨n, r, cell, hn, hrmono, hrT', hcell, hcellT', hmass, hgrid⟩ :=
    grid_representatives T hT hTne μ hμ ∅ measure_empty
      (fun t ht ε' hε' => ⟨t, ht, by simp, by simpa using hε'⟩) g hgi (min δv δl / 2) hδ
  have hrT : ∀ i < n, r i ∈ T := fun i hi => (hrT' i hi).1
  have hrle : ∀ k l, k ≤ l → l < n → r k ≤ r l := by
    intro k l hkl hl
    rcases hkl.lt_or_eq with h | h
    · exact (hrmono k l h hl).le
    · rw [h]
  have hcellT : ∀ t ∈ T, cell t < n := fun t ht => (hcellT' t ht).1
  have hclose : ∀ t ∈ T, |t - r (cell t)| < min δv δl := fun t ht =>
    lt_of_le_of_lt (hcellT' t ht).2 (half_lt_self (lt_min hδv hδl))
  have haA : ∀ i < n, m.alloc (r i) ∈ A := fun i hi => hran _ (hrT i hi)
  have hlr : ∀ t ∈ T, lam (r (cell t)) ≤ lam t + ωl := by
    intro t ht
    have h1 := hl_close (r (cell t)) (hrT _ (hcellT t ht)) t ht
      (by rw [abs_sub_comm]; exact lt_of_lt_of_le (hclose t ht) (min_le_right _ _))
    have := (abs_lt.1 h1).2
    linarith
  -- weights
  obtain ⟨lw, hlw⟩ : ∃ lw : ℕ → ℝ, ∀ i, lw i = θ * lam (r i) := ⟨_, fun _ => rfl⟩
  have hlwT : ∀ t ∈ T, lw (cell t) ≤ lam t + ωl := by
    intro t ht
    have h2 := hlam.2.1 _ (hrT _ (hcellT t ht))
    have h3 : θ * lam (r (cell t)) ≤ lam (r (cell t)) := by nlinarith
    rw [hlw]
    linarith [hlr t ht]
  have hcellae : ∀ᵐ t ∂μ, cell t < n := by
    filter_upwards [hTae] with t ht
    exact hcellT t ht
  have hmass_def := downward_approx_cell μ cell hcell n hcellae (fun k => lam (r k))
  have hsum_lam : ∑ k ∈ Finset.range n, (μ {t | cell t = k}).toReal * lam (r k) ≤ 1 + ωl := by
    rw [← hmass_def.2]
    calc ∫ t, lam (r (cell t)) ∂μ ≤ ∫ t, (lam t + ωl) ∂μ := by
          apply integral_mono_ae hmass_def.1 (hlami.add (integrable_const ωl))
          filter_upwards [hTae] with t ht
          exact hlr t ht
      _ = ∫ t, lam t ∂μ + ωl := by
          rw [integral_add hlami (integrable_const ωl)]
          simp
      _ ≤ 1 + ωl := by linarith [hlam.2.2.2]
  have hsum : ∑ i ∈ Finset.range n, (μ {t | cell t = i}).toReal * lw i ≤
      ∑ i ∈ Finset.range n, (μ {t | cell t = i}).toReal := by
    rw [hmass]
    have h1 : ∑ i ∈ Finset.range n, (μ {t | cell t = i}).toReal * lw i =
        θ * ∑ k ∈ Finset.range n, (μ {t | cell t = k}).toReal * lam (r k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hlw]
      ring
    rw [h1]
    calc θ * _ ≤ θ * (1 + ωl) := mul_le_mul_of_nonneg_left hsum_lam hθ0.le
      _ = 1 := hθm
  -- finite downward sufficiency
  obtain ⟨σ, hσn, hσmono, hfin⟩ := fin_downward_sufficiency n r
    (fun i => (μ {t | cell t = i}).toReal) lw hrmono (fun i _ => ENNReal.toReal_nonneg)
    (fun i hi => by rw [hlw]; exact mul_nonneg hθ0.le (hlam.2.1 _ (hrT i hi)))
    (fun i j hij hj => by
      rw [hlw, hlw]
      exact mul_le_mul_of_nonneg_left
        (hlam.2.2.1 (hrT i (lt_of_le_of_lt hij hj)) (hrT j hj) (hrle i j hij hj)) hθ0.le)
    hsum v (· ≤ ·) (fun i => m.alloc (r i))
    (fun i _ => le_rfl) (fun i _ j _ k _ h1 h2 => le_trans h1 h2) (fun i _ j _ => le_total _ _)
    (fun i hi j hj hle k l hkl hl => downward_approx_wid A T v hsid _ _ (haA i hi) (haA j hj) hle
      _ _ (hrT k (lt_of_le_of_lt hkl hl)) (hrT l hl) (hrle k l hkl hl))
    (fun i hi k l hkl hl => hmono _ (haA i hi) (hrT k (lt_of_le_of_lt hkl hl)) (hrT l hl)
      (hrle k l hkl hl))
    (fun i => m.pay (r i))
    (fun i hi j hji => hdic (r i) (hrT i hi) (r j) (hrT j (hji.trans hi)) (hrmono j i hji hi))
    (fun i hi => hir (r i) (hrT i hi))
  have hbA : ∀ i < n, m.alloc (r (σ i)) ∈ A := fun i hi => haA _ (hσn i hi)
  -- binding local downward IC
  obtain ⟨hIC0, hU0, hUle⟩ := loc_binding_ic n r hrmono v (fun k => m.alloc (r (σ k)))
    (fun i j hij hj k l hkl hl => downward_approx_wid A T v hsid _ _ (hbA i (lt_of_le_of_lt hij hj))
      (hbA j hj) (hσmono i j hij hj) _ _ (hrT k (lt_of_le_of_lt hkl hl)) (hrT l hl)
      (hrle k l hkl hl))
    (fun i hi k l hkl hl => hmono _ (hbA i hi) (hrT k (lt_of_le_of_lt hkl hl)) (hrT l hl)
      (hrle k l hkl hl))
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, ∀ i, S i = ∑ k ∈ Finset.range i,
      (v (m.alloc (r (σ k))) (r (k + 1)) - v (m.alloc (r (σ k))) (r k)) := ⟨_, fun _ => rfl⟩
  simp only [← hS] at hIC0 hU0 hUle hfin
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ℝ, ∀ i, q i = v (m.alloc (r (σ i))) (r i) - S i :=
    ⟨_, fun _ => rfl⟩
  have hr0 : r 0 ∈ T := hrT 0 hn
  have hICq : ∀ i < n, ∀ j < n, v (m.alloc (r (σ j))) (r i) - q j ≤
      v (m.alloc (r (σ i))) (r i) - q i := by
    intro i hi j hj
    have h1 := hIC0 i hi j hj
    rw [hq, hq]
    linarith
  have hIRq : ∀ i < n, 0 ≤ v (m.alloc (r (σ i))) (r i) - q i := by
    intro i hi
    rw [hq]
    linarith [hU0 i hi]
  have hS2 : ∀ i < n, S i ≤ 2 * V := by
    intro i hi
    have h1 := hUle i hi
    have h2 := abs_le.1 (hV _ (hbA i hi) _ (hrT i hi))
    have h3 := abs_le.1 (hV _ (hbA i hi) _ hr0)
    linarith
  have hqK : ∀ i < n, |q i| ≤ 3 * V := by
    intro i hi
    have h2 := abs_le.1 (hV _ (hbA i hi) _ (hrT i hi))
    have h4 := hS2 i hi
    have h5 := hU0 i hi
    rw [hq, abs_le]
    constructor <;> linarith
  have hUK : ∀ i < n, v (m.alloc (r (σ i))) (r i) - q i ≤ 3 * V := by
    intro i hi
    rw [hq]
    linarith [hS2 i hi]
  have hωT : ∀ t ∈ T, ∀ j < n,
      |v (m.alloc (r (σ j))) t - v (m.alloc (r (σ j))) (r (cell t))| ≤ ω := fun t ht j hj =>
    (hv_close _ (hbA j hj) t ht _ (hrT _ (hcellT t ht))
      (lt_of_lt_of_le (hclose t ht) (min_le_left _ _))).le
  have hcontb : ∀ i < n, ContinuousOn (v (m.alloc (r (σ i)))) T := by
    intro i hi
    have h := hcont.comp (f := fun t : ℝ => (m.alloc (r (σ i)), t))
      (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hbA i hi, ht⟩)
    exact h
  -- extension
  obtain ⟨m', hreg', hran', hic', hir', hobj'⟩ := mp_extension (α := ℝ) T hT μ hμ lam hlam.1
    hlam.2.1 v n hn r (fun k => m.alloc (r (σ k))) q lw hrT hcontb hICq hIRq (3 * V) hqK hUK
    cell hcell hcellT ω ωl η hωl0.le hη0 hη1 hωT hlwT
  have hranA : RangeIn T A m' := by
    intro t ht
    obtain ⟨k, hk, hkt⟩ := hran' t ht
    rw [← hkt]
    exact hbA k hk
  refine ⟨m', ⟨hreg', hranA, hic', hir'⟩, ?_⟩
  -- objective chain
  have e1 : ∑ i ∈ Finset.range n, (μ {t | cell t = i}).toReal * g (r i) =
      ∑ i ∈ Finset.range n, (μ {t | cell t = i}).toReal *
        (lw i * (v (m.alloc (r i)) (r i) - m.pay (r i)) + m.pay (r i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hgdef, hlw]
    ring
  have e2 : ∑ i ∈ Finset.range n, (μ {t | cell t = i}).toReal *
        (v (m.alloc (r (σ i))) (r i) - (1 - lw i) * S i) =
      ∑ i ∈ Finset.range n, (μ {t | cell t = i}).toReal *
        (lw i * (v (m.alloc (r (σ i))) (r i) - q i) + q i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hq]
    ring
  have hθC : (1 - θ) * C ≤ ωl * |C| := by
    have h1 : 1 - θ = θ * ωl := by linarith
    have h2 : 0 ≤ 1 - θ := by linarith
    have h3 : (1 - θ) * C ≤ (1 - θ) * |C| := mul_le_mul_of_nonneg_left (le_abs_self C) h2
    have h4 : (1 - θ) * |C| ≤ ωl * |C| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg C)
      rw [h1]
      nlinarith
    linarith
  have hE : ωl * (3 * V) + 2 * η * (3 * V) + ω + 2 * ω / η + ωl * |C| ≤ ε := by
    have h1 : 2 * ω / η = ε / 6 := by rw [hωdef]; field_simp; ring
    have h2 : ω ≤ ε / 12 := by rw [hωdef]; nlinarith
    have h3 : 2 * η * (3 * V) ≤ ε / 4 := by nlinarith
    have h4 : ωl * (3 * V) + ωl * |C| ≤ ε / 4 := by nlinarith
    linarith
  have hchain := hfin.trans (le_of_eq e2)
  rw [← e1] at hchain
  linarith [hsplit, hgrid, hchain, hobj', hθC, hE]

theorem solution (A T : Set ℝ) (hA : IsCompact A) (hT : IsCompact T) (v : ℝ → ℝ → ℝ)
    (hcont : ContinuousOn (fun z : ℝ × ℝ => v z.1 z.2) (A ×ˢ T))
    (hmono : ∀ a ∈ A, MonotoneOn (v a) T)
    (hsid : ∀ a ∈ A, ∀ a' ∈ A, a < a' → ∀ t ∈ T, ∀ t' ∈ T, t < t' →
      v a' t - v a t < v a' t' - v a t')
    (μ : Measure ℝ) (hμ : IsTypeDistribution T μ)
    (lam : ℝ → ℝ) (hlam : IsRedistributive T μ lam)
    (m : Mech ℝ) (hreg : Regular v μ m) (hran : RangeIn T A m)
    (hdic : DownwardIC v T m) (hir : IR v T m) (ε : ℝ) (hε : 0 < ε) :
    ∃ m' : Mech ℝ, Feasible v T A μ m' ∧ objective v μ lam m - ε ≤ objective v μ lam m' :=
  downward_approx_main A T hA hT v hcont hmono hsid μ hμ lam hlam m hreg hran hdic hir ε hε
