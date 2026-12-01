-- Prove2me | solution 1 for ScheduledQueue.Diffusion.donsker_limit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T05:37:51.111515+00:00
-- url     : https://prove2.me/submissions/6937fa8f-7336-4552-b110-e73da433217f

import Mathlib
import Definitions.hex_22.hex_55.Def_ScheduledQueue_Diffusion_Setting
import Theorems.hex_b6.hex_ce.Thm_ScheduledQueue_Diffusion_walk_max_tendsto_reflected
import Theorems.hex_cf.hex_b9.Thm_ScheduledQueue_Diffusion_walk_oscillation
import Theorems.hex_7b.hex_74.Thm_ScheduledQueue_Diffusion_proposition_1
import Theorems.hex_61.hex_e5.Thm_ScheduledQueue_Diffusion_count_decomposition
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace SQDL

/-- arrival times as a function of `(u, ξ, v)`. -/
def arrF (h : ℝ) (p : ℝ × (ℤ → ℝ) × (ℕ → ℝ)) (j : ℤ) : ℝ := j * h + h * p.1 + p.2.1 j

noncomputable def cntF (h : ℝ) (p : ℝ × (ℤ → ℝ) × (ℕ → ℝ)) (τ : ℝ) : ℕ :=
  {j : ℤ | arrF h p j ∈ Ioc 0 τ}.ncard

noncomputable def SF (h : ℝ) (p : ℝ × (ℤ → ℝ) × (ℕ → ℝ)) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, (p.2.2 (k + 1) - h)

noncomputable def termF (h t : ℝ) (p : ℝ × (ℤ → ℝ) × (ℕ → ℝ)) : Option ℤ → ℝ
  | none => 0
  | some j => if arrF h p j ∈ Ioc 0 t then SF h p (cntF h p (arrF h p j)) else 0

noncomputable def PhiF (h t : ℝ) (p : ℝ × (ℤ → ℝ) × (ℕ → ℝ)) : ℝ := ⨆ o, termF h t p o

lemma encard_meas {α : Type*} [MeasurableSpace α] (A : ℤ → Set α)
    (hA : ∀ j, MeasurableSet (A j)) : Measurable (fun p => {j : ℤ | p ∈ A j}.encard) := by
  set Ψ : α → ENNReal := fun p => ∑' j : ℤ, {j : ℤ | p ∈ A j}.indicator 1 j with hΨ
  have hΨm : Measurable Ψ := by
    refine Measurable.ennreal_tsum (fun j => ?_)
    have : (fun p : α => {j : ℤ | p ∈ A j}.indicator (1 : ℤ → ENNReal) j) = (A j).indicator 1 := by
      funext p; simp [Set.indicator]
    rw [this]
    exact measurable_const.indicator (hA j)
  have hΨeq : ∀ p, Ψ p = (({j : ℤ | p ∈ A j}.encard : ℕ∞) : ENNReal) := by
    intro p
    simp only [hΨ]
    rw [← tsum_subtype]; simp only [Pi.one_apply]; rw [ENNReal.tsum_set_one]
  apply measurable_to_countable'
  intro n
  have : (fun p => {j : ℤ | p ∈ A j}.encard) ⁻¹' {n} = Ψ ⁻¹' {(n : ENNReal)} := by
    ext p
    simp only [mem_preimage, mem_singleton_iff, hΨeq, ENat.toENNReal_inj]
  rw [this]
  exact hΨm (measurableSet_singleton _)

lemma measurable_arrF (h : ℝ) (j : ℤ) : Measurable fun p => arrF h p j := by
  unfold arrF
  have : Measurable fun p : ℝ × (ℤ → ℝ) × (ℕ → ℝ) => p.2.1 j :=
    (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
  fun_prop

lemma measurable_cnt_arr (h : ℝ) (j : ℤ) : Measurable fun p => cntF h p (arrF h p j) := by
  have hA : ∀ i, MeasurableSet {p : ℝ × (ℤ → ℝ) × (ℕ → ℝ) |
      arrF h p i ∈ Ioc 0 (arrF h p j)} := fun i =>
    (measurableSet_lt measurable_const (measurable_arrF h i)).inter
      (measurableSet_le (measurable_arrF h i) (measurable_arrF h j))
  have := encard_meas _ hA
  have h2 : Measurable fun x : ℕ∞ => x.toNat := Measurable.of_discrete
  exact h2.comp this

lemma measurable_SF_comp (h : ℝ) {c : ℝ × (ℤ → ℝ) × (ℕ → ℝ) → ℕ} (hc : Measurable c) :
    Measurable fun p => SF h p (c p) := by
  have h1 : Measurable fun q : ℕ × (ℝ × (ℤ → ℝ) × (ℕ → ℝ)) => SF h q.2 q.1 := by
    refine measurable_from_prod_countable_right fun m => ?_
    show Measurable fun y : ℝ × (ℤ → ℝ) × (ℕ → ℝ) => ∑ k ∈ Finset.range m, (y.2.2 (k + 1) - h)
    refine Finset.measurable_sum _ fun k _ => ?_
    exact ((measurable_pi_apply (k + 1)).comp (measurable_snd.comp measurable_snd)).sub_const _
  exact h1.comp (hc.prodMk measurable_id)

lemma measurable_PhiF (h t : ℝ) : Measurable (PhiF h t) := by
  unfold PhiF
  refine Measurable.iSup fun o => ?_
  cases o with
  | none => exact measurable_const
  | some j =>
    simp only [termF]
    refine Measurable.ite ?_ (measurable_SF_comp h (measurable_cnt_arr h j)) measurable_const
    exact (measurableSet_lt measurable_const (measurable_arrF h j)).inter
      (measurableSet_le (measurable_arrF h j) measurable_const)

lemma cntF_zero (h : ℝ) (p : ℝ × (ℤ → ℝ) × (ℕ → ℝ)) : cntF h p 0 = 0 := by
  unfold cntF
  have : {j : ℤ | arrF h p j ∈ Ioc 0 0} = ∅ := by
    ext j; simp
  rw [this, Set.ncard_empty]

lemma Q_eq (h t : ℝ) (ht : 0 < t) (p : ℝ × (ℤ → ℝ) × (ℕ → ℝ))
    (hfin : {j : ℤ | arrF h p j ∈ Ioc 0 t}.Finite) :
    ⨆ s : Icc (0 : ℝ) 1, SF h p (cntF h p (s * t)) = PhiF h t p := by
  unfold PhiF
  show sSup (range fun s : Icc (0 : ℝ) 1 => SF h p (cntF h p (s * t))) = sSup (range (termF h t p))
  congr 1
  ext y
  constructor
  · rintro ⟨⟨s, hs0, hs1⟩, rfl⟩
    simp only
    set A := {j : ℤ | arrF h p j ∈ Ioc 0 (s * t)} with hA
    have hAsub : A ⊆ {j : ℤ | arrF h p j ∈ Ioc 0 t} := by
      intro j hj
      simp only [hA, mem_setOf_eq, mem_Ioc] at hj ⊢
      exact ⟨hj.1, hj.2.trans (by nlinarith)⟩
    rcases A.eq_empty_or_nonempty with hAe | hAne
    · refine ⟨none, ?_⟩
      have : cntF h p (s * t) = 0 := by
        unfold cntF; rw [← hA, hAe, Set.ncard_empty]
      rw [this]; simp [termF, SF]
    · obtain ⟨j, hjA, hjmax⟩ := Set.exists_max_image A (arrF h p) (hfin.subset hAsub) hAne
      refine ⟨some j, ?_⟩
      have hjA' := hjA
      simp only [hA, mem_setOf_eq, mem_Ioc] at hjA'
      have hjt : arrF h p j ∈ Ioc 0 t := ⟨hjA'.1, hjA'.2.trans (by nlinarith)⟩
      simp only [termF, hjt, if_true]
      congr 1
      unfold cntF
      congr 1
      ext i
      simp only [mem_setOf_eq, mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2.trans hjA'.2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, hjmax i ⟨h1, h2⟩⟩
  · rintro ⟨o, rfl⟩
    cases o with
    | none =>
      refine ⟨⟨0, le_rfl, zero_le_one⟩, ?_⟩
      simp [termF, SF, cntF_zero]
    | some j =>
      by_cases hj : arrF h p j ∈ Ioc 0 t
      · refine ⟨⟨arrF h p j / t, div_nonneg hj.1.le ht.le, (div_le_one ht).2 hj.2⟩, ?_⟩
        simp only [termF, hj, if_true]
        rw [div_mul_cancel₀ _ ht.ne']
      · refine ⟨⟨0, le_rfl, zero_le_one⟩, ?_⟩
        simp [termF, hj, SF, cntF_zero]

end SQDL
namespace SQDL

lemma sum_Icc_shift (f : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, f i = ∑ k ∈ Finset.range m, f (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- pathwise comparison of the time-changed maximum with the maximum of the walk. -/
lemma path_compare (h : ℝ) (hh : 0 < h) (N : ℝ → ℕ) (S : ℕ → ℝ) (t : ℝ) (ht : 0 < t)
    (D : ℝ) (hD : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → |h * (N (s * t) : ℝ) - s * t| ≤ D)
    (hL : D / h + 1 ≤ ⌊t / h⌋₊) (η : ℝ)
    (hosc : ∀ a ≤ 2 * ⌊t / h⌋₊, ∀ b ≤ 2 * ⌊t / h⌋₊, |(b : ℝ) - a| ≤ D / h + 1 →
      |S b - S a| ≤ η) :
    |(⨆ s : Icc (0 : ℝ) 1, S (N (s * t))) -
      (Finset.range (⌊t / h⌋₊ + 1)).sup' Finset.nonempty_range_add_one S| ≤ η := by
  set n := ⌊t / h⌋₊ with hn
  set M := (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one S with hM
  have hth : 0 ≤ t / h := (div_pos ht hh).le
  have hn_le : (n : ℝ) ≤ t / h := Nat.floor_le hth
  have hn_gt : t / h < n + 1 := Nat.lt_floor_add_one _
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0 le_rfl zero_le_one)
  have hDh : 0 ≤ D / h := div_nonneg hD0 hh.le
  have hη : 0 ≤ η := by
    have := hosc 0 (Nat.zero_le _) 0 (Nat.zero_le _) (by simp; linarith)
    simpa using this
  have hMle : ∀ m ≤ n, S m ≤ M := fun m hm =>
    Finset.le_sup' S (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
  -- upper bound
  have hup : ∀ s : Icc (0 : ℝ) 1, S (N (s * t)) ≤ M + η := by
    rintro ⟨s, hs0, hs1⟩
    set a := N (s * t) with ha
    have h1 := (abs_le.1 (hD s hs0 hs1)).2
    have hat : (a : ℝ) ≤ t / h + D / h := by
      rw [← add_div, le_div_iff₀ hh]
      nlinarith
    by_cases han : a ≤ n
    · have := hMle a han; show S a ≤ M + η; linarith
    · push_neg at han
      have han' : (n : ℝ) < a := by exact_mod_cast han
      have ha2 : a ≤ 2 * n := by
        have : (a : ℝ) < 2 * n := by linarith
        exact_mod_cast this.le
      have hab := hosc n (by omega) a ha2 (by
        rw [abs_of_pos (by linarith)]; linarith)
      have := hMle n le_rfl
      show S a ≤ M + η
      have := (abs_le.1 hab).2
      linarith
  have hbdd : BddAbove (Set.range fun s : Icc (0 : ℝ) 1 => S (N (s * t))) :=
    ⟨M + η, by rintro _ ⟨s, rfl⟩; exact hup s⟩
  have hne : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  have i1 : (⨆ s : Icc (0 : ℝ) 1, S (N (s * t))) ≤ M + η := ciSup_le hup
  have i2 : M ≤ (⨆ s : Icc (0 : ℝ) 1, S (N (s * t))) + η := by
    refine Finset.sup'_le _ _ fun m hm => ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hmh : (m : ℝ) * h ≤ t := by
      have := mul_le_mul_of_nonneg_right (hmn'.trans hn_le) hh.le
      rwa [div_mul_cancel₀ _ hh.ne'] at this
    set s : ℝ := m * h / t with hs
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s ≤ 1 := by rw [hs, div_le_one ht]; exact hmh
    have hst : s * t = m * h := by rw [hs]; field_simp
    set a := N (s * t) with ha
    have h1 : |h * (a : ℝ) - m * h| ≤ D := by
      have := hD s hs0 hs1
      rwa [← ha, hst] at this
    have hma : |(a : ℝ) - m| ≤ D / h := by
      rw [le_div_iff₀ hh]
      calc |(a : ℝ) - m| * h = |h * (a : ℝ) - m * h| := by
            rw [show h * (a : ℝ) - m * h = ((a : ℝ) - m) * h by ring, abs_mul,
              abs_of_pos hh]
        _ ≤ D := h1
    have ha2 : a ≤ 2 * n := by
      have : (a : ℝ) ≤ 2 * n := by
        have := (abs_le.1 hma).2; linarith
      exact_mod_cast this
    have hab := hosc m (by omega) a ha2 (by linarith)
    have hle : S a ≤ ⨆ s : Icc (0 : ℝ) 1, S (N (s * t)) :=
      le_ciSup hbdd ⟨s, hs0, hs1⟩
    have := (abs_le.1 hab).1
    linarith
  rw [abs_le]; constructor <;> linarith

lemma tim_congr {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : Filter ι}
    {f f' : ι → Ω → ℝ} {g : Ω → ℝ} (hf : TendstoInMeasure P f l g)
    (h : ∀ᶠ i in l, f i = f' i) : TendstoInMeasure P f' l g := by
  rw [tendstoInMeasure_iff_dist] at hf ⊢
  intro ε hε
  refine (hf ε hε).congr' ?_
  filter_upwards [h] with i hi
  rw [hi]

lemma tim_affine {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : Filter ι}
    {f : ι → Ω → ℝ} (hf : TendstoInMeasure P f l (fun _ => 0)) (a b : ι → ℝ)
    (ha : ∀ᶠ i in l, |a i| ≤ 1) (hb : Tendsto b l (𝓝 0)) :
    TendstoInMeasure P (fun i ω => a i * f i ω + b i) l (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist] at hf ⊢
  intro ε hε
  have h1 := hf (ε / 2) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => bot_le) ?_
  have hb' : ∀ᶠ i in l, |b i| < ε / 2 := by
    have := (hb.abs).eventually (gt_mem_nhds (show |(0:ℝ)| < ε / 2 by simp; linarith))
    exact this
  filter_upwards [ha, hb'] with i hai hbi
  refine measure_mono fun ω hω => ?_
  simp only [mem_setOf_eq, Real.dist_eq, sub_zero] at hω ⊢
  by_contra hc
  push_neg at hc
  have : |a i * f i ω + b i| < ε := by
    calc |a i * f i ω + b i| ≤ |a i * f i ω| + |b i| := abs_add_le _ _
      _ = |a i| * |f i ω| + |b i| := by rw [abs_mul]
      _ ≤ 1 * |f i ω| + |b i| := by gcongr
      _ < ε := by linarith
  linarith

lemma tim_const {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : Filter ι}
    {c : ι → ℝ} {c₀ : ℝ} (hc : Tendsto c l (𝓝 c₀)) :
    TendstoInMeasure P (fun i (_ : Ω) => c i) l (fun _ => c₀) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  have := (Metric.tendsto_nhds.1 hc) ε hε
  filter_upwards [this] with i hi
  symm
  have : {x : Ω | ε ≤ dist (c i) c₀} = ∅ := by
    ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]; exact hi
  rw [this, measure_empty]

end SQDL

open MeasureTheory ProbabilityTheory Set Filter Topology NNReal
open ScheduledQueue.Diffusion SQDL in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ) (hh : 0 < h) (ξ : ℤ → Ω → ℝ) (U : Ω → ℝ) (hin : ScheduledQueue.Stability.ScheduledInput P ξ U)
    (V : ℕ → Ω → ℝ) (hV : ServiceInput P ξ U V) (hmean : ∫ ω, V 1 ω ∂P = h)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : ℝ≥0 → Ω' → ℝ) (hB : IsBrownianReal B P') :
    TendstoInDistribution
      (fun t : ℝ => fun ω => (Real.sqrt t)⁻¹ *
        ⨆ s : Icc (0 : ℝ) 1, ∑ i ∈ Finset.Icc 1 (ScheduledQueue.Stability.count h ξ U (s * t) ω), (V i ω - h))
      atTop (fun ω' => Real.sqrt (variance (V 1) P / h) * reflectedAtOne B ω') (fun _ => P) P' := by
  -- the centred walk
  set Y : ℕ → Ω → ℝ := fun k ω => V (k + 1) ω - h with hY
  set S : ℕ → Ω → ℝ := fun m ω => ∑ k ∈ Finset.range m, Y k ω with hS
  have hsum : ∀ m ω, ∑ i ∈ Finset.Icc 1 m, (V i ω - h) = S m ω := fun m ω =>
    sum_Icc_shift (fun i => V i ω - h) m
  have hYm : ∀ k, Measurable (Y k) := fun k => (hV.measurable _).sub_const _
  have hYind : iIndepFun Y P := by
    have h1 : iIndepFun (fun k : ℕ => V (k + 1)) P :=
      hV.indep.precomp (g := fun k => k + 1) (add_left_injective 1)
    exact h1.comp (fun _ x => x - h) (fun _ => measurable_id.sub_const _)
  have hYid : ∀ k, IdentDistrib (Y k) (Y 0) P P := fun k =>
    ((hV.identDistrib (k + 1)).trans (hV.identDistrib (0 + 1)).symm).comp
      (measurable_id.sub_const h)
  have hYL2 : MemLp (Y 0) 2 P := hV.memLp.sub (memLp_const h)
  have hint1 : Integrable (V 1) P := hV.memLp.integrable one_le_two
  have hYmean : ∫ ω, Y 0 ω ∂P = 0 := by
    simp only [hY]
    rw [integral_sub hint1 (integrable_const h), hmean, integral_const]
    simp
  have hvarY : variance (Y 0) P = variance (V 1) P :=
    variance_sub_const hV.memLp.aestronglyMeasurable h
  have hZ := walk_max_tendsto_reflected hYm hYind hYid hYL2 hYmean hB
  -- the deterministic time `n(t) = ⌊t/h⌋`
  set nt : ℝ → ℕ := fun t => ⌊t / h⌋₊ with hnt_def
  have hnt : Tendsto nt atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hh)
  have hZt : TendstoInDistribution (fun t ω => (Real.sqrt (nt t))⁻¹ *
      (Finset.range (nt t + 1)).sup' Finset.nonempty_range_add_one (fun m => S m ω)) atTop
      (fun ω' => Real.sqrt (variance (Y 0) P) * reflectedAtOne B ω') (fun _ => P) P' :=
    ⟨fun t => hZ.forall_aemeasurable _, hZ.aemeasurable_limit, hZ.tendsto.comp hnt⟩
  set c : ℝ → ℝ := fun t => Real.sqrt (nt t) / Real.sqrt t with hc_def
  have hc : Tendsto c atTop (𝓝 (Real.sqrt h)⁻¹) := by
    have h1 : Tendsto (fun t : ℝ => ((⌊t / h⌋₊ : ℝ) / (t / h)) / h) atTop (𝓝 (1 / h)) :=
      (tendsto_nat_floor_div_atTop.comp (tendsto_id.atTop_div_const hh)).div_const h
    have h2 : Tendsto (fun t : ℝ => (nt t : ℝ) / t) atTop (𝓝 (1 / h)) := by
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp only [hnt_def]
      field_simp
    have h3 := (Real.continuous_sqrt.tendsto _).comp h2
    rw [one_div, Real.sqrt_inv] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [Function.comp_apply, hc_def]
    rw [Real.sqrt_div (Nat.cast_nonneg _)]
  have hM := hZt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun x : ℝ × ℝ => x.2 * x.1) (by fun_prop) (tim_const (P := P) hc)
    (fun _ => aemeasurable_const)
  set M : ℝ → Ω → ℝ := fun t ω => (Real.sqrt t)⁻¹ *
    (Finset.range (nt t + 1)).sup' Finset.nonempty_range_add_one (fun m => S m ω) with hM_def
  have hMeq : ∀ t ω, c t * ((Real.sqrt (nt t))⁻¹ *
      (Finset.range (nt t + 1)).sup' Finset.nonempty_range_add_one (fun m => S m ω)) = M t ω := by
    intro t ω
    simp only [hM_def, hc_def]
    rcases Nat.eq_zero_or_pos (nt t) with h0 | hpos
    · rw [h0]; simp [hS]
    · have : Real.sqrt (nt t) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hpos)).ne'
      field_simp
  have hM' : TendstoInDistribution M atTop
      (fun ω' => (Real.sqrt h)⁻¹ * (Real.sqrt (variance (Y 0) P) * reflectedAtOne B ω'))
      (fun _ => P) P' :=
    hM.congr (fun t => ae_of_all _ fun ω => hMeq t ω) (ae_of_all _ fun _ => rfl)
  -- the good event: all counts finite
  have hfin : ∀ᵐ ω ∂P, ∀ k : ℕ,
      {j : ℤ | ScheduledQueue.Stability.arrival h ξ U j ω ∈ Ioc 0 ((k : ℝ) * h)}.Finite :=
    ae_all_iff.2 (fun k => (count_decomposition P h hh ξ U hin ((k : ℝ) * h) (by positivity)).mono
      (fun ω hω => hω.2.2.2.2.1))
  obtain ⟨G, hG, hGm⟩ : ∃ G : Set Ω, P Gᶜ = 0 ∧ ∀ ω ∈ G, ∀ k : ℕ,
      {j : ℤ | ScheduledQueue.Stability.arrival h ξ U j ω ∈ Ioc 0 ((k : ℝ) * h)}.Finite := by
    refine ⟨_, ?_, fun ω hω => hω⟩
    rw [ae_iff] at hfin
    exact hfin
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := mem_ae_iff.2 hG
  have hfinb : ∀ ω ∈ G, ∀ b : ℝ,
      {j : ℤ | ScheduledQueue.Stability.arrival h ξ U j ω ∈ Ioc 0 b}.Finite := by
    intro ω hω b
    set k := ⌈b / h⌉₊
    have hbk : b ≤ (k : ℝ) * h := by
      have := Nat.le_ceil (b / h)
      rwa [div_le_iff₀ hh] at this
    refine (hGm ω hω k).subset (fun j hj => ?_)
    simp only [mem_setOf_eq, mem_Ioc] at hj ⊢
    exact ⟨hj.1, by linarith [hj.2]⟩
  have hmono : ∀ ω ∈ G, ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      ScheduledQueue.Stability.count h ξ U a ω ≤ ScheduledQueue.Stability.count h ξ U b ω := by
    intro ω hω a b ha hab
    refine Set.ncard_le_ncard (fun j hj => ?_) (hfinb ω hω b)
    simp only [mem_setOf_eq, mem_Ioc] at hj ⊢
    exact ⟨hj.1, by linarith [hj.2]⟩
  -- measurability of the time-changed maximum
  set Q : ℝ → Ω → ℝ := fun t ω => (Real.sqrt t)⁻¹ *
    ⨆ s : Icc (0 : ℝ) 1, ∑ i ∈ Finset.Icc 1 (ScheduledQueue.Stability.count h ξ U (s * t) ω),
      (V i ω - h) with hQ_def
  have hQS : ∀ t ω, Q t ω = (Real.sqrt t)⁻¹ *
      ⨆ s : Icc (0 : ℝ) 1, S (ScheduledQueue.Stability.count h ξ U (s * t) ω) ω := by
    intro t ω
    simp only [hQ_def, hsum]
  have hQmeas : ∀ t, AEMeasurable (Q t) P := by
    intro t
    rcases le_or_gt t 0 with ht | ht
    · have : Q t = fun _ => 0 := by
        funext ω; simp [hQ_def, Real.sqrt_eq_zero'.2 ht]
      rw [this]; exact aemeasurable_const
    · have hp : AEMeasurable (fun ω => (U ω, (fun j => ξ j ω), (fun k => V k ω))) P :=
        hin.uniform.aemeasurable.prodMk
          ((measurable_pi_lambda _ hin.measurable).aemeasurable.prodMk
            (measurable_pi_lambda _ hV.measurable).aemeasurable)
      have hm := ((measurable_PhiF h t).comp_aemeasurable hp).const_mul (Real.sqrt t)⁻¹
      refine hm.congr ?_
      filter_upwards [hGae] with ω hω
      simp only [Function.comp_apply]
      rw [← Q_eq h t ht (U ω, (fun j => ξ j ω), (fun k => V k ω)) (hfinb ω hω t), hQS]
      rfl
  -- the error term
  have hP1 := proposition_1 P h hh ξ U hin
  have hX := hP1.comp (tendsto_nat_ceil_atTop (α := ℝ))
  set R : ℕ → Ω → ℝ := fun k ω => ⨆ v : Icc (0 : ℝ) 1,
    |h * (ScheduledQueue.Stability.count h ξ U ((k : ℝ) * v) ω : ℝ) - (k : ℝ) * v| with hR_def
  set K : ℝ → Ω → ℝ := fun t ω => R ⌈t⌉₊ ω / h + 1 with hK_def
  have hn2 : Tendsto (fun t => 2 * nt t) atTop atTop :=
    tendsto_atTop_mono (fun t => by omega) hnt
  have hK : TendstoInMeasure P (fun t ω => K t ω / ((2 * nt t : ℕ) : ℝ)) atTop (fun _ => 0) := by
    have ha : ∀ᶠ t in atTop, |Real.log ⌈t⌉₊ / (h * ((2 * nt t : ℕ) : ℝ))| ≤ 1 := by
      filter_upwards [eventually_ge_atTop (max (2 * h) 2)] with t ht
      have ht2 : 2 ≤ t := le_of_max_le_right ht
      have ht2h : 2 * h ≤ t := le_of_max_le_left ht
      have hk1 : (1 : ℝ) ≤ ⌈t⌉₊ := by
        have := Nat.le_ceil t; exact_mod_cast (by linarith : (1:ℝ) ≤ ⌈t⌉₊)
      have hlog0 : 0 ≤ Real.log ⌈t⌉₊ := Real.log_nonneg hk1
      have hlog : Real.log ⌈t⌉₊ < t := by
        have h1 := Real.log_le_sub_one_of_pos (show (0:ℝ) < ⌈t⌉₊ by linarith)
        have h2 : (⌈t⌉₊ : ℝ) < t + 1 := Nat.ceil_lt_add_one (by linarith)
        linarith
      have hnlt : t / h < nt t + 1 := Nat.lt_floor_add_one _
      have hhn : t - h < h * nt t := by
        have := mul_lt_mul_of_pos_left hnlt hh
        rw [mul_div_cancel₀ _ hh.ne'] at this; linarith
      have hden : t ≤ h * ((2 * nt t : ℕ) : ℝ) := by push_cast; nlinarith
      have hdpos : 0 < h * ((2 * nt t : ℕ) : ℝ) := by linarith
      rw [abs_of_nonneg (div_nonneg hlog0 hdpos.le), div_le_one hdpos]
      linarith
    have hb : Tendsto (fun t => 1 / ((2 * nt t : ℕ) : ℝ)) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn2)
      refine this.congr fun t => ?_
      simp [one_div]
    have hA := tim_affine hX _ _ ha hb
    refine tim_congr hA ?_
    filter_upwards [eventually_ge_atTop (max (2 * h) 3)] with t ht
    have ht3 : 3 ≤ t := le_of_max_le_right ht
    have ht2h : 2 * h ≤ t := le_of_max_le_left ht
    have hk : (2 : ℝ) < ⌈t⌉₊ := by have := Nat.le_ceil t; linarith
    have hlog : 0 < Real.log ⌈t⌉₊ := Real.log_pos (by linarith)
    have hn1 : (1 : ℝ) ≤ nt t := by
      have : (1 : ℝ) ≤ t / h := by rw [le_div_iff₀ hh]; linarith
      have := Nat.floor_le_floor this
      simp only [Nat.floor_one] at this
      exact_mod_cast this
    funext ω
    simp only [Function.comp_apply, hK_def, hR_def]
    push_cast
    field_simp
  have hfinal : TendstoInDistribution Q atTop
      (fun ω' => (Real.sqrt h)⁻¹ * (Real.sqrt (variance (Y 0) P) * reflectedAtOne B ω'))
      (fun _ => P) P' := by
    refine tendstoInDistribution_of_tendstoInMeasure_sub Q _ hM' ?_ hQmeas
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have hsq : 0 < Real.sqrt (2 / h) := Real.sqrt_pos.2 (by positivity)
    set ε' := ε / (2 * Real.sqrt (2 / h)) with hε'
    have hε'pos : 0 < ε' := by positivity
    have hosc := walk_oscillation hYm hYind hYid hYL2 hYmean (fun t => 2 * nt t) hn2 K hK ε' hε'pos
    have hKd := (tendstoInMeasure_iff_dist.1 hK) (1 / 2) (by norm_num)
    have hsum0 := hKd.add hosc
    rw [add_zero] at hsum0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum0
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [eventually_ge_atTop (max (2 * h) 3)] with t ht
    have ht3 : 3 ≤ t := le_of_max_le_right ht
    have htpos : 0 < t := by linarith
    set n := nt t with hn
    set k := ⌈t⌉₊ with hk
    have htk : t ≤ k := Nat.le_ceil t
    have hkpos : (0 : ℝ) < k := by linarith
    have hnle : (n : ℝ) ≤ t / h := Nat.floor_le (div_pos htpos hh).le
    refine le_trans (measure_mono (t := Gᶜ ∪ ({ω | 1 / 2 ≤ dist (K t ω / ((2 * nt t : ℕ) : ℝ)) 0} ∪
        {ω | ∃ a ≤ 2 * nt t, ∃ b ≤ 2 * nt t, |(b : ℝ) - a| ≤ K t ω ∧
          ε' * Real.sqrt ((2 * nt t : ℕ) : ℝ) ≤
            |∑ k ∈ Finset.range b, Y k ω - ∑ k ∈ Finset.range a, Y k ω|})) ?_) ?_
    · intro ω hω
      by_cases hωG : ω ∈ G
      swap
      · exact Or.inl hωG
      right
      by_contra hc
      simp only [mem_union, mem_setOf_eq, not_or, not_exists, not_and, not_le] at hc
      obtain ⟨hA, hO⟩ := hc
      simp only [mem_setOf_eq] at hω
      -- the window bound
      have hR : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
          |h * (ScheduledQueue.Stability.count h ξ U (s * t) ω : ℝ) - s * t| ≤ R k ω := by
        intro s hs0 hs1
        have hRbdd : BddAbove (Set.range fun v : Icc (0 : ℝ) 1 =>
            |h * (ScheduledQueue.Stability.count h ξ U ((k : ℝ) * v) ω : ℝ) - (k : ℝ) * v|) := by
          refine ⟨h * ScheduledQueue.Stability.count h ξ U k ω + k, ?_⟩
          rintro _ ⟨⟨v, hv0, hv1⟩, rfl⟩
          have hkv : (k : ℝ) * v ≤ k := by nlinarith
          have hNv := hmono ω hωG _ _ (by positivity) hkv
          have hNvR : (ScheduledQueue.Stability.count h ξ U ((k : ℝ) * v) ω : ℝ) ≤
              ScheduledQueue.Stability.count h ξ U k ω := by exact_mod_cast hNv
          have h0 : (0 : ℝ) ≤ (ScheduledQueue.Stability.count h ξ U ((k : ℝ) * v) ω : ℝ) :=
            Nat.cast_nonneg _
          simp only
          rw [abs_le]; constructor <;> nlinarith
        have hv0 : 0 ≤ s * t / k := by positivity
        have hv1 : s * t / k ≤ 1 := by rw [div_le_one hkpos]; nlinarith
        have e2 : (k : ℝ) * (s * t / k) = s * t := by field_simp
        have := le_ciSup hRbdd ⟨s * t / k, hv0, hv1⟩
        simp only [e2] at this
        exact this
      have hL : R k ω / h + 1 ≤ n := by
        have hA' : |K t ω / ((2 * nt t : ℕ) : ℝ)| < 1 / 2 := by
          rw [Real.dist_eq, sub_zero] at hA; exact hA
        have hnpos : (0 : ℝ) < ((2 * nt t : ℕ) : ℝ) := by
          have : (1 : ℝ) ≤ n := by
            have : (1 : ℝ) ≤ t / h := by
              rw [le_div_iff₀ hh]; linarith [le_of_max_le_left ht]
            have := Nat.floor_le_floor this
            simp only [Nat.floor_one] at this
            exact_mod_cast this
          push_cast; linarith
        have := (abs_lt.1 hA').2
        rw [div_lt_iff₀ hnpos] at this
        simp only [hK_def] at this
        push_cast at this
        linarith
      have hosc' : ∀ a ≤ 2 * n, ∀ b ≤ 2 * n, |(b : ℝ) - a| ≤ R k ω / h + 1 →
          |S b ω - S a ω| ≤ ε' * Real.sqrt ((2 * n : ℕ) : ℝ) :=
        fun a ha b hb hab => (hO a ha b hb hab).le
      have hpc := path_compare h hh (fun τ => ScheduledQueue.Stability.count h ξ U τ ω)
        (fun m => S m ω) t htpos (R k ω) hR hL _ hosc'
      have hQM : |Q t ω - M t ω| ≤ ε / 2 := by
        rw [hQS]
        simp only [hM_def]
        rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 htpos))]
        have hs2n : Real.sqrt ((2 * n : ℕ) : ℝ) ≤ Real.sqrt (2 / h) * Real.sqrt t := by
          rw [← Real.sqrt_mul (by positivity)]
          apply Real.sqrt_le_sqrt
          push_cast
          have : 2 / h * t = 2 * (t / h) := by ring
          rw [this]; linarith
        calc (Real.sqrt t)⁻¹ * |_| ≤ (Real.sqrt t)⁻¹ * (ε' * Real.sqrt ((2 * n : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hpc (inv_nonneg.2 (Real.sqrt_nonneg _))
          _ ≤ (Real.sqrt t)⁻¹ * (ε' * (Real.sqrt (2 / h) * Real.sqrt t)) := by gcongr
          _ = ε / 2 := by
            rw [hε']
            have : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 htpos).ne'
            field_simp
      have : ε ≤ |Q t ω - M t ω| := by
        have := hω
        simpa [Real.dist_eq] using this
      linarith
    · calc P (Gᶜ ∪ _) ≤ P Gᶜ + P (_ ∪ _) := measure_union_le _ _
        _ ≤ 0 + (P _ + P _) := add_le_add (le_of_eq hG) (measure_union_le _ _)
        _ = _ := zero_add _
  refine hfinal.congr (fun t => ae_of_all _ fun ω => rfl) (ae_of_all _ fun ω' => ?_)
  simp only
  rw [hvarY, ← mul_assoc, Real.sqrt_div' _ hh.le, div_eq_mul_inv, mul_comm (Real.sqrt h)⁻¹]
