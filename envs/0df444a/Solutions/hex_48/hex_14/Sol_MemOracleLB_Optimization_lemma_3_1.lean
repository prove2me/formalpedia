-- Prove2me | solution 1 for MemOracleLB.Optimization.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:12:19.389602+00:00
-- url     : https://prove2.me/submissions/4e5de566-aca7-465e-aecf-76fe4dd20b4e

import Mathlib
import Definitions.hex_12.hex_f7.Def_MemOracleLB_Optimization_Probability
import Theorems.hex_4c.hex_7b.Thm_ConvexOptimization_prekopa_leindler

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace MemOracleLB.Optimization.L31

variable {n : ℕ}



/-- The positivity set of a log-concave function is convex. -/
lemma lc_pos_convex {F : E n → ℝ} (hF : ConvexOptimization.LogConcaveOn Set.univ F) :
    Convex ℝ {x | 0 < F x} := by
  intro x hx y hy a b ha hb hab
  have h := hF.2 x trivial y trivial a b ha hb hab
  have : 0 < F x ^ a * F y ^ b := mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _)
  exact lt_of_lt_of_le this h

lemma lc_log_concave {F : E n → ℝ} (hF : ConvexOptimization.LogConcaveOn Set.univ F) :
    ConcaveOn ℝ {x | 0 < F x} (fun x => Real.log (F x)) := by
  refine ⟨lc_pos_convex hF, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := hF.2 x trivial y trivial a b ha hb hab
  have hx' : 0 < F x := hx
  have hy' : 0 < F y := hy
  have hp : 0 < F x ^ a * F y ^ b := mul_pos (Real.rpow_pos_of_pos hx' _) (Real.rpow_pos_of_pos hy' _)
  have := Real.log_le_log hp h
  rw [Real.log_mul (Real.rpow_pos_of_pos hx' _).ne' (Real.rpow_pos_of_pos hy' _).ne',
    Real.log_rpow hx', Real.log_rpow hy'] at this
  simpa [smul_eq_mul] using this

/-- Measurable log-concave version of a log-concave function. -/
lemma lc_regularize {F : E n → ℝ} (hF : ConvexOptimization.LogConcaveOn Set.univ F) :
    ∃ G : E n → ℝ, Measurable G ∧ ConvexOptimization.LogConcaveOn Set.univ G ∧
      G =ᵐ[volume] F := by
  classical
  set C := {x | 0 < F x} with hC
  set U := interior C
  have hUC : ∀ z ∈ U, 0 < F z := fun z hz => (interior_subset hz : z ∈ C)
  have hcont : ContinuousOn F U := by
    have h1 := (lc_log_concave hF).continuousOn_interior
    have h2 : ContinuousOn (fun x => Real.exp (Real.log (F x))) U :=
      Real.continuous_exp.comp_continuousOn h1
    refine h2.congr ?_
    intro x hx
    have : 0 < F x := hUC x hx
    simp [Real.exp_log this]
  refine ⟨U.piecewise F 0, ?_, ?_, ?_⟩
  · exact hcont.measurable_piecewise continuousOn_const isOpen_interior.measurableSet
  · refine ⟨?_, ?_⟩
    · intro x _
      by_cases hx : x ∈ U
      · simp [Set.piecewise, hx]; exact (hUC x hx).le
      · simp [Set.piecewise, hx]
    · intro x _ y _ a b ha hb hab
      have hUc : Convex ℝ U := (lc_pos_convex hF).interior
      rcases ha.eq_or_lt with ha0 | ha0
      · subst ha0
        have hb1 : b = 1 := by linarith
        subst hb1
        simp
      rcases hb.eq_or_lt with hb0 | hb0
      · subst hb0
        have ha1 : a = 1 := by linarith
        subst ha1
        simp
      by_cases hx : x ∈ U
      · by_cases hy : y ∈ U
        · have hxy : a • x + b • y ∈ U := hUc hx hy ha hb hab
          simp only [Set.piecewise, hx, hy, hxy, if_true]
          exact hF.2 x trivial y trivial a b ha hb hab
        · have h0 : (U.piecewise F 0) y = 0 := by simp [Set.piecewise, hy]
          rw [h0, Real.zero_rpow hb0.ne', mul_zero]
          by_cases hz : a • x + b • y ∈ U
          · simp [Set.piecewise, hz]; exact (hUC _ hz).le
          · simp [Set.piecewise, hz]
      · have h0 : (U.piecewise F 0) x = 0 := by simp [Set.piecewise, hx]
        rw [h0, Real.zero_rpow ha0.ne', zero_mul]
        by_cases hz : a • x + b • y ∈ U
        · simp [Set.piecewise, hz]; exact (hUC _ hz).le
        · simp [Set.piecewise, hz]
  · -- differ only on C \ interior C ⊆ frontier C
    have hfr : volume (frontier C) = 0 := (lc_pos_convex hF).addHaar_frontier volume
    have hsub : {x | (U.piecewise F 0) x ≠ F x} ⊆ frontier C := by
      intro x hx
      simp only [Set.mem_setOf_eq] at hx
      by_cases hxU : x ∈ U
      · simp [Set.piecewise, hxU] at hx
      · simp [Set.piecewise, hxU] at hx
        have hxC : x ∈ C := by
          rcases (hF.1 x trivial).lt_or_eq with h | h
          · exact h
          · exact absurd h hx
        exact ⟨subset_closure hxC, hxU⟩
    exact measure_mono_null hsub hfr


/-- Prékopa–Leindler for sets under a log-concave law. -/
lemma lc_measure_pl {F : E n → ℝ} (hF : ConvexOptimization.LogConcaveOn Set.univ F)
    {A B C : Set (E n)} (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hsub : ∀ a ∈ A, ∀ b ∈ B, (1 - l) • a + l • b ∈ C) :
    (volume.withDensity (fun x => ENNReal.ofReal (F x))) A ^ (1 - l) *
      (volume.withDensity (fun x => ENNReal.ofReal (F x))) B ^ l ≤
      (volume.withDensity (fun x => ENNReal.ofReal (F x))) C := by
  classical
  obtain ⟨G, hGm, hG, hGF⟩ := lc_regularize hF
  have hμ : volume.withDensity (fun x => ENNReal.ofReal (F x)) =
      volume.withDensity (fun x => ENNReal.ofReal (G x)) := by
    apply withDensity_congr_ae
    filter_upwards [hGF] with x hx
    rw [hx]
  rw [hμ, withDensity_apply _ hA, withDensity_apply _ hB, withDensity_apply _ hC,
    ← lintegral_indicator hA, ← lintegral_indicator hB, ← lintegral_indicator hC]
  have hm : Measurable (fun x => ENNReal.ofReal (G x)) := ENNReal.measurable_ofReal.comp hGm
  refine ConvexOptimization.prekopa_leindler l hl0 hl1 _ _ _ (hm.indicator hA)
    (hm.indicator hB) (hm.indicator hC) ?_
  intro x y
  by_cases hx : x ∈ A
  · by_cases hy : y ∈ B
    · have hz := hsub x hx y hy
      simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hy, Set.indicator_of_mem hz]
      have h1 := hG.2 x trivial y trivial (1 - l) l (by linarith) hl0.le (by ring)
      rw [ENNReal.ofReal_rpow_of_nonneg (hG.1 x trivial) (by linarith),
        ENNReal.ofReal_rpow_of_nonneg (hG.1 y trivial) hl0.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (hG.1 x trivial) _)]
      exact ENNReal.ofReal_le_ofReal h1
    · simp [Set.indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hl0]
  · simp [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos (by linarith : (0:ℝ) < 1 - l)]

lemma lc_measure_min {F : E n → ℝ} (hF : ConvexOptimization.LogConcaveOn Set.univ F)
    {A B C : Set (E n)} (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hsub : ∀ a ∈ A, ∀ b ∈ B, (1 - l) • a + l • b ∈ C)
    (hfin : (volume.withDensity (fun x => ENNReal.ofReal (F x))) A ≠ ⊤) :
    min ((volume.withDensity (fun x => ENNReal.ofReal (F x))) A)
      ((volume.withDensity (fun x => ENNReal.ofReal (F x))) B) ≤
      (volume.withDensity (fun x => ENNReal.ofReal (F x))) C := by
  set μ := volume.withDensity (fun x => ENNReal.ofReal (F x))
  have h := lc_measure_pl hF hA hB hC hl0 hl1 hsub
  set m := min (μ A) (μ B)
  have hmt : m ≠ ⊤ := ne_top_of_le_ne_top hfin (min_le_left _ _)
  by_cases hm0 : m = 0
  · rw [hm0]; exact bot_le
  calc m = m ^ (1 - l) * m ^ l := by
          rw [← ENNReal.rpow_add _ _ hm0 hmt]; simp
    _ ≤ μ A ^ (1 - l) * μ B ^ l := by
          gcongr
          · exact min_le_left _ _
          · exact min_le_right _ _
    _ ≤ μ C := h

/-- The central-mass lemma: a log-concave law putting mass at least `a` on both sides of a
slab `|Z| ≤ w` inside a convex set puts mass `a / ⌈w/s⌉` in the central slab of half-width `s`. -/
lemma central_mass {F : E n → ℝ} (hF : ConvexOptimization.LogConcaveOn Set.univ F)
    (hfin : IsFiniteMeasure (volume.withDensity (fun x => ENNReal.ofReal (F x))))
    (z : E n) {S : Set (E n)} (hSc : Convex ℝ S) (hSm : MeasurableSet S)
    {w s : ℝ} (hw : 0 < w) (hs : 0 < s) (a : ℝ≥0∞)
    (h1 : a ≤ (volume.withDensity (fun x => ENNReal.ofReal (F x)))
      (S ∩ {x | -w ≤ ⟪z, x⟫ ∧ ⟪z, x⟫ ≤ 0}))
    (h2 : a ≤ (volume.withDensity (fun x => ENNReal.ofReal (F x)))
      (S ∩ {x | 0 ≤ ⟪z, x⟫ ∧ ⟪z, x⟫ ≤ w})) :
    a ≤ (⌈w / s⌉₊ : ℝ≥0∞) * (volume.withDensity (fun x => ENNReal.ofReal (F x)))
      (S ∩ {x | -s ≤ ⟪z, x⟫ ∧ ⟪z, x⟫ ≤ s}) := by
  set μ := volume.withDensity (fun x => ENNReal.ofReal (F x))
  set I : ℝ → Set (E n) := fun c => S ∩ {x | c ≤ ⟪z, x⟫ ∧ ⟪z, x⟫ ≤ c + s} with hI
  have hIm : ∀ c, MeasurableSet (I c) := by
    intro c
    have hcm : Measurable (fun x : E n => ⟪z, x⟫) := (continuous_const.inner continuous_id).measurable
    exact hSm.inter ((measurableSet_le measurable_const hcm).inter (measurableSet_le hcm measurable_const))
  set φ : ℝ → ℝ≥0∞ := fun c => μ (I c)
  -- quasi-concavity
  have hq : ∀ x y w', x < y → y < w' → min (φ x) (φ w') ≤ φ y := by
    intro x y w' hxy hyw
    set l := (y - x) / (w' - x)
    have hl0 : 0 < l := div_pos (by linarith) (by linarith)
    have hl1 : l < 1 := (div_lt_one (by linarith)).2 (by linarith)
    refine lc_measure_min hF (hIm x) (hIm w') (hIm y) hl0 hl1 ?_ (measure_ne_top _ _)
    intro p hp q hq
    have hyl : y = (1 - l) * x + l * w' := by
      have hne : w' - x ≠ 0 := by linarith
      simp only [l]; field_simp; ring
    obtain ⟨hpS, hp1, hp2⟩ := hp
    obtain ⟨hqS, hq1, hq2⟩ := hq
    refine ⟨hSc hpS hqS (by linarith) hl0.le (by ring), ?_, ?_⟩
    · rw [inner_add_right, inner_smul_right, inner_smul_right, hyl]
      nlinarith
    · rw [inner_add_right, inner_smul_right, inner_smul_right, hyl]
      nlinarith
  set k := ⌈w / s⌉₊ with hk
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
    simp only [k, ne_eq, Nat.ceil_eq_zero, not_le]; exact div_pos hw hs)
  have hwk : w ≤ k * s := by
    have := Nat.le_ceil (w / s)
    rw [div_le_iff₀ hs] at this; exact this
  -- coverings
  have hcov : ∀ t : ℝ, 0 ≤ t → t ≤ w → ∃ j ∈ Finset.range k, j * s ≤ t ∧ t ≤ (j + 1) * s := by
    intro t ht0 htw
    refine ⟨min ⌊t / s⌋₊ (k - 1), ?_, ?_, ?_⟩
    · simp only [Finset.mem_range]; omega
    · calc ((min ⌊t / s⌋₊ (k - 1) : ℕ) : ℝ) * s ≤ (⌊t / s⌋₊ : ℝ) * s := by
            gcongr; exact_mod_cast min_le_left _ _
        _ ≤ t / s * s := by gcongr; exact Nat.floor_le (div_nonneg ht0 hs.le)
        _ = t := by field_simp
    · rcases le_total ⌊t / s⌋₊ (k - 1) with h | h
      · rw [min_eq_left h]
        have := Nat.lt_floor_add_one (t / s)
        rw [div_lt_iff₀ hs] at this; linarith
      · rw [min_eq_right h]
        have : ((k - 1 : ℕ) : ℝ) + 1 = k := by
          rw [Nat.cast_sub hk1]; simp
        rw [this]; linarith
  have hneg : a ≤ ∑ j ∈ Finset.range k, φ (-((j + 1) * s)) := by
    refine h1.trans ((measure_mono ?_).trans (measure_biUnion_finset_le _ _))
    intro x ⟨hxS, hx1, hx2⟩
    obtain ⟨j, hj, hj1, hj2⟩ := hcov (-⟪z, x⟫) (by linarith) (by linarith)
    simp only [Set.mem_iUnion]
    exact ⟨j, hj, hxS, by linarith, by linarith⟩
  have hpos : a ≤ ∑ j ∈ Finset.range k, φ (j * s) := by
    refine h2.trans ((measure_mono ?_).trans (measure_biUnion_finset_le _ _))
    intro x ⟨hxS, hx1, hx2⟩
    obtain ⟨j, hj, hj1, hj2⟩ := hcov (⟪z, x⟫) hx1 hx2
    simp only [Set.mem_iUnion]
    exact ⟨j, hj, hxS, by linarith, by linarith⟩
  have hcent : φ (-s) ≤ μ (S ∩ {x | -s ≤ ⟪z, x⟫ ∧ ⟪z, x⟫ ≤ s}) := by
    apply measure_mono
    intro x ⟨hxS, hx1, hx2⟩
    exact ⟨hxS, hx1, by linarith⟩
  have key : a ≤ k * φ (-s) := by
    by_cases hall : ∀ j ∈ Finset.range k, φ (-((j + 1) * s)) ≤ φ (-s)
    · calc a ≤ ∑ j ∈ Finset.range k, φ (-((j + 1) * s)) := hneg
        _ ≤ ∑ j ∈ Finset.range k, φ (-s) := Finset.sum_le_sum hall
        _ = k * φ (-s) := by simp
    · push_neg at hall
      obtain ⟨j, hj, hlt⟩ := hall
      have hj1 : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with h | h
        · subst h; simp at hlt
        · exact h
      have hall2 : ∀ j' ∈ Finset.range k, φ (j' * s) ≤ φ (-s) := by
        intro j' _
        have hx : -((j + 1) * s) < -s := by
          have : (1:ℝ) ≤ j := by exact_mod_cast hj1
          nlinarith
        have hy : -s < j' * s := by
          have : (0:ℝ) ≤ j' := by positivity
          nlinarith
        have := hq _ _ _ hx hy
        rcases le_total (φ (-((j + 1) * s))) (φ (j' * s)) with h | h
        · rw [min_eq_left h] at this; exact absurd this (not_le.mpr hlt)
        · rw [min_eq_right h] at this; exact this
      calc a ≤ ∑ j ∈ Finset.range k, φ (j * s) := hpos
        _ ≤ ∑ j ∈ Finset.range k, φ (-s) := Finset.sum_le_sum hall2
        _ = k * φ (-s) := by simp
  exact key.trans (by gcongr)





lemma memLp_inner_of_cov {μ : Measure (E n)} [IsProbabilityMeasure μ] {b : ℝ}
    (hc : CovarianceBound μ b) (z : E n) : MemLp (fun x => ⟪z, x⟫) 2 μ := by
  have hm : AEStronglyMeasurable (fun x : E n => ⟪z, x⟫) μ :=
    (continuous_const.inner continuous_id).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  refine Integrable.mono' (hc.1.const_mul (‖z‖ ^ 2)) (hm.pow 2) ?_
  refine Filter.Eventually.of_forall (fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow, ← mul_pow, sq_abs]
  have := abs_real_inner_le_norm z x
  exact pow_le_pow_left₀ (abs_nonneg _) this 2 |>.trans_eq' (by rw [sq_abs])

/-- Strip mass from both-sided mass: Chebyshev with the variance bound. -/
lemma strip_mass {μ : Measure (E n)} [IsProbabilityMeasure μ] (hn : 0 < n)
    (hc : CovarianceBound μ (1 / (n : ℝ))) {z : E n} (hz : ‖z‖ = 1) (E' : Set (E n))
    (hneg : (1 / 1024 : ℝ≥0∞) ≤ μ (E' ∩ {x | ⟪z, x⟫ < 0}))
    (hpos : (1 / 1024 : ℝ≥0∞) ≤ μ (E' ∩ {x | 0 < ⟪z, x⟫})) :
    (3 / 4096 : ℝ≥0∞) ≤ μ (E' ∩ {x | -(96 / Real.sqrt n) ≤ ⟪z, x⟫ ∧ ⟪z, x⟫ ≤ 0}) ∧
    (3 / 4096 : ℝ≥0∞) ≤ μ (E' ∩ {x | 0 ≤ ⟪z, x⟫ ∧ ⟪z, x⟫ ≤ 96 / Real.sqrt n}) := by
  set Y : E n → ℝ := fun x => ⟪z, x⟫ with hY
  have hYm : Measurable Y := (continuous_const.inner continuous_id).measurable
  have hL := memLp_inner_of_cov hc z
  set r := Real.sqrt n with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hrr : r ^ 2 = n := Real.sq_sqrt (by positivity)
  have hvar : variance Y μ ≤ 1 / r ^ 2 := by
    have := hc.2 z; rw [hz, one_pow, mul_one, ← hrr] at this; exact this
  set M := μ[Y]
  -- probabilities of the two sides
  have hnegR : (1 / 1024 : ℝ) ≤ μ.real {x | Y x < 0} := by
    have h := hneg.trans (measure_mono (Set.inter_subset_right))
    rw [Measure.real]; exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1
      (by simpa [ENNReal.ofReal_div_of_pos] using h)
  have hposR : (1 / 1024 : ℝ) ≤ μ.real {x | 0 < Y x} := by
    have h := hpos.trans (measure_mono (Set.inter_subset_right))
    rw [Measure.real]; exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1
      (by simpa [ENNReal.ofReal_div_of_pos] using h)
  have hVeq : variance Y μ = ∫ x, (Y x - M) ^ 2 ∂μ := variance_eq_integral hYm.aemeasurable
  have hint2 : Integrable (fun x => (Y x - M) ^ 2) μ := (hL.sub (memLp_const M)).integrable_sq
  -- mean bound: (1/1024) M^2 ≤ Var
  have hmean : (1 / 1024 : ℝ) * M ^ 2 ≤ variance Y μ := by
    rw [hVeq]
    rcases le_total 0 M with hM | hM
    · have hs : MeasurableSet {x | Y x < 0} := measurableSet_lt hYm measurable_const
      calc (1 / 1024 : ℝ) * M ^ 2 ≤ μ.real {x | Y x < 0} * M ^ 2 := by gcongr
        _ = ∫ x, ({x | Y x < 0} : Set (E n)).indicator (fun _ => M ^ 2) x ∂μ := by
            rw [integral_indicator_const _ hs]; simp [smul_eq_mul]
        _ ≤ ∫ x, (Y x - M) ^ 2 ∂μ := by
            refine integral_mono ((integrable_const _).indicator hs) hint2 (fun x => ?_)
            by_cases hx : Y x < 0
            · rw [Set.indicator_apply, if_pos (show x ∈ {x | Y x < 0} from hx)]; nlinarith
            · rw [Set.indicator_apply, if_neg (show x ∉ {x | Y x < 0} from hx)]; positivity
    · have hs : MeasurableSet {x | 0 < Y x} := measurableSet_lt measurable_const hYm
      calc (1 / 1024 : ℝ) * M ^ 2 ≤ μ.real {x | 0 < Y x} * M ^ 2 := by gcongr
        _ = ∫ x, ({x | 0 < Y x} : Set (E n)).indicator (fun _ => M ^ 2) x ∂μ := by
            rw [integral_indicator_const _ hs]; simp [smul_eq_mul]
        _ ≤ ∫ x, (Y x - M) ^ 2 ∂μ := by
            refine integral_mono ((integrable_const _).indicator hs) hint2 (fun x => ?_)
            by_cases hx : 0 < Y x
            · rw [Set.indicator_apply, if_pos (show x ∈ {x | 0 < Y x} from hx)]; nlinarith
            · rw [Set.indicator_apply, if_neg (show x ∉ {x | 0 < Y x} from hx)]; positivity
  have hMb : |M| * r ≤ 32 := by
    have h1 : (|M| * r) ^ 2 ≤ 32 ^ 2 := by
      rw [mul_pow, sq_abs]
      have := hmean.trans hvar
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
      have h2 : M ^ 2 * r ^ 2 ≤ 1024 := by nlinarith
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).1 h1
  -- tail
  have htail : μ {x | 96 / r < |Y x|} ≤ 1 / 4096 := by
    have hc64 : (0 : ℝ) < 64 / r := by positivity
    have hsub : {x | 96 / r < |Y x|} ⊆ {x | 64 / r ≤ |Y x - M|} := by
      intro x hx
      simp only [Set.mem_setOf_eq] at hx ⊢
      have hM' : |M| ≤ 32 / r := by rw [le_div_iff₀ hr0]; exact hMb
      have : |Y x| ≤ |Y x - M| + |M| := by
        have := abs_add_le (Y x - M) M; simpa using this
      have e : 96 / r = 64 / r + 32 / r := by ring
      linarith
    refine (measure_mono hsub).trans ((meas_ge_le_variance_div_sq hL hc64).trans ?_)
    have : variance Y μ / (64 / r) ^ 2 ≤ 1 / 4096 := by
      rw [div_le_iff₀ (by positivity)]
      calc variance Y μ ≤ 1 / r ^ 2 := hvar
        _ = 1 / 4096 * (64 / r) ^ 2 := by field_simp; ring
    calc ENNReal.ofReal (variance Y μ / (64 / r) ^ 2) ≤ ENNReal.ofReal (1 / 4096) :=
          ENNReal.ofReal_le_ofReal this
      _ = 1 / 4096 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have hfinal : ∀ T U : Set (E n), (1 / 1024 : ℝ≥0∞) ≤ μ (E' ∩ T) →
      (∀ x ∈ E' ∩ T, |Y x| ≤ 96 / r → x ∈ U) → (3 / 4096 : ℝ≥0∞) ≤ μ U := by
    intro T U hT hU
    have hsub : E' ∩ T ⊆ U ∪ {x | 96 / r < |Y x|} := by
      intro x hx
      by_cases h : |Y x| ≤ 96 / r
      · exact Or.inl (hU x hx h)
      · exact Or.inr (not_le.1 h)
    have h := hT.trans ((measure_mono hsub).trans (measure_union_le _ _))
    have h2 : (1 / 1024 : ℝ≥0∞) ≤ μ U + 1 / 4096 := h.trans (by gcongr)
    have e : (3 / 4096 : ℝ≥0∞) + 1 / 4096 = 1 / 1024 := by
      rw [ENNReal.div_add_div_same]
      rw [ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      norm_num
    rw [← e] at h2
    exact (ENNReal.add_le_add_iff_right (by simp)).1 h2
  refine ⟨hfinal _ _ hneg ?_, hfinal _ _ hpos ?_⟩
  · rintro x ⟨hxE, hx⟩ hb
    simp only [Set.mem_setOf_eq] at hx
    exact ⟨hxE, by have := neg_abs_le (Y x); linarith, hx.le⟩
  · rintro x ⟨hxE, hx⟩ hb
    simp only [Set.mem_setOf_eq] at hx
    exact ⟨hxE, hx.le, by have := le_abs_self (Y x); linarith⟩




/-- The square matrix with rows `B` and last row `y`. -/
noncomputable def appendRow {m : ℕ} (B : Fin m → E (m + 1)) (y : E (m + 1)) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun r j => if h : r.val < m then B ⟨r.val, h⟩ j else y j

lemma projectedSign_eq {m : ℕ} (u : E (m + 1)) (B : Fin m → E (m + 1)) :
    projectedSign u B = Real.sign (appendRow B u).det := rfl

lemma det_appendRow {m : ℕ} (B : Fin m → E (m + 1)) (y : E (m + 1)) :
    (appendRow B y).det = (-1) ^ m * ⟪cofactorNormal B, y⟫ := by
  rw [Matrix.det_succ_row _ (Fin.last m)]
  simp only [cofactorNormal, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have h1 : (appendRow B y) (Fin.last m) j = y j := by simp [appendRow]
  have h2 : (appendRow B y).submatrix (Fin.last m).succAbove j.succAbove =
      fun r k => B r (j.succAbove k) := by
    ext r k
    simp [appendRow, Matrix.submatrix, Fin.succAbove_last]
  rw [h1, h2]
  simp only [Fin.val_last, pow_add, WithLp.ofLp_toLp]
  ring

lemma cofactor_orth {m : ℕ} (B : Fin m → E (m + 1)) (j : Fin m) :
    ⟪cofactorNormal B, B j⟫ = 0 := by
  have h : (appendRow B (B j)).det = 0 := by
    apply Matrix.det_zero_of_row_eq (i := Fin.castSucc j) (j := Fin.last m)
    · exact (Fin.castSucc_lt_last j).ne
    · ext k; simp [appendRow]
  rw [det_appendRow] at h
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h (pow_ne_zero _ (by norm_num))
  · exact h

lemma indep_of_cofactor_ne {m : ℕ} (B : Fin m → E (m + 1)) (h : cofactorNormal B ≠ 0) :
    LinearIndependent ℝ B := by
  obtain ⟨j, hj⟩ : ∃ j, cofactorNormal B j ≠ 0 := by
    by_contra hc; push_neg at hc
    exact h (by ext j; simp [hc j])
  have hdet : Matrix.det (fun r k => B r (j.succAbove k)) ≠ 0 := by
    intro h0; apply hj; simp [cofactorNormal, h0]
  have hli := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  let π : E (m + 1) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun x k => x (j.succAbove k)
      map_add' := by intro x y; ext k; simp
      map_smul' := by intro c x; ext k; simp }
  exact LinearIndependent.of_comp π hli

lemma norm_normal_of_dist {m : ℕ} {B : Fin m → E (m + 1)} {u : E (m + 1)} (hu : ‖u‖ = 1)
    {ε : ℝ} (hε : ε < 1) (h : projectiveDistance (normal B) u ≤ ε) :
    cofactorNormal B ≠ 0 ∧ ‖normal B‖ = 1 := by
  have hc : cofactorNormal B ≠ 0 := by
    intro h0
    simp [projectiveDistance, normal, unit, h0, hu] at h
    linarith
  refine ⟨hc, ?_⟩
  simp only [normal, unit, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hc)


lemma others_set_eq {m : ℕ} (A : Fin m → E (m + 1)) (i : Fin m) (X : E (m + 1)) :
    {x | ∃ j, j ≠ i ∧ Function.update A i X j = x} = {x | ∃ j, j ≠ i ∧ A j = x} := by
  ext x; constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, by simp [Function.update_of_ne hj]⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, by simp [Function.update_of_ne hj]⟩

lemma geom_basis {m : ℕ} (A : Fin m → E (m + 1)) (i : Fin m) {u : E (m + 1)} (hu : ‖u‖ = 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) {z : E (m + 1)} (hz : ‖z‖ = 1)
    (hzA : ∀ j, j ≠ i → ⟪z, A j⟫ = 0) (hzu : ⟪z, u⟫ = 0)
    (hX0 : ∃ X₀, projectiveDistance (normal (Function.update A i X₀)) u ≤ ε) :
    ∃ e : E (m + 1), ‖e‖ = 1 ∧ ⟪z, e⟫ = 0 ∧
      (∀ y ∈ Submodule.span ℝ {x | ∃ j, j ≠ i ∧ A j = x}, ⟪e, y⟫ = 0) ∧
      ∀ x : E (m + 1), (∀ y ∈ Submodule.span ℝ {x | ∃ j, j ≠ i ∧ A j = x}, ⟪x, y⟫ = 0) →
        x = ⟪z, x⟫ • z + ⟪e, x⟫ • e := by
  classical
  set H : Submodule ℝ (E (m + 1)) := Submodule.span ℝ {x | ∃ j, j ≠ i ∧ A j = x} with hH
  set L := Hᗮ with hL
  -- independence of the other rows
  obtain ⟨X₀, hX₀⟩ := hX0
  have hcof := (norm_normal_of_dist hu (by linarith) hX₀).1
  have hind := indep_of_cofactor_ne _ hcof
  let b : {j // j ≠ i} → E (m + 1) := fun j => A j
  have hb : LinearIndependent ℝ b := by
    have heq : b = Function.update A i X₀ ∘ Subtype.val := by
      funext j; simp [b, Function.update_of_ne j.2]
    rw [heq]; exact hind.comp _ Subtype.val_injective
  have hHb : H = Submodule.span ℝ (Set.range b) := by
    rw [hH]; congr 1
    ext x; constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨j.1, j.2, rfl⟩
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (fun h => by subst h; exact i.elim0)
  have hfH : Module.finrank ℝ H = m - 1 := by
    rw [hHb, finrank_span_eq_card hb]; simp
  have hfL : Module.finrank ℝ L = 2 := by
    apply Submodule.finrank_add_finrank_orthogonal'
    rw [hfH, finrank_euclideanSpace_fin]; omega
  -- membership facts
  have hHorth : ∀ y ∈ H, ∀ v : E (m + 1), (∀ j, j ≠ i → ⟪v, A j⟫ = 0) → ⟪v, y⟫ = 0 := by
    intro y hy v hv
    induction hy using Submodule.span_induction with
    | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; exact hv j hj
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]
  have hmemL : ∀ v : E (m + 1), (∀ j, j ≠ i → ⟪v, A j⟫ = 0) → v ∈ L := by
    intro v hv
    rw [hL, Submodule.mem_orthogonal]
    intro y hy
    rw [real_inner_comm]; exact hHorth y hy v hv
  have hzL : z ∈ L := hmemL z hzA
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; norm_num at hz
  set Z1 : Submodule ℝ (E (m + 1)) := ℝ ∙ z
  have hZ1L : Z1 ≤ L := by
    rw [Submodule.span_singleton_le_iff_mem]; exact hzL
  have hfK : Module.finrank ℝ (Z1ᗮ ⊓ L : Submodule ℝ (E (m + 1))) = 1 := by
    apply Submodule.finrank_add_inf_finrank_orthogonal' hZ1L
    rw [finrank_span_singleton hz0, hfL]
  set K : Submodule ℝ (E (m + 1)) := Z1ᗮ ⊓ L
  have hKne : K ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hfK; norm_num at hfK
  obtain ⟨e', he'K, he'0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKne
  set e := ‖e'‖⁻¹ • e'
  have he : ‖e‖ = 1 := by
    simp only [e, norm_smul, norm_inv, norm_norm]; exact inv_mul_cancel₀ (norm_ne_zero_iff.2 he'0)
  have heK : e ∈ K := K.smul_mem _ he'K
  have heL : e ∈ L := (Submodule.mem_inf.1 heK).2
  have hze : ⟪z, e⟫ = 0 := by
    have := (Submodule.mem_inf.1 heK).1
    rw [Submodule.mem_orthogonal] at this
    exact this z (Submodule.mem_span_singleton_self z)
  have hzz : ⟪z, z⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hz]; norm_num
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  -- decomposition in L
  have hdec : ∀ x ∈ L, x = ⟪z, x⟫ • z + ⟪e, x⟫ • e := by
    intro x hx
    set r := x - ⟪z, x⟫ • z - ⟪e, x⟫ • e with hr
    have hrL : r ∈ L := L.sub_mem (L.sub_mem hx (L.smul_mem _ hzL)) (L.smul_mem _ heL)
    have hrz : ⟪z, r⟫ = 0 := by
      simp only [hr, inner_sub_right, inner_smul_right, hzz, hze]; ring
    have hre : ⟪e, r⟫ = 0 := by
      simp only [hr, inner_sub_right, inner_smul_right, hee, real_inner_comm z e, hze]; ring
    have hrK : r ∈ K := by
      refine Submodule.mem_inf.2 ⟨?_, hrL⟩
      rw [Submodule.mem_orthogonal]
      intro y hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      rw [inner_smul_left, hrz]; simp
    have h1 := (finrank_eq_one_iff_of_nonzero' (⟨e, heK⟩ : K) (by
      intro h; apply he'0; have := congrArg Subtype.val h
      simp only [Submodule.coe_zero] at this
      have hn : ‖e‖ = 0 := by rw [this, norm_zero]
      rw [he] at hn; norm_num at hn)).1 hfK ⟨r, hrK⟩
    obtain ⟨c, hc⟩ := h1
    have hc' : c • e = r := congrArg Subtype.val hc
    have : c = 0 := by
      have := hre; rw [← hc', inner_smul_right, hee] at this; linarith
    have hr0 : r = 0 := by rw [← hc', this, zero_smul]
    rw [hr] at hr0
    have : x = ⟪z, x⟫ • z + ⟪e, x⟫ • e := by
      rw [sub_sub, sub_eq_zero] at hr0; exact hr0
    exact this
  refine ⟨e, he, hze, fun y hy => ?_, fun x hx => hdec x ?_⟩
  · rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).1 heL y hy
  · rw [hL, Submodule.mem_orthogonal]; intro y hy; rw [real_inner_comm]; exact hx y hy

/-- Geometric core of Lemma 3.1 for a fixed set of other rows. -/
lemma geom_core {m : ℕ} (A : Fin m → E (m + 1)) (i : Fin m) {u : E (m + 1)} (hu : ‖u‖ = 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) {z : E (m + 1)} (hz : ‖z‖ = 1)
    (hzA : ∀ j, j ≠ i → ⟪z, A j⟫ = 0) (hzu : ⟪z, u⟫ = 0)
    (hX0 : ∃ X₀, projectiveDistance (normal (Function.update A i X₀)) u ≤ ε) :
    ∃ e : E (m + 1), ∀ X : E (m + 1),
      (projectiveDistance (normal (Function.update A i X)) u ≤ ε →
        ⟪e, X⟫ ^ 2 ≤ 4 * ε ^ 2 * ⟪z, X⟫ ^ 2) ∧
      rowResidual (Function.update A i X) i ^ 2 ≤ ⟪e, X⟫ ^ 2 + ⟪z, X⟫ ^ 2 := by
  classical
  obtain ⟨e, he, hze, heH, hdec⟩ := geom_basis A i hu hε0 hε hz hzA hzu hX0
  set H : Submodule ℝ (E (m + 1)) := Submodule.span ℝ {x | ∃ j, j ≠ i ∧ A j = x} with hH
  have hHorth : ∀ y ∈ H, ∀ v : E (m + 1), (∀ j, j ≠ i → ⟪v, A j⟫ = 0) → ⟪v, y⟫ = 0 := by
    intro y hy v hv
    induction hy using Submodule.span_induction with
    | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; exact hv j hj
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]
  have hzz : ⟪z, z⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hz]; norm_num
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  refine ⟨e, fun X => ?_⟩
  obtain ⟨h, hh, q, hq, hXq⟩ := H.exists_add_mem_mem_orthogonal X
  have hzh : ⟪z, h⟫ = 0 := hHorth h hh z hzA
  have heh : ⟪e, h⟫ = 0 := heH h hh
  have hZq : ⟪z, X⟫ = ⟪z, q⟫ := by rw [hXq, inner_add_right, hzh, zero_add]
  have hTq : ⟪e, X⟫ = ⟪e, q⟫ := by rw [hXq, inner_add_right, heh, zero_add]
  have hqdec := hdec q (fun y hy => by
    rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).1 hq y hy)
  have hqn : ‖q‖ ^ 2 = ⟪z, q⟫ ^ 2 + ⟪e, q⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [hqdec]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hzz, hee,
      hze, real_inner_comm z e, conj_trivial]
    ring
  refine ⟨fun hE => ?_, ?_⟩
  · obtain ⟨hcX, hvn⟩ := norm_normal_of_dist hu (by linarith) hE
    set v := normal (Function.update A i X)
    have hvrow : ∀ j, ⟪v, Function.update A i X j⟫ = 0 := by
      intro j
      simp only [v, normal, unit, inner_smul_left, cofactor_orth, mul_zero]
    have hvL : ∀ y ∈ H, ⟪v, y⟫ = 0 := fun y hy => hHorth y hy v (fun j hj => by
      have := hvrow j; rwa [Function.update_of_ne hj] at this)
    have hvX : ⟪v, X⟫ = 0 := by have := hvrow i; rwa [Function.update_self] at this
    have hvh : ⟪v, h⟫ = 0 := hHorth h hh v (fun j hj => by
      have := hvrow j; rwa [Function.update_of_ne hj] at this)
    have hvq : ⟪v, q⟫ = 0 := by
      have := hvX; rw [hXq, inner_add_right, hvh, zero_add] at this; exact this
    have hvdec := hdec v hvL
    set a := ⟪z, v⟫
    set bb := ⟪e, v⟫
    have hab : a ^ 2 + bb ^ 2 = 1 := by
      have : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hvn]; norm_num
      rw [hvdec] at this
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hzz, hee,
        hze, real_inner_comm z e, conj_trivial] at this
      nlinarith [this]
    have horth : a * ⟪z, q⟫ + bb * ⟪e, q⟫ = 0 := by
      have := hvq; rw [hvdec] at this
      simp only [inner_add_left, inner_smul_left, conj_trivial] at this
      exact this
    have ha : |a| ≤ ε := by
      have hunitv : unit v = v := by simp [unit, hvn]
      have hunitu : unit u = u := by simp [unit, hu]
      have h1 : |a| ≤ ‖unit v - unit u‖ := by
        rw [hunitv, hunitu]
        have : a = ⟪z, v - u⟫ := by rw [inner_sub_right, hzu, sub_zero]
        rw [this]; exact (abs_real_inner_le_norm z _).trans (by rw [hz, one_mul])
      have h2 : |a| ≤ ‖unit v + unit u‖ := by
        rw [hunitv, hunitu]
        have : a = ⟪z, v + u⟫ := by rw [inner_add_right, hzu, add_zero]
        rw [this]; exact (abs_real_inner_le_norm z _).trans (by rw [hz, one_mul])
      exact (le_min h1 h2).trans hE
    have ha2 : a ^ 2 ≤ ε ^ 2 := by
      have := abs_le_abs ha (by linarith [abs_nonneg a])
      nlinarith [sq_abs a, abs_nonneg a]
    rw [hZq, hTq]
    have hb2 : bb ^ 2 * ⟪e, q⟫ ^ 2 = a ^ 2 * ⟪z, q⟫ ^ 2 := by
      have : bb * ⟪e, q⟫ = -(a * ⟪z, q⟫) := by linarith
      calc bb ^ 2 * ⟪e, q⟫ ^ 2 = (bb * ⟪e, q⟫) ^ 2 := by ring
        _ = (a * ⟪z, q⟫) ^ 2 := by rw [this]; ring
        _ = a ^ 2 * ⟪z, q⟫ ^ 2 := by ring
    have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
    have hbb : 3 / 4 ≤ bb ^ 2 := by linarith
    clear_value a bb v
    generalize ⟪e, q⟫ = T at hb2 ⊢
    generalize ⟪z, q⟫ = Zq at hb2 ⊢
    have h1 := mul_le_mul_of_nonneg_right hbb (sq_nonneg T)
    have h2 := mul_le_mul_of_nonneg_right ha2 (sq_nonneg Zq)
    have h3 : 0 ≤ ε ^ 2 * Zq ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  · rw [hZq, hTq, show ⟪e, q⟫ ^ 2 + ⟪z, q⟫ ^ 2 = ‖q‖ ^ 2 by rw [hqn]; ring]
    have hres : rowResidual (Function.update A i X) i ≤ ‖q‖ := by
      unfold rowResidual
      rw [others_set_eq, Function.update_self]
      have := Metric.infDist_le_dist_of_mem (x := X) (s := (H : Set (E (m + 1)))) hh
      rw [dist_eq_norm] at this
      have e2 : X - h = q := by rw [hXq]; abel
      rw [e2] at this
      exact this
    have h0 : 0 ≤ rowResidual (Function.update A i X) i := Metric.infDist_nonneg
    exact pow_le_pow_left₀ h0 hres 2


lemma appendRow_update {m : ℕ} (A : Fin m → E (m + 1)) (i : Fin m) (u X : E (m + 1)) :
    appendRow (Function.update A i X) u =
      (appendRow A u).updateRow (Fin.castSucc i) (fun j => X j) := by
  ext r j
  by_cases hr : r = Fin.castSucc i
  · subst hr; simp [appendRow, Matrix.updateRow_self]
  · rw [Matrix.updateRow_ne hr]
    simp only [appendRow]
    split_ifs with h
    · have : (⟨r.val, h⟩ : Fin m) ≠ i := by
        intro h'; apply hr; ext; simp [← h']
      rw [Function.update_of_ne this]
    · rfl

/-- The projected determinant is a linear functional of row `i`, represented by a vector
orthogonal to the other rows and to `u`. -/
lemma det_linear {m : ℕ} (A : Fin m → E (m + 1)) (i : Fin m) (u : E (m + 1)) :
    ∃ w : E (m + 1), (∀ X, (appendRow (Function.update A i X) u).det = ⟪w, X⟫) ∧
      (∀ j, j ≠ i → ⟪w, A j⟫ = 0) ∧ ⟪w, u⟫ = 0 := by
  classical
  let Lm : E (m + 1) →ₗ[ℝ] ℝ :=
    { toFun := fun X => (appendRow (Function.update A i X) u).det
      map_add' := by
        intro X Y
        simp only [appendRow_update]
        have : (fun j => (X + Y) j) = (fun j => X j) + (fun j => Y j) := by ext j; simp
        rw [this, Matrix.det_updateRow_add]
      map_smul' := by
        intro c X
        simp only [appendRow_update, RingHom.id_apply, smul_eq_mul]
        have : (fun j => (c • X) j) = c • (fun j => X j) := by ext j; simp
        rw [this, Matrix.det_updateRow_smul] }
  refine ⟨(InnerProductSpace.toDual ℝ (E (m + 1))).symm (LinearMap.toContinuousLinearMap Lm),
    fun X => ?_, fun j hj => ?_, ?_⟩
  · rw [InnerProductSpace.toDual_symm_apply]; rfl
  · rw [InnerProductSpace.toDual_symm_apply]
    show (appendRow (Function.update A i (A j)) u).det = 0
    apply Matrix.det_zero_of_row_eq (i := Fin.castSucc i) (j := Fin.castSucc j)
    · intro h; exact hj (Fin.castSucc_injective _ h).symm
    · ext k; simp [appendRow, Function.update_of_ne hj]
  · rw [InnerProductSpace.toDual_symm_apply]
    show (appendRow (Function.update A i u) u).det = 0
    apply Matrix.det_zero_of_row_eq (i := Fin.castSucc i) (j := Fin.last m)
    · exact (Fin.castSucc_lt_last i).ne
    · ext k; simp [appendRow]



lemma sign_lt_zero_iff' (r : ℝ) : Real.sign r < 0 ↔ r < 0 := by
  rcases lt_trichotomy r 0 with h | h | h
  · simp [Real.sign_of_neg h, h]
  · subst h; simp
  · simp [Real.sign_of_pos h, h.le, not_lt.2 h.le]

lemma sign_pos_iff' (r : ℝ) : 0 < Real.sign r ↔ 0 < r := by
  rcases lt_trichotomy r 0 with h | h | h
  · simp [Real.sign_of_neg h, h.le, not_lt.2 h.le]
  · subst h; simp
  · simp [Real.sign_of_pos h, h]

/-- Constant of Lemma 3.1 before averaging over good pairs. -/
lemma good_resid {m : ℕ} (ν : Measure (E (m + 1))) [IsProbabilityMeasure ν]
    (hlc : LogConcaveLaw ν) (hcov : CovarianceBound ν (1 / (m + 1 : ℝ)))
    (A : Fin m → E (m + 1)) (i : Fin m) {u : E (m + 1)} (hu : ‖u‖ = 1) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1)
    (hneg : (1 / 1024 : ℝ≥0∞) ≤ ν ({x | projectiveDistance (normal (Function.update A i x)) u ≤
        t / 384} ∩ {x | projectedSign u (Function.update A i x) < 0}))
    (hpos : (1 / 1024 : ℝ≥0∞) ≤ ν ({x | projectiveDistance (normal (Function.update A i x)) u ≤
        t / 384} ∩ {x | 0 < projectedSign u (Function.update A i x)})) :
    ENNReal.ofReal (3 / (4096 * 193) * t) ≤
      ν {x | rowResidual (Function.update A i x) i ≤ t / Real.sqrt (m + 1)} := by
  classical
  obtain ⟨w, hw, hwA, hwu⟩ := det_linear A i u
  set E' := {x | projectiveDistance (normal (Function.update A i x)) u ≤ t / 384} with hE'
  have hsgn : ∀ x, projectedSign u (Function.update A i x) = Real.sign ⟪w, x⟫ := by
    intro x; rw [projectedSign_eq, hw]
  have hw0 : w ≠ 0 := by
    intro h
    have : E' ∩ {x | projectedSign u (Function.update A i x) < 0} = ∅ := by
      ext x; simp [hsgn, h]
    rw [this, measure_empty] at hneg; norm_num at hneg
  set z := ‖w‖⁻¹ • w with hzdef
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hz : ‖z‖ = 1 := by
    simp only [z, norm_smul, norm_inv, norm_norm]; exact inv_mul_cancel₀ hwn.ne'
  have hzx : ∀ x, ⟪z, x⟫ = ‖w‖⁻¹ * ⟪w, x⟫ := by intro x; simp [z, inner_smul_left]
  have hzneg : ∀ x, ⟪z, x⟫ < 0 ↔ ⟪w, x⟫ < 0 := by
    intro x; rw [hzx]; constructor
    · intro h; by_contra h'; push_neg at h'; have := mul_nonneg (inv_nonneg.2 hwn.le) h'; linarith
    · intro h; exact mul_neg_of_pos_of_neg (inv_pos.2 hwn) h
  have hzpos : ∀ x, 0 < ⟪z, x⟫ ↔ 0 < ⟪w, x⟫ := by
    intro x; rw [hzx]; constructor
    · intro h; by_contra h'; push_neg at h'
      have := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hwn.le) h'; linarith
    · intro h; exact mul_pos (inv_pos.2 hwn) h
  have hzA : ∀ j, j ≠ i → ⟪z, A j⟫ = 0 := by intro j hj; rw [hzx, hwA j hj, mul_zero]
  have hzu : ⟪z, u⟫ = 0 := by rw [hzx, hwu, mul_zero]
  have hX0 : ∃ X₀, projectiveDistance (normal (Function.update A i X₀)) u ≤ t / 384 := by
    by_contra hc; push_neg at hc
    have : E' = ∅ := by ext x; simp [E', not_le.2 (hc x)]
    rw [this, Set.empty_inter, measure_empty] at hneg; norm_num at hneg
  obtain ⟨e, he⟩ := geom_core A i hu (by positivity) (by linarith) hz hzA hzu hX0
  -- strip masses
  have hcov' : CovarianceBound ν (1 / ((m + 1 : ℕ) : ℝ)) := by push_cast; exact hcov
  have hneg' : (1 / 1024 : ℝ≥0∞) ≤ ν (E' ∩ {x | ⟪z, x⟫ < 0}) := by
    refine hneg.trans (measure_mono ?_)
    rintro x ⟨hx1, hx2⟩
    refine ⟨hx1, ?_⟩
    simp only [Set.mem_setOf_eq, hsgn, sign_lt_zero_iff'] at hx2 ⊢
    exact (hzneg x).2 hx2
  have hpos' : (1 / 1024 : ℝ≥0∞) ≤ ν (E' ∩ {x | 0 < ⟪z, x⟫}) := by
    refine hpos.trans (measure_mono ?_)
    rintro x ⟨hx1, hx2⟩
    refine ⟨hx1, ?_⟩
    simp only [Set.mem_setOf_eq, hsgn, sign_pos_iff'] at hx2 ⊢
    exact (hzpos x).2 hx2
  obtain ⟨hs1, hs2⟩ := strip_mass (n := m + 1) (by omega) hcov' hz E' hneg' hpos'
  set r := Real.sqrt ((m + 1 : ℕ) : ℝ) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hrr : r = Real.sqrt (m + 1) := by rw [hr]; push_cast; rfl
  set w0 := 96 / r
  set s := t / (2 * r)
  set S := {x : E (m + 1) | |⟪e, x⟫| ≤ s}
  have hSc : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    simp only [S, Set.mem_setOf_eq, inner_add_right, inner_smul_right] at hx hy ⊢
    calc |a * ⟪e, x⟫ + b * ⟪e, y⟫| ≤ a * |⟪e, x⟫| + b * |⟪e, y⟫| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * s + b * s := by gcongr
      _ = s := by rw [← add_mul, hab, one_mul]
  have hSm : MeasurableSet S :=
    measurableSet_le ((continuous_const.inner continuous_id).abs.measurable) measurable_const
  -- the strip contains the localized two-sided parts
  have hstrip : ∀ x ∈ E', |⟪z, x⟫| ≤ w0 → x ∈ S := by
    intro x hx hxw
    have h1 := (he x).1 hx
    have h2 : ⟪e, x⟫ ^ 2 ≤ s ^ 2 := by
      have hzz : ⟪z, x⟫ ^ 2 ≤ w0 ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hxw 2
      calc ⟪e, x⟫ ^ 2 ≤ 4 * (t / 384) ^ 2 * ⟪z, x⟫ ^ 2 := h1
        _ ≤ 4 * (t / 384) ^ 2 * w0 ^ 2 := by gcongr
        _ = s ^ 2 := by simp only [w0, s]; field_simp; ring
    have hs0 : 0 ≤ s := by positivity
    simp only [S, Set.mem_setOf_eq]
    exact abs_le_of_sq_le_sq' h2 hs0 |> fun h => abs_le.2 h
  obtain ⟨F, hFi, hFlc, hνF⟩ := hlc
  have hfin : IsFiniteMeasure (volume.withDensity (fun x => ENNReal.ofReal (F x))) := by
    rw [← hνF]; infer_instance
  have hc1 : (3 / 4096 : ℝ≥0∞) ≤ (volume.withDensity (fun x => ENNReal.ofReal (F x)))
      (S ∩ {x | -w0 ≤ ⟪z, x⟫ ∧ ⟪z, x⟫ ≤ 0}) := by
    rw [← hνF]; refine hs1.trans (measure_mono ?_)
    rintro x ⟨hxE, hx1, hx2⟩
    exact ⟨hstrip x hxE (abs_le.2 ⟨hx1, by linarith [show 0 ≤ w0 by positivity]⟩), hx1, hx2⟩
  have hc2 : (3 / 4096 : ℝ≥0∞) ≤ (volume.withDensity (fun x => ENNReal.ofReal (F x)))
      (S ∩ {x | 0 ≤ ⟪z, x⟫ ∧ ⟪z, x⟫ ≤ w0}) := by
    rw [← hνF]; refine hs2.trans (measure_mono ?_)
    rintro x ⟨hxE, hx1, hx2⟩
    exact ⟨hstrip x hxE (abs_le.2 ⟨by linarith [show 0 ≤ w0 by positivity], hx2⟩), hx1, hx2⟩
  have hcm := central_mass hFlc hfin z hSc hSm (by positivity : 0 < w0) (by positivity : 0 < s)
    _ hc1 hc2
  rw [← hνF] at hcm
  -- the central square lies in the short-residual event
  have hsq : S ∩ {x | -s ≤ ⟪z, x⟫ ∧ ⟪z, x⟫ ≤ s} ⊆
      {x | rowResidual (Function.update A i x) i ≤ t / Real.sqrt (m + 1)} := by
    rintro x ⟨hxS, hx1, hx2⟩
    simp only [Set.mem_setOf_eq] at hxS ⊢
    have h1 := (he x).2
    have h2 : ⟪e, x⟫ ^ 2 ≤ s ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hxS 2
    have h3 : ⟪z, x⟫ ^ 2 ≤ s ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨hx1, hx2⟩) 2
    have h4 : rowResidual (Function.update A i x) i ^ 2 ≤ (t / r) ^ 2 := by
      have : 2 * s ^ 2 ≤ (t / r) ^ 2 := by
        simp only [s]; field_simp; nlinarith [sq_nonneg t, sq_nonneg r]
      linarith
    rw [← hrr]
    exact abs_le_of_sq_le_sq' h4 (by positivity) |>.2
  -- numerics
  have hK : ((⌈w0 / s⌉₊ : ℕ) : ℝ) ≤ 193 / t := by
    have he1 : w0 / s = 192 / t := by simp only [w0, s]; field_simp; ring
    rw [he1]
    have := Nat.ceil_lt_add_one (show 0 ≤ 192 / t by positivity)
    have h2 : 192 / t + 1 ≤ 193 / t := by
      rw [div_add_one ht0.ne', div_le_div_iff_of_pos_right ht0]; linarith
    linarith
  set sq := S ∩ {x | -s ≤ ⟪z, x⟫ ∧ ⟪z, x⟫ ≤ s}
  have hreal : (3 / 4096 : ℝ) ≤ (⌈w0 / s⌉₊ : ℝ) * ν.real sq := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (measure_ne_top ν sq)) hcm
    rw [ENNReal.toReal_mul] at this
    simpa [Measure.real] using this
  have hpos2 : 3 / (4096 * 193) * t ≤ ν.real sq := by
    have hνs : 0 ≤ ν.real sq := measureReal_nonneg
    have h := hreal.trans (mul_le_mul_of_nonneg_right hK hνs)
    rw [div_mul_eq_mul_div, le_div_iff₀ ht0] at h
    linarith
  calc ENNReal.ofReal (3 / (4096 * 193) * t) ≤ ν sq := by
        rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]; exact hpos2
    _ ≤ _ := measure_mono hsq



lemma hyperplane_null {d : ℕ} {ν : Measure (E d)} (hac : ν ≪ volume) {w : E d} (hw : w ≠ 0) :
    ν {x | ⟪w, x⟫ = 0} = 0 := by
  apply hac
  let L : Submodule ℝ (E d) := LinearMap.ker ((innerSL ℝ w : E d →L[ℝ] ℝ) : E d →ₗ[ℝ] ℝ)
  have hset : {x | ⟪w, x⟫ = 0} = (L : Set (E d)) := by
    ext x; simp [L]
  rw [hset]
  apply Measure.addHaar_submodule
  intro h
  have : w ∈ L := by rw [h]; trivial
  simp [L] at this
  exact hw this

lemma two_mul_le_half {x y : ℝ≥0∞} (h : x + y ≤ 1) : 2 * (x * y) ≤ 1 / 2 := by
  have hx : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans le_self_add h)
  have hy : y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans le_add_self h)
  rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_toReal hy] at h ⊢
  set a := x.toReal
  set b := y.toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)]
    at h
  have e1 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [e1, ← ENNReal.ofReal_mul ha, e2, ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [sq_nonneg (a - b)]

lemma flip_cond {d : ℕ} (ν : Measure (E d)) [IsProbabilityMeasure ν] (hac : ν ≪ volume)
    (w : E d) :
    (ν.prod ν) {q | Real.sign ⟪w, q.1⟫ ≠ Real.sign ⟪w, q.2⟫} ≤
      2 * (ν {x | ⟪w, x⟫ < 0} * ν {x | 0 < ⟪w, x⟫}) := by
  by_cases hw : w = 0
  · have : {q : E d × E d | Real.sign ⟪w, q.1⟫ ≠ Real.sign ⟪w, q.2⟫} = ∅ := by
      ext q; simp [hw]
    rw [this, measure_empty]; exact bot_le
  set N := {x : E d | ⟪w, x⟫ < 0}
  set P := {x : E d | 0 < ⟪w, x⟫}
  set Z := {x : E d | ⟪w, x⟫ = 0}
  have hZ : ν Z = 0 := hyperplane_null hac hw
  have hsub : {q : E d × E d | Real.sign ⟪w, q.1⟫ ≠ Real.sign ⟪w, q.2⟫} ⊆
      ((N ×ˢ P ∪ P ×ˢ N) ∪ Z ×ˢ Set.univ) ∪ Set.univ ×ˢ Z := by
    rintro ⟨a, b⟩ hq
    simp only [Set.mem_setOf_eq] at hq
    simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and, N, P, Z,
      Set.mem_setOf_eq]
    rcases lt_trichotomy ⟪w, a⟫ 0 with ha | ha | ha <;>
    rcases lt_trichotomy ⟪w, b⟫ 0 with hb | hb | hb
    all_goals first
      | (exfalso; apply hq; simp [Real.sign_of_neg, Real.sign_of_pos, *]; done)
      | (simp [*]; done)
      | skip
  calc (ν.prod ν) _ ≤ (ν.prod ν) (((N ×ˢ P ∪ P ×ˢ N) ∪ Z ×ˢ Set.univ) ∪ Set.univ ×ˢ Z) :=
        measure_mono hsub
    _ ≤ (ν.prod ν) ((N ×ˢ P ∪ P ×ˢ N) ∪ Z ×ˢ Set.univ) + (ν.prod ν) (Set.univ ×ˢ Z) :=
        measure_union_le _ _
    _ ≤ ((ν.prod ν) (N ×ˢ P ∪ P ×ˢ N) + (ν.prod ν) (Z ×ˢ Set.univ)) +
          (ν.prod ν) (Set.univ ×ˢ Z) := by gcongr; exact measure_union_le _ _
    _ ≤ (ν.prod ν) (N ×ˢ P) + (ν.prod ν) (P ×ˢ N) + (ν.prod ν) (Z ×ˢ Set.univ) +
          (ν.prod ν) (Set.univ ×ˢ Z) := by gcongr; exact measure_union_le _ _
    _ = 2 * (ν N * ν P) := by
        simp only [Measure.prod_prod, hZ, zero_mul, mul_zero, add_zero]; ring


lemma continuous_det_appendRow {m : ℕ} (u : E (m + 1)) :
    Continuous (fun A : Fin m → E (m + 1) => (appendRow A u).det) := by
  apply Continuous.matrix_det
  refine continuous_pi (fun r => continuous_pi (fun j => ?_))
  simp only [appendRow]
  split_ifs with h
  · exact (PiLp.continuous_apply 2 _ j).comp (continuous_apply _)
  · exact continuous_const

lemma measurable_sign' : Measurable Real.sign := by
  have : Real.sign = fun r => if r < 0 then -1 else if 0 < r then 1 else 0 := by
    funext r; rfl
  rw [this]
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const)

lemma measurable_projectedSign {m : ℕ} (u : E (m + 1)) :
    Measurable (fun A : Fin m → E (m + 1) => projectedSign u A) := by
  simp only [projectedSign_eq]
  exact measurable_sign'.comp (continuous_det_appendRow u).measurable

lemma continuous_cofactorNormal {m : ℕ} :
    Continuous (fun A : Fin m → E (m + 1) => cofactorNormal A) := by
  unfold cofactorNormal
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun j => ?_))
  refine continuous_const.mul (Continuous.matrix_det ?_)
  exact continuous_pi (fun r => continuous_pi (fun k =>
    (PiLp.continuous_apply 2 _ _).comp (continuous_apply _)))

lemma measurable_unit {d : ℕ} : Measurable (fun x : E d => unit x) := by
  unfold unit
  exact (measurable_norm.inv).smul measurable_id

lemma measurableSet_loc {m : ℕ} (u : E (m + 1)) (r : ℝ) :
    MeasurableSet {A : Fin m → E (m + 1) | projectiveDistance (normal A) u ≤ r} := by
  refine measurableSet_le ?_ measurable_const
  have hn : Measurable (fun A : Fin m → E (m + 1) => normal A) :=
    measurable_unit.comp continuous_cofactorNormal.measurable
  unfold projectiveDistance
  have hu : Measurable (fun A : Fin m → E (m + 1) => unit (normal A)) := measurable_unit.comp hn
  exact Measurable.min (hu.sub measurable_const).norm (hu.add measurable_const).norm

section Fub
variable {k : ℕ} (μ : Fin (k + 1) → Measure (E (k + 1 + 1))) [∀ i, IsProbabilityMeasure (μ i)]
  (i : Fin (k + 1))

lemma ins_eq (x : E (k + 1 + 1)) (b : Fin k → E (k + 1 + 1)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ => E (k + 1 + 1)) i).symm (x, b) =
      Fin.insertNth i x b := rfl

lemma fub_eq {S : Set (Fin (k + 1) → E (k + 1 + 1))} (hS : MeasurableSet S) :
    Measure.pi μ S = ∫⁻ b, μ i {x | Fin.insertNth i x b ∈ S}
      ∂(Measure.pi fun j => μ (i.succAbove j)) := by
  have hmp := (measurePreserving_piFinSuccAbove μ i).symm
  set e := MeasurableEquiv.piFinSuccAbove (fun _ => E (k + 1 + 1)) i
  rw [← hmp.measure_preimage hS.nullMeasurableSet,
    Measure.prod_apply_symm (e.symm.measurable hS)]
  rfl

lemma fub_ge (S : Set (Fin (k + 1) → E (k + 1 + 1))) :
    ∫⁻ b, μ i {x | Fin.insertNth i x b ∈ S} ∂(Measure.pi fun j => μ (i.succAbove j)) ≤
      Measure.pi μ S := by
  calc _ ≤ ∫⁻ b, μ i {x | Fin.insertNth i x b ∈ toMeasurable (Measure.pi μ) S}
        ∂(Measure.pi fun j => μ (i.succAbove j)) :=
        lintegral_mono (fun b => measure_mono (fun x hx => subset_toMeasurable _ _ hx))
    _ = Measure.pi μ (toMeasurable (Measure.pi μ) S) :=
        (fub_eq μ i (measurableSet_toMeasurable _ _)).symm
    _ = Measure.pi μ S := measure_toMeasurable S

lemma fub_meas {S : Set (Fin (k + 1) → E (k + 1 + 1))} (hS : MeasurableSet S) :
    Measurable (fun b : Fin k → E (k + 1 + 1) => μ i {x | Fin.insertNth i x b ∈ S}) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ => E (k + 1 + 1)) i
  exact measurable_measure_prodMk_right (e.symm.measurable hS)

lemma flip_eq {f : (Fin (k + 1) → E (k + 1 + 1)) → ℝ} (hf : Measurable f) :
    ((Measure.pi μ).prod (μ i)) {p | f p.1 ≠ f (Function.update p.1 i p.2)} =
      ∫⁻ b, ((μ i).prod (μ i)) {q | f (Fin.insertNth i q.1 b) ≠ f (Fin.insertNth i q.2 b)}
        ∂(Measure.pi fun j => μ (i.succAbove j)) := by
  classical
  set e := MeasurableEquiv.piFinSuccAbove (fun _ => E (k + 1 + 1)) i
  have hmp := (measurePreserving_piFinSuccAbove μ i).symm
  have hT : MeasurableSet {p : (Fin (k + 1) → E (k + 1 + 1)) × E (k + 1 + 1) |
      f p.1 ≠ f (Function.update p.1 i p.2)} :=
    (measurableSet_eq_fun (hf.comp measurable_fst) (hf.comp measurable_update')).compl
  rw [Measure.prod_apply hT]
  have hg := measurable_measure_prodMk_left (ν := μ i) hT
  rw [← hmp.lintegral_comp hg]
  have h2 := lintegral_prod_symm' (μ := μ i) (ν := Measure.pi fun j => μ (i.succAbove j))
    (fun a => μ i (Prod.mk (e.symm a) ⁻¹' {p : (Fin (k + 1) → E (k + 1 + 1)) × E (k + 1 + 1) |
      f p.1 ≠ f (Function.update p.1 i p.2)})) (hg.comp e.symm.measurable)
  rw [h2]
  congr 1; funext b
  have hTb : MeasurableSet {q : E (k + 1 + 1) × E (k + 1 + 1) |
      f (Fin.insertNth i q.1 b) ≠ f (Fin.insertNth i q.2 b)} := by
    have hins : Measurable (fun x : E (k + 1 + 1) =>
        (Fin.insertNth i x b : Fin (k + 1) → E (k + 1 + 1))) :=
      e.symm.measurable.comp (measurable_id.prodMk (measurable_const (a := b)))
    exact (measurableSet_eq_fun (hf.comp (hins.comp measurable_fst))
      (hf.comp (hins.comp measurable_snd))).compl
  rw [Measure.prod_apply hTb]
  congr 1; funext x
  congr 1; ext x'
  show f (e.symm (x, b)) ≠ f (Function.update (e.symm (x, b)) i x') ↔ _
  rw [ins_eq, Fin.update_insertNth]
  rfl

end Fub



lemma per_row {k : ℕ} (μ : Fin (k + 1) → Measure (E (k + 1 + 1)))
    [∀ i, IsProbabilityMeasure (μ i)] (hlc : ∀ i, LogConcaveLaw (μ i))
    (hcov : ∀ i, CovarianceBound (μ i) (1 / ((k + 1 : ℕ) + 1 : ℝ)))
    {u : E (k + 1 + 1)} (hu : ‖u‖ = 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (i : Fin (k + 1)) :
    ∃ g : ℝ≥0∞, g ≤ 1 ∧
      ((Measure.pi μ).prod (μ i))
          {p | projectedSign u p.1 ≠ projectedSign u (Function.update p.1 i p.2)} ≤
        1 / 2 * g + (2 * (1 / 1024) + 2 * (Measure.pi μ)
          {A | projectiveDistance (normal A) u ≤ t / 384}ᶜ) ∧
      ENNReal.ofReal (3 / (4096 * 193) * t) * g ≤
        (Measure.pi μ) {A | rowResidual A i ≤ t / Real.sqrt ((k + 1 : ℕ) + 1)} := by
  classical
  set ρ := Measure.pi fun j => μ (i.succAbove j)
  set Eset := {A : Fin (k + 1) → E (k + 1 + 1) | projectiveDistance (normal A) u ≤ t / 384}
  have hEm : MeasurableSet Eset := measurableSet_loc u _
  set f := fun A : Fin (k + 1) → E (k + 1 + 1) => projectedSign u A
  set ins : (Fin k → E (k + 1 + 1)) → E (k + 1 + 1) → (Fin (k + 1) → E (k + 1 + 1)) :=
    fun b x => Fin.insertNth i x b
  have hupd : ∀ b x, Function.update (ins b 0) i x = ins b x := by
    intro b x; simp [ins, Fin.update_insertNth]
  set G := {b : Fin k → E (k + 1 + 1) |
    (1 / 1024 : ℝ≥0∞) ≤ μ i ({x | ins b x ∈ Eset} ∩ {x | f (ins b x) < 0}) ∧
    (1 / 1024 : ℝ≥0∞) ≤ μ i ({x | ins b x ∈ Eset} ∩ {x | 0 < f (ins b x)})}
  refine ⟨∫⁻ b, G.indicator 1 b ∂ρ, ?_, ?_, ?_⟩
  · calc ∫⁻ b, G.indicator 1 b ∂ρ ≤ ∫⁻ _, 1 ∂ρ :=
          lintegral_mono (fun b => Set.indicator_le_self' (fun _ _ => zero_le_one) b |>.trans
            (by simp))
      _ = 1 := by simp
  · -- flip bound
    have hac : ∀ j, μ j ≪ volume := by
      intro j; obtain ⟨F, -, -, hF⟩ := hlc j; rw [hF]; exact withDensity_absolutelyContinuous _ _
    rw [flip_eq μ i (measurable_projectedSign u)]
    have hpt : ∀ b, ((μ i).prod (μ i)) {q | f (ins b q.1) ≠ f (ins b q.2)} ≤
        G.indicator (fun _ => (1 / 2 : ℝ≥0∞)) b +
          (2 * (1 / 1024) + 2 * μ i {x | ins b x ∈ Esetᶜ}) := by
      intro b
      obtain ⟨w, hw, -, -⟩ := det_linear (ins b 0) i u
      have hfx : ∀ x, f (ins b x) = Real.sign ⟪w, x⟫ := by
        intro x; simp only [f, projectedSign_eq, ← hupd b x, hw]
      have hset : {q : E (k + 1 + 1) × E (k + 1 + 1) | f (ins b q.1) ≠ f (ins b q.2)} =
          {q | Real.sign ⟪w, q.1⟫ ≠ Real.sign ⟪w, q.2⟫} := by
        ext q; simp [hfx]
      rw [hset]
      have hfc := flip_cond (μ i) (hac i) w
      set pN := μ i {x | ⟪w, x⟫ < 0}
      set pP := μ i {x | 0 < ⟪w, x⟫}
      have hNm : MeasurableSet {x : E (k + 1 + 1) | ⟪w, x⟫ < 0} :=
        measurableSet_lt (continuous_const.inner continuous_id).measurable measurable_const
      have hPm : MeasurableSet {x : E (k + 1 + 1) | 0 < ⟪w, x⟫} :=
        measurableSet_lt measurable_const (continuous_const.inner continuous_id).measurable
      have hsum : pN + pP ≤ 1 := by
        rw [← measure_union _ hPm]
        · exact prob_le_one
        · rw [Set.disjoint_left]; intro x h1 h2
          simp only [Set.mem_setOf_eq] at h1 h2; linarith
      have hN1 : pN ≤ 1 := prob_le_one
      have hP1 : pP ≤ 1 := prob_le_one
      have hcomp : ∀ T : Set (E (k + 1 + 1)), μ i T ≤
          μ i ({x | ins b x ∈ Eset} ∩ T) + μ i {x | ins b x ∈ Esetᶜ} := by
        intro T
        refine (measure_mono ?_).trans (measure_union_le _ _)
        intro x hx
        by_cases h : ins b x ∈ Eset
        · exact Or.inl ⟨h, hx⟩
        · exact Or.inr h
      by_cases hG : b ∈ G
      · rw [Set.indicator_of_mem hG]
        exact hfc.trans ((two_mul_le_half hsum).trans le_self_add)
      · rw [Set.indicator_of_notMem hG, zero_add]
        simp only [G, Set.mem_setOf_eq, not_and_or, not_le] at hG
        have hNeq : pN = μ i {x | f (ins b x) < 0} := by
          simp only [pN, hfx, sign_lt_zero_iff']
        have hPeq : pP = μ i {x | 0 < f (ins b x)} := by
          simp only [pP, hfx, sign_pos_iff']
        rcases hG with h | h
        · have hN : pN ≤ 1 / 1024 + μ i {x | ins b x ∈ Esetᶜ} :=
            hNeq ▸ (hcomp _).trans (by gcongr)
          calc _ ≤ 2 * (pN * pP) := hfc
            _ ≤ 2 * pN := by gcongr; exact mul_le_of_le_one_right' hP1
            _ ≤ 2 * (1 / 1024 + μ i {x | ins b x ∈ Esetᶜ}) := by gcongr
            _ = _ := by ring
        · have hP : pP ≤ 1 / 1024 + μ i {x | ins b x ∈ Esetᶜ} :=
            hPeq ▸ (hcomp _).trans (by gcongr)
          calc _ ≤ 2 * (pN * pP) := hfc
            _ ≤ 2 * pP := by gcongr; exact mul_le_of_le_one_left' hN1
            _ ≤ 2 * (1 / 1024 + μ i {x | ins b x ∈ Esetᶜ}) := by gcongr
            _ = _ := by ring
    calc _ ≤ ∫⁻ b, (G.indicator (fun _ => (1 / 2 : ℝ≥0∞)) b +
          (2 * (1 / 1024) + 2 * μ i {x | ins b x ∈ Esetᶜ})) ∂ρ := lintegral_mono hpt
      _ = ∫⁻ b, G.indicator (fun _ => (1 / 2 : ℝ≥0∞)) b ∂ρ +
          ∫⁻ b, (2 * (1 / 1024) + 2 * μ i {x | ins b x ∈ Esetᶜ}) ∂ρ := by
          rw [lintegral_add_right]
          exact measurable_const.add ((fub_meas μ i hEm.compl).const_mul _)
      _ = 1 / 2 * ∫⁻ b, G.indicator 1 b ∂ρ + (2 * (1 / 1024) + 2 * (Measure.pi μ) Esetᶜ) := by
          congr 1
          · rw [← lintegral_const_mul' _ _ (by simp)]
            congr 1; funext b
            by_cases hb : b ∈ G <;> simp [hb]
          · rw [lintegral_add_left measurable_const, lintegral_const_mul _ (fub_meas μ i hEm.compl),
              ← fub_eq μ i hEm.compl]
            simp
  · -- residual bound
    calc ENNReal.ofReal (3 / (4096 * 193) * t) * ∫⁻ b, G.indicator 1 b ∂ρ
        = ∫⁻ b, ENNReal.ofReal (3 / (4096 * 193) * t) * G.indicator 1 b ∂ρ :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ b, μ i {x | ins b x ∈ {A | rowResidual A i ≤ t / Real.sqrt ((k + 1 : ℕ) + 1)}} ∂ρ := by
          refine lintegral_mono (fun b => ?_)
          by_cases hb : b ∈ G
          · rw [Set.indicator_of_mem hb, Pi.one_apply, mul_one]
            have hcov' : CovarianceBound (μ i) (1 / ((k + 1 : ℕ) + 1 : ℝ)) := hcov i
            have h1 : (1 / 1024 : ℝ≥0∞) ≤ μ i ({x | projectiveDistance (normal
                (Function.update (ins b 0) i x)) u ≤ t / 384} ∩
                {x | projectedSign u (Function.update (ins b 0) i x) < 0}) := by
              simp only [hupd]; exact hb.1
            have h2 : (1 / 1024 : ℝ≥0∞) ≤ μ i ({x | projectiveDistance (normal
                (Function.update (ins b 0) i x)) u ≤ t / 384} ∩
                {x | 0 < projectedSign u (Function.update (ins b 0) i x)}) := by
              simp only [hupd]; exact hb.2
            have h := good_resid (m := k + 1) (μ i) (hlc i) hcov' (ins b 0) i hu ht0 ht1 h1 h2
            simp only [hupd] at h
            exact h
          · rw [Set.indicator_of_notMem hb, mul_zero]; exact bot_le
      _ ≤ _ := fub_ge μ i _



lemma per_row_real {k : ℕ} (μ : Fin (k + 1) → Measure (E (k + 1 + 1)))
    [∀ i, IsProbabilityMeasure (μ i)] (hlc : ∀ i, LogConcaveLaw (μ i))
    (hcov : ∀ i, CovarianceBound (μ i) (1 / ((k + 1 : ℕ) + 1 : ℝ)))
    {u : E (k + 1 + 1)} (hu : ‖u‖ = 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (i : Fin (k + 1)) :
    ∃ g : ℝ, 0 ≤ g ∧
      ((Measure.pi μ).prod (μ i)).real
          {p | projectedSign u p.1 ≠ projectedSign u (Function.update p.1 i p.2)} ≤
        1 / 2 * g + 2 * (1 / 1024) + 2 * (1 - (Measure.pi μ).real
          {A | projectiveDistance (normal A) u ≤ t / 384}) ∧
      3 / (4096 * 193) * t * g ≤
        (Measure.pi μ).real {A | rowResidual A i ≤ t / Real.sqrt ((k + 1 : ℕ) + 1)} := by
  obtain ⟨g, hg1, hflip, hres⟩ := per_row μ hlc hcov hu ht0 ht1 i
  have hgt : g ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hg1
  have hEm := measurableSet_loc (m := k + 1) u (t / 384)
  refine ⟨g.toReal, ENNReal.toReal_nonneg, ?_, ?_⟩
  · have h2n : (2 * (1 / 1024) : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top (by simp) (by simp)
    have hfin : 1 / 2 * g + (2 * (1 / 1024) + 2 * (Measure.pi μ)
        {A | projectiveDistance (normal A) u ≤ t / 384}ᶜ) ≠ ⊤ := by
      refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) hgt, ENNReal.add_ne_top.2
        ⟨h2n, ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)⟩⟩
    have h := ENNReal.toReal_mono hfin hflip
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) hgt) (ENNReal.add_ne_top.2
        ⟨h2n, ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)⟩),
      ENNReal.toReal_add h2n (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul] at h
    have hc : ((Measure.pi μ) {A | projectiveDistance (normal A) u ≤ t / 384}ᶜ).toReal =
        1 - (Measure.pi μ).real {A | projectiveDistance (normal A) u ≤ t / 384} := by
      rw [← Measure.real, measureReal_compl hEm, probReal_univ]
    rw [hc] at h
    have e1 : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by simp
    have e2 : (2 : ℝ≥0∞).toReal = 2 := by simp
    have e3 : (1 / 1024 : ℝ≥0∞).toReal = 1 / 1024 := by simp
    rw [e1, e2, e3] at h
    refine le_of_le_of_eq h ?_
    ring
  · have h := ENNReal.toReal_mono (measure_ne_top _ _) hres
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
    exact h

theorem main_31 : ∃ c C : ℝ, 0 < c ∧ c < 1 ∧ 1 ≤ C ∧
    ∃ N : ℕ, 2 ≤ N ∧ ∀ m : ℕ, N ≤ m + 1 → ShortResidualProperty m c C := by
  refine ⟨3 / (4096 * 193 * 8), 384, by norm_num, by norm_num, by norm_num, 2, le_rfl, ?_⟩
  intro m hm t ht0 ht1 μ hprob hlc hcov u hu hloc hflip
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hcov' : ∀ i, CovarianceBound (μ i) (1 / ((k + 1 : ℕ) + 1 : ℝ)) := hcov
  choose g hg0 hfl hres using fun i => per_row_real μ hlc hcov' hu ht0 ht1 i
  set β := 1 - (Measure.pi μ).real {A | projectiveDistance (normal A) u ≤ t / 384}
  have hβ : β ≤ 1 / 1024 := by simp only [β]; linarith
  have hmpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  unfold projectedFlip at hflip
  rw [le_div_iff₀ hmpos] at hflip
  have hsumflip := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hfl i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsumflip
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsumflip
  have hsumres := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hres i)
  rw [← Finset.mul_sum] at hsumres
  rw [le_div_iff₀ hmpos]
  have hG : ((k + 1 : ℕ) : ℝ) * (1 / 4 - 1 / 128) ≤ ∑ i, g i := by nlinarith
  have hct : 0 ≤ 3 / (4096 * 193) * t := by positivity
  have := mul_le_mul_of_nonneg_left hG hct
  nlinarith


end MemOracleLB.Optimization.L31

open MemOracleLB.Optimization in
theorem solution : ∃ c C : ℝ, 0 < c ∧ c < 1 ∧ 1 ≤ C ∧
    ∃ N : ℕ, 2 ≤ N ∧ ∀ m : ℕ, N ≤ m + 1 → ShortResidualProperty m c C :=
  MemOracleLB.Optimization.L31.main_31
