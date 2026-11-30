-- Prove2me | solution 1 for poincare_inequality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:54:31.605356+00:00
-- url     : https://prove2.me/submissions/0f434879-92b3-4a94-8dea-7d34e454abdc

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_dc.hex_cf.Thm_integral_sq_eq_neg_integral_re_mul

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Metric
set_option maxHeartbeats 1000000
theorem _root_.solution (Ω : Set ℂ) (hb : Bornology.IsBounded Ω) :
    ∃ C : NNReal, 0 < C ∧ ∀ u ∈ testFunctions Ω, l2NormSq u ≤ C * dirichletEnergy u := by
  obtain ⟨R₀, hR₀⟩ := hb.subset_closedBall 0
  set R : ℝ := max R₀ 1 with hR
  have hR1 : 1 ≤ R := le_max_right _ _
  have hΩR : Ω ⊆ closedBall 0 R := hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  refine ⟨(4 * R ^ 2).toNNReal, Real.toNNReal_pos.2 (by positivity), ?_⟩
  rintro u ⟨hu, hc, hsupp⟩
  have hd : Differentiable ℝ u := hu.differentiable (by simp)
  have hfc : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have hcf : HasCompactSupport (fderiv ℝ u) := hc.fderiv (𝕜 := ℝ)
  have hcu : Continuous u := hu.continuous
  have hsq : HasCompactSupport (fun z => u z ^ 2) :=
    hc.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
  have hprod : HasCompactSupport fun z : ℂ => -(z.re * (2 * u z * fderiv ℝ u z 1)) := by
    apply HasCompactSupport.neg
    apply HasCompactSupport.mul_left
    apply HasCompactSupport.mul_right
    apply HasCompactSupport.mul_left
    exact hc
  set A := ∫ z, (u z) ^ 2 with hA
  set D := ∫ z, ‖fderiv ℝ u z‖ ^ 2 with hD
  have hintA : Integrable (fun z => (u z) ^ 2) volume :=
    (hu.continuous.pow 2).integrable_of_hasCompactSupport hsq
  have hintD : Integrable (fun z => ‖fderiv ℝ u z‖ ^ 2) volume := by
    refine (hfc.norm.pow 2).integrable_of_hasCompactSupport ?_
    set_option maxHeartbeats 1000000 in
      exact hcf.norm.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
  -- pointwise AM-GM bound
  have hpt : ∀ z, -(z.re * (2 * u z * fderiv ℝ u z 1)) ≤
      (u z) ^ 2 / 2 + 2 * R ^ 2 * ‖fderiv ℝ u z‖ ^ 2 := by
    intro z
    by_cases huz : u z = 0
    · simp [huz]; positivity
    have hz : z ∈ closedBall (0 : ℂ) R :=
      hΩR (hsupp (subset_tsupport u huz))
    have hre : |z.re| ≤ R := by
      have := Complex.abs_re_le_norm z
      rw [mem_closedBall, dist_zero_right] at hz
      linarith
    have hder : |fderiv ℝ u z 1| ≤ ‖fderiv ℝ u z‖ := by
      have := (fderiv ℝ u z).le_opNorm 1
      rw [norm_one, mul_one, Real.norm_eq_abs] at this
      exact this
    set a := u z
    set d := fderiv ℝ u z 1
    set N := ‖fderiv ℝ u z‖
    have h1 : -(z.re * (2 * a * d)) ≤ 2 * R * |a| * |d| := by
      have : |z.re * (2 * a * d)| = 2 * |z.re| * |a| * |d| := by
        rw [abs_mul, abs_mul, abs_mul]; norm_num; ring
      have h3 : -(z.re * (2 * a * d)) ≤ |z.re * (2 * a * d)| := neg_le_abs _
      rw [this] at h3
      have : 2 * |z.re| * |a| * |d| ≤ 2 * R * |a| * |d| := by gcongr
      linarith
    have h2 : 2 * R * |a| * |d| ≤ a ^ 2 / 2 + 2 * R ^ 2 * d ^ 2 := by
      nlinarith [sq_nonneg (|a| - 2 * R * |d|), sq_abs a, sq_abs d]
    have h4 : d ^ 2 ≤ N ^ 2 := by
      rw [← sq_abs d]; exact pow_le_pow_left₀ (abs_nonneg _) hder 2
    nlinarith
  have hint_lhs : Integrable (fun z : ℂ => -(z.re * (2 * u z * fderiv ℝ u z 1))) volume := by
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) hprod
  have hAD : A ≤ A / 2 + 2 * R ^ 2 * D := by
    have := integral_mono (g := fun z => u z ^ 2 / 2 + 2 * R ^ 2 * ‖fderiv ℝ u z‖ ^ 2)
      hint_lhs ((hintA.div_const 2).add (hintD.const_mul _)) hpt
    rw [integral_neg, ← integral_sq_eq_neg_integral_re_mul u hu hc, integral_add
      (hintA.div_const 2) (hintD.const_mul _), integral_div, integral_const_mul] at this
    exact this
  have hAD' : A ≤ 4 * R ^ 2 * D := by linarith
  -- convert to lintegrals
  have hl2 : l2NormSq u = ENNReal.ofReal A := by
    rw [hA, ofReal_integral_eq_lintegral_ofReal hintA (Filter.Eventually.of_forall
      fun z => sq_nonneg _)]
    unfold l2NormSq
    congr 1; ext z
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  have hen : dirichletEnergy u = ENNReal.ofReal D := by
    rw [hD, ofReal_integral_eq_lintegral_ofReal hintD (Filter.Eventually.of_forall
      fun z => sq_nonneg _)]
    unfold dirichletEnergy
    congr 1; ext z
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hl2, hen]
  change ENNReal.ofReal A ≤ ENNReal.ofReal (4 * R ^ 2) * ENNReal.ofReal D
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hAD'
