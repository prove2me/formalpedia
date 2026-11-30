-- Prove2me | solution 1 for bdMat_close
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:24:07.268031+00:00
-- url     : https://prove2.me/submissions/b68b621c-e8de-468c-95ad-39dd2dba6377

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_ac.hex_c4.Thm_conj_mul_close

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {m : ℕ} (h d h' d' : Fin m → ℝ → ℂ) (hh : ∀ i, Continuous (h i))
    (hd : ∀ i, Continuous (d i)) (hh' : ∀ i, Continuous (h' i)) (hd' : ∀ i, Continuous (d' i))
    (C : ℝ) {B ε : ℝ} (hB : ∀ i, ∀ θ ∈ Icc (0 : ℝ) (2 * π), ‖h i θ‖ ≤ B ∧ ‖d i θ‖ ≤ B)
    (hε : ∀ i, ∀ θ ∈ Icc (0 : ℝ) (2 * π), ‖h' i θ - h i θ‖ ≤ ε ∧ ‖d' i θ - d i θ‖ ≤ ε)
    (hε1 : ε ≤ 1) (i j : Fin m) :
    ‖bdMat h' d' C i j - bdMat h d C i j‖ ≤ (1 + |C|) * ((2 * B + 1) * ε) * (2 * π) := by
  have hcont : ∀ (h d : Fin m → ℝ → ℂ), (∀ i, Continuous (h i)) → (∀ i, Continuous (d i)) →
      Continuous fun θ => -(conj (h i θ) * d j θ) - C * (conj (h i θ) * h j θ) := by
    intro h d hh hd
    have := (hh i).star
    have := hd j
    have := hh j
    fun_prop
  unfold bdMat
  rw [← intervalIntegral.integral_sub ((hcont h' d' hh' hd').intervalIntegrable _ _)
    ((hcont h d hh hd).intervalIntegrable _ _)]
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => ?_).trans_eq
    (by rw [sub_zero, abs_of_nonneg h2π])
  rw [uIoc_of_le h2π] at hθ
  have hθ' : θ ∈ Icc (0 : ℝ) (2 * π) := ⟨hθ.1.le, hθ.2⟩
  have e1 := conj_mul_close (hB i θ hθ').1 (hB j θ hθ').2 (hε i θ hθ').1 (hε j θ hθ').2 hε1
  have e2 := conj_mul_close (hB i θ hθ').1 (hB j θ hθ').1 (hε i θ hθ').1 (hε j θ hθ').1 hε1
  have : -(conj (h' i θ) * d' j θ) - C * (conj (h' i θ) * h' j θ) -
      (-(conj (h i θ) * d j θ) - C * (conj (h i θ) * h j θ)) =
      -(conj (h' i θ) * d' j θ - conj (h i θ) * d j θ) -
        C * (conj (h' i θ) * h' j θ - conj (h i θ) * h j θ) := by ring
  rw [this]
  have hK : 0 ≤ (2 * B + 1) * ε := (norm_nonneg _).trans e1
  calc _ ≤ ‖conj (h' i θ) * d' j θ - conj (h i θ) * d j θ‖ +
        |C| * ‖conj (h' i θ) * h' j θ - conj (h i θ) * h j θ‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (2 * B + 1) * ε + |C| * ((2 * B + 1) * ε) := by gcongr
    _ = (1 + |C|) * ((2 * B + 1) * ε) := by ring
