-- Prove2me | solution 1 for massW_weight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:09:52.56916+00:00
-- url     : https://prove2.me/submissions/f2e9a44b-2887-4721-be91-de3aa6b0fd06

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_04.hex_ae.Thm_norm_toLp_sq
public import Theorems.hex_a2.hex_85.Thm_test_eq_zero_of_not_mem
public import Theorems.hex_22.hex_1a.Thm_lintegral_ofReal_ball
public import Theorems.hex_52.hex_bc.Thm_enorm_sq_eq_ofReal

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem _root_.solution (hw : WeightOK a A) {ψ : ℂ → ℝ} (hψ : ψ ∈ testFunctions (ball (0 : ℂ) 1)) :
    massW (fun η => a η ^ 2) ψ = ENNReal.ofReal (‖weightLp hw hψ‖ ^ 2) := by
  rw [weightLp, norm_toLp_sq]
  unfold massW
  have e : (fun z => ENNReal.ofReal (a z ^ 2) * ‖ψ z‖ₑ ^ 2) =
      fun z => ENNReal.ofReal ((a z * ψ z) ^ 2) := by
    funext z
    rw [enorm_sq_eq_ofReal, ← ENNReal.ofReal_mul (sq_nonneg _), mul_pow]
  rw [e]
  exact lintegral_ofReal_ball (fun z => sq_nonneg _) (memLp_weight_test hw hψ).integrable_sq
    fun z hz => by simp [test_eq_zero_of_not_mem hψ hz]
