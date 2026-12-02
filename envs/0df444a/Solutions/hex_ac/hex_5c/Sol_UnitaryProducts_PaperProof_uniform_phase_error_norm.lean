-- Prove2me | solution 1 for UnitaryProducts.PaperProof.uniform_phase_error_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:26:43.629866+00:00
-- url     : https://prove2.me/submissions/058de255-2221-43ec-8f7d-0095400a51ca

module
public import Definitions.hex_39.hex_80.Def_UnitaryProducts_Comparison_UnitStepPathDAT
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_cb.hex_8e.Def_UnitaryProducts_Evolution_RoundedTransfer
public import Theorems.hex_69.hex_a8.Thm_UnitaryProducts_norm_evol_mul_mul_evol
public import Theorems.hex_13.hex_71.Thm_UnitaryProducts_evol_add
public import Theorems.hex_3a.hex_90.Thm_UnitaryProducts_evol_zero


set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Set Real UnitaryProducts.Corrector MeasureTheory Complex
open UnitaryProducts
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
open UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution (A₀ A₁ W X : 𝕄)
    (h₀ : A₀.IsHermitian) (h₁ : A₁.IsHermitian) (t : ℝ) :
    ‖W - evol A₁ (-t) * X * evol A₀ t‖ =
      ‖evol A₁ t * W * evol A₀ (-t) - X‖ := by
  have he : evol A₁ t * (W - evol A₁ (-t) * X * evol A₀ t) * evol A₀ (-t) =
      evol A₁ t * W * evol A₀ (-t) - X := by
    simp only [mul_sub, sub_mul, mul_assoc, ← evol_add, add_neg_cancel, evol_zero, mul_one]
    simp only [← mul_assoc, ← evol_add, add_neg_cancel, evol_zero, one_mul]
  rw [← he, norm_evol_mul_mul_evol h₁ h₀]
end UnitaryProducts.PaperProof
