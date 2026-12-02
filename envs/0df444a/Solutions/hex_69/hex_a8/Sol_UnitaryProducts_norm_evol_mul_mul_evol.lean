-- Prove2me | solution 1 for UnitaryProducts.norm_evol_mul_mul_evol
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:10:42.722455+00:00
-- url     : https://prove2.me/submissions/2cdbe165-d188-46d6-8b77-a5eb0bbbf87c

module
public import Definitions.hex_39.hex_80.Def_UnitaryProducts_Comparison_UnitStepPathDAT
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_cb.hex_8e.Def_UnitaryProducts_Evolution_RoundedTransfer
public import Theorems.hex_3f.hex_2a.Thm_UnitaryProducts_evol_mem_unitary


set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Set Real UnitaryProducts.Corrector MeasureTheory Complex
open UnitaryProducts
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {A B : 𝕄} (hA : A.IsHermitian) (hB : B.IsHermitian) (X : 𝕄)
    (u v : ℝ) : ‖evol A u * X * evol B v‖ = ‖X‖ := by
  rw [CStarRing.norm_mul_mem_unitary _ (evol_mem_unitary hB v),
    CStarRing.norm_mem_unitary_mul _ (evol_mem_unitary hA u)]
end UnitaryProducts
