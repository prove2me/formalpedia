-- Prove2me | solution 1 for UnitaryProducts.Separation.isHermitian_real_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:09:23.249486+00:00
-- url     : https://prove2.me/submissions/43c1ecad-e36a-4458-9fd4-b8bca1a5b455

module
public import Definitions.hex_24.hex_9d.Def_UnitaryProducts_Corrector_SeparatedFrameKernel
public import Definitions.hex_01.hex_04.Def_UnitaryProducts_Corrector_SeparatedFrameBounds

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator FourierTransform
open Complex MeasureTheory Set
noncomputable section
open UnitaryProducts UnitaryProducts.Separation
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Separation
theorem _root_.solution {h : 𝕄} (hh : h.IsHermitian) (r : ℝ) :
    (r • h).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSelfAdjoint] at hh ⊢; exact (IsSelfAdjoint.all r).smul hh
end UnitaryProducts.Separation
