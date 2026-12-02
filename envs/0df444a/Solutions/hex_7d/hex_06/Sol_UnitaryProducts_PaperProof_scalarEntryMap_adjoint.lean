-- Prove2me | solution 1 for UnitaryProducts.PaperProof.scalarEntryMap_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:06:21.895903+00:00
-- url     : https://prove2.me/submissions/f77aa621-3b90-432b-bb20-75bba9ff293a

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Set UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (F : ℝ → ℝ) (hodd : Function.Odd F) (A : 𝕄) :
    (scalarEntryMap F A).conjTranspose = scalarEntryMap F A.conjTranspose := by
  ext i j
  apply Complex.ext
  · rfl
  · exact (hodd (A j i).im).symm
end UnitaryProducts.PaperProof
