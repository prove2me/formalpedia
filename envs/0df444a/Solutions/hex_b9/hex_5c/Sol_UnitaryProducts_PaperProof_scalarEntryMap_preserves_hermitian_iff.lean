-- Prove2me | solution 1 for UnitaryProducts.PaperProof.scalarEntryMap_preserves_hermitian_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:41:00.400157+00:00
-- url     : https://prove2.me/submissions/6ae64cdc-4f26-4d94-af19-70665760af22

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Theorems.hex_da.hex_0d.Thm_UnitaryProducts_PaperProof_scalarEntryMap_and_error_isHermitian
public import Theorems.hex_54.hex_3b.Thm_UnitaryProducts_PaperProof_odd_of_scalarEntryMap_preserves_hermitian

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
theorem _root_.solution (hd : 2 ≤ d) (F : ℝ → ℝ) :
    (∀ A : 𝕄, A.IsHermitian → (scalarEntryMap F A).IsHermitian) ↔ Function.Odd F :=
  ⟨odd_of_scalarEntryMap_preserves_hermitian hd F,
    fun hF _ hA ↦ (scalarEntryMap_and_error_isHermitian F hF hA).1⟩
end UnitaryProducts.PaperProof
