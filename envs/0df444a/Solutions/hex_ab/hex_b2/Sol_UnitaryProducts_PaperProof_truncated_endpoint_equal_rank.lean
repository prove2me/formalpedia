-- Prove2me | solution 1 for UnitaryProducts.PaperProof.truncated_endpoint_equal_rank
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:36:13.861556+00:00
-- url     : https://prove2.me/submissions/83ee976e-75c6-4649-98cb-2c7fb675bf17

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_1a.hex_06.Def_UnitaryProducts_PaperProof_ThmTransfer
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_3e.hex_ba.Def_UnitaryProducts_PaperProof_RemTruncatedEndpoints
public import Theorems.hex_a4.hex_1c.Thm_UnitaryProducts_PaperProof_bandProj_finrank
public import Theorems.hex_1c.hex_b7.Thm_UnitaryProducts_Paper_hull_windowProj_eq_bandProj


set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator InnerProductSpace BigOperators
open Set UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {A D : 𝕄} (hA : A.IsHermitian) (hD : D.IsHermitian)
    {S : Finset (Fin d)} (hS : IsBand hA S) (he : ‖A - D‖ < bandGap hA hS / 2) :
    let a := S.inf' hS.1 hA.eigenvalues
    let b := S.sup' hS.1 hA.eigenvalues
    let P := UnitaryProducts.windowProj ((a + b) / 2) ((b - a) / 2) A
    let Q := UnitaryProducts.windowProj ((a + b) / 2) ((b - a) / 2 + ‖A - D‖) D
    Module.finrank ℂ ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) P).toLinearMap.range = S.card ∧
    Module.finrank ℂ ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) Q).toLinearMap.range = S.card
      := by
  intro a b P Q
  obtain ⟨hp, hq⟩ := hull_windowProj_eq_bandProj hA hD hS he
  change Module.finrank ℂ ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ))
    (UnitaryProducts.windowProj _ _ A)).toLinearMap.range = _ ∧
    Module.finrank ℂ ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) (UnitaryProducts.windowProj _
      _ D)).toLinearMap.range = _
  rw [hp, hq]
  exact ⟨bandProj_finrank hA S, bandProj_finrank hD S⟩
end UnitaryProducts.PaperProof
