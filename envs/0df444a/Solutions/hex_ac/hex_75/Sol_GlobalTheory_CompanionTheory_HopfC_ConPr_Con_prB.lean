-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfC.ConPr.Con_prB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:58:42.366155+00:00
-- url     : https://prove2.me/submissions/4913be9d-7382-4c90-aac1-21156ec1a5b0

import Mathlib
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_d2.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionNaturalInFaceMaps
import Theorems.hex_6d.hex_88.Thm_GlobalTheory_CompanionTheory_HopfC_ConPr_Con_apply
import Theorems.hex_55.hex_86.Thm_GlobalTheory_CompanionTheory_HopfC_ConPr_con_lTensor
import Theorems.hex_5c.hex_18.Thm_GlobalTheory_CompanionTheory_HopfC_ConPr_tmap_id_eq
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_3e.hex_e1.Thm_GlobalTheory_CompanionTheory_HopfC_prB_apply
import Theorems.hex_48.hex_44.Thm_GlobalTheory_CompanionTheory_HopfC_pr_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply



set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC GlobalTheory.CompanionTheory.HopfC.ConPr
namespace GlobalTheory.CompanionTheory.HopfC.ConPr
theorem _root_.solution {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R) {p q q' : ℕ}
    [Finite (Fin (p + 1) ⥤ C)] (Ξ : Cn F p →ₗ[R] R) (e : Fin (q + 1) →o Fin (q' + 1)) (B : Bi F p q) :
    Con F Ξ q' (prB F e B) = pr F e (Con F Ξ q B) := by
  funext b
  rw [pr_apply, Con_apply, Con_apply]
  simp only [prB_apply, tmap_id_eq]
  exact con_lTensor (fun a : Fin (p + 1) ⥤ C ↦ F.obj (a.obj (Fin.last p))) Ξ _ _
end GlobalTheory.CompanionTheory.HopfC.ConPr
