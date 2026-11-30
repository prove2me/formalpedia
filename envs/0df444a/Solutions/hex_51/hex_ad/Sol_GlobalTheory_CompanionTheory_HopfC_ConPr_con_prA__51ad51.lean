-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfC.ConPr.con_prA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:43:29.221972+00:00
-- url     : https://prove2.me/submissions/4705f947-d15d-4e91-9d70-93b70406c2a2

import Mathlib
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_d2.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionNaturalInFaceMaps
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_69.hex_9f.Thm_GlobalTheory_CompanionTheory_HopfC_con_pure
import Theorems.hex_b6.hex_d4.Thm_GlobalTheory_CompanionTheory_HopfC_pure_induction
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
theorem _root_.solution {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R) {p p' : ℕ}
    [Finite (Fin (p + 1) ⥤ C)] [Finite (Fin (p' + 1) ⥤ C)] (Ξ' : Cn F p' →ₗ[R] R)
    (e : Fin (p + 1) →o Fin (p' + 1)) (M : Type) [AddCommGroup M] [Module R M]
    (u : ∀ a : Fin (p + 1) ⥤ C, F.obj (a.obj (Fin.last p)) ⊗[R] M) :
    con (fun a : Fin (p' + 1) ⥤ C ↦ F.obj (a.obj (Fin.last p'))) M Ξ'
      (fun a ↦ LinearMap.rTensor M (mp F (a.map (homOfLE (Fin.le_last (e (Fin.last p)))))).toLinearMap
        (u (e.monotone.functor ⋙ a))) =
    con (fun a : Fin (p + 1) ⥤ C ↦ F.obj (a.obj (Fin.last p))) M (Ξ' ∘ₗ (pr F e).toLinearMap) u := by
  induction u using pure_induction with
  | h0 =>
    have h : (fun a : Fin (p' + 1) ⥤ C ↦ LinearMap.rTensor M (mp F (a.map (homOfLE (Fin.le_last (e (Fin.last p)))))).toLinearMap
        ((0 : ∀ a : Fin (p + 1) ⥤ C, F.obj (a.obj (Fin.last p)) ⊗[R] M) (e.monotone.functor ⋙ a))) = 0 := by
      funext a; exact map_zero _
    rw [h]; simp
  | hp f m =>
    simp only [LinearMap.rTensor_tmul]
    rw [con_pure (V := fun a : Fin (p + 1) ⥤ C ↦ F.obj (a.obj (Fin.last p)))]
    exact con_pure (fun a : Fin (p' + 1) ⥤ C ↦ F.obj (a.obj (Fin.last p'))) M Ξ' (pr F e f) m
  | ha u v hu hv =>
    rw [map_add, ← hu, ← hv, ← map_add]
    congr 1
    funext a
    exact map_add _ _ _
end GlobalTheory.CompanionTheory.HopfC.ConPr
