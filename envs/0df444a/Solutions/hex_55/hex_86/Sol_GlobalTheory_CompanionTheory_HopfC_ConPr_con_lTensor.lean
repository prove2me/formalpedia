-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfC.ConPr.con_lTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:49:29.321245+00:00
-- url     : https://prove2.me/submissions/05e27c15-5888-46f4-9943-70ee9803fbf4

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
theorem _root_.solution {R : Type} [CommRing R] {I : Type} [Finite I] (V : I → Type) [∀ i, AddCommGroup (V i)]
    [∀ i, Module R (V i)] {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    (Ξ : (∀ i, V i) →ₗ[R] R) (φ : M →ₗ[R] M') (u : ∀ i, V i ⊗[R] M) :
    con V M' Ξ (fun i ↦ LinearMap.lTensor (V i) φ (u i)) = φ (con V M Ξ u) := by
  induction u using pure_induction with
  | h0 =>
    have h : (fun i ↦ LinearMap.lTensor (V i) φ ((0 : ∀ i, V i ⊗[R] M) i)) = 0 := by
      funext i; simp
    rw [h]; simp
  | hp f m =>
    simp only [LinearMap.lTensor_tmul]
    rw [con_pure, con_pure, map_smul]
  | ha u v hu hv =>
    have h : (fun i ↦ LinearMap.lTensor (V i) φ ((u + v) i)) =
        (fun i ↦ LinearMap.lTensor (V i) φ (u i)) + (fun i ↦ LinearMap.lTensor (V i) φ (v i)) := by
      funext i; simp
    rw [h, map_add, map_add, map_add, hu, hv]
end GlobalTheory.CompanionTheory.HopfC.ConPr
