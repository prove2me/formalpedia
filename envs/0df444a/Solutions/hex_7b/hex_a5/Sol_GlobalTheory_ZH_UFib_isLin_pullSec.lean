-- Prove2me | solution 1 for GlobalTheory.ZH.UFib.isLin_pullSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:45:35.657239+00:00
-- url     : https://prove2.me/submissions/969f7f94-74a4-4562-a7ed-d435da49a5e5

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_57.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasWtZero
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_93.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChange
import Definitions.hex_cb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TestFieldFiniteOverPadicStatement
import Definitions.hex_34.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistedPowerSectionBasisBaseChangeStatement
import Definitions.hex_38.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtDatumOfTorusCoordsStatement
import Definitions.hex_ee.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtDatumBaseChangeMapsStatement
import Definitions.hex_46.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPrincipalPolarisationAbelianFibreStatement
import Definitions.hex_9c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAffineRefinementSplitExtChartsStatement
import Definitions.hex_d0.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionPullbackMulGeneratorStatement
import Definitions.hex_07.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsLinCombIffPullbackMulGeneratorStatement
import Definitions.hex_41.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SameCoordsOfGermsCommonUnitStatement
import Definitions.hex_9b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPurePullbackSectionMulWeightGeneratorStatement
import Definitions.hex_de.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPureWeightSectionReductionStatement
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_79.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyGeometricSpecialFibreUniformised
import Theorems.hex_ed.hex_a7.Thm_GlobalTheory_ZH_UFib_cst_spMap
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ae.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gs_fsum
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ee.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_constFn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.UFib
namespace GlobalTheory.ZH.UFib
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') {X Y Y' : Scheme.{0}} (L : LB X)
    {K : Type} [Fintype K] (ψ : K → (Y ⟶ X)) (ε : K → ℤ) (p : Y ⟶ Sp R) (p' : Y' ⟶ Sp R') (π : Y' ⟶ Y)
    (w : π ≫ p = p' ≫ spMap φ) {I : Type} [Fintype I] (β : I → LB.Sec (LB.LinComb L ψ ε)) (a : I → R)
    (s : LB.Sec (LB.LinComb L ψ ε)) (h : IsLin p β a s) :
    IsLin p' (fun i => DVR.pullSec L ψ ε (β i) π) (fun i => φ (a i)) (DVR.pullSec L ψ ε s π) := by
  intro j
  refine fn_ext fun y hy => ?_
  have hm : (𝟙 Y' ≫ π) y ∈ LB.wchart L ψ j := DVR.wchart_comp_le ψ π j hy
  have v : ∀ s : LB.Sec (LB.LinComb L ψ ε), gs (𝟙 Y') y _ ((DVR.pullSec L ψ ε s π).f j) =
      gs (𝟙 Y' ≫ π) y (LB.wchart L ψ j) (s.f j) := fun s =>
    (gs_res (𝟙 Y') y (DVR.wchart_comp_le ψ π j) hy _).trans (gs_pull (𝟙 Y') π y _ hm _)
  refine (v s).trans ((congrArg _ (h j)).trans ((DVR.gs_fsum _ y _ hm _ _).trans
    (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (DVR.gs_fsum (𝟙 Y') y _ hy _ _).symm)))
  refine (gs_mul _ y _ hm _ _).trans (Eq.trans (congrArg₂ (· * ·) ?_ (v _).symm) (gs_mul (𝟙 Y') y _ hy _ _).symm)
  refine (gs_constFn p _ _ y hm _).trans (Eq.trans ?_ (gs_constFn p' _ (𝟙 Y') y hy _).symm)
  rw [Category.assoc, w, ← Category.assoc, cst_spMap]
end GlobalTheory.ZH.UFib
