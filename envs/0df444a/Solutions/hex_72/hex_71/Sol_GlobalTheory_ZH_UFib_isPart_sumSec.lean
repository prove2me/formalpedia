-- Prove2me | solution 1 for GlobalTheory.ZH.UFib.isPart_sumSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:48:26.301152+00:00
-- url     : https://prove2.me/submissions/420476a1-a31c-44af-893c-bb53baf56bde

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
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_1d.hex_c0.Thm_GlobalTheory_ZH_WtPart_cf_sum
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
theorem _root_.solution {k : Type} [Field k] (Φ : FibPre k) {A : Type} (e : A → Φ.E.X) (he : Function.Injective e)
    (S : Finset A) (φ : A → (Φ.H 1).Sec) (hφ : ∀ α, Φ.Pure (e α) (φ α)) (h₀ : ∀ α ∉ S, ∀ l, (φ α).f l = 0) (α : A) :
    Φ.IsPart (e α) (sumSec S φ) (φ α) := by
  refine ⟨hφ α, fun l => Eq.symm ?_⟩
  refine (WtPart.cf_sum (Φ.D.coord (Φ.ch l) (Φ.N₀.U l) (Φ.aff l) (Φ.le l)) (e α) S _).trans ?_
  change ∑ β ∈ S, Φ.wt (φ β) (e α) l = _
  refine Finset.sum_eq_single α (fun β _ hne => ?_) (fun hα => ?_)
  · by_contra h
    exact hne (he (hφ β ⟨l, h⟩)).symm
  · rw [FibPre.wt, h₀ α hα l]
    exact WtPart.cf_zero (Φ.D.coord (Φ.ch l) (Φ.N₀.U l) (Φ.aff l) (Φ.le l)) _
end GlobalTheory.ZH.UFib
