-- Prove2me | solution 1 for GlobalTheory.Mum.ClosureDescent.cDvr_of_finExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:22:32.20556+00:00
-- url     : https://prove2.me/submissions/2d2aab64-1cab-445f-a168-69f6fd185552

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_d3.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniTrait
import Definitions.hex_01.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegenerationDataPullbackInjectiveLocalHom
import Definitions.hex_91.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSemiAbelianUniformisationOfFiniteExtTrans
import Definitions.hex_7e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullDegUniqueAndComp
import Definitions.hex_d9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonPullbackFractionFieldFiniteLocalExt
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPrimitiveRootUnitOnIff
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSymmetryHypothesisBaseChange
import Definitions.hex_60.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDescOfPoints
import Definitions.hex_8c.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaleCompletionOfDimOneNormal
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
import Definitions.hex_5f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisedTraitDescentFiniteExt
import Theorems.hex_a9.hex_a6.Thm_GlobalTheory_CdvrExt_isDVR_of_ringKrullDim_eq_one
import Theorems.hex_5e.hex_44.Thm_GlobalTheory_NormIntegers_ringKrullDim_eq_one
import Theorems.hex_8b.hex_e6.Thm_ReciprocityTheory_CA_ringKrullDim_eq_of_isIntegral_of_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.ClosureDescent
open GlobalTheory.ThetaDescent
namespace GlobalTheory.Mum.ClosureDescent
theorem _root_.solution {R R' : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [CommRing R'] [IsDomain R']
    [IsLocalRing R'] {ρ : R →+* R'} (hR : GlobalTheory.LN.CDvr R) (h : FinExt ρ) : GlobalTheory.LN.CDvr R' := by
  obtain ⟨hdvr, -, h0⟩ := hR
  obtain ⟨⟨hn, -, hic, hc⟩, hinj, hfin⟩ := h
  letI := ρ.toAlgebra
  haveI : Algebra.IsIntegral R R' := ⟨fun x => (RingHom.IsIntegral.of_finite hfin) x⟩
  have hd : ringKrullDim R' = 1 := by
    rw [ReciprocityTheory.CA.ringKrullDim_eq_of_isIntegral_of_injective hinj]
    exact IsDiscreteValuationRing.ringKrullDim_eq_one R
  exact ⟨GlobalTheory.CdvrExt.isDVR_of_ringKrullDim_eq_one hd, hc, charZero_of_injective_ringHom hinj⟩
end GlobalTheory.Mum.ClosureDescent
