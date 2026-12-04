-- Prove2me | solution 1 for GlobalTheory.UT.TorsionValue.sumV_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:49:20.665168+00:00
-- url     : https://prove2.me/submissions/d7502cfe-3f9f-458e-8086-4f28d2fd3446

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_71.hex_73.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLeOnFinset
import Definitions.hex_f3.hex_92.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SumVOfConvolution
import Definitions.hex_2e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameRatio
import Definitions.hex_09.hex_88.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpBijFAndExpandsFLin
import Definitions.hex_a2.hex_25.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValueAtOrigin
import Definitions.hex_68.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNsmulAndNeg
import Definitions.hex_82.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationsTorusPointsFramesFamilyTerms
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ProductOfSectionsExpandsToConvolutionStatement
import Definitions.hex_02.hex_99.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionMapsCompatibleInLevel
import Definitions.hex_5f.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpansionPullbackSectionEndomorphismStatement
import Definitions.hex_d9.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SumVRootOfConvolutionPow
import Definitions.hex_b2.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsActValue
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecNeZero
import Definitions.hex_cf.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CoefFe
import Definitions.hex_f4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GenVOfPow
import Definitions.hex_65.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PullMulValue
import Definitions.hex_58.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenMulPullPowUnif
import Definitions.hex_67.hex_62.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SectionValueAtTorsionPointEqSumTerms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.TorsionValue
open GlobalTheory.UT.CoefBasic
variable {F : Type} [Field F] {v : AddValuation F (WithTop ℚ)}
namespace GlobalTheory.UT.TorsionValue
theorem _root_.solution {Ix Iy : Type} {f : Ix → Iy} (hf : Function.Injective f) {x : Iy → F} {s : F}
    (h0 : ∀ β, β ∉ Set.range f → x β = 0) (h : SumV v x s) : SumV v (fun i => x (f i)) s := by
  classical
  intro q
  obtain ⟨S, hS⟩ := h q
  refine ⟨S.preimage f hf.injOn, fun T hT => ?_⟩
  have e : ∑ i ∈ T, x (f i) = ∑ β ∈ T.image f ∪ S, x β := by
    rw [← Finset.sum_image (f := x) (g := f) fun a _ b _ e => hf e]
    refine Finset.sum_subset Finset.subset_union_left fun β hβ hn => h0 β ?_
    rintro ⟨i, rfl⟩
    rcases Finset.mem_union.1 hβ with h₁ | h₁
    · exact hn h₁
    · exact hn (Finset.mem_image_of_mem f (hT (Finset.mem_preimage.2 h₁)))
  rw [e]
  exact hS _ Finset.subset_union_right
end GlobalTheory.UT.TorsionValue
