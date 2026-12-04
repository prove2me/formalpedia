-- Prove2me | solution 1 for GlobalTheory.UnitTheta.norm_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T18:01:47.889014+00:00
-- url     : https://prove2.me/submissions/1cdbbb07-f3e8-478f-b821-7dd7290d4f38

import Mathlib
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_1f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantBoundedByShortestVectorStatement
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_02.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnitThetaConstantsGenerateIntegralTorsionImports
import Definitions.hex_88.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPrimitiveScalingStatement
import Definitions.hex_f6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionFramePowEqIntegralGeneratorStatement
import Definitions.hex_c5.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionOfBaseProductSectionStatement
import Definitions.hex_28.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMemNonzeroLocusFibreOfSecBasisStatement
import Definitions.hex_d5.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSectionNonzeroLocusSpecialFibreIffStatement
import Definitions.hex_73.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGoodTorsionTranslateOfSectionStatement
import Definitions.hex_f2.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecialFibreProjectionAbelianPartStatement
import Definitions.hex_55.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PointDescendsToValuationRingStatement
import Definitions.hex_0c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionLiftSpecialFibreOfGenericRationalStatement
import Definitions.hex_62.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaModelTorsionRationalOverFractionFieldStatement
import Definitions.hex_0f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLabelOfPowEqOneStatement
import Definitions.hex_d3.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelPointExtendsTorsionPointMulStatement
import Definitions.hex_22.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosureEqKerOfMeetsTorsionCosetsStatement
import Definitions.hex_13.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnitThetaConstantsGenerateIntegralTorsion
import Theorems.hex_61.hex_45.Thm_GlobalTheory_UnitTheta_norm_le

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UnitTheta
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {p : ℕ} [Fact p.Prime]
  {y₀ : S.R →+* PadicAlgCl p}
namespace GlobalTheory.UnitTheta
theorem _root_.solution (u : ρ.UTest p y₀) {v : u.V} (hv : IsUnit v) :
    ‖algebraMap (FractionRing u.V) (PadicAlgCl p) (algebraMap u.V (FractionRing u.V) v)‖ = 1 := by
  obtain ⟨w, hw⟩ := hv.exists_right_inv
  have h₁ := norm_le u v
  have h₂ := norm_le u w
  have h₃ : ‖algebraMap (FractionRing u.V) (PadicAlgCl p) (algebraMap u.V (FractionRing u.V) v)‖ *
      ‖algebraMap (FractionRing u.V) (PadicAlgCl p) (algebraMap u.V (FractionRing u.V) w)‖ = 1 := by
    rw [← norm_mul, ← map_mul, ← map_mul, hw, map_one, map_one, norm_one]
  nlinarith [norm_nonneg (algebraMap (FractionRing u.V) (PadicAlgCl p) (algebraMap u.V (FractionRing u.V) v)),
    norm_nonneg (algebraMap (FractionRing u.V) (PadicAlgCl p) (algebraMap u.V (FractionRing u.V) w))]
end GlobalTheory.UnitTheta
