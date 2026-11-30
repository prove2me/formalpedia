-- Prove2me | solution 1 for GlobalTheory.LevQuot.field_hom_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:00:05.691227+00:00
-- url     : https://prove2.me/submissions/696d872d-7d39-47af-baa9-93906e4a98aa

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_1b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModNOfDvdModulus
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsObjTwistBySimilitude
import Definitions.hex_ac.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SpMapComp
import Definitions.hex_40.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSimTrivialOfMult
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_3e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliRepOfBase
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompEqIdOfTwists
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjective
import Definitions.hex_df.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteDimensionalField
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
noncomputable section
open GlobalTheory GlobalTheory.LevQuot
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
namespace GlobalTheory.LevQuot
theorem _root_.solution (l : Level H) {k : Type} [Field k] (β β' : KA l →+* k)
    (h₁ : β (baseKA l).ρ = β' (baseKA l).ρ) (h₂ : β (baseKA l).ζ = β' (baseKA l).ζ) : β = β' := by
  have : CharZero k := (RingHom.charZero_iff β.injective).1 inferInstance
  have key : β.toRatAlgHom = β'.toRatAlgHom := by
    refine IntermediateField.adjoin_algHom_ext ℚ (s := {H.rt0, zeta l.A}) ?_
    rintro x (rfl | rfl)
    · exact h₁
    · exact h₂
  refine RingHom.ext fun x => ?_
  exact DFunLike.congr_fun key x
end GlobalTheory.LevQuot
