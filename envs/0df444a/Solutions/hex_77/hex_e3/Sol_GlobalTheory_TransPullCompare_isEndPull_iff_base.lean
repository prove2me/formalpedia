-- Prove2me | solution 1 for GlobalTheory.TransPullCompare.isEndPull_iff_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:16:02.452171+00:00
-- url     : https://prove2.me/submissions/410e9983-93e8-4172-b789-7a0dbaf951b9

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_a7.hex_47.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_EndomorphismPullbackRigid
import Definitions.hex_6c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaGrpPullback
import Definitions.hex_06.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalNormalisedMulByNatPullbackIso
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SpanEqTopOfFunctionals
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_14.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HasGenPull
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_f7.hex_32.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsTranslatedPullOfIsTransPull
import Theorems.hex_ca.hex_9f.Thm_GlobalTheory_TransPullCompare_isNormPull_iff_comesFrom
import Theorems.hex_37.hex_49.Thm_GlobalTheory_TransPullCompare_isEndPull_of_isNormPull
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (endT IsNormEnd)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PtTie GlobalTheory.IndefiniteRowSideFullHecke.EndomorphismPullbackRigid
open GlobalTheory GlobalTheory.TransPullCompare
variable {X : Scheme.{0}} {A : Over X}
variable [GrpObj A] [IsCommMonObj A] (L : RigLB A)
namespace GlobalTheory.TransPullCompare
theorem _root_.solution (φ : A ⟶ A) [IsMonHom φ] (a b : ℤ) (s : LB.Sec (LPow A L.L b (𝟙_ (Over X))))
    (s' : LB.Sec (LPow A L.L a (𝟙_ (Over X)))) : IsEndPull L φ a b s s' ↔ IsNormPull A L φ a b s s' := by
  refine ⟨fun ⟨w, n, c⟩ => (isNormPull_iff_comesFrom L φ a b s s').2 ⟨w, w, n, fun W t v i j hi hj => ?_, n, c⟩,
    isEndPull_of_isNormPull L φ a b⟩
  obtain rfl := toUnit_unique t (toUnit W)
  rfl
end GlobalTheory.TransPullCompare
