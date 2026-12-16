-- Prove2me | solution 1 for GlobalTheory.T.uniformisation_determined_by_degenerationData_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:27:04.382942+00:00
-- url     : https://prove2.me/submissions/25d5dfde-8572-4fd8-9d06-8abab9032573

import Mathlib
import Definitions.hex_d2.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationDeterminedByDegenerationDataNormal
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_8c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationDeterminedByDegenerationDataNormalStatement
import Theorems.hex_2e.hex_7c.Thm_GlobalTheory_unif_determined_by_data_normal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], AdmBase R (maximalIdeal R) → ∀ (D : DegData R (maximalIdeal R)) (A : PolAV (Sp (FractionRing R))) (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ U : Unif (maximalIdeal R) D A G, GlobalTheory.UT.Cl.Determined U := by
  first | exact @GlobalTheory.unif_determined_by_data_normal | exact GlobalTheory.unif_determined_by_data_normal | (intros; apply GlobalTheory.unif_determined_by_data_normal <;> assumption)
end _root_.GlobalTheory.T
