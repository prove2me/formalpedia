-- Prove2me | solution 1 for GlobalTheory.T.torusTorsion_to_abelianTorsion_theta_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:47:08.116634+00:00
-- url     : https://prove2.me/submissions/6e9b61d6-c566-4228-9bb5-9d44715b9b8f

import Mathlib
import Definitions.hex_5f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusTorsionToAbelianTorsionThetaAction
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_e5.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusTorsionToAbelianTorsionThetaActionStatement
import Theorems.hex_fe.hex_46.Thm_GlobalTheory_BaseExpansionExists_main
import Theorems.hex_3a.hex_ea.Thm_GlobalTheory_ClosedFibreTerm_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_fa.hex_a2.Thm_GlobalTheory_LiftTest_main
import Theorems.hex_0a.hex_09.Thm_GlobalTheory_NilpotentLift_main
import Theorems.hex_bc.hex_cc.Thm_GlobalTheory_RedTotal_main
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_57.hex_f1.Thm_GlobalTheory_UU_Eqv_main
import Theorems.hex_dd.hex_34.Thm_GlobalTheory_UU_ExpExt_main
import Theorems.hex_5c.hex_f9.Thm_GlobalTheory_UU_ExpFUniq_main
import Theorems.hex_76.hex_92.Thm_GlobalTheory_UU_RedAdd_main
import Theorems.hex_f6.hex_37.Thm_GlobalTheory_UU_RedOnto_main
import Theorems.hex_9d.hex_2b.Thm_GlobalTheory_UU_Transl_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Laws → Laws2 → (AllPre fun {V} _ _ _ {D} {A} {_} _ _ U => ∀ N : ℕ, 1 ≤ N → ∃ m : {g : GtPtF D (Kbar V) // GtTors D N g} → (TFK (R := V) (Kbar V) ⟶ A.A), Function.Injective m ∧ (∀ g, U.Acts (Kbar V) N 0 g.1 (m g)) ∧ ∀ g g' g'', GtPtF.IsAdd g.1 g'.1 g''.1 → m g'' = m g * m g') := by
  first | exact @GlobalTheory.UU.Eqv.main | exact GlobalTheory.UU.Eqv.main | (intros; apply GlobalTheory.UU.Eqv.main <;> assumption)
end _root_.GlobalTheory.T
