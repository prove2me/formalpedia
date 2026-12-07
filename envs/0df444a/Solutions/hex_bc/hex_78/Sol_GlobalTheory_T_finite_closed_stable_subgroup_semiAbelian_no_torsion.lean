-- Prove2me | solution 1 for GlobalTheory.T.finite_closed_stable_subgroup_semiAbelian_no_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:05:45.978486+00:00
-- url     : https://prove2.me/submissions/1ea596fd-673f-4777-aa9f-32488fa26c04

import Mathlib
import Definitions.hex_cd.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClosedStableSubgroupSemiAbelianNoTorsion
import Mathlib
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinitePointsOfIsOpenImmersion
import Definitions.hex_27.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClosedStableSubgroupSemiAbelianNoTorsionStatement
import Theorems.hex_c1.hex_ec.Thm_GlobalTheory_OStableAbelian_finite_of_isClosed_of_no_torsion
import Theorems.hex_af.hex_fd.Thm_GlobalTheory_OStableClosed_finite_of_isClosed_of_no_torsion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory CategoryTheory.Hom.group
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (G : Over (Sp k)) [GrpObj G] (act : OAct (𝓞 E) G) (π : 𝓞 E), IsSemiAbelian G → π ≠ 0 → ¬ IsUnit π → ∀ (C : Subgroup (𝟙_ (Over (Sp k)) ⟶ G)) (Z : Set G.left), IsClosed Z → (∀ x, x ∈ C ↔ Set.range x.left ⊆ Z) → (∀ (a : 𝓞 E), ∀ x ∈ C, x ≫ act.act a ∈ C) → (∀ x ∈ C, x ≫ act.act π = 1 → x = 1) → Finite C := by
  first | exact @GlobalTheory.OStableClosed.finite_of_isClosed_of_no_torsion | exact GlobalTheory.OStableClosed.finite_of_isClosed_of_no_torsion | (intros; apply GlobalTheory.OStableClosed.finite_of_isClosed_of_no_torsion <;> assumption)
end _root_.GlobalTheory.T
