-- Prove2me | solution 1 for P2M_GlobalTheory_VB_isVB_of_isTorsionFree_and_isSubbundle_sat__55a2c806041e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:11:01.865562+00:00
-- url     : https://prove2.me/submissions/29e00e68-a6cc-4b12-9805-f6dad1418331

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_a8.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleOfFreeStalksStatement
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_be.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrincipalIdealRingStalk
import Theorems.hex_da.hex_84.Thm_GlobalTheory_VB_IsTorsionFree_isTorsionFree_stalk
import Theorems.hex_51.hex_40.Thm_GlobalTheory_VB_finrank_stalk_eq_genRank
import Theorems.hex_1b.hex_b6.Thm_GlobalTheory_VB_IsSmoothProjCurve_isPrincipalIdealRing_stalk
import Theorems.hex_3f.hex_8a.Thm_GlobalTheory_T_vector_bundle_of_free_stalks
import Theorems.hex_82.hex_71.Thm_GlobalTheory_VB_IsProjCurve_isNoetherian
import Theorems.hex_53.hex_5f.Thm_GlobalTheory_VB_IsProperCurve_isNoetherian
import Theorems.hex_66.hex_2b.Thm_P2M_GlobalTheory_VB_isSaturated_sat__d4c132be90ee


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB
open GlobalTheory.Twist (resM germ_resM)
open GlobalTheory GlobalTheory.VB
variable {X : Scheme.{0}} [IsIntegral X] {F : X.Modules}
namespace GlobalTheory.VB
theorem _root_.solution : ∀ (k : Type) [Field k] (C : Scheme.{0}) [Algebra k Γ(C, ⊤)] [IsIntegral C], IsSmoothProjCurve k C → (∀ (F : C.Modules) [GlobalTheory.QCoh.IsFiniteQC F], IsTorsionFree F → IsVB F (genRank F)) ∧ ∀ (F G : C.Modules) (i : G ⟶ F) [GlobalTheory.QCoh.IsFiniteQC F], IsSubbundle (satι i) := by
  intro k _ C _ _ hC
  have := hC.toIsProjCurve.isNoetherian
  have H : ∀ (F : C.Modules) [GlobalTheory.QCoh.IsFiniteQC F], IsTorsionFree F → IsVB F (genRank F) := by
    intro F _ hF
    refine GlobalTheory.T.vector_bundle_of_free_stalks C F _ fun x => ?_
    have := hC.isPrincipalIdealRing_stalk x
    have := hF.isTorsionFree_stalk x
    exact ⟨Module.finBasisOfFinrankEq _ _ (finrank_stalk_eq_genRank x)⟩
  exact ⟨H, fun F G i _ => ⟨inferInstance, _, H _ (isSaturated_satι i)⟩⟩
end GlobalTheory.VB
