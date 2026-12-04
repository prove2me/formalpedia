-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Fib.mass_clsRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:02:28.923712+00:00
-- url     : https://prove2.me/submissions/0c4f7b94-8ccb-46bb-ad7a-25cb6c04d5fd

import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_eb.hex_f5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountFib
import Theorems.hex_81.hex_9e.Thm_Formalism_MainNotions_Gaps_CC_Fib_sum_inv_card_stabilizer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Fib
open MulAction
variable {G : Type*} [Group G]
namespace Formalism.MainNotions.Gaps.CC.Fib
theorem _root_.solution {Γ K U : Subgroup G} (hUK : U ≤ K) (rep : DoubleCoset.Quotient (Γ : Set G) K → G)
    (hrep : ∀ c, DoubleCoset.mk Γ K (rep c) = c) [Fintype (DoubleCoset.Quotient (Γ : Set G) K)]
    [Fintype (DoubleCoset.Quotient (Γ : Set G) U)]
    [Finite (K ⧸ U.subgroupOf K)] (hfin : ∀ c, Finite (Gam Γ K (rep c))) :
    ∑ q : DoubleCoset.Quotient (Γ : Set G) U, ((Nat.card (Gam Γ U (Quotient.out q)) : ℝ))⁻¹ =
      (∑ c, ((Nat.card (Gam Γ K (rep c)) : ℝ))⁻¹) * Nat.card (K ⧸ U.subgroupOf K) := by
  classical
  haveI : ∀ c : DoubleCoset.Quotient (Γ : Set G) K,
      Fintype (orbitRel.Quotient (Gam Γ K (rep c)) (K ⧸ U.subgroupOf K)) := fun c => Fintype.ofFinite _
  rw [← Equiv.sum_comp (fibRep hUK rep hrep).symm, Fintype.sum_sigma, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  haveI := hfin c
  rw [inv_mul_eq_div, ← sum_inv_card_stabilizer (Gam Γ K (rep c)) (K ⧸ U.subgroupOf K)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have e := stabEquivCls hUK rep hrep c (Quotient.out ω)
  have hω : (Quotient.mk'' (Quotient.out ω) : orbitRel.Quotient (Gam Γ K (rep c)) (K ⧸ U.subgroupOf K)) = ω :=
    Quotient.out_eq ω
  rw [hω] at e
  rw [Nat.card_congr e.toEquiv]
end Formalism.MainNotions.Gaps.CC.Fib
