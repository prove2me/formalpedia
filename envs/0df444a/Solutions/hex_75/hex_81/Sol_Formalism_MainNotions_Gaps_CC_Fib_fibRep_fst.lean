-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Fib.fibRep_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:42:06.657339+00:00
-- url     : https://prove2.me/submissions/a5438f4a-eaa6-42a7-b625-1d2e0c88aea6

import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_eb.hex_f5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountFib
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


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
    (hrep : ∀ c, DoubleCoset.mk Γ K (rep c) = c) (x : G) :
    (fibRep hUK rep hrep (DoubleCoset.mk Γ U x)).1 = DoubleCoset.mk Γ K x := by
  have hp := (fibRep hUK rep hrep).symm_apply_apply (DoubleCoset.mk Γ U x)
  generalize fibRep hUK rep hrep (DoubleCoset.mk Γ U x) = p at hp ⊢
  obtain ⟨c, o⟩ := p
  induction o using Quotient.inductionOn' with
  | h y =>
  induction y using QuotientGroup.induction_on with
  | H k =>
  rw [fibRep_symm_mk] at hp
  obtain ⟨h, hh, u, hu, he⟩ := (DoubleCoset.eq Γ U _ _).1 hp
  show c = DoubleCoset.mk Γ K x
  rw [← hrep c]
  refine (DoubleCoset.eq Γ K _ _).2 ⟨h, hh, (k : G) * u, K.mul_mem k.2 (hUK hu), ?_⟩
  rw [he]
  group
end Formalism.MainNotions.Gaps.CC.Fib
