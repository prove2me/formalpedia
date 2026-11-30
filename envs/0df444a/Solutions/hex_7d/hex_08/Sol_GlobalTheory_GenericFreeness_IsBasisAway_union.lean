-- Prove2me | solution 1 for GlobalTheory.GenericFreeness.IsBasisAway.union
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:57:40.810272+00:00
-- url     : https://prove2.me/submissions/d170b1f2-d836-44eb-9486-572e95dda8a6

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule TensorProduct
open GlobalTheory
open GlobalTheory.GenericFreeness
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {X : Type*} [AddCommGroup X] [Module R X]
namespace GlobalTheory.GenericFreeness
namespace IsBasisAway
theorem _root_.solution {a : R} {P Q U : Submodule R M} {s t : Set M} (hPQ : P ≤ Q)
    (hQU : Q ≤ U) (hs : IsBasisAway a P Q s) (ht : IsBasisAway a Q U t) :
    IsBasisAway a P U (s ∪ t) := by
  obtain ⟨s1, s2, s3⟩ := hs
  obtain ⟨t1, t2, t3⟩ := ht
  have t2' : LinearIndepOn R (factor hPQ ∘ P.mkQ) t := t2
  refine ⟨Set.union_subset (s1.trans hQU) t1, ?_, fun m hm => ?_⟩
  · refine s2.union (LinearIndepOn.of_comp _ t2') ?_
    have hd : Disjoint (span R (Set.range fun x : t => P.mkQ x)) (LinearMap.ker (factor hPQ)) :=
      range_ker_disjoint (f := factor hPQ) t2'
    rw [← Set.image_eq_range] at hd
    refine (hd.mono_right ?_).symm
    rw [span_le]
    rintro _ ⟨x, hx, rfl⟩
    simpa using s1 hx
  · obtain ⟨n, hn⟩ := t3 m hm
    obtain ⟨q, hq, x, hx, e⟩ := mem_sup.1 hn
    obtain ⟨k, hk⟩ := s3 q hq
    refine ⟨k + n, ?_⟩
    rw [pow_add, mul_smul, ← e, smul_add, span_union, ← sup_assoc]
    exact add_mem_sup hk (smul_mem _ _ hx)
end IsBasisAway
end GlobalTheory.GenericFreeness
