-- Prove2me | solution 1 for MindUpload.ClosedLoop.neuralContrastIdentifiable_iff_sharedBodyPath
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T16:07:18.52461+00:00
-- url     : https://prove2.me/submissions/ffce00ba-f7e2-436d-95b3-c249261529f5

import Mathlib.Data.Int.Basic
import Mathlib.Logic.Relation

namespace P2MAlias
namespace MindUpload.ClosedLoop

def sharedBody {N B : Type*} (tested : N → B → Prop) (u v : N) : Prop :=
  ∃ b, tested u b ∧ tested v b

end MindUpload.ClosedLoop
end P2MAlias

open P2MAlias.MindUpload.ClosedLoop in
theorem solution
    {N B : Type*} (tested : N → B → Prop) (p q : N) :
    (∀ (a a' : N → ℤ) (b b' : B → ℤ),
      (∀ i j, tested i j → a i + b j = a' i + b' j) →
      a p - a q = a' p - a' q) ↔
    Relation.ReflTransGen (sharedBody tested) p q := by
  classical
  constructor
  · intro h
    by_contra hpq
    have key := h (fun _ => 0) (fun x => if Relation.ReflTransGen (sharedBody tested) p x then 1 else 0) (fun _ => 0)
      (fun j => if ∃ c, Relation.ReflTransGen (sharedBody tested) p c ∧ tested c j then -1 else 0)
      (by
        intro i j hij
        by_cases hi : Relation.ReflTransGen (sharedBody tested) p i
        · have hj : ∃ c, Relation.ReflTransGen (sharedBody tested) p c ∧ tested c j := ⟨i, hi, hij⟩
          simp [hi, hj]
        · have hj : ¬ ∃ c, Relation.ReflTransGen (sharedBody tested) p c ∧ tested c j := by
            rintro ⟨c, hc, hcj⟩
            exact hi (hc.tail ⟨j, hcj, hij⟩)
          simp [hi, hj])
    simp [hpq, Relation.ReflTransGen.refl] at key
  · intro hr a a' b b' hab
    induction hr with
    | refl => simp
    | tail _ hst ih =>
      obtain ⟨j, h1, h2⟩ := hst
      have e1 := hab _ _ h1
      have e2 := hab _ _ h2
      omega
