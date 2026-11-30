-- Prove2me | solution 1 for PvsNP.FreshChallengeCapacity.adaptive_choices_description_budget
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T08:05:20.509976+00:00
-- url     : https://prove2.me/submissions/196ffd9e-122f-443d-b25a-51991f14bd82

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

set_option autoImplicit false

namespace CapacityProof

/-- An accepting word that exposes the payload and distinguishes each new
challenge conditional on its predecessors encodes the entire execution's
challenge choices. Later blocks need not be independent of earlier ones. -/
theorem payload_and_choices_fit {Choice Accepted View : Type}
    [Fintype Choice] [Fintype Accepted] {r q : ℕ}
    (encode : (Fin r → Bool) → (Fin q → Choice) → Accepted)
    (payload : Accepted → (Fin r → Bool))
    (observesPayload : ∀ (a : Fin r → Bool) (u : Fin q → Choice),
      payload (encode a u) = a)
    (block : Accepted → Fin q → View)
    (separates : ∀ (a : Fin r → Bool) (u v : Fin q → Choice) (i : Fin q),
      (∀ j : Fin q, j < i → u j = v j) →
      block (encode a u) i = block (encode a v) i → u i = v i) :
    2 ^ r * (Fintype.card Choice) ^ q ≤ Fintype.card Accepted := by
  let pack : (Fin r → Bool) × (Fin q → Choice) → Accepted :=
    fun av => encode av.1 av.2
  have unique : Function.Injective pack := by
    rintro ⟨a, u⟩ ⟨b, v⟩ same
    change encode a u = encode b v at same
    have payloadEqual := congrArg payload same
    rw [observesPayload, observesPayload] at payloadEqual
    subst b
    congr 1
    funext i
    have byStage : ∀ (k : ℕ) (upper : k < q),
        u ⟨k, upper⟩ = v ⟨k, upper⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k earlier =>
        intro upper
        apply separates a u v ⟨k, upper⟩
        · intro j before
          exact earlier j.val before j.isLt
        · exact congrArg (fun w => block w ⟨k, upper⟩) same
    exact byStage i.val i.isLt
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool] using Fintype.card_le_of_injective pack unique

/-- If each round admits at least `2 ^ k` distinct challenges for every
payload and prior choice sequence, its fresh choices consume `k` budget
bits in addition to the independently recoverable payload bits. -/
theorem budget_ge_payload_add_challenges (r q k choices accepted budget : ℕ)
    (enough : 2 ^ k ≤ choices)
    (independent : 2 ^ r * choices ^ q ≤ accepted)
    (capacity : accepted ≤ 2 ^ budget) : r + k*q ≤ budget := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
  calc
    2 ^ (r + k*q) = 2 ^ r * (2 ^ k) ^ q := by rw [pow_add, pow_mul]
    _ ≤ 2 ^ r * choices ^ q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left enough _)
    _ ≤ accepted := independent
    _ ≤ 2 ^ budget := capacity

/-- In the two-or-more-choice case, even charging the full payload width
in every round keeps the resulting direct-sum charge within the square of
the accepted-word description budget. -/
theorem repeated_payload_charge_le_budget_sq (r q choices accepted budget : ℕ)
    (fresh : 2 ≤ choices)
    (independent : 2 ^ r * choices ^ q ≤ accepted)
    (capacity : accepted ≤ 2 ^ budget) : r*q ≤ budget^2 := by
  have total := budget_ge_payload_add_challenges r q 1 choices accepted budget
    (by simpa using fresh) independent capacity
  rw [one_mul] at total
  rw [pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

end CapacityProof

theorem solution {Choice Accepted View : Type}
    [Fintype Choice] [Fintype Accepted] {r q : ℕ}
    (encode : (Fin r → Bool) → (Fin q → Choice) → Accepted)
    (payload : Accepted → (Fin r → Bool))
    (observesPayload : ∀ (a : Fin r → Bool) (u : Fin q → Choice),
      payload (encode a u) = a)
    (block : Accepted → Fin q → View)
    (separates : ∀ (a : Fin r → Bool) (u v : Fin q → Choice) (i : Fin q),
      (∀ j : Fin q, j < i → u j = v j) →
      block (encode a u) i = block (encode a v) i → u i = v i)
    (k budget : ℕ) (choices : 2 ^ k ≤ Fintype.card Choice)
    (capacity : Fintype.card Accepted ≤ 2 ^ budget) : r + k*q ≤ budget := by
  exact CapacityProof.budget_ge_payload_add_challenges r q k _ _ budget choices
    (CapacityProof.payload_and_choices_fit encode payload observesPayload block separates) capacity
