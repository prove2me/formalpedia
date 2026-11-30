-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.good_pair_degree_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:44:39.50525+00:00
-- url     : https://prove2.me/submissions/54300cec-8102-4863-bf54-d8925a636806

import Theorems.hex_e0.hex_5b.Thm_StudentTeacher976_Adaptivity_good_pair_counting_bound
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open scoped BigOperators Classical
open StudentTeacher976.Adaptivity

theorem solution {α : Type*} [DecidableEq α] (U : Finset α)
    (k : ℕ) (hk : 0 < k) (hku : k ≤ U.card)
    (G : Finset α → α → Prop)
    (hgood : ∀ V ⊆ U, V.card = k → ∃ x ∈ V, G (V.erase x) x) :
    ∃ S ⊆ U, S.card = k - 1 ∧
      U.card - k + 1 ≤ k * (U.filter fun x => x ∉ S ∧ G S x).card := by
  classical
  let A := U.powersetCard (k - 1)
  let C := fun S : Finset α => U.filter fun x => x ∉ S ∧ G S x
  have hA : A.Nonempty := Finset.powersetCard_nonempty.mpr (by omega)
  obtain ⟨S, hS, hmax⟩ := A.exists_max_image (fun S => (C S).card) hA
  have hScard : S.card = k - 1 := (Finset.mem_powersetCard.mp hS).2
  have hSsub : S ⊆ U := (Finset.mem_powersetCard.mp hS).1
  have hcount : U.card.choose k ≤ A.card * (C S).card := by
    calc
      U.card.choose k ≤ ∑ T ∈ A, (C T).card :=
        good_pair_counting_bound U k hk G hgood
      _ ≤ ∑ _T ∈ A, (C S).card := Finset.sum_le_sum fun T hT => hmax T hT
      _ = A.card * (C S).card := by simp
  have hidentity : U.card.choose k * k = U.card.choose (k - 1) * (U.card - k + 1) := by
    have hchoose := Nat.choose_succ_right_eq U.card (k - 1)
    rw [show U.card - (k - 1) = U.card - k + 1 by omega] at hchoose
    simpa [Nat.sub_add_cancel hk] using hchoose
  have hApos : 0 < U.card.choose (k - 1) := Nat.choose_pos (by omega)
  refine ⟨S, hSsub, hScard, ?_⟩
  have hm := Nat.mul_le_mul_right k hcount
  rw [hidentity] at hm
  have hcardA : A.card = U.card.choose (k - 1) := Finset.card_powersetCard _ _
  rw [hcardA] at hm
  nlinarith

