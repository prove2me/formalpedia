-- Prove2me | solution 1 for LosslessCond.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:44:07.464486+00:00
-- url     : https://prove2.me/submissions/7f9a2711-3e04-46ba-b37b-ee8c0161e35f

import Mathlib
import Definitions.hex_06.hex_ba.Def_DetCCHard_commCost
import Definitions.hex_19.hex_72.Def_LosslessCond_domain

set_option autoImplicit false

namespace LC32

open DetCCHard LosslessCond

variable {X Y : Type}

/-- Pad/convert a protocol of depth `≤ s` into a complete partial protocol of depth `s`. -/
theorem conv : ∀ (s : ℕ) (Q : Protocol X Y), Q.depth ≤ s →
    ∃ P : PartialProtocol X s, ∀ y : Y, ∃ β : P.BobBits, ∀ x, P.run β x = Q.eval x y := by
  intro s
  induction s with
  | zero =>
    intro Q hQ
    cases Q with
    | leaf b => exact ⟨PartialProtocol.leaf b, fun y => ⟨(), fun x => rfl⟩⟩
    | alice f p₀ p₁ => simp [Protocol.depth] at hQ
    | bob g p₀ p₁ => simp [Protocol.depth] at hQ
  | succ s ih =>
    intro Q hQ
    cases Q with
    | leaf b =>
      obtain ⟨P', hP'⟩ := ih (Protocol.leaf b) (by simp [Protocol.depth])
      refine ⟨PartialProtocol.alice (fun _ => false) P' P', fun y => ?_⟩
      obtain ⟨β', hβ'⟩ := hP' y
      refine ⟨(β', β'), fun x => ?_⟩
      show (if (false : Bool) = true then P'.run β' x else P'.run β' x) = _
      simp [hβ' x]
    | alice f p₀ p₁ =>
      have hd : max p₀.depth p₁.depth + 1 ≤ s + 1 := hQ
      obtain ⟨P0, h0⟩ := ih p₀ (by have := le_max_left p₀.depth p₁.depth; omega)
      obtain ⟨P1, h1⟩ := ih p₁ (by have := le_max_right p₀.depth p₁.depth; omega)
      refine ⟨PartialProtocol.alice f P0 P1, fun y => ?_⟩
      obtain ⟨β0, hβ0⟩ := h0 y
      obtain ⟨β1, hβ1⟩ := h1 y
      refine ⟨(β0, β1), fun x => ?_⟩
      show (if f x = true then P1.run β1 x else P0.run β0 x)
        = (if f x = true then p₁.eval x y else p₀.eval x y)
      rw [hβ0 x, hβ1 x]
    | bob g p₀ p₁ =>
      have hd : max p₀.depth p₁.depth + 1 ≤ s + 1 := hQ
      obtain ⟨P0, h0⟩ := ih p₀ (by have := le_max_left p₀.depth p₁.depth; omega)
      obtain ⟨P1, h1⟩ := ih p₁ (by have := le_max_right p₀.depth p₁.depth; omega)
      refine ⟨PartialProtocol.bob P0 P1, fun y => ?_⟩
      obtain ⟨β0, hβ0⟩ := h0 y
      obtain ⟨β1, hβ1⟩ := h1 y
      refine ⟨(g y, β0, β1), fun x => ?_⟩
      show (if g y = true then P1.run β1 x else P0.run β0 x)
        = (if g y = true then p₁.eval x y else p₀.eval x y)
      rw [hβ0 x, hβ1 x]

/-- Complete a partial protocol with Bob's bit functions. -/
theorem conv2 : ∀ (s : ℕ) (P : PartialProtocol X s) (β : Y → P.BobBits),
    ∃ Q : Protocol X Y, Q.depth ≤ s ∧ ∀ x y, Q.eval x y = P.run (β y) x := by
  intro s P
  induction P with
  | leaf b => intro β; exact ⟨Protocol.leaf b, le_refl _, fun x y => rfl⟩
  | @alice s f p₀ p₁ ih0 ih1 =>
    intro β
    obtain ⟨Q0, hd0, h0⟩ := ih0 (fun y => (β y).1)
    obtain ⟨Q1, hd1, h1⟩ := ih1 (fun y => (β y).2)
    refine ⟨Protocol.alice f Q0 Q1, ?_, fun x y => ?_⟩
    · show max Q0.depth Q1.depth + 1 ≤ s + 1
      have := max_le hd0 hd1; omega
    · show (if f x = true then Q1.eval x y else Q0.eval x y)
        = (if f x = true then p₁.run (β y).2 x else p₀.run (β y).1 x)
      rw [h0, h1]
  | @bob s p₀ p₁ ih0 ih1 =>
    intro β
    obtain ⟨Q0, hd0, h0⟩ := ih0 (fun y => (β y).2.1)
    obtain ⟨Q1, hd1, h1⟩ := ih1 (fun y => (β y).2.2)
    refine ⟨Protocol.bob (fun y => (β y).1) Q0 Q1, ?_, fun x y => ?_⟩
    · show max Q0.depth Q1.depth + 1 ≤ s + 1
      have := max_le hd0 hd1; omega
    · show (if (β y).1 = true then Q1.eval x y else Q0.eval x y)
        = (if (β y).1 = true then p₁.run (β y).2.2 x else p₀.run (β y).2.1 x)
      rw [h0, h1]

/-- A trivial protocol correct on every row of a list. -/
theorem triv (M : X → Y → Bool) : ∀ l : List X,
    ∃ Q : Protocol X Y, ∀ x ∈ l, ∀ y, Q.eval x y = M x y := by
  classical
  intro l
  induction l with
  | nil => exact ⟨Protocol.leaf false, fun x hx => by simp at hx⟩
  | cons a l ih =>
    obtain ⟨Q, hQ⟩ := ih
    refine ⟨Protocol.alice (fun x => decide (x = a)) Q
      (Protocol.bob (M a) (Protocol.leaf false) (Protocol.leaf true)), fun x hx y => ?_⟩
    show (if decide (x = a) = true then
        (if M a y = true then true else false) else Q.eval x y) = M x y
    by_cases hxa : x = a
    · subst hxa; simp
    · have : x ∈ l := by
        rcases List.mem_cons.1 hx with h | h
        · exact absurd h hxa
        · exact h
      simp [hxa, hQ x this y]

theorem cost_mem [Fintype X] (M : X → Y → Bool) (U : Set X) (V : Set Y) :
    ∃ P : Protocol X Y, P.depth ≤ commCost M U V ∧ ∀ x ∈ U, ∀ y ∈ V, P.eval x y = M x y := by
  have hne : {n : ℕ | ∃ P : Protocol X Y, P.depth ≤ n ∧
      ∀ x ∈ U, ∀ y ∈ V, P.eval x y = M x y}.Nonempty := by
    obtain ⟨Q, hQ⟩ := triv (Y := Y) M (Finset.univ : Finset X).toList
    exact ⟨Q.depth, Q, le_refl _, fun x _ y _ => hQ x (by simp) y⟩
  exact Nat.sInf_mem hne

theorem back (M : X → Y → Bool) (s : ℕ) (U : Set X) (V : Set Y) (hV : V.Nonempty)
    (P : PartialProtocol X s) (hP : V ⊆ domain M P U) : commCost M U V ≤ s := by
  classical
  obtain ⟨y0, hy0⟩ := hV
  have hch : ∀ y : Y, ∃ β : P.BobBits, y ∈ V → ∀ x ∈ U, P.run β x = M x y := by
    intro y
    by_cases hy : y ∈ V
    · obtain ⟨β, hβ⟩ := hP hy
      exact ⟨β, fun _ => hβ⟩
    · obtain ⟨β, -⟩ := hP hy0
      exact ⟨β, fun h => absurd h hy⟩
  choose β hβ using hch
  obtain ⟨Q, hd, hQ⟩ := conv2 s P β
  exact Nat.sInf_le ⟨Q, hd, fun x hx y hy => by rw [hQ]; exact hβ y hy x hx⟩

end LC32

open LosslessCond in
theorem solution {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) (s : ℕ)
    (U : Set X) (hU : U.Nonempty) :
    (∀ V : Set Y, V.Nonempty →
      (DetCCHard.commCost M U V ≤ s ↔ ∃ P : PartialProtocol X s, V ⊆ domain M P U)) ∧
    (∀ P : PartialProtocol X s, (domain M P U).Nonempty →
      DetCCHard.commCost M U (domain M P U) ≤ s) := by
  refine ⟨fun V hV => ⟨fun h => ?_, fun ⟨P, hP⟩ => LC32.back M s U V hV P hP⟩,
    fun P hne => LC32.back M s U _ hne P (le_refl _)⟩
  obtain ⟨Q, hd, hQ⟩ := LC32.cost_mem M U V
  obtain ⟨P, hP⟩ := LC32.conv s Q (le_trans hd h)
  refine ⟨P, fun y hy => ?_⟩
  obtain ⟨β, hβ⟩ := hP y
  exact ⟨β, fun x hx => by rw [hβ x]; exact hQ x hx y hy⟩
