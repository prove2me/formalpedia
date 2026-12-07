-- Prove2me | solution 1 for LosslessCond.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:49:44.697859+00:00
-- url     : https://prove2.me/submissions/455b7032-9430-43d6-8b28-536363d5fe1f

import Mathlib
import Definitions.hex_06.hex_ba.Def_DetCCHard_commCost
import Definitions.hex_52.hex_3e.Def_DetCCHard_realRank
import Definitions.hex_e1.hex_85.Def_LosslessCond_B
import Theorems.hex_95.hex_e1.Thm_LosslessCond_lemma_5_2

set_option autoImplicit false

namespace LC53

open DetCCHard LosslessCond

/-- Swap the two players and relabel inputs along `f`, `g`. -/
theorem swapmap {X Y X' Y' : Type} (f : Y' → X) (g : X' → Y) : ∀ P : Protocol X Y,
    ∃ Q : Protocol X' Y', Q.depth = P.depth ∧ ∀ x' y', Q.eval x' y' = P.eval (f y') (g x') := by
  intro P
  induction P with
  | leaf b => exact ⟨Protocol.leaf b, rfl, fun _ _ => rfl⟩
  | alice h p₀ p₁ ih0 ih1 =>
    obtain ⟨Q0, hd0, h0⟩ := ih0
    obtain ⟨Q1, hd1, h1⟩ := ih1
    refine ⟨Protocol.bob (fun y' => h (f y')) Q0 Q1, ?_, fun x' y' => ?_⟩
    · show max Q0.depth Q1.depth + 1 = max p₀.depth p₁.depth + 1
      rw [hd0, hd1]
    · show (if h (f y') = true then Q1.eval x' y' else Q0.eval x' y')
        = (if h (f y') = true then p₁.eval (f y') (g x') else p₀.eval (f y') (g x'))
      rw [h0, h1]
  | bob h p₀ p₁ ih0 ih1 =>
    obtain ⟨Q0, hd0, h0⟩ := ih0
    obtain ⟨Q1, hd1, h1⟩ := ih1
    refine ⟨Protocol.alice (fun x' => h (g x')) Q0 Q1, ?_, fun x' y' => ?_⟩
    · show max Q0.depth Q1.depth + 1 = max p₀.depth p₁.depth + 1
      rw [hd0, hd1]
    · show (if h (g x') = true then Q1.eval x' y' else Q0.eval x' y')
        = (if h (g x') = true then p₁.eval (f y') (g x') else p₀.eval (f y') (g x'))
      rw [h0, h1]

/-- A trivial protocol correct on every row of a list. -/
theorem triv {X Y : Type} (M : X → Y → Bool) : ∀ l : List X,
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

theorem cost_mem {X Y : Type} [Fintype X] (M : X → Y → Bool) (U : Set X) (V : Set Y) :
    ∃ P : Protocol X Y, P.depth ≤ commCost M U V ∧ ∀ x ∈ U, ∀ y ∈ V, P.eval x y = M x y := by
  have hne : {n : ℕ | ∃ P : Protocol X Y, P.depth ≤ n ∧
      ∀ x ∈ U, ∀ y ∈ V, P.eval x y = M x y}.Nonempty := by
    obtain ⟨Q, hQ⟩ := triv (Y := Y) M (Finset.univ : Finset X).toList
    exact ⟨Q.depth, Q, le_refl _, fun x _ y _ => hQ x (by simp) y⟩
  exact Nat.sInf_mem hne

theorem rank_le {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) (C : Finset Y) :
    realRank (fun (c : ↥C) (x : X) => M x c.1) ≤ realRank M := by
  unfold realRank
  have h : (Matrix.of fun (c : ↥C) (x : X) => if M x c.1 then (1 : ℝ) else 0)
      = ((Matrix.of fun x y => if M x y then (1 : ℝ) else 0).submatrix id
          (Subtype.val : ↥C → Y)).transpose := by
    ext c x; rfl
  rw [h, Matrix.rank_transpose]
  exact Matrix.rank_submatrix_le _ _ _

end LC53

open LosslessCond in
theorem solution {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) (r : ℕ) (hr : 1 ≤ r)
    (hrank : DetCCHard.realRank M ≤ r) (H : ℕ) (hH : Nat.clog 2 r ≤ H) (s : ℕ)
    (hD : s + 2 * H < DetCCHard.Dcost M) :
    ∃ (U : Finset X) (V : Finset Y), s < DetCCHard.commCost M (U : Set X) (V : Set Y) ∧
      U.card ≤ a r s ∧ V.card ≤ a r (s + H) := by
  classical
  -- Step 1: a small column set on which `M` stays hard.
  have h1 : ∃ C : Finset Y, C.Nonempty ∧ C.card ≤ a r (s + H) ∧
      s + H < DetCCHard.commCost M Set.univ (C : Set Y) := by
    by_contra hcon
    have := lemma_5_2 M r hr hrank (s + H) (fun C hC hc => by
      by_contra hlt
      exact hcon ⟨C, hC, hc, not_le.1 hlt⟩)
    omega
  obtain ⟨C, hCne, hCc, hCcost⟩ := h1
  obtain ⟨c0, hc0⟩ := hCne
  -- Step 2: the transposed restriction.
  set N : ↥C → X → Bool := fun c x => M x c.1 with hN
  have hNrank : DetCCHard.realRank N ≤ r := le_trans (LC53.rank_le M C) hrank
  have h2 : ∃ U : Finset X, U.Nonempty ∧ U.card ≤ a r s ∧
      s < DetCCHard.commCost N Set.univ (U : Set X) := by
    by_contra hcon
    have h52 := lemma_5_2 N r hr hNrank s (fun U hU hc => by
      by_contra hlt
      exact hcon ⟨U, hU, hc, not_le.1 hlt⟩)
    obtain ⟨P, hd, hP⟩ := LC53.cost_mem N Set.univ Set.univ
    obtain ⟨Q, hQd, hQ⟩ := LC53.swapmap (X' := X) (Y' := Y)
      (fun y => if h : y ∈ C then (⟨y, h⟩ : ↥C) else ⟨c0, hc0⟩) (fun x => x) P
    have : DetCCHard.commCost M Set.univ (C : Set Y) ≤ s + H := by
      refine Nat.sInf_le ⟨Q, ?_, fun x _ y hy => ?_⟩
      · rw [hQd]
        have : P.depth ≤ s + Nat.clog 2 r := le_trans hd h52
        omega
      · have hy' : y ∈ C := hy
        rw [hQ, dif_pos hy', hP _ (Set.mem_univ _) _ (Set.mem_univ _)]
    omega
  obtain ⟨U, -, hUc, hUcost⟩ := h2
  refine ⟨U, C, ?_, hUc, hCc⟩
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨P, hd, hP⟩ := LC53.cost_mem M (U : Set X) (C : Set Y)
  obtain ⟨Q, hQd, hQ⟩ := LC53.swapmap (X' := ↥C) (Y' := X) (fun x => x)
    (fun c : ↥C => c.1) P
  have : DetCCHard.commCost N Set.univ (U : Set X) ≤ s := by
    refine Nat.sInf_le ⟨Q, by rw [hQd]; exact le_trans hd hle, fun c _ x hx => ?_⟩
    rw [hQ, hP x hx c.1 (Finset.mem_coe.2 c.2)]
  omega
