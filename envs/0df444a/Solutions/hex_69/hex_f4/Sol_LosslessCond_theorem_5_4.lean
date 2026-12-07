-- Prove2me | solution 1 for LosslessCond.theorem_5_4
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:51:42.309158+00:00
-- url     : https://prove2.me/submissions/006b24e8-3edd-49c5-b8d9-09e4d02f02e8

import Mathlib
import Definitions.hex_06.hex_ba.Def_DetCCHard_commCost
import Definitions.hex_52.hex_3e.Def_DetCCHard_realRank
import Definitions.hex_e1.hex_85.Def_LosslessCond_B
import Theorems.hex_62.hex_5f.Thm_LosslessCond_lemma_5_3
import Theorems.hex_18.hex_72.Thm_LosslessCond_lemma_4_1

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

namespace LC54
open DetCCHard LosslessCond

theorem mono {X Y : Type} [Fintype X] (M : X → Y → Bool) {U U' : Set X} {V V' : Set Y}
    (hU : U ⊆ U') (hV : V ⊆ V') : commCost M U V ≤ commCost M U' V' := by
  obtain ⟨P, hd, hP⟩ := LC53.cost_mem M U' V'
  exact Nat.sInf_le ⟨P, hd, fun x hx y hy => hP x (hU hx) y (hV hy)⟩

theorem size (r H L s c : ℕ) (hr : 1 ≤ r) (hH : r + 1 ≤ 2 ^ H) (hL : H + 1 ≤ 2 ^ L)
    (hs : s + 2 * H + L + 2 = c) :
    ((r + 1) * H + 2) * 2 ^ (s + H) ≤ 2 ^ (c - 2) := by
  have h1 : (r + 1) * H + 2 ≤ 2 ^ H * 2 ^ L := by
    calc (r + 1) * H + 2 ≤ (r + 1) * (H + 1) := by nlinarith
      _ ≤ 2 ^ H * 2 ^ L := Nat.mul_le_mul hH hL
  have h2 : c - 2 = (H + L) + (s + H) := by omega
  rw [h2, pow_add 2 (H + L) (s + H), pow_add 2 H L]
  exact Nat.mul_le_mul_right _ h1

end LC54

open LosslessCond in
theorem solution {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) (c : ℕ)
    (hc : DetCCHard.Dcost M = c) (hc2 : 2 ≤ c) :
    ∃ (U : Finset X) (V : Finset Y), U.card = 2 ^ (c - 2) ∧ V.card = 2 ^ (c - 2) ∧
      (c : ℤ) - 2 * (Nat.clog 2 (DetCCHard.realRank M + 1) : ℤ)
          - (Nat.clog 2 (Nat.clog 2 (DetCCHard.realRank M + 1) + 1) : ℤ) - 1 ≤
        (DetCCHard.commCost M (U : Set X) (V : Set Y) : ℤ) := by
  classical
  have h41 := lemma_4_1 M
  have hr : 1 ≤ DetCCHard.realRank M := by
    have := h41.1.2.2; omega
  obtain ⟨hXc, hYc⟩ := h41.2.2.2 c hc2 (le_of_eq hc.symm)
  set r := DetCCHard.realRank M with hrdef
  set H := Nat.clog 2 (r + 1) with hHdef
  set L := Nat.clog 2 (H + 1) with hLdef
  have key : ∀ (U : Finset X) (V : Finset Y), U.card ≤ 2 ^ (c - 2) → V.card ≤ 2 ^ (c - 2) →
      ∃ (U' : Finset X) (V' : Finset Y), U'.card = 2 ^ (c - 2) ∧ V'.card = 2 ^ (c - 2) ∧
        DetCCHard.commCost M (U : Set X) (V : Set Y)
          ≤ DetCCHard.commCost M (U' : Set X) (V' : Set Y) := by
    intro U V hU hV
    obtain ⟨U', hUU, hU'⟩ := Finset.exists_superset_card_eq hU (le_of_lt hXc)
    obtain ⟨V', hVV, hV'⟩ := Finset.exists_superset_card_eq hV (le_of_lt hYc)
    exact ⟨U', V', hU', hV', LC54.mono M (Finset.coe_subset.2 hUU) (Finset.coe_subset.2 hVV)⟩
  by_cases hcase : c < 2 * H + L + 2
  · obtain ⟨U', V', hU', hV', -⟩ := key ∅ ∅ (by simp) (by simp)
    refine ⟨U', V', hU', hV', ?_⟩
    have : (0 : ℤ) ≤ (DetCCHard.commCost M (U' : Set X) (V' : Set Y) : ℤ) := Int.natCast_nonneg _
    omega
  · rw [not_lt] at hcase
    obtain ⟨s, hs⟩ : ∃ s, s + 2 * H + L + 2 = c := ⟨c - (2 * H + L + 2), by omega⟩
    have hHr : Nat.clog 2 r ≤ H := Nat.clog_mono_right 2 (Nat.le_succ r)
    obtain ⟨U, V, hcost, hUc, hVc⟩ := lemma_5_3 M r hr (le_refl _) H hHr s (by omega)
    have hsz : a r (s + H) ≤ 2 ^ (c - 2) :=
      LC54.size r H L s c hr (Nat.le_pow_clog (by norm_num) _) (Nat.le_pow_clog (by norm_num) _)
        hs
    have hmono : a r s ≤ a r (s + H) := by
      unfold a
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right s H))
    obtain ⟨U', V', hU', hV', hle⟩ := key U V (by omega) (by omega)
    refine ⟨U', V', hU', hV', ?_⟩
    have : s + 1 ≤ DetCCHard.commCost M (U' : Set X) (V' : Set Y) := by omega
    have h2 : ((s + 1 : ℕ) : ℤ) ≤ (DetCCHard.commCost M (U' : Set X) (V' : Set Y) : ℤ) := by
      exact_mod_cast this
    have h3 : (c : ℤ) = s + 2 * H + L + 2 := by exact_mod_cast hs.symm
    push_cast at h2
    omega
