-- Prove2me | solution 1 for LosslessCond.section_2_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:52:55.507065+00:00
-- url     : https://prove2.me/submissions/f6eb101f-aabe-44f7-94f9-6b3209689c8d

import Mathlib
import Definitions.hex_06.hex_ba.Def_DetCCHard_commCost
import Definitions.hex_52.hex_3e.Def_DetCCHard_realRank

set_option autoImplicit false

namespace LC53

open DetCCHard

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

namespace S21
open DetCCHard

theorem relabel {X Y X' Y' : Type} (f : X' → X) (g : Y' → Y) : ∀ P : Protocol X Y,
    ∃ Q : Protocol X' Y', Q.depth = P.depth ∧ ∀ x' y', Q.eval x' y' = P.eval (f x') (g y') := by
  intro P
  induction P with
  | leaf b => exact ⟨Protocol.leaf b, rfl, fun _ _ => rfl⟩
  | alice h p₀ p₁ ih0 ih1 =>
    obtain ⟨Q0, hd0, h0⟩ := ih0
    obtain ⟨Q1, hd1, h1⟩ := ih1
    refine ⟨Protocol.alice (fun x' => h (f x')) Q0 Q1, ?_, fun x' y' => ?_⟩
    · show max Q0.depth Q1.depth + 1 = max p₀.depth p₁.depth + 1
      rw [hd0, hd1]
    · show (if h (f x') = true then Q1.eval x' y' else Q0.eval x' y')
        = (if h (f x') = true then p₁.eval (f x') (g y') else p₀.eval (f x') (g y'))
      rw [h0, h1]
  | bob h p₀ p₁ ih0 ih1 =>
    obtain ⟨Q0, hd0, h0⟩ := ih0
    obtain ⟨Q1, hd1, h1⟩ := ih1
    refine ⟨Protocol.bob (fun y' => h (g y')) Q0 Q1, ?_, fun x' y' => ?_⟩
    · show max Q0.depth Q1.depth + 1 = max p₀.depth p₁.depth + 1
      rw [hd0, hd1]
    · show (if h (g y') = true then Q1.eval x' y' else Q0.eval x' y')
        = (if h (g y') = true then p₁.eval (f x') (g y') else p₀.eval (f x') (g y'))
      rw [h0, h1]

theorem mono {X Y : Type} [Fintype X] (M : X → Y → Bool) {U U' : Set X} {V V' : Set Y}
    (hU : U ⊆ U') (hV : V ⊆ V') : commCost M U V ≤ commCost M U' V' := by
  obtain ⟨P, hd, hP⟩ := LC53.cost_mem M U' V'
  exact Nat.sInf_le ⟨P, hd, fun x hx y hy => hP x (hU hx) y (hV hy)⟩

theorem dupcols {X Y : Type} [Fintype X] (M : X → Y → Bool) (U : Set X) (V V₀ : Set Y)
    (hsub : V₀ ⊆ V) (hdup : ∀ y ∈ V, ∃ y₀ ∈ V₀, ∀ x ∈ U, M x y = M x y₀) :
    commCost M U V₀ = commCost M U V := by
  classical
  refine le_antisymm (mono M (le_refl _) hsub) ?_
  obtain ⟨P, hd, hP⟩ := LC53.cost_mem M U V₀
  have hch : ∀ y : Y, ∃ y₀ : Y, y ∈ V → y₀ ∈ V₀ ∧ ∀ x ∈ U, M x y = M x y₀ := by
    intro y
    by_cases hy : y ∈ V
    · obtain ⟨y₀, h1, h2⟩ := hdup y hy
      exact ⟨y₀, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨y, fun h => absurd h hy⟩
  choose ρ hρ using hch
  obtain ⟨Q, hQd, hQ⟩ := relabel (fun x : X => x) ρ P
  refine Nat.sInf_le ⟨Q, by rw [hQd]; exact hd, fun x hx y hy => ?_⟩
  rw [hQ, hP x hx _ (hρ y hy).1, (hρ y hy).2 x hx]

theorem duprows {X Y : Type} [Fintype X] (M : X → Y → Bool) (U U₀ : Set X) (V : Set Y)
    (hsub : U₀ ⊆ U) (hdup : ∀ x ∈ U, ∃ x₀ ∈ U₀, ∀ y ∈ V, M x y = M x₀ y) :
    commCost M U₀ V = commCost M U V := by
  classical
  refine le_antisymm (mono M hsub (le_refl _)) ?_
  obtain ⟨P, hd, hP⟩ := LC53.cost_mem M U₀ V
  have hch : ∀ x : X, ∃ x₀ : X, x ∈ U → x₀ ∈ U₀ ∧ ∀ y ∈ V, M x y = M x₀ y := by
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨x₀, h1, h2⟩ := hdup x hx
      exact ⟨x₀, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨x, fun h => absurd h hx⟩
  choose ρ hρ using hch
  obtain ⟨Q, hQd, hQ⟩ := relabel ρ (fun y : Y => y) P
  refine Nat.sInf_le ⟨Q, by rw [hQd]; exact hd, fun x hx y hy => ?_⟩
  rw [hQ, hP _ (hρ x hx).1 y hy, (hρ x hx).2 y hy]

theorem rankcols {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) (V₀ : Finset Y)
    (h : ∀ y, ∃ y₀ ∈ V₀, ∀ x, M x y = M x y₀) :
    realRank (fun x (y : V₀) => M x y) = realRank M := by
  unfold realRank
  set A : Matrix X Y ℝ := Matrix.of fun x y => if M x y then (1 : ℝ) else 0 with hA
  have hS : (Matrix.of fun (x : X) (y : ↥V₀) => if M x y then (1 : ℝ) else 0)
      = A.submatrix id (Subtype.val : ↥V₀ → Y) := by
    ext x y; rfl
  rw [hS]
  refine le_antisymm (Matrix.rank_submatrix_le _ _ _) ?_
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  apply Submodule.finrank_mono
  rw [Submodule.span_le]
  rintro _ ⟨y, rfl⟩
  obtain ⟨y₀, hy₀, hcol⟩ := h y
  apply Submodule.subset_span
  refine ⟨⟨y₀, hy₀⟩, ?_⟩
  funext x
  show (if M x y₀ then (1 : ℝ) else 0) = (if M x y then (1 : ℝ) else 0)
  rw [hcol x]

theorem rankrows {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) (U₀ : Finset X)
    (h : ∀ x, ∃ x₀ ∈ U₀, ∀ y, M x y = M x₀ y) :
    realRank (fun (x : U₀) y => M x y) = realRank M := by
  unfold realRank
  set A : Matrix X Y ℝ := Matrix.of fun x y => if M x y then (1 : ℝ) else 0 with hA
  have hS : (Matrix.of fun (x : ↥U₀) (y : Y) => if M x y then (1 : ℝ) else 0)
      = A.submatrix (Subtype.val : ↥U₀ → X) id := by
    ext x y; rfl
  rw [hS]
  refine le_antisymm (Matrix.rank_submatrix_le _ _ _) ?_
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  apply Submodule.finrank_mono
  rw [Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  obtain ⟨x₀, hx₀, hrow⟩ := h x
  apply Submodule.subset_span
  refine ⟨⟨x₀, hx₀⟩, ?_⟩
  funext y
  show (if M x₀ y then (1 : ℝ) else 0) = (if M x y then (1 : ℝ) else 0)
  rw [hrow y]

end S21

theorem solution {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) :
    (∀ (U : Set X) (V V₀ : Set Y), V₀ ⊆ V → (∀ y ∈ V, ∃ y₀ ∈ V₀, ∀ x ∈ U, M x y = M x y₀) →
      DetCCHard.commCost M U V₀ = DetCCHard.commCost M U V) ∧
    (∀ (U U₀ : Set X) (V : Set Y), U₀ ⊆ U → (∀ x ∈ U, ∃ x₀ ∈ U₀, ∀ y ∈ V, M x y = M x₀ y) →
      DetCCHard.commCost M U₀ V = DetCCHard.commCost M U V) ∧
    (∀ V₀ : Finset Y, (∀ y, ∃ y₀ ∈ V₀, ∀ x, M x y = M x y₀) →
      DetCCHard.realRank (fun x (y : V₀) => M x y) = DetCCHard.realRank M) ∧
    (∀ U₀ : Finset X, (∀ x, ∃ x₀ ∈ U₀, ∀ y, M x y = M x₀ y) →
      DetCCHard.realRank (fun (x : U₀) y => M x y) = DetCCHard.realRank M) :=
  ⟨fun U V V₀ h1 h2 => S21.dupcols M U V V₀ h1 h2,
   fun U U₀ V h1 h2 => S21.duprows M U U₀ V h1 h2,
   fun V₀ h => S21.rankcols M V₀ h, fun U₀ h => S21.rankrows M U₀ h⟩
