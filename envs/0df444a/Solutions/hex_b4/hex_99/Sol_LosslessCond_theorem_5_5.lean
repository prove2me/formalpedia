-- Prove2me | solution 1 for LosslessCond.theorem_5_5
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:56:41.848793+00:00
-- url     : https://prove2.me/submissions/f060f75d-31e5-446a-b666-dfe86cf1f343

import Mathlib
import Definitions.hex_06.hex_ba.Def_DetCCHard_commCost
import Definitions.hex_52.hex_3e.Def_DetCCHard_realRank
import Theorems.hex_69.hex_f4.Thm_LosslessCond_theorem_5_4
import Theorems.hex_18.hex_72.Thm_LosslessCond_lemma_4_1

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

open LosslessCond in
theorem solution {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) (c : ℕ)
    (hc : DetCCHard.Dcost M = c) (hc4 : 4 ≤ c) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ c - 1 ∧ ∃ (U : Finset X) (V : Finset Y),
      U.card = 2 ^ k ∧ V.card = 2 ^ k ∧
      (1 - ε) * ((k : ℝ) + 1) ≤ (DetCCHard.commCost M (U : Set X) (V : Set Y) : ℝ) ∧
      max ((ε * c - 4) / 3) ((ε * c - Nat.clog 2 (c + 1) - 3) / 2) ≤ (k : ℝ) := by
  classical
  have h41 := lemma_4_1 M
  obtain ⟨⟨-, -, hDr⟩, hrk, ⟨hminor, hfull⟩, -⟩ := h41
  set r := DetCCHard.realRank M with hrdef
  set H := Nat.clog 2 (r + 1) with hHdef
  set L := Nat.clog 2 (H + 1) with hLdef
  set T := Nat.clog 2 (c + 1) with hTdef
  have hr3 : 3 ≤ r := by omega
  have hr2 : r ≤ 2 ^ (c - 1) := hrk c (by omega) (le_of_eq hc)
  have hHc : H ≤ c := by
    rw [hHdef, Nat.clog_le_iff_le_pow (by norm_num)]
    have : 2 ^ c = 2 * 2 ^ (c - 1) := by
      rw [← pow_succ']; congr 1; omega
    have : 1 ≤ 2 ^ (c - 1) := Nat.one_le_two_pow
    omega
  have hLT : L ≤ T := Nat.clog_mono_right 2 (by omega)
  have hLH : L ≤ H := by
    rw [hLdef, Nat.clog_le_iff_le_pow (by norm_num)]
    exact Nat.lt_two_pow_self
  have hc' : (4 : ℝ) ≤ c := by exact_mod_cast hc4
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hLT' : (L : ℝ) ≤ T := by exact_mod_cast hLT
  have hLH' : (L : ℝ) ≤ H := by exact_mod_cast hLH
  have hεc : ε * c ≤ c := by nlinarith
  have hexp : ε * ((c : ℝ) - 1) = ε * c - ε := by ring
  by_cases hcase : 2 * (H : ℝ) + L ≤ ε * ((c : ℝ) - 1)
  · obtain ⟨U, V, hU, hV, hcost⟩ := theorem_5_4 M c hc (by omega)
    refine ⟨c - 2, by omega, by omega, U, V, hU, hV, ?_, ?_⟩
    · have h2 : (c : ℝ) - 2 * (H : ℝ) - (L : ℝ) - 1
          ≤ (DetCCHard.commCost M (U : Set X) (V : Set Y) : ℝ) := by exact_mod_cast hcost
      have h3 : ((c - 2 : ℕ) : ℝ) = (c : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [h3]
      have : (1 - ε) * ((c : ℝ) - 2 + 1) = (c : ℝ) - 1 - ε * ((c : ℝ) - 1) := by ring
      rw [this]
      linarith
    · have h3 : ((c - 2 : ℕ) : ℝ) = (c : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [h3]
      refine max_le ?_ ?_
      · linarith
      · linarith
  · rw [not_le] at hcase
    have hH2 : 2 ≤ H := by
      rw [hHdef]
      by_contra hlt
      have h1 : Nat.clog 2 (r + 1) ≤ 1 := by omega
      rw [Nat.clog_le_iff_le_pow (by norm_num)] at h1
      omega
    set k := min (H - 1) (c - 1) with hk
    have hk1 : 1 ≤ k := by rw [hk]; exact le_min (by omega) (by omega)
    have hkc : k ≤ c - 1 := min_le_right _ _
    have hkH : k ≤ H - 1 := min_le_left _ _
    have hq : 2 ^ k ≤ r := by
      have h1 : 2 ^ (Nat.clog 2 (r + 1)).pred < r + 1 :=
        Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
      have h2 : 2 ^ k ≤ 2 ^ (Nat.clog 2 (r + 1)).pred :=
        Nat.pow_le_pow_right (by norm_num) (by rw [Nat.pred_eq_sub_one]; exact hkH)
      omega
    obtain ⟨f, g, hf, hg, hdet⟩ := hminor (2 ^ k) Nat.one_le_two_pow hq
    have hN := hfull k hk1 (fun i j => M (f i) (g j)) hdet
    have hge : k + 1 ≤ DetCCHard.commCost M
        ((Finset.univ.image f : Finset X) : Set X) ((Finset.univ.image g : Finset Y) : Set Y) := by
      rw [← hN]
      obtain ⟨P, hd, hP⟩ := LC53.cost_mem M
        ((Finset.univ.image f : Finset X) : Set X) ((Finset.univ.image g : Finset Y) : Set Y)
      obtain ⟨Q, hQd, hQ⟩ := S21.relabel f g P
      refine Nat.sInf_le ⟨Q, by rw [hQd]; exact hd, fun i _ j _ => ?_⟩
      rw [hQ]
      exact hP _ (by simp) _ (by simp)
    refine ⟨k, hk1, hkc, Finset.univ.image f, Finset.univ.image g, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]
    · have h2 : ((k + 1 : ℕ) : ℝ) ≤ (DetCCHard.commCost M
          ((Finset.univ.image f : Finset X) : Set X)
          ((Finset.univ.image g : Finset Y) : Set Y) : ℝ) := by exact_mod_cast hge
      rw [Nat.cast_add, Nat.cast_one] at h2
      have hk0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      nlinarith [mul_nonneg hε0.le hk0]
    · have h4 : (k : ℝ) = min ((H : ℝ) - 1) ((c : ℝ) - 1) := by
        rw [hk, Nat.cast_min, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      rw [h4]
      rw [hexp] at hcase
      refine max_le (le_min ?_ ?_) (le_min ?_ ?_)
      · linarith
      · linarith
      · linarith
      · linarith
