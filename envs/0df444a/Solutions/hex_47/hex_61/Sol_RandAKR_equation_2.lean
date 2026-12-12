-- Prove2me | solution 1 for RandAKR.equation_2
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T08:54:17.531145+00:00
-- url     : https://prove2.me/submissions/17b6aa8f-e678-431f-b0eb-c191532240e0

import Mathlib
import Definitions.hex_ea.hex_55.Def_RandAKR_Bipartite
import Definitions.hex_67.hex_22.Def_RandAKR_Query
import Definitions.hex_69.hex_c8.Def_RandAKR_Restriction

namespace RandAKR.Aux
open RandAKR

/-! ### Boolean-algebra layer: signs, restrictions, symmetries -/
section BA
variable {B : Type} [BooleanAlgebra B]

theorem bool_ne_true {b : Bool} : b ≠ true ↔ b = false := by cases b <;> simp

theorem dual_mono {h : B → Bool} (hm : Monotone h) : Monotone (dual h) := by
  intro X Y hXY
  have := hm (compl_le_compl hXY)
  unfold dual
  revert this
  cases h Xᶜ <;> cases h Yᶜ <;> simp

theorem signed_mono {h : B → Bool} (hm : Monotone h) (s : Bool) : Monotone (signed h s) := by
  cases s
  · exact dual_mono hm
  · exact hm

theorem signed_not (h : B → Bool) (s : Bool) (X : B) : signed h (!s) X = !signed h s Xᶜ := by
  cases s <;> simp [signed, dual]

theorem disj_bg (ρ : Restriction B) (s : Bool) : Disjoint ρ.free (ρ.background s) := by
  cases s
  · exact disjoint_compl_right.mono_left le_sup_left
  · exact ρ.disjoint

theorem bg_not (ρ : Restriction B) (s : Bool) : ρ.background (!s) = (ρ.free ⊔ ρ.background s)ᶜ := by
  cases s
  · have : ρ.free ⊔ (ρ.free ⊔ ρ.fixed)ᶜ = ρ.fixedᶜ := by
      rw [compl_sup, sup_inf_left, sup_compl_eq_top, top_inf_eq]
      exact sup_eq_right.mpr ρ.disjoint.le_compl_right
    simp only [Bool.not_false, Restriction.background]
    rw [this, compl_compl]
  · rfl

/-- The key duality: in a restriction, exactly one of `X` on `s`, `free \ X` on `!s` is accepted. -/
theorem accepts_not {h : B → Bool} {ρ : Restriction B} {s : Bool} {X : B} (hX : X ≤ ρ.free) :
    ρ.Accepts h (!s) (ρ.free \ X) ↔ ¬ ρ.Accepts h s X := by
  have key : (ρ.background (!s) ⊔ ρ.free \ X)ᶜ = ρ.background s ⊔ X := by
    rw [bg_not, compl_sup, compl_compl, sdiff_eq, compl_inf, compl_compl]
    have h1 : ρ.background s ≤ ρ.freeᶜ := (disj_bg ρ s).symm.le_compl_right
    rw [inf_sup_left, inf_sup_right, inf_compl_eq_bot, bot_sup_eq, inf_eq_left.mpr h1, inf_comm,
      inf_sup_left, inf_eq_left.mpr hX]
    exact le_antisymm (sup_le le_sup_left (sup_le le_sup_right (inf_le_right.trans le_sup_left)))
      (sup_le le_sup_left (le_sup_left.trans le_sup_right))
  unfold Restriction.Accepts
  rw [signed_not, key]
  simp [hX]

theorem accepts_mono {h : B → Bool} (hm : Monotone h) {ρ : Restriction B} {s : Bool} {X Y : B}
    (hX : ρ.Accepts h s X) (hXY : X ≤ Y) (hY : Y ≤ ρ.free) : ρ.Accepts h s Y :=
  ⟨hY, le_antisymm (Bool.le_true _)
    (hX.2 ▸ signed_mono hm s (sup_le_sup_left hXY _))⟩

/-- Nonpacking inside a restriction. -/
theorem nonpacking {h : B → Bool} (hm : Monotone h) {ρ : Restriction B} {s : Bool} {X Y : B}
    (hX : ρ.Accepts h s X) (hY : ρ.Accepts h (!s) Y) : ¬ Disjoint X Y := by
  intro hd
  refine (accepts_not hX.1).1 (accepts_mono hm hY ?_ sdiff_le) hX
  exact le_sdiff.mpr ⟨hY.1, hd.symm⟩

theorem nonconstant_iff {h : B → Bool} (hm : Monotone h) {ρ : Restriction B} (s : Bool) :
    ρ.Nonconstant h ↔ ρ.Accepts h s ρ.free ∧ ¬ ρ.Accepts h s ⊥ := by
  have key : ρ.Nonconstant h ↔ ρ.Accepts h true ρ.free ∧ ¬ ρ.Accepts h true ⊥ := by
    constructor
    · rintro ⟨⟨X, hX, h1⟩, ⟨Y, hY, h2⟩⟩
      refine ⟨accepts_mono hm (X := X) ⟨hX, h1⟩ hX le_rfl, fun h3 => ?_⟩
      have := (accepts_mono hm h3 bot_le hY).2
      simp only [signed, Restriction.background] at this
      rw [this] at h2; exact absurd h2 (by decide)
    · rintro ⟨h1, h2⟩
      refine ⟨⟨_, le_rfl, h1.2⟩, ⊥, bot_le, ?_⟩
      by_contra h3
      exact h2 ⟨bot_le, by simpa [signed, Restriction.background] using h3⟩
  rw [key]
  cases s
  · have a := accepts_not (h := h) (ρ := ρ) (s := true) (X := ⊥) bot_le
    have b := accepts_not (h := h) (ρ := ρ) (s := true) (X := ρ.free) le_rfl
    rw [sdiff_bot] at a
    rw [sdiff_self] at b
    simp only [Bool.not_true] at a b
    rw [a, b, not_not, and_comm]
  · rfl

/-! #### Narrowing -/

theorem narrow_bg_fill (ρ : Restriction B) (Λ : B) (s : Bool) :
    (ρ.narrow Λ s).background s = ρ.background s ⊔ ρ.free \ Λ := by
  cases s
  · simp only [Restriction.background, Restriction.narrow, Bool.false_eq_true, if_false]
    have h1 := ρ.disjoint.le_compl_right
    apply compl_injective
    rw [compl_compl, compl_sup, compl_compl, sdiff_eq, compl_inf, compl_compl, inf_sup_left,
      inf_sup_right, inf_compl_eq_bot, bot_sup_eq, inf_comm (a := ρ.fixed),
      inf_eq_right.mpr ρ.disjoint.symm.le_compl_right]
    rw [inf_sup_right]
    refine le_antisymm (sup_le (le_sup_of_le_right le_sup_left) le_sup_left)
      (sup_le le_sup_right (sup_le le_sup_left (inf_le_left.trans le_sup_right)))
  · simp [Restriction.background, Restriction.narrow]

theorem narrow_bg_empty (ρ : Restriction B) (Λ : B) (s : Bool) :
    (ρ.narrow Λ (!s)).background s = ρ.background s := by
  cases s
  · simp only [Restriction.background, Restriction.narrow, Bool.not_false, if_true]
    congr 1
    rw [sup_left_comm, sup_inf_sdiff, sup_comm]
  · simp [Restriction.background, Restriction.narrow]

theorem narrow_free (ρ : Restriction B) (Λ : B) (b : Bool) : (ρ.narrow Λ b).free = ρ.free ⊓ Λ := rfl

/-- Outside `Λ` filled on the sign `s`. -/
theorem narrow_accepts_fill {h : B → Bool} {ρ : Restriction B} {Λ X : B} {s : Bool}
    (hX : X ≤ ρ.free ⊓ Λ) :
    (ρ.narrow Λ s).Accepts h s X ↔ ρ.Accepts h s (X ⊔ ρ.free \ Λ) := by
  unfold Restriction.Accepts
  rw [narrow_bg_fill, sup_assoc, sup_comm (a := ρ.free \ Λ)]
  simp [narrow_free, hX, hX.trans inf_le_left]

/-- Outside `Λ` empty on the sign `s`. -/
theorem narrow_accepts_empty {h : B → Bool} {ρ : Restriction B} {Λ X : B} {s : Bool}
    (hX : X ≤ ρ.free ⊓ Λ) :
    (ρ.narrow Λ (!s)).Accepts h s X ↔ ρ.Accepts h s X := by
  unfold Restriction.Accepts
  rw [narrow_bg_empty]
  simp only [narrow_free, hX, hX.trans inf_le_left]

/-! #### Releasing fixed coordinates -/

/-- Make all coordinates of `Λ` free, keeping the other fixed values. -/
def release (ρ : Restriction B) (Λ : B) : Restriction B where
  free := Λ
  fixed := ρ.fixed \ Λ
  disjoint := disjoint_sdiff_self_right

theorem release_bg {ρ : Restriction B} {Λ : B} (hΛ : ρ.free ≤ Λ) (s : Bool) :
    (release ρ Λ).background s = ρ.background s \ Λ := by
  cases s
  · simp only [Restriction.background, release]
    rw [sup_sdiff_self_right, sdiff_eq, ← compl_sup]
    congr 1
    rw [sup_comm (a := ρ.free), sup_assoc, sup_eq_right.mpr hΛ, sup_comm]
  · rfl

/-! #### Symmetries -/

/-- The order automorphism `θ` of the inputs preserves the restriction `ρ` of `h`. -/
def Pres (h : B → Bool) (ρ : Restriction B) (θ : B ≃o B) : Prop :=
  θ ρ.free = ρ.free ∧ ∀ X ≤ ρ.free, h (ρ.fixed ⊔ θ X) = h (ρ.fixed ⊔ X)

theorem Pres.le {h : B → Bool} {ρ : Restriction B} {θ : B ≃o B} (hθ : Pres h ρ θ) {X : B}
    (hX : X ≤ ρ.free) : θ X ≤ ρ.free := hθ.1 ▸ θ.monotone hX

theorem Pres.accepts {h : B → Bool} {ρ : Restriction B} {θ : B ≃o B} (hθ : Pres h ρ θ) {s : Bool}
    {X : B} (hX : ρ.Accepts h s X) : ρ.Accepts h s (θ X) := by
  cases s
  · have e : ∀ Y ≤ ρ.free, ρ.Accepts h false Y ↔ ¬ ρ.Accepts h true (ρ.free \ Y) := by
      intro Y hY
      have := accepts_not (h := h) (ρ := ρ) (s := true) (X := ρ.free \ Y) sdiff_le
      rwa [sdiff_sdiff_eq_self hY] at this
    rw [e _ (hθ.le hX.1)]
    have h1 := (e _ hX.1).1 hX
    intro h2
    apply h1
    have h3 : ρ.free \ θ X = θ (ρ.free \ X) := by
      conv_lhs => rw [← hθ.1]
      simp [map_sdiff]
    rw [h3] at h2
    refine ⟨sdiff_le, ?_⟩
    have := h2.2
    simp only [signed, Restriction.background] at this ⊢
    rwa [hθ.2 _ sdiff_le] at this
  · refine ⟨hθ.le hX.1, ?_⟩
    have := hX.2
    simp only [signed, Restriction.background] at this ⊢
    rwa [hθ.2 _ hX.1]

/-- A symmetry of `ρ` that fixes `Λ` is a symmetry of `ρ.narrow Λ b`. -/
theorem Pres.narrow {h : B → Bool} {ρ : Restriction B} {θ : B ≃o B} (hθ : Pres h ρ θ) {Λ : B}
    (hΛ : θ Λ = Λ) (b : Bool) : Pres h (ρ.narrow Λ b) θ := by
  refine ⟨by rw [narrow_free, map_inf, hθ.1, hΛ], fun X hX => ?_⟩
  have hX' : X ≤ ρ.free := hX.trans inf_le_left
  cases b
  · simpa [Restriction.narrow] using hθ.2 X hX'
  · simp only [Restriction.narrow, if_true]
    have h1 : θ (ρ.free \ Λ) = ρ.free \ Λ := by rw [map_sdiff, hθ.1, hΛ]
    have := hθ.2 (ρ.free \ Λ ⊔ X) (sup_le sdiff_le hX')
    rw [map_sup, h1] at this
    simpa [sup_assoc] using this

/-- If `h` itself is invariant under `θ` and `θ` fixes the background, `θ` preserves `ρ`. -/
theorem Pres.of_fixed {h : B → Bool} {ρ : Restriction B} {θ : B ≃o B} (hh : ∀ X, h (θ X) = h X)
    (h1 : θ ρ.free = ρ.free) (h2 : θ ρ.fixed = ρ.fixed) : Pres h ρ θ :=
  ⟨h1, fun X _ => by conv_lhs => rw [← h2, ← map_sup, hh]⟩

/-! #### Minimal and maximal witnesses -/

theorem exists_minterm [Finite B] {h : B → Bool} {ρ : Restriction B} {s : Bool} {X : B}
    (hX : ρ.Accepts h s X) : ∃ P ≤ X, ρ.IsMinterm h s P := by
  obtain ⟨P, hP, hm⟩ := (Set.toFinite {Y | ρ.Accepts h s Y}).exists_le_minimal hX
  exact ⟨P, hP, hm⟩

theorem exists_max_neg [Finite B] {h : B → Bool} {ρ : Restriction B} {s : Bool} {X : B}
    (hX : X ≤ ρ.free) (hn : ¬ ρ.Accepts h s X) :
    ∃ N, X ≤ N ∧ N ≤ ρ.free ∧ ¬ ρ.Accepts h s N ∧ ρ.IsMinterm h (!s) (ρ.free \ N) := by
  obtain ⟨P, hP, hm⟩ := exists_minterm ((accepts_not hX).2 hn)
  have hPf : P ≤ ρ.free := hm.prop.1
  refine ⟨ρ.free \ P, ?_, sdiff_le, ?_, ?_⟩
  · exact le_sdiff.mpr ⟨hX, (disjoint_sdiff_self_left.mono_left hP).symm⟩
  · rw [← accepts_not (s := s) (X := ρ.free \ P) sdiff_le, sdiff_sdiff_eq_self hPf]
    exact hm.prop
  · rwa [sdiff_sdiff_eq_self hPf]

end BA
end RandAKR.Aux

namespace RandAKR.Aux
open RandAKR
section BA2
variable {B : Type} [BooleanAlgebra B]

theorem Pres.symm {h : B → Bool} {ρ : Restriction B} {θ : B ≃o B} (hθ : Pres h ρ θ) :
    Pres h ρ θ.symm := by
  have h1 : θ.symm ρ.free = ρ.free := by rw [OrderIso.symm_apply_eq, hθ.1]
  refine ⟨h1, fun X hX => ?_⟩
  have hX' : θ.symm X ≤ ρ.free := h1 ▸ θ.symm.monotone hX
  have := hθ.2 _ hX'
  rw [OrderIso.apply_symm_apply] at this
  exact this.symm

theorem Pres.trans {h : B → Bool} {ρ : Restriction B} {θ₁ θ₂ : B ≃o B} (h₁ : Pres h ρ θ₁)
    (h₂ : Pres h ρ θ₂) : Pres h ρ (θ₁.trans θ₂) := by
  refine ⟨by rw [OrderIso.trans_apply, h₁.1, h₂.1], fun X hX => ?_⟩
  rw [OrderIso.trans_apply, h₂.2 _ (h₁.le hX), h₁.2 _ hX]

theorem Pres.accepts_iff {h : B → Bool} {ρ : Restriction B} {θ : B ≃o B} (hθ : Pres h ρ θ)
    {s : Bool} {X : B} : ρ.Accepts h s (θ X) ↔ ρ.Accepts h s X :=
  ⟨fun h => by simpa using hθ.symm.accepts h, fun h => hθ.accepts h⟩

theorem Pres.minterm {h : B → Bool} {ρ : Restriction B} {θ : B ≃o B} (hθ : Pres h ρ θ) {s : Bool}
    {P : B} (hP : ρ.IsMinterm h s P) : ρ.IsMinterm h s (θ P) := by
  refine ⟨hθ.accepts hP.1, fun Y hY hle => ?_⟩
  have h1 : θ.symm Y ≤ P := by rw [← θ.symm_apply_apply P]; exact θ.symm.monotone hle
  have := hP.2 (hθ.symm.accepts hY) h1
  rw [← θ.apply_symm_apply Y]; exact θ.monotone this

/-- Coordinates for a restriction: transfer between sets of free coordinates and `B`. -/
theorem coord {Ω : Type} {h : B → Bool} {ρ : Restriction B} (em : Set Ω → B)
    (hle : ∀ X, em X ≤ ρ.free) (hiff : ∀ X Y, em X ≤ em Y ↔ X ≤ Y)
    (hsurj : ∀ Y ≤ ρ.free, ∃ X, em X = Y) (hc : ∀ X, em Xᶜ = ρ.free \ em X)
    (F : Set Ω → Bool) (hF : ∀ X, F X = h (ρ.fixed ⊔ em X)) (s : Bool) :
    (∀ X, signed F s X = true ↔ ρ.Accepts h s (em X)) ∧
      ∀ P, ρ.IsMinterm h s (em P) ↔ Minimal (fun X => signed F s X = true) P := by
  have h1 : ∀ X, signed F s X = true ↔ ρ.Accepts h s (em X) := by
    have ht : ∀ X, F X = true ↔ ρ.Accepts h true (em X) := fun X => by
      simp [Restriction.Accepts, hF, hle, signed, Restriction.background]
    intro X
    cases s
    · have h2 := accepts_not (h := h) (s := true) (hle Xᶜ)
      rw [← hc, compl_compl] at h2
      simp only [Bool.not_true] at h2
      rw [h2, ← ht, signed, dual]; simp
    · exact ht X
  refine ⟨h1, fun P => ⟨fun hP => ⟨(h1 _).2 hP.1, fun Y hY hYP => ?_⟩,
    fun hP => ⟨(h1 _).1 hP.1, fun Y hY hYP => ?_⟩⟩⟩
  · exact (hiff _ _).1 (hP.2 ((h1 _).1 hY) ((hiff _ _).2 hYP))
  · obtain ⟨Y, rfl⟩ := hsurj Y hY.1
    exact (hiff _ _).2 (hP.2 ((h1 _).2 hY) ((hiff _ _).1 hYP))

end BA2

section Perm
variable {V : Type} [DecidableEq V]

/-- Extend a partial injection inside a finite set `S` to a permutation moving only `S`. -/
theorem exists_perm {S A : Finset V} (hA : A ⊆ S) (g : V → V) (hg : ∀ a ∈ A, g a ∈ S)
    (hinj : Set.InjOn g A) : ∃ σ : Equiv.Perm V, (∀ v, v ∉ S → σ v = v) ∧ ∀ a ∈ A, σ a = g a := by
  classical
  obtain ⟨e, he⟩ := Finset.exists_equiv_extend_of_card_eq (α := S) (t := S)
    (by simp) (s := A.subtype (· ∈ S)) (f := fun x => g x)
    (by intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact hg _ (by simpa using hx))
    (by intro x hx y hy hxy
        exact Subtype.ext (hinj (by simpa using hx) (by simpa using hy) hxy))
  refine ⟨Equiv.Perm.ofSubtype e, fun v hv => Equiv.Perm.ofSubtype_apply_of_not_mem _ hv, ?_⟩
  intro a ha
  rw [Equiv.Perm.ofSubtype_apply_of_mem _ (hA ha)]
  exact he ⟨a, hA ha⟩ (by simpa using ha)

/-- Move a set `A ⊆ S` into a set `T ⊆ S` that is at least as large. -/
theorem exists_perm_into {S A T : Finset V} (hA : A ⊆ S) (hT : T ⊆ S) (h : A.card ≤ T.card) :
    ∃ σ : Equiv.Perm V, (∀ v, v ∉ S → σ v = v) ∧ ∀ a ∈ A, σ a ∈ T := by
  classical
  obtain ⟨T', hT', hc⟩ := Finset.exists_subset_card_eq h
  let e := Finset.equivOfCardEq hc.symm
  obtain ⟨σ, h1, h2⟩ := exists_perm hA (fun v => if hv : v ∈ A then (e ⟨v, hv⟩ : V) else v)
    (fun a ha => by simp only [ha, dif_pos]; exact hT (hT' (e ⟨a, ha⟩).2))
    (fun a ha b hb hab => by
      have ha' : a ∈ A := ha
      have hb' : b ∈ A := hb
      simp only [ha', hb', dif_pos] at hab
      simpa using e.injective (Subtype.ext hab))
  exact ⟨σ, h1, fun a ha => by rw [h2 a ha]; simp only [ha, dif_pos]; exact hT' (e ⟨a, ha⟩).2⟩

end Perm
end RandAKR.Aux

namespace RandAKR.Aux
open RandAKR QAlgorithms
open scoped ENNReal

section Trees
variable {Ω Ω' : Type}

/-- Simulate a tree: coordinate `e` is either a constant or read off one coordinate of the new
input, possibly negated; the output is post-composed with `o`. -/
def simTree (q : Ω → Bool ⊕ (Ω' × Bool)) (o : Bool → Bool) :
    DecisionTree Ω Bool Bool → DecisionTree Ω' Bool Bool
  | .leaf a => .leaf (o a)
  | .node i next => match q i with
    | .inl c => simTree q o (next c)
    | .inr (j, b) => .node j fun x => simTree q o (next (xor b x))

theorem simTree_eval (q : Ω → Bool ⊕ (Ω' × Bool)) (o : Bool → Bool) (x : Ω → Bool) (y : Ω' → Bool)
    (hxy : ∀ e, x e = Sum.elim id (fun jb => xor jb.2 (y jb.1)) (q e))
    (t : DecisionTree Ω Bool Bool) : (simTree q o t).eval y = o (t.eval x) := by
  induction t with
  | leaf a => rfl
  | node i next ih =>
    have h := hxy i
    unfold simTree
    cases hq : q i with
    | inl c => rw [hq] at h; simp only [Sum.elim_inl, id] at h; simp [DecisionTree.eval, ih, h]
    | inr jb => rw [hq] at h; simp only [Sum.elim_inr] at h; simp [DecisionTree.eval, ih, h]

theorem simTree_queries (q : Ω → Bool ⊕ (Ω' × Bool)) (o : Bool → Bool) (x : Ω → Bool)
    (y : Ω' → Bool) (hxy : ∀ e, x e = Sum.elim id (fun jb => xor jb.2 (y jb.1)) (q e))
    (t : DecisionTree Ω Bool Bool) : (simTree q o t).queries y ≤ t.queries x := by
  induction t with
  | leaf a => simp [simTree, DecisionTree.queries]
  | node i next ih =>
    have h := hxy i
    unfold simTree
    cases hq : q i with
    | inl c =>
      rw [hq] at h; simp only [Sum.elim_inl, id] at h
      simp only [DecisionTree.queries, h]; exact (ih c).trans (Nat.le_add_left _ _)
    | inr jb =>
      rw [hq] at h; simp only [Sum.elim_inr] at h
      simp only [DecisionTree.queries, h]; exact Nat.add_le_add_left (ih _) 1

/-- A tree querying a whole finite set of coordinates and then answering `F`. -/
theorem exists_full_tree [Finite Ω] (h : Set Ω → Bool) :
    ∃ t : DecisionTree Ω Bool Bool, (∀ X, t.eval (bits X) = h X) ∧ ∃ N, t.MakesAtMost N := by
  classical
  have := Fintype.ofFinite Ω
  have key : ∀ A : Finset Ω, ∀ F : (Ω → Bool) → Bool,
      (∀ x y, (∀ e ∈ A, x e = y e) → F x = F y) →
      ∃ t : DecisionTree Ω Bool Bool, (∀ x, t.eval x = F x) ∧ t.MakesAtMost A.card := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro F hF
      exact ⟨.leaf (F fun _ => false), fun x => hF _ _ (by simp), fun x => by
        simp [DecisionTree.queries]⟩
    | insert a A ha ih =>
      intro F hF
      have h1 : ∀ b : Bool, ∃ t : DecisionTree Ω Bool Bool,
          (∀ x, t.eval x = F (Function.update x a b)) ∧ t.MakesAtMost A.card := by
        intro b
        apply ih
        intro x y hxy
        apply hF
        intro e he
        by_cases hea : e = a
        · subst hea; simp
        · rw [Function.update_of_ne hea, Function.update_of_ne hea]
          exact hxy e ((Finset.mem_insert.mp he).resolve_left hea)
      choose t ht hq using h1
      refine ⟨.node a t, fun x => ?_, fun x => ?_⟩
      · simp [DecisionTree.eval, ht]
      · rw [Finset.card_insert_of_notMem ha, DecisionTree.queries]
        have := hq (x a) x; omega
  obtain ⟨t, h1, h2⟩ := key Finset.univ (fun x => h {e | x e = true}) (by
    intro x y hxy
    congr 1; ext e; simp [hxy e (Finset.mem_univ e)])
  refine ⟨t, fun X => ?_, _, h2⟩
  rw [h1]; congr 1; ext e; simp [bits]

end Trees

section Prob
variable {Ω Ω' : Type}

/-- Real-valued probability of a set of trees. -/
noncomputable def pr (A : RandDecisionTree Ω Bool Bool) (E : Set (DecisionTree Ω Bool Bool)) : ℝ :=
  (A.toOuterMeasure E).toReal

theorem pr_ne_top (A : RandDecisionTree Ω Bool Bool) (E) : A.toOuterMeasure E ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (by
    calc A.toOuterMeasure E ≤ A.toOuterMeasure Set.univ := A.toOuterMeasure.mono (Set.subset_univ _)
      _ = 1 := (PMF.toOuterMeasure_apply_eq_one_iff A _).2 (Set.subset_univ _))

theorem pr_mono {A : RandDecisionTree Ω Bool Bool} {E F : Set _} (h : E ∩ A.support ⊆ F) :
    pr A E ≤ pr A F :=
  ENNReal.toReal_mono (pr_ne_top _ _) (PMF.toOuterMeasure_mono A h)

theorem pr_nonneg (A : RandDecisionTree Ω Bool Bool) (E) : 0 ≤ pr A E := ENNReal.toReal_nonneg

theorem pr_union_le (A : RandDecisionTree Ω Bool Bool) (E F) : pr A (E ∪ F) ≤ pr A E + pr A F := by
  unfold pr
  rw [← ENNReal.toReal_add (pr_ne_top _ _) (pr_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨pr_ne_top _ _, pr_ne_top _ _⟩)
    (MeasureTheory.measure_union_le _ _)

theorem pr_univ (A : RandDecisionTree Ω Bool Bool) : pr A Set.univ = 1 := by
  unfold pr
  rw [(PMF.toOuterMeasure_apply_eq_one_iff A _).2 (Set.subset_univ _)]; rfl

theorem pr_le_one (A : RandDecisionTree Ω Bool Bool) (E) : pr A E ≤ 1 :=
  (pr_mono (Set.subset_univ _)).trans (pr_univ A).le

theorem successProb_eq (A : RandDecisionTree Ω Bool Bool) (x : Ω → Bool) (a : Bool) :
    successProb A x a = pr A {t | t.eval x = a} := by
  unfold successProb pr
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  rfl

theorem queryProb_eq (A : RandDecisionTree Ω Bool Bool) (X : Set Ω) (e : Ω) :
    queryProb A X e = pr A {t | e ∈ queriedSet t (bits X)} := rfl

/-- Expected counts: if every tree in the support lies in at most `N` of the sets `E i`, the
probabilities sum to at most `N`. -/
theorem sum_pr_le {ι : Type*} (A : RandDecisionTree Ω Bool Bool) (I : Finset ι)
    (E : ι → Set (DecisionTree Ω Bool Bool)) (N : ℝ) (hN : 0 ≤ N)
    (h : ∀ t ∈ A.support, (({i ∈ (I : Set ι) | t ∈ E i}.ncard : ℕ) : ℝ) ≤ N) :
    ∑ i ∈ I, pr A (E i) ≤ N := by
  classical
  have h1 : ∑ i ∈ I, A.toOuterMeasure (E i) ≤ ENNReal.ofReal N := by
    simp only [PMF.toOuterMeasure_apply]
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    calc ∑' t, ∑ i ∈ I, (E i).indicator A t ≤ ∑' t, A t * ENNReal.ofReal N := by
          refine ENNReal.tsum_le_tsum fun t => ?_
          by_cases ht : t ∈ A.support
          · have e : ∑ i ∈ I, (E i).indicator A t = A t * (({i ∈ (I : Set ι) | t ∈ E i}.ncard : ℕ) : ℝ≥0∞) := by
              have : {i ∈ (I : Set ι) | t ∈ E i} = ((I.filter fun i => t ∈ E i : Finset ι) : Set ι) := by
                ext; simp
              rw [this, Set.ncard_coe_finset, Finset.card_filter]
              push_cast
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hi : t ∈ E i <;> simp [hi]
            rw [e]
            refine mul_le_mul_right ?_ _
            rw [← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal (h t ht)
          · have h0 : A t = 0 := by simpa using ht
            simp [Set.indicator, h0]
      _ = ENNReal.ofReal N := by rw [ENNReal.tsum_mul_right, A.tsum_coe, one_mul]
  unfold pr
  rw [← ENNReal.toReal_sum (fun i _ => pr_ne_top _ _)]
  exact ENNReal.toReal_le_of_le_ofReal hN h1

theorem queried_ncard (t : DecisionTree Ω Bool Bool) (x : Ω → Bool) :
    (queriedSet t x).Finite ∧ (queriedSet t x).ncard ≤ t.queries x := by
  induction t with
  | leaf a => simp [queriedSet]
  | node i next ih =>
    refine ⟨(ih (x i)).1.insert _, ?_⟩
    simp only [queriedSet, DecisionTree.queries]
    have := Set.ncard_insert_le i (queriedSet (next (x i)) x)
    have := (ih (x i)).2
    omega

/-- If two inputs agree on the coordinates queried on the first, the runs agree. -/
theorem eval_congr (t : DecisionTree Ω Bool Bool) (x y : Ω → Bool)
    (h : ∀ e ∈ queriedSet t x, x e = y e) : t.eval x = t.eval y := by
  induction t with
  | leaf a => rfl
  | node i next ih =>
    have h1 : x i = y i := h i (Set.mem_insert _ _)
    simp only [DecisionTree.eval]
    rw [← h1]
    exact ih _ fun e he => h e (Set.mem_insert_of_mem _ he)

/-- If the run on `x` meets a coordinate where `x`, `y` differ, then one of the two runs meets a
coordinate that is `0` on its own input and `1` on the other. -/
theorem first_diff (t : DecisionTree Ω Bool Bool) (x y : Ω → Bool)
    (h : ∃ e ∈ queriedSet t x, x e ≠ y e) :
    (∃ e ∈ queriedSet t x, x e = false ∧ y e = true) ∨
      ∃ e ∈ queriedSet t y, y e = false ∧ x e = true := by
  induction t with
  | leaf a => simp [queriedSet] at h
  | node i next ih =>
    by_cases h1 : x i = y i
    · obtain ⟨e, he, hne⟩ := h
      rcases he with rfl | he
      · exact absurd h1 hne
      rcases ih (x i) ⟨e, he, hne⟩ with ⟨e', h2, h3⟩ | ⟨e', h2, h3⟩
      · exact Or.inl ⟨e', Set.mem_insert_of_mem _ h2, h3⟩
      · exact Or.inr ⟨e', Set.mem_insert_of_mem _ (h1 ▸ h2), h3⟩
    · cases hx : x i <;> cases hy : y i
      · exact absurd (hx.trans hy.symm) h1
      · exact Or.inl ⟨i, Set.mem_insert _ _, hx, hy⟩
      · exact Or.inr ⟨i, Set.mem_insert _ _, hy, hx⟩
      · exact absurd (hx.trans hy.symm) h1

theorem bits_eq_true {X : Set Ω} {e : Ω} : bits X e = true ↔ e ∈ X := by simp [bits]
theorem bits_eq_false {X : Set Ω} {e : Ω} : bits X e = false ↔ e ∉ X := by simp [bits]

/-- `R` is attained. -/
theorem exists_alg [Finite Ω] (h : Set Ω → Bool) : ∃ A, ComputesWithin A h (R h) := by
  have hne : {t : ℕ | ∃ A : RandDecisionTree Ω Bool Bool, ComputesWithin A h t}.Nonempty := by
    obtain ⟨t, h1, N, h2⟩ := exists_full_tree h
    refine ⟨N, PMF.pure t, ?_, fun X => ?_⟩
    · intro t' ht'
      rw [PMF.support_pure, Set.mem_singleton_iff] at ht'
      exact ht' ▸ h2
    · rw [successProb, PMF.pure_map, h1, PMF.pure_apply_self]; norm_num
  exact Nat.sInf_mem hne

theorem exists_alg_le [Finite Ω] (h : Set Ω → Bool) {t : ℕ} (ht : R h ≤ t) :
    ∃ A, ComputesWithin A h t := by
  obtain ⟨A, h1, h2⟩ := exists_alg h
  exact ⟨A, fun T hT x => (h1 T hT x).trans ht, h2⟩

theorem R_le {h : Set Ω → Bool} {t : ℕ} {A} (hA : ComputesWithin A h t) : R h ≤ t :=
  Nat.sInf_le ⟨A, hA⟩

/-- General simulation inequality. -/
theorem R_sim [Finite Ω] (h : Set Ω → Bool) (h' : Set Ω' → Bool) (φ : Set Ω' → Set Ω)
    (q : Ω → Bool ⊕ (Ω' × Bool)) (o : Bool → Bool)
    (hq : ∀ Y e, bits (φ Y) e = Sum.elim id (fun jb => xor jb.2 (bits Y jb.1)) (q e))
    (ho : Function.Injective o) (hh : ∀ Y, h' Y = o (h (φ Y))) : R h' ≤ R h := by
  obtain ⟨A, h1, h2⟩ := exists_alg h
  refine R_le (A := A.map (simTree q o)) ⟨?_, fun Y => ?_⟩
  · intro t ht y
    rw [PMF.support_map] at ht
    obtain ⟨t, ht, rfl⟩ := ht
    refine (simTree_queries q o (bits (φ {e | y e = true})) y ?_ t).trans (h1 t ht _)
    intro e; rw [hq]
    congr 1; funext jb; congr 1
    simp [bits]
  · refine (h2 (φ Y)).trans ?_
    rw [successProb_eq, successProb]
    rw [PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    refine pr_mono fun t ht => ?_
    have := ht.1
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp, Set.mem_singleton_iff] at this ⊢
    rw [simTree_eval q o _ _ (hq Y), this, hh]

theorem R_restrict [Finite Ω] (h : Set Ω → Bool) (Λ Γ : Set Ω) (hd : Disjoint Λ Γ) :
    R (restrictFn h Λ Γ) ≤ R h := by
  classical
  refine R_sim h _ (fun Y => Γ ∪ Subtype.val '' Y)
    (fun e => if he : e ∈ Λ then .inr (⟨e, he⟩, false) else .inl (decide (e ∈ Γ))) id ?_
    Function.injective_id fun Y => rfl
  intro Y e
  by_cases he : e ∈ Λ
  · have hg : e ∉ Γ := fun hg => Set.disjoint_left.mp hd he hg
    simp [he, bits, hg]
  · simp [he, bits]

theorem R_compl_out [Finite Ω] (h : Set Ω → Bool) : R (fun X => !h X) ≤ R h :=
  R_sim h _ id (fun e => .inr (e, false)) not (by simp) Bool.not_injective fun _ => rfl

theorem R_dual_le [Finite Ω] (h : Set Ω → Bool) : R (dual h) ≤ R h :=
  R_sim h _ compl (fun e => .inr (e, true)) not (by intro Y e; by_cases he : e ∈ Y <;> simp [bits, he])
    Bool.not_injective fun _ => rfl

theorem dual_dual {B : Type} [BooleanAlgebra B] (h : B → Bool) : dual (dual h) = h := by
  funext X; simp [dual]

theorem R_dual [Finite Ω] (h : Set Ω → Bool) : R (dual h) = R h :=
  le_antisymm (R_dual_le h) (by simpa [dual_dual] using R_dual_le (dual h))

theorem R_relabel_le [Finite Ω] (h : Set Ω → Bool) (e : Ω ≃ Ω') :
    R (fun X : Set Ω' => h (e ⁻¹' X)) ≤ R h :=
  R_sim h _ (fun Y => e ⁻¹' Y) (fun x => .inr (e x, false)) id
    (by intro Y x; by_cases he : e x ∈ Y <;> simp [bits, he]) Function.injective_id fun _ => rfl

theorem R_relabel [Finite Ω] (h : Set Ω → Bool) (e : Ω ≃ Ω') :
    R (fun X : Set Ω' => h (e ⁻¹' X)) = R h := by
  refine le_antisymm (R_relabel_le h e) ?_
  have : Finite Ω' := Finite.of_equiv Ω e
  have := R_relabel_le (fun X : Set Ω' => h (e ⁻¹' X)) e.symm
  refine le_of_eq_of_le ?_ this
  congr 1; funext X; congr 1; ext x; simp

/-- A nonconstant function needs at least one query. -/
theorem one_le_R [Finite Ω] (h : Set Ω → Bool) (hn : IsNontrivial h) : 1 ≤ R h := by
  by_contra h0
  have h0 : R h = 0 := by omega
  obtain ⟨A, h1, h2⟩ := exists_alg h
  rw [h0] at h1
  obtain ⟨⟨X, hX⟩, Y, hY⟩ := hn
  have a := h2 X
  have b := h2 Y
  rw [successProb_eq, hX] at a
  rw [successProb_eq, hY] at b
  have hle : pr A {t | t.eval (bits X) = true} + pr A {t | t.eval (bits Y) = false} ≤ 1 := by
    have e : ∀ t ∈ A.support, t.eval (bits X) = t.eval (bits Y) := by
      intro t ht
      apply eval_congr
      have hq := queried_ncard t (bits X)
      have := (hq.2.trans (h1 t ht (bits X)))
      rw [Nat.le_zero, Set.ncard_eq_zero hq.1] at this
      simp [this]
    have := sum_pr_le A (Finset.univ : Finset Bool) (fun b => {t | t.eval (bits X) = b}) 1 zero_le_one ?_
    · rw [Fintype.sum_bool] at this
      refine le_trans ?_ this
      gcongr
      refine pr_mono fun t ht => ?_
      simp only [Set.mem_ofPred_eq]; rw [e t ht.2]; exact ht.1
    · intro t _
      have : {i ∈ ((Finset.univ : Finset Bool) : Set Bool) | t ∈ {t | t.eval (bits X) = i}} = {t.eval (bits X)} := by
        ext i; simp [eq_comm]
      rw [this]; simp
  linarith

/-- Lemma 5, first part. -/
theorem queryProb_ge {h : Set Ω → Bool} {t : ℕ} {P : Set Ω}
    (hP : Minimal (fun X => h X = true) P) {A : RandDecisionTree Ω Bool Bool}
    (hA : ComputesWithin A h t) {e : Ω} (he : e ∈ P) : 1 / 3 ≤ queryProb A P e := by
  have h1 := hA.2 P
  have h2 := hA.2 (P \ {e})
  have h3 : h (P \ {e}) = false := by
    by_contra hc
    have := hP.le_of_le (y := P \ {e}) (by simpa using hc) Set.sdiff_subset he
    exact this.2 rfl
  rw [successProb_eq, hP.prop] at h1
  rw [successProb_eq, h3] at h2
  rw [queryProb_eq]
  have h4 : 1 ≤ pr A {t | e ∈ queriedSet t (bits P)} + pr A {t | t.eval (bits P) = t.eval (bits (P \ {e}))} := by
    rw [← pr_univ A]
    refine le_trans (pr_mono ?_) (pr_union_le _ _ _)
    rintro t -
    by_cases hq : e ∈ queriedSet t (bits P)
    · exact Or.inl hq
    · right
      apply eval_congr
      intro e' he'
      have hne : e' ≠ e := fun h => hq (h ▸ he')
      by_cases hm : e' ∈ P <;> simp [bits, hm, hne]
  have h5 := sum_pr_le A (Finset.univ : Finset (Fin 3)) ![{t | t.eval (bits P) = true},
    {t | t.eval (bits (P \ {e})) = false}, {t | t.eval (bits P) = t.eval (bits (P \ {e}))}] 2
    (by norm_num) ?_
  · simp [Fin.sum_univ_three] at h5
    linarith
  · intro t _
    have : {i ∈ ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) | t ∈ (![{t | t.eval (bits P) = true},
      {t | t.eval (bits (P \ {e})) = false}, {t | t.eval (bits P) = t.eval (bits (P \ {e}))}] :
      Fin 3 → Set (DecisionTree Ω Bool Bool)) i} ≠ Set.univ := by
      intro hu
      have a0 : (0 : Fin 3) ∈ (Set.univ : Set (Fin 3)) := trivial
      have a1 : (1 : Fin 3) ∈ (Set.univ : Set (Fin 3)) := trivial
      have a2 : (2 : Fin 3) ∈ (Set.univ : Set (Fin 3)) := trivial
      rw [← hu] at a0 a1 a2
      have b0 := a0.2; have b1 := a1.2; have b2 := a2.2
      change t.eval (bits P) = true at b0
      change t.eval (bits (P \ {e})) = false at b1
      change t.eval (bits P) = t.eval (bits (P \ {e})) at b2
      rw [b0, b1] at b2; exact absurd b2 (by decide)
    have h6 := Set.ncard_lt_card this
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h6
    exact_mod_cast Nat.lt_succ_iff.mp h6

theorem minterm_card [Finite Ω] {h : Set Ω → Bool} {t : ℕ} (ht : R h ≤ t) {P : Set Ω}
    (hP : Minimal (fun X => h X = true) P) : P.ncard ≤ 3 * t := by
  classical
  have := Fintype.ofFinite Ω
  obtain ⟨A, hA⟩ := exists_alg_le h ht
  have h1 := sum_pr_le A P.toFinset (fun e => {t | e ∈ queriedSet t (bits P)}) t (by positivity) ?_
  · have h2 : ∑ e ∈ P.toFinset, (1 / 3 : ℝ) ≤ t :=
      (Finset.sum_le_sum fun e he => queryProb_ge hP hA (by simpa using he)).trans h1
    rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card'] at h2
    have : (P.ncard : ℝ) ≤ 3 * t := by linarith
    exact_mod_cast this
  · intro T hT
    have hq := queried_ncard T (bits P)
    exact_mod_cast ((Set.ncard_le_ncard (s := {i | i ∈ (↑P.toFinset : Set Ω) ∧ T ∈ {t | i ∈ queriedSet t (bits P)}}) (fun e he => he.2) hq.1).trans hq.2).trans (hA.1 T hT _)

/-- **Abstract swap bound.** `Q i`, `i ∈ ι`, are minterms of `h`; for every pair `j ∈ J`,
`act j` permutes the indices. If for every `i` at least `m` pairs `j` come with a coordinate of
`Q i` that is missing from `Q (act j i)`, and every coordinate missing from `Q i` belongs to
`Q (act j i)` for at most `D` pairs `j`, then `m ≤ 6 D t`. -/
theorem swap_abstract [Finite Ω] {h : Set Ω → Bool} {t : ℕ} (ht : R h ≤ t)
    {ι J : Type*} [Fintype ι] [Nonempty ι] [Fintype J] (Q : ι → Set Ω)
    (hQ : ∀ i, Minimal (fun X => h X = true) (Q i)) (act : J → ι → ι)
    (hact : ∀ j i, act j (act j i) = i) (m D : ℝ)
    (hD : 0 ≤ D) (hlow : ∀ i, ∃ T : Finset J, m ≤ T.card ∧ ∀ j ∈ T, ∃ e ∈ Q i, e ∉ Q (act j i))
    (hup : ∀ i, ∀ e ∉ Q i, (({j | e ∈ Q (act j i)}.ncard : ℕ) : ℝ) ≤ D) :
    m ≤ 6 * D * t := by
  classical
  obtain ⟨A, hA⟩ := exists_alg_le h ht
  let Z : ι → ι → Set (DecisionTree Ω Bool Bool) := fun i i' =>
    {T | ∃ e ∈ queriedSet T (bits (Q i)), bits (Q i) e = false ∧ bits (Q i') e = true}
  let Y : ι → ι → Set (DecisionTree Ω Bool Bool) := fun i i' =>
    {T | ∃ e ∈ queriedSet T (bits (Q i)), bits (Q i) e ≠ bits (Q i') e}
  have hYZ : ∀ i i', pr A (Y i i') ≤ pr A (Z i i') + pr A (Z i' i) := fun i i' =>
    (pr_mono fun T hT => by
      rcases first_diff T _ _ hT.1 with h | h
      · exact Or.inl h
      · exact Or.inr h).trans (pr_union_le _ _ _)
  have lower : ∀ i, m / 3 ≤ ∑ j, pr A (Y i (act j i)) := by
    intro i
    obtain ⟨T, hT, hj⟩ := hlow i
    calc m / 3 ≤ ∑ j ∈ T, (1 / 3 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; linarith
      _ ≤ ∑ j ∈ T, pr A (Y i (act j i)) := by
          refine Finset.sum_le_sum fun j hjT => ?_
          obtain ⟨e, he, he'⟩ := hj j hjT
          refine (queryProb_ge (hQ i) hA he).trans (pr_mono fun T hT => ⟨e, hT.1, ?_⟩)
          rw [bits_eq_true.2 he, bits_eq_false.2 he']; decide
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun j => pr_nonneg _ _
  have upper : ∀ i, ∑ j, pr A (Z i (act j i)) ≤ D * t := by
    intro i
    refine sum_pr_le A Finset.univ (fun j => Z i (act j i)) (D * t) (by positivity) fun T hT => ?_
    have hq := queried_ncard T (bits (Q i))
    have hqt := hq.2.trans (hA.1 T hT _)
    let q : Finset Ω := (hq.1.subset (t := queriedSet T (bits (Q i)) \ Q i) Set.sdiff_subset).toFinset
    have hsub : {j ∈ ((Finset.univ : Finset J) : Set J) | T ∈ Z i (act j i)} ⊆
        ((q.biUnion fun e => Finset.univ.filter fun j => e ∈ Q (act j i) : Finset J) : Set J) := by
      rintro j ⟨-, e, he, h1, h2⟩
      simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.coe_filter, Finset.mem_univ, true_and]
      exact ⟨e, by simpa [q] using ⟨he, bits_eq_false.1 h1⟩, bits_eq_true.1 h2⟩
    have h1 := (Set.ncard_le_ncard hsub (Finset.finite_toSet _))
    rw [Set.ncard_coe_finset] at h1
    have h2 : ((q.biUnion fun e => Finset.univ.filter fun j => e ∈ Q (act j i)).card : ℝ) ≤ q.card * D := by
      refine le_trans (Nat.cast_le.mpr Finset.card_biUnion_le) ?_
      push_cast
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun e he => ?_
      have he' : e ∉ Q i := by
        have : e ∈ queriedSet T (bits (Q i)) \ Q i := by simpa [q] using he
        exact this.2
      have := hup i e he'
      rwa [show {j | e ∈ Q (act j i)} = ((Finset.univ.filter fun j => e ∈ Q (act j i) : Finset J) : Set J) by
        ext; simp, Set.ncard_coe_finset] at this
    have h3 : (q.card : ℝ) ≤ t := by
      have : q.card ≤ (queriedSet T (bits (Q i))).ncard := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard (by simp [q]) hq.1
      exact_mod_cast this.trans hqt
    calc _ ≤ (((q.biUnion fun e => Finset.univ.filter fun j => e ∈ Q (act j i)).card : ℕ) : ℝ) := by
          exact_mod_cast h1
      _ ≤ q.card * D := h2
      _ ≤ D * t := by rw [mul_comm]; gcongr
  have flip : ∑ i, ∑ j, pr A (Z (act j i) i) = ∑ i, ∑ j, pr A (Z i (act j i)) := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => pr A (Z i (act j i)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Fintype.sum_equiv (⟨act j, act j, hact j, hact j⟩ : ι ≃ ι) _ _ fun i => ?_
    simp only [Equiv.coe_fn_mk, hact]
  have tot : ∑ _i : ι, m / 3 ≤ ∑ _i : ι, 2 * (D * t) := by
    calc _ ≤ ∑ i, ∑ j, pr A (Y i (act j i)) := Finset.sum_le_sum fun i _ => lower i
      _ ≤ ∑ i, ∑ j, (pr A (Z i (act j i)) + pr A (Z (act j i) i)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hYZ _ _
      _ = 2 * ∑ i, ∑ j, pr A (Z i (act j i)) := by
          simp only [Finset.sum_add_distrib]; rw [flip]; ring
      _ ≤ _ := by rw [← Finset.mul_sum]; gcongr with i _; exact upper i
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at tot
  have hc : (0 : ℝ) < (Finset.univ : Finset ι).card := by
    exact_mod_cast Finset.card_pos.2 Finset.univ_nonempty
  have := le_of_mul_le_mul_left tot hc
  linarith

/-- Stop after `k` queries, answering `false`. -/
def trunc : ℕ → DecisionTree Ω Bool Bool → DecisionTree Ω Bool Bool
  | _, .leaf a => .leaf a
  | 0, .node _ _ => .leaf false
  | k + 1, .node i next => .node i fun b => trunc k (next b)

theorem trunc_queries (t : DecisionTree Ω Bool Bool) (k : ℕ) (x : Ω → Bool) :
    (trunc k t).queries x ≤ k := by
  induction t generalizing k with
  | leaf a => cases k <;> simp [trunc, DecisionTree.queries]
  | node i next ih =>
    cases k with
    | zero => simp [trunc, DecisionTree.queries]
    | succ k => simp only [trunc, DecisionTree.queries]; have := ih (x i) k; omega

theorem trunc_eval (t : DecisionTree Ω Bool Bool) (k : ℕ) (x : Ω → Bool) (h : t.queries x ≤ k) :
    (trunc k t).eval x = t.eval x := by
  induction t generalizing k with
  | leaf a => cases k <;> simp [trunc]
  | node i next ih =>
    cases k with
    | zero => simp [DecisionTree.queries] at h
    | succ k =>
      simp only [trunc, DecisionTree.eval]
      simp only [DecisionTree.queries] at h
      exact ih _ _ (by omega)

theorem R_le_of_zeroError (h : Set Ω → Bool) (A : RandDecisionTree Ω Bool Bool)
    (hA : IsZeroError A h) : (R h : ℝ≥0∞) ≤ 3 * ⨆ X : Set Ω, expectedQueries A X := by
  set T := ⨆ X : Set Ω, expectedQueries A X with hT
  by_cases htop : T = ∞
  · rw [htop, ENNReal.mul_top (by norm_num)]; exact le_top
  have h3 : 3 * T ≠ ∞ := ENNReal.mul_ne_top (by norm_num) htop
  set K := ⌊(3 * T).toReal⌋₊ with hK
  have hKle : (K : ℝ≥0∞) ≤ 3 * T := by
    rw [← ENNReal.ofReal_toReal h3, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le ENNReal.toReal_nonneg)
  have hlt : T.toReal * 3 < K + 1 := by
    have := Nat.lt_floor_add_one (3 * T).toReal
    rw [ENNReal.toReal_mul] at this
    simp only [ENNReal.toReal_ofNat] at this
    rw [ENNReal.toReal_mul] at hK
    simp only [ENNReal.toReal_ofNat] at hK
    rw [hK]; linarith
  refine le_trans ?_ hKle
  rw [Nat.cast_le]
  refine R_le (A := A.map (trunc K)) ⟨?_, fun X => ?_⟩
  · intro t ht x
    rw [PMF.support_map] at ht
    obtain ⟨t, -, rfl⟩ := ht
    exact trunc_queries t K x
  · rw [successProb, PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton,
      PMF.toOuterMeasure_map_apply]
    change 2 / 3 ≤ pr A _
    have h1 : 1 ≤ pr A (((fun t => t.eval (bits X)) ∘ trunc K) ⁻¹' {h X}) +
        pr A {t | K + 1 ≤ t.queries (bits X)} := by
      rw [← pr_univ A]
      refine le_trans (pr_mono fun t ht => ?_) (pr_union_le _ _ _)
      by_cases hq : K + 1 ≤ t.queries (bits X)
      · exact Or.inr hq
      · left
        simp only [Set.mem_preimage, Function.comp, Set.mem_singleton_iff]
        rw [trunc_eval _ _ _ (by omega)]
        exact hA t ht.2 X
    have h2 : ((K + 1 : ℕ) : ℝ≥0∞) * A.toOuterMeasure {t | K + 1 ≤ t.queries (bits X)} ≤ T := by
      refine le_trans ?_ (le_iSup (fun X => expectedQueries A X) X)
      rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left, expectedQueries]
      refine ENNReal.tsum_le_tsum fun t => ?_
      by_cases ht : K + 1 ≤ t.queries (bits X)
      · rw [Set.indicator_of_mem (by exact ht), mul_comm]
        gcongr
      · rw [Set.indicator_of_notMem (by exact ht)]; simp
    have h4 : ((K : ℝ) + 1) * pr A {t | K + 1 ≤ t.queries (bits X)} ≤ T.toReal := by
      have := ENNReal.toReal_mono htop h2
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
      push_cast at this
      exact this
    have hp := pr_nonneg A {t | K + 1 ≤ t.queries (bits X)}
    have h5 : pr A {t | K + 1 ≤ t.queries (bits X)} ≤ 1 / 3 := by
      by_contra hc
      push Not at hc
      have : ((K : ℝ) + 1) * (1 / 3) < ((K : ℝ) + 1) * pr A {t | K + 1 ≤ t.queries (bits X)} := by
        gcongr
      linarith
    linarith

/-- `R_{1/3} ≤ 3 R_0`. -/
theorem R_le_three_R0 (h : Set Ω → Bool) : (R h : ℝ≥0∞) ≤ 3 * R0 h := by
  by_contra hc
  push Not at hc
  rw [mul_comm, ← ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))] at hc
  simp only [R0, iInf_lt_iff] at hc
  obtain ⟨A, hA, hlt⟩ := hc
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_comm] at hlt
  exact absurd (R_le_of_zeroError h A hA) (not_le.mpr hlt)

end Prob
end RandAKR.Aux

namespace RandAKR.Aux
open RandAKR QAlgorithms

section
variable {U V : Type}

/-- Relabelling rows and columns, as an order automorphism. -/
def bmap (σ : Equiv.Perm U) (τ : Equiv.Perm V) : Set (U × V) ≃o Set (U × V) where
  toFun X := Prod.map σ τ '' X
  invFun X := Prod.map σ.symm τ.symm '' X
  left_inv X := by ext ⟨u, v⟩; simp [Set.mem_image]
  right_inv X := by ext ⟨u, v⟩; simp [Set.mem_image]
  map_rel_iff' := by
    intro X Y
    exact Set.image_subset_image_iff (σ.injective.prodMap τ.injective)

theorem bmap_apply (σ : Equiv.Perm U) (τ : Equiv.Perm V) (X : Set (U × V)) :
    bmap σ τ X = Prod.map σ τ '' X := rfl

theorem mem_bmap (σ : Equiv.Perm U) (τ : Equiv.Perm V) (X : Set (U × V)) (u : U) (v : V) :
    (u, v) ∈ bmap σ τ X ↔ (σ.symm u, τ.symm v) ∈ X := by
  rw [bmap_apply]
  constructor
  · rintro ⟨⟨a, b⟩, h, h'⟩
    simp only [Prod.map_apply, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    simpa using h
  · intro h; exact ⟨_, h, by simp⟩

theorem bmap_mul (σ σ' : Equiv.Perm U) (τ τ' : Equiv.Perm V) (X : Set (U × V)) :
    bmap σ' τ' (bmap σ τ X) = bmap (σ' * σ) (τ' * τ) X := by
  ext ⟨u, v⟩; simp only [mem_bmap]; rfl

theorem rows_iff {g : Set (U × V) → Bool} {ρ : Restriction (Set (U × V))} {S : Finset U} :
    RowsInterchangeable g ρ S ↔
      ∀ σ : Equiv.Perm U, (∀ u, u ∉ S → σ u = u) → Pres g ρ (bmap σ 1) := Iff.rfl

theorem cols_iff {g : Set (U × V) → Bool} {ρ : Restriction (Set (U × V))} {S : Finset V} :
    ColsInterchangeable g ρ S ↔
      ∀ τ : Equiv.Perm V, (∀ u, u ∉ S → τ u = u) → Pres g ρ (bmap 1 τ) := Iff.rfl

theorem RowsInterchangeable.mono' {g : Set (U × V) → Bool} {ρ : Restriction (Set (U × V))}
    {S T : Finset U} (h : RowsInterchangeable g ρ S) (hT : T ⊆ S) : RowsInterchangeable g ρ T :=
  fun σ hσ => h σ fun v hv => hσ v fun hv' => hv (hT hv')

theorem ColsInterchangeable.mono' {g : Set (U × V) → Bool} {ρ : Restriction (Set (U × V))}
    {S T : Finset V} (h : ColsInterchangeable g ρ S) (hT : T ⊆ S) : ColsInterchangeable g ρ T :=
  fun σ hσ => h σ fun v hv => hσ v fun hv' => hv (hT hv')

/-- Permuting interchangeable rows and columns simultaneously. -/
theorem pres_both {g : Set (U × V) → Bool} {ρ : Restriction (Set (U × V))} {S : Finset U}
    {T : Finset V} (h₁ : RowsInterchangeable g ρ S) (h₂ : ColsInterchangeable g ρ T)
    {σ : Equiv.Perm U} {τ : Equiv.Perm V} (hσ : ∀ u, u ∉ S → σ u = u) (hτ : ∀ v, v ∉ T → τ v = v) :
    Pres g ρ (bmap σ τ) := by
  have := (rows_iff.1 h₁ σ hσ).trans (cols_iff.1 h₂ τ hτ)
  have e : (bmap σ 1).trans (bmap 1 τ) = (bmap σ τ : Set (U × V) ≃o Set (U × V)) := by
    refine DFunLike.ext _ _ fun X => ?_
    rw [OrderIso.trans_apply, bmap_mul, one_mul, mul_one]
  rwa [e] at this

theorem bcoord {g : Set (U × V) → Bool} {ρ : Restriction (Set (U × V))} (s : Bool) :
    (∀ X, signed (restrictFn g ρ.free ρ.fixed) s X = true ↔
        ρ.Accepts g s ((Subtype.val '' X : Set (U × V)))) ∧
      ∀ P, ρ.IsMinterm g s ((Subtype.val '' P : Set (U × V))) ↔
        Minimal (fun X => signed (restrictFn g ρ.free ρ.fixed) s X = true) P := by
  refine coord (fun X : Set ρ.free => (Subtype.val '' X : Set (U × V))) ?_ ?_ ?_ ?_
    (restrictFn g ρ.free ρ.fixed) (fun X => rfl) s
  · rintro X _ ⟨x, -, rfl⟩; exact x.2
  · intro X Y; exact Set.image_subset_image_iff Subtype.val_injective
  · intro Y hY; exact ⟨Subtype.val ⁻¹' Y, by
      change Subtype.val '' _ = _
      rw [Subtype.image_preimage_coe]; exact Set.inter_eq_right.2 hY⟩
  · intro X; change Subtype.val '' _ = ρ.free \ Subtype.val '' X
    rw [Set.image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe]

theorem val_surj {Λ Y : Set (U × V)} (hY : Y ⊆ Λ) :
    (Subtype.val '' (Subtype.val ⁻¹' Y : Set Λ) : Set (U × V)) = Y := by
  rw [Subtype.image_preimage_coe]; exact Set.inter_eq_right.2 hY

theorem R_signed' {Ω : Type} [Finite Ω] (h : Set Ω → Bool) (s : Bool) : R (signed h s) = R h := by
  cases s
  · exact R_dual h
  · rfl

/-- Lemma 5 for bipartite graphs. -/
theorem bminterm_card [Finite U] [Finite V] {g : Set (U × V) → Bool}
    {ρ : Restriction (Set (U × V))} {s : Bool} {P : Set (U × V)} (hP : ρ.IsMinterm g s P) :
    P.ncard ≤ 3 * R g := by
  have h1 := hP
  rw [← val_surj hP.1.1] at h1
  have h2 := minterm_card (t := R g)
    ((R_signed' _ s).trans_le (R_restrict g ρ.free ρ.fixed ρ.disjoint)) (((bcoord s).2 _).1 h1)
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, val_surj hP.1.1] at h2
  exact h2

end

section Swap

open Classical in
/-- The swap bound for lines of one kind: coordinates are embedded in `L × O` by `i`. -/
theorem swap_lines {Ω L O : Type} [Finite Ω] [Fintype L] [Fintype O] (i : Ω → L × O)
    (h : Set Ω → Bool) (t : ℕ) (ht : R h ≤ t) (S : Finset L) (P : Set (L × O))
    (hmin : ∀ σ : Equiv.Perm L, (∀ v, v ∉ S → σ v = v) →
      Minimal (fun X => h X = true) {ω | (σ.symm (i ω).1, (i ω).2) ∈ P} ∧
        ∀ x : L × O, (σ.symm x.1, x.2) ∈ P → x ∈ Set.range i)
    (d : ℕ) (hd : ∀ v : O, {u | u ∈ S ∧ (u, v) ∈ P}.ncard ≤ d) :
    ({u | u ∈ S ∧ ∃ v, (u, v) ∈ P}.ncard : ℝ) * ((S.card : ℝ) - d - 1) ≤ 24 * t * d := by
  rcases isEmpty_or_nonempty O with hO | hO
  · have : {u | u ∈ S ∧ ∃ v, (u, v) ∈ P} = ∅ := by
      ext u; simp
    rw [this]; simp; positivity
  let ι := {σ : Equiv.Perm L // ∀ v, v ∉ S → σ v = v}
  let J := {j : L × L // j.1 ∈ S ∧ j.2 ∈ S}
  let act : J → ι → ι := fun j σ => ⟨Equiv.swap j.1.1 j.1.2 * σ.1, fun v hv => by
    rw [Equiv.Perm.mul_apply, σ.2 v hv]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hv (h ▸ j.2.1)) (fun h => hv (h ▸ j.2.2))⟩
  let Q : ι → Set Ω := fun σ => {ω | (σ.1.symm (i ω).1, (i ω).2) ∈ P}
  have hQ : ∀ σ, Minimal (fun X => h X = true) (Q σ) := fun σ => (hmin σ.1 σ.2).1
  have : Nonempty ι := ⟨⟨1, fun _ _ => rfl⟩⟩
  have hmem : ∀ σ : ι, ∀ v, σ.1.symm v ∈ S ↔ v ∈ S := by
    intro σ v
    constructor
    · intro h; by_contra hv
      have := σ.2 v hv
      rw [← this, Equiv.symm_apply_apply] at h; exact hv h
    · intro h; by_contra hv
      have := σ.2 _ hv
      rw [Equiv.apply_symm_apply] at this; exact hv (this ▸ h)
  have hdeg : ∀ σ : ι, ∀ v, (S.filter fun u => (σ.1.symm u, v) ∈ P).card ≤ d := by
    intro σ v
    refine le_trans ?_ (hd v)
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ σ.1.symm.injective]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨u, hu, rfl⟩
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hu
    exact ⟨(hmem σ u).2 hu.1, hu.2⟩
  have hk : ∀ σ : ι, (S.filter fun u => ∃ w, (σ.1.symm u, w) ∈ P).card =
      {u | u ∈ S ∧ ∃ v, (u, v) ∈ P}.ncard := by
    intro σ
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ σ.1.symm.injective]
    congr 1; ext v
    simp only [Finset.coe_filter, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, ⟨hu, w, hw⟩, rfl⟩
      exact ⟨(hmem σ u).2 hu, _, hw⟩
    · rintro ⟨hv, u, hu⟩
      refine ⟨σ.1 v, ⟨?_, u, by simpa using hu⟩, by simp⟩
      rw [← hmem σ]; simpa using hv
  have hsw : ∀ (j : J) (σ : ι) (a : L), (act j σ).1.symm a =
      σ.1.symm (Equiv.swap j.1.1 j.1.2 a) := by
    intro j σ a
    rw [Equiv.symm_apply_eq]
    change a = Equiv.swap _ _ (σ.1 _)
    simp
  have key := swap_abstract (t := t) ht Q hQ act
    (by intro j σ; apply Subtype.ext
        change Equiv.swap _ _ * (Equiv.swap _ _ * σ.1) = σ.1
        rw [← mul_assoc, Equiv.swap_mul_self, one_mul])
    ({u | u ∈ S ∧ ∃ v, (u, v) ∈ P}.ncard * ((S.card : ℝ) - d - 1)) (4 * d) (by positivity) ?_ ?_
  · linarith
  · intro σ
    set N := S.filter fun u => ∃ w, (σ.1.symm u, w) ∈ P with hN
    have hx : ∀ u : L, ∃ x, u ∈ N → (σ.1.symm u, x) ∈ P := fun u => by
      by_cases hu : u ∈ N
      · exact (Finset.mem_filter.1 hu).2.imp fun x hx _ => hx
      · exact ⟨Classical.arbitrary O, fun h => absurd h hu⟩
    choose x hx using hx
    let T₀ : Finset (L × L) := N.biUnion fun u =>
      (S.filter fun v => (σ.1.symm v, x u) ∉ P).image fun v => (u, v)
    have hT₀ : ∀ j ∈ T₀, j.1 ∈ N ∧ j.2 ∈ S ∧ (σ.1.symm j.2, x j.1) ∉ P := by
      intro j hj
      simp only [T₀, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hj
      obtain ⟨u, hu, v, hv, rfl⟩ := hj
      exact ⟨hN ▸ by simpa [hN] using hu, hv⟩
    refine ⟨T₀.subtype fun j => j.1 ∈ S ∧ j.2 ∈ S, ?_, ?_⟩
    · have h1 : (T₀.subtype fun j => j.1 ∈ S ∧ j.2 ∈ S).card = T₀.card := by
        rw [Finset.card_subtype, Finset.filter_true_of_mem]
        intro j hj
        exact ⟨(Finset.mem_filter.1 (hT₀ j hj).1).1, (hT₀ j hj).2.1⟩
      rw [h1, Finset.card_biUnion]
      · push_cast
        rw [← hk σ, ← nsmul_eq_mul]
        refine Finset.card_nsmul_le_sum _ _ _ fun u hu => ?_
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.1 h).2)]
        have h2 : S.card ≤ (S.filter fun v => (σ.1.symm v, x u) ∉ P).card + d := by
          have := Finset.card_filter_add_card_filter_not (s := S) fun v => (σ.1.symm v, x u) ∈ P
          have := hdeg σ (x u)
          omega
        have h3 : (S.card : ℝ) ≤ (S.filter fun v => (σ.1.symm v, x u) ∉ P).card + d := by
          exact_mod_cast h2
        linarith
      · intro u _ u' _ huu'
        rw [Function.onFun, Finset.disjoint_left]
        intro j hj hj'
        simp only [Finset.mem_image] at hj hj'
        obtain ⟨v, -, rfl⟩ := hj
        obtain ⟨v', -, h⟩ := hj'
        exact huu' (Prod.ext_iff.1 h).1.symm
    · rintro ⟨⟨u, v⟩, hj⟩ hjT
      have h1 := hT₀ (u, v) (Finset.mem_subtype.1 hjT)
      have hux := hx u h1.1
      simp only at h1
      obtain ⟨ω, hω⟩ := (hmin σ.1 σ.2).2 (u, x u) hux
      refine ⟨ω, ?_, ?_⟩
      · change (σ.1.symm (i ω).1, (i ω).2) ∈ P
        rw [hω]; exact hux
      · change ((act _ σ).1.symm (i ω).1, (i ω).2) ∉ P
        rw [hω, hsw]
        simp only [Equiv.swap_apply_left]
        exact h1.2.2
  · rintro σ e heQ
    obtain ⟨y, z⟩ : L × O := i e
    set y := (i e).1 with hy
    set z := (i e).2 with hz
    have hyz : (σ.1.symm y, z) ∉ P := heQ
    let Ay := (S.filter fun w => (σ.1.symm w, z) ∈ P)
    let B : Finset (L × L) := (Ay.image (fun w => (y, w)) ∪ Ay.image (fun w => (w, y)))
    have hB : B.card ≤ 4 * d := by
      have a1 : Ay.card ≤ d := hdeg σ z
      have : B.card ≤ _ := Finset.card_union_le (Ay.image (fun w => (y, w))) (Ay.image (fun w => (w, y)))
      have := Finset.card_image_le (s := Ay) (f := fun w => (y, w))
      have := Finset.card_image_le (s := Ay) (f := fun w => (w, y))
      omega
    have : ({j : J | e ∈ Q (act j σ)}.ncard : ℕ) ≤ B.card := by
      rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
      refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
      rintro _ ⟨⟨⟨u, v⟩, hu, hv⟩, hj, rfl⟩
      have h1 : ((act ⟨(u, v), hu, hv⟩ σ).1.symm y, z) ∈ P := hj
      rw [hsw] at h1
      simp only at h1 hu hv
      simp only [B, Ay, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
        Finset.coe_filter, Set.mem_ofPred_eq, Prod.mk.injEq]
      rw [Equiv.swap_apply_def] at h1
      split_ifs at h1 with a b
      · exact Or.inl ⟨v, ⟨hv, h1⟩, a, rfl⟩
      · exact Or.inr ⟨u, ⟨hu, h1⟩, rfl, b⟩
      · exact absurd h1 hyz
    exact_mod_cast this.trans hB

variable {U V : Type} [Fintype U] [Fintype V]

/-- Lemma 6 for rows. -/
theorem swap_rows (g : Set (U × V) → Bool) (ρ : Restriction (Set (U × V))) (t : ℕ)
    (ht : R (restrictFn g ρ.free ρ.fixed) ≤ t) (S : Finset U) (hinter : RowsInterchangeable g ρ S)
    (s : Bool) (P : Set (U × V)) (hP : ρ.IsMinterm g s P)
    (d : ℕ) (hd : ∀ v : V, {u | u ∈ S ∧ (u, v) ∈ P}.ncard ≤ d) :
    ({u | u ∈ S ∧ ∃ v, (u, v) ∈ P}.ncard : ℝ) * ((S.card : ℝ) - d - 1) ≤ 24 * t * d := by
  classical
  refine swap_lines (Ω := ρ.free) (fun ω => ω.1) _ t ((R_signed' _ s).trans_le ht) S P ?_ d hd
  intro σ hσ
  have h1 := (rows_iff.1 hinter σ hσ).minterm hP
  have h2 : ∀ x : U × V, (σ.symm x.1, x.2) ∈ P ↔ x ∈ bmap σ 1 P := fun x =>
    (mem_bmap σ 1 P x.1 x.2).symm
  constructor
  · have := h1
    rw [← val_surj h1.1.1] at this
    convert ((bcoord s).2 _).1 this using 1
    ext ω; exact h2 _
  · intro x hx
    rw [Subtype.range_coe]
    exact h1.1.1 ((h2 x).1 hx)

/-- Lemma 6 for columns. -/
theorem swap_cols (g : Set (U × V) → Bool) (ρ : Restriction (Set (U × V))) (t : ℕ)
    (ht : R (restrictFn g ρ.free ρ.fixed) ≤ t) (S : Finset V) (hinter : ColsInterchangeable g ρ S)
    (s : Bool) (P : Set (U × V)) (hP : ρ.IsMinterm g s P)
    (d : ℕ) (hd : ∀ u : U, {v | v ∈ S ∧ (u, v) ∈ P}.ncard ≤ d) :
    ({v | v ∈ S ∧ ∃ u, (u, v) ∈ P}.ncard : ℝ) * ((S.card : ℝ) - d - 1) ≤ 24 * t * d := by
  classical
  refine swap_lines (Ω := ρ.free) (fun ω => (ω.1.2, ω.1.1)) _ t ((R_signed' _ s).trans_le ht) S
    {x | (x.2, x.1) ∈ P} ?_ d hd
  intro τ hτ
  have h1 := (cols_iff.1 hinter τ hτ).minterm hP
  have h2 : ∀ x : V × U, (x.2, τ.symm x.1) ∈ P ↔ (x.2, x.1) ∈ bmap 1 τ P := fun x =>
    (mem_bmap 1 τ P x.2 x.1).symm
  constructor
  · have := h1
    rw [← val_surj h1.1.1] at this
    convert ((bcoord s).2 _).1 this using 1
    ext ω; exact h2 (ω.1.2, ω.1.1)
  · intro x hx
    exact ⟨⟨(x.2, x.1), h1.1.1 ((h2 x).1 hx)⟩, rfl⟩

end Swap
end RandAKR.Aux

namespace RandAKR.Aux
open RandAKR

section Count
variable {U V : Type} [Fintype U] [Fintype V]

/-- Double counting by columns. -/
theorem count_cols (M : Set (U × V)) (Y : Finset V) (m : ℝ)
    (h : ∀ v ∈ Y, m ≤ ({u | (u, v) ∈ M}.ncard : ℝ)) : Y.card * m ≤ M.ncard := by
  classical
  have h1 : ∑ v ∈ Y, ({u | (u, v) ∈ M}.ncard) ≤ M.ncard := by
    have e : ∀ v, {u | (u, v) ∈ M}.ncard = (M.toFinset.filter fun c => c.2 = v).card := by
      intro v
      rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (Prod.mk_left_injective v)]
      congr 1; ext ⟨a, b⟩
      simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.mk.injEq, Finset.coe_filter,
        Set.mem_toFinset]
      constructor
      · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨hx, rfl⟩
      · rintro ⟨hx, rfl⟩; exact ⟨a, hx, rfl, rfl⟩
    simp only [e]
    rw [← Finset.card_biUnion, Set.ncard_eq_toFinset_card']
    · exact Finset.card_le_card (by intro c; simp only [Finset.mem_biUnion, Finset.mem_filter]; rintro ⟨_, _, h, _⟩; exact h)
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro c hc hc'
      exact hab ((Finset.mem_filter.1 hc).2.symm.trans (Finset.mem_filter.1 hc').2)
  calc Y.card * m = ∑ v ∈ Y, m := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ Y, ({u | (u, v) ∈ M}.ncard : ℝ) := Finset.sum_le_sum h
    _ ≤ M.ncard := by exact_mod_cast h1

/-- Double counting by rows. -/
theorem count_rows (M : Set (U × V)) (X : Finset U) (m : ℝ)
    (h : ∀ u ∈ X, m ≤ ({v | (u, v) ∈ M}.ncard : ℝ)) : X.card * m ≤ M.ncard := by
  have := count_cols (Prod.swap '' M) X m (fun u hu => (h u hu).trans_eq (by
    congr 2; ext v; simp))
  rwa [Set.ncard_image_of_injective _ Prod.swap_injective] at this

end Count

theorem mem_rect {U V : Type} {A : Finset U} {B : Finset V} {u : U} {v : V} :
    (u, v) ∈ rect A B ↔ u ∈ A ∧ v ∈ B := Iff.rfl

theorem perm_mem {V : Type} {S : Finset V} {σ : Equiv.Perm V} (hσ : ∀ v, v ∉ S → σ v = v) (v : V) :
    σ v ∈ S ↔ v ∈ S := by
  by_cases hv : v ∈ S
  · refine ⟨fun _ => hv, fun _ => ?_⟩
    by_contra h
    have := hσ _ h
    exact h (by rw [σ.injective this]; exact hv)
  · rw [hσ v hv]

theorem perm_symm_fix {V : Type} {S : Finset V} {σ : Equiv.Perm V} (hσ : ∀ v, v ∉ S → σ v = v) :
    ∀ v, v ∉ S → σ.symm v = v := fun v hv => by rw [Equiv.symm_apply_eq, hσ v hv]

theorem perm_inv {V : Type} [DecidableEq V] {S X : Finset V} {σ : Equiv.Perm V}
    (hσ : ∀ v, v ∉ S → σ v = v) (h : S ⊆ X ∨ Disjoint S X) (v : V) : σ v ∈ X ↔ v ∈ X := by
  rcases h with h | h
  · exact perm_mem (fun w hw => hσ w fun hw' => hw (h hw')) v
  · constructor
    · intro h1
      have := hσ _ (fun h2 => (Finset.disjoint_left.1 h h2) h1)
      rw [σ.injective this] at h1; exact h1
    · intro h1
      rwa [hσ v fun h2 => (Finset.disjoint_left.1 h h2) h1]

theorem bmap_rect {U V : Type} {X : Finset U} {Y : Finset V} {σ : Equiv.Perm U}
    {τ : Equiv.Perm V} (hσ : ∀ u, σ u ∈ X ↔ u ∈ X) (hτ : ∀ v, τ v ∈ Y ↔ v ∈ Y) :
    bmap σ τ (rect X Y) = rect X Y := by
  ext ⟨u, v⟩
  rw [mem_bmap, mem_rect, mem_rect, ← hσ, ← hτ]; simp

/-- Numerical facts in the regime `(q+1)/6 ≤ T ≤ δ p √q`. -/
structure Regime (p q T a b sq δ : ℝ) : Prop where
  hp : 0 < p
  hq : 0 < q
  hT : 0 < T
  hs : 0 < sq
  ha : 0 < a
  hb : 0 < b
  hqq : sq * sq = q
  hpq : p ≤ q
  s_le : sq ≤ 6 * δ * p
  one_le : 1 ≤ 6 * δ * sq
  le_a : p ≤ a * sq
  a_le : a * sq ≤ 2 * p
  le_b : sq ≤ b
  b_le : b ≤ 2 * sq
  T_le : T ≤ δ * (p * sq)

theorem regime {p q : ℕ} {δ : ℝ} {g : Set (Fin p × Fin q) → Bool} (hδ : 0 < δ) (hδ1 : 6 * δ ≤ 1)
    (h : IsLowCostBip δ g) (hR : q + 1 ≤ 6 * R g) :
    Regime p q (R g) (blockHeight p q) (blockWidth q) (Real.sqrt q) δ := by
  have hR' : (q : ℝ) + 1 ≤ 6 * R g := by exact_mod_cast hR
  have hc := h.cost
  have hqn : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hpn : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hsn := Real.sqrt_nonneg (q : ℝ)
  have hT : (0 : ℝ) < R g := by linarith
  have hpos : 0 < (p : ℝ) * Real.sqrt q := by
    by_contra hn
    have : δ * (p * Real.sqrt q) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδ.le (not_lt.1 hn)
    linarith
  have hp : (0 : ℝ) < p := lt_of_le_of_ne hpn fun h0 => by rw [← h0] at hpos; simp at hpos
  have hs : 0 < Real.sqrt (q : ℝ) := lt_of_le_of_ne hsn fun h0 => by rw [← h0] at hpos; simp at hpos
  have hqq := Real.mul_self_sqrt hqn
  have hpq : (p : ℝ) ≤ q := by exact_mod_cast h.le
  set sq := Real.sqrt (q : ℝ)
  have hq : (0 : ℝ) < q := hqq ▸ mul_pos hs hs
  have s_le : sq ≤ 6 * δ * p := by
    have : sq * sq ≤ (6 * δ * p) * sq := by rw [hqq]; nlinarith
    exact le_of_mul_le_mul_right this hs
  have one_le : 1 ≤ 6 * δ * sq := by
    have : 1 * sq ≤ (6 * δ * sq) * sq := by
      rw [one_mul, mul_assoc, hqq]
      exact s_le.trans (by gcongr)
    exact le_of_mul_le_mul_right this hs
  have hps : 1 ≤ (p : ℝ) / sq := by
    rw [le_div_iff₀ hs, one_mul]
    exact s_le.trans (by nlinarith)
  have h1s : 1 ≤ sq := one_le.trans (by nlinarith)
  have ha1 : (p : ℝ) / sq ≤ blockHeight p q := Nat.le_ceil _
  have ha2 : (blockHeight p q : ℝ) < p / sq + 1 := Nat.ceil_lt_add_one (by positivity)
  have hb1 : sq ≤ blockWidth q := Nat.le_ceil _
  have hb2 : (blockWidth q : ℝ) < sq + 1 := Nat.ceil_lt_add_one hsn
  refine ⟨hp, hq, hT, hs, by linarith, by linarith, hqq, hpq, s_le, one_le, ?_, ?_, hb1, by linarith, hc⟩
  · rwa [div_le_iff₀ hs] at ha1
  · have : (blockHeight p q : ℝ) ≤ 2 * (p / sq) := by linarith
    calc (blockHeight p q : ℝ) * sq ≤ 2 * (p / sq) * sq := by gcongr
      _ = 2 * p := by field_simp

end RandAKR.Aux

namespace RandAKR.Aux
open RandAKR

section Eq2
variable {U V : Type} [Fintype U] [Fintype V]

theorem eq2_cols {g : Set (U × V) → Bool} (hmono : Monotone g)
    {ρ : Restriction (Set (U × V))} {A A' : Finset U} {B B' : Finset V}
    (hρ : IsSymmetric g ρ A B) (s : Bool) (hA' : A' ⊆ A) (hB' : B' ⊆ B)
    {H : Set (U × V)} (hH : H ⊆ ρ.free) (hneg : ¬ ρ.Accepts g s H)
    (hinv : ∀ (σ : Equiv.Perm U) (τ : Equiv.Perm V),
      (∀ u, u ∉ A' → σ u = u) → (∀ v, v ∉ B' → τ v = v) → Prod.map σ τ '' H = H)
    {v : V} (hv : v ∈ B') {K : Finset U} (hK : K ⊆ A') (hacc : ρ.Accepts g s (H ∪ rect K {v})) :
    (A'.card : ℝ) - 3 * R g / B'.card < K.card := by
  classical
  obtain ⟨N, hHN, hN, hNn, hmin⟩ := exists_max_neg hH hneg
  have hcard := bminterm_card hmin
  have hpos : (0 : ℝ) < B'.card := by exact_mod_cast Finset.card_pos.2 ⟨v, hv⟩
  have key := count_cols (ρ.free \ N) B' ((A'.card : ℝ) - K.card + 1) ?_
  · have h1 : ((ρ.free \ N).ncard : ℝ) ≤ 3 * R g := by exact_mod_cast hcard
    have h2 : (A'.card : ℝ) - K.card + 1 ≤ 3 * R g / B'.card := by
      rw [le_div_iff₀ hpos, mul_comm]; exact key.trans h1
    linarith
  · intro v' hv'
    set T := A'.filter fun u => (u, v') ∈ N with hT
    have hlt : T.card < K.card := by
      by_contra hc
      push Not at hc
      obtain ⟨σ, hσ, hσK⟩ := exists_perm_into hK (Finset.filter_subset (fun u => (u, v') ∈ N) A') hc
      have hτ : ∀ w, w ∉ B' → Equiv.swap v v' w = w := fun w hw =>
        Equiv.swap_apply_of_ne_of_ne (fun h => hw (h ▸ hv)) (fun h => hw (h ▸ hv'))
      have h1 := (pres_both (RowsInterchangeable.mono' hρ.rows hA') (ColsInterchangeable.mono' hρ.cols hB') hσ hτ).accepts hacc
      refine hNn (accepts_mono hmono h1 ?_ hN)
      rw [show H ∪ rect K {v} = H ⊔ rect K {v} from rfl, map_sup]
      refine sup_le ?_ ?_
      · rw [bmap_apply, hinv σ _ hσ hτ]; exact hHN
      · rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        have hb : b = v := by simpa using hb
        subst hb
        have := (Finset.mem_filter.1 (hσK a ha)).2
        simpa using this
    have hc : A'.card ≤ T.card + {u | (u, v') ∈ ρ.free \ N}.ncard := by
      rw [← Finset.card_filter_add_card_filter_not (s := A') fun u => (u, v') ∈ N]
      refine Nat.add_le_add_left ?_ _
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      intro u hu
      have hu := Finset.mem_filter.1 hu
      exact ⟨by rw [hρ.free_eq]; exact ⟨hA' hu.1, hB' hv'⟩, hu.2⟩
    have h2 : (A'.card : ℝ) + 1 ≤ K.card + {u | (u, v') ∈ ρ.free \ N}.ncard := by
      exact_mod_cast (by omega : A'.card + 1 ≤ K.card + {u | (u, v') ∈ ρ.free \ N}.ncard)
    linarith

theorem eq2_rows {g : Set (U × V) → Bool} (hmono : Monotone g)
    {ρ : Restriction (Set (U × V))} {A A' : Finset U} {B B' : Finset V}
    (hρ : IsSymmetric g ρ A B) (s : Bool) (hA' : A' ⊆ A) (hB' : B' ⊆ B)
    {H : Set (U × V)} (hH : H ⊆ ρ.free) (hneg : ¬ ρ.Accepts g s H)
    (hinv : ∀ (σ : Equiv.Perm U) (τ : Equiv.Perm V),
      (∀ u, u ∉ A' → σ u = u) → (∀ v, v ∉ B' → τ v = v) → Prod.map σ τ '' H = H)
    {u : U} (hu : u ∈ A') {K : Finset V} (hK : K ⊆ B') (hacc : ρ.Accepts g s (H ∪ rect {u} K)) :
    (B'.card : ℝ) - 3 * R g / A'.card < K.card := by
  classical
  obtain ⟨N, hHN, hN, hNn, hmin⟩ := exists_max_neg hH hneg
  have hcard := bminterm_card hmin
  have hpos : (0 : ℝ) < A'.card := by exact_mod_cast Finset.card_pos.2 ⟨u, hu⟩
  have key := count_rows (ρ.free \ N) A' ((B'.card : ℝ) - K.card + 1) ?_
  · have h1 : ((ρ.free \ N).ncard : ℝ) ≤ 3 * R g := by exact_mod_cast hcard
    have h2 : (B'.card : ℝ) - K.card + 1 ≤ 3 * R g / A'.card := by
      rw [le_div_iff₀ hpos, mul_comm]; exact key.trans h1
    linarith
  · intro u' hu'
    set T := B'.filter fun v => (u', v) ∈ N with hT
    have hlt : T.card < K.card := by
      by_contra hc
      push Not at hc
      obtain ⟨τ, hτ, hτK⟩ := exists_perm_into hK (Finset.filter_subset (fun v => (u', v) ∈ N) B') hc
      have hσ : ∀ w, w ∉ A' → Equiv.swap u u' w = w := fun w hw =>
        Equiv.swap_apply_of_ne_of_ne (fun h => hw (h ▸ hu)) (fun h => hw (h ▸ hu'))
      have h1 := (pres_both (RowsInterchangeable.mono' hρ.rows hA') (ColsInterchangeable.mono' hρ.cols hB') hσ hτ).accepts hacc
      refine hNn (accepts_mono hmono h1 ?_ hN)
      rw [show H ∪ rect {u} K = H ⊔ rect {u} K from rfl, map_sup]
      refine sup_le ?_ ?_
      · rw [bmap_apply, hinv _ τ hσ hτ]; exact hHN
      · rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        have ha : a = u := by simpa using ha
        subst ha
        have := (Finset.mem_filter.1 (hτK b hb)).2
        simpa using this
    have hc : B'.card ≤ T.card + {v | (u', v) ∈ ρ.free \ N}.ncard := by
      rw [← Finset.card_filter_add_card_filter_not (s := B') fun v => (u', v) ∈ N]
      refine Nat.add_le_add_left ?_ _
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      intro v hv
      have hv := Finset.mem_filter.1 hv
      exact ⟨by rw [hρ.free_eq]; exact ⟨hA' hu', hB' hv.1⟩, hv.2⟩
    have h2 : (B'.card : ℝ) + 1 ≤ K.card + {v | (u', v) ∈ ρ.free \ N}.ncard := by
      exact_mod_cast (by omega : B'.card + 1 ≤ K.card + {v | (u', v) ∈ ρ.free \ N}.ncard)
    linarith

end Eq2

section Eq1
variable {U V : Type} [Fintype U] [Fintype V]

theorem cols_symm {g : Set (U × V) → Bool} (hprop : IsBipartiteProperty g) {J J' : Finset V}
    (h : J.card = J'.card) : g {c | c.2 ∈ J} = g {c | c.2 ∈ J'} := by
  classical
  obtain ⟨τ, -, hτ⟩ := exists_perm_into (Finset.subset_univ J) (Finset.subset_univ J') h.le
  have hJ' : J.image τ = J' := Finset.eq_of_subset_of_card_le
    (fun x hx => by obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx; exact hτ a ha)
    (by rw [Finset.card_image_of_injective _ τ.injective, h])
  rw [← hprop 1 τ]
  congr 1; ext ⟨u, v⟩
  rw [← bmap_apply, mem_bmap, ← hJ']
  simp only [Set.mem_ofPred_eq, Finset.mem_image]
  exact ⟨fun h => ⟨_, h, by simp⟩, fun ⟨a, ha, h⟩ => by rw [← h]; simpa using ha⟩

theorem eq1_bound {g : Set (U × V) → Bool}
    (hprop : IsBipartiteProperty g) (hmono : Monotone g) (hnt : IsNontrivial g) {j : ℕ}
    (hj : IsLeast {k | ∃ J : Finset V, J.card = k ∧ g {c | c.2 ∈ J} = true} j) :
    1 ≤ j ∧ j ≤ Fintype.card V ∧ j ≤ 3 * R g ∧ Fintype.card V - j + 1 ≤ 3 * R g := by
  classical
  obtain ⟨⟨J, hJ, hgJ⟩, hleast⟩ := hj
  have hj1 : 1 ≤ j := by
    by_contra h0
    have : J = ∅ := by rw [← Finset.card_eq_zero]; omega
    subst this
    obtain ⟨-, X, hX⟩ := hnt
    have := hmono (a := {c : U × V | c.2 ∈ (∅ : Finset V)}) (b := X) (by intro c hc; simp at hc)
    rw [hgJ, hX] at this; exact absurd this (by decide)
  have hjV : j ≤ Fintype.card V := hJ ▸ Finset.card_le_univ J
  have hfew : ∀ J' : Finset V, J'.card < j → g {c | c.2 ∈ J'} = false := by
    intro J' h'
    by_contra hc
    exact absurd (hleast ⟨J', rfl, by simpa using hc⟩) (not_le.2 h')
  refine ⟨hj1, hjV, ?_, ?_⟩
  · obtain ⟨P, hPJ, hP⟩ := (Set.toFinite {X | g X = true}).exists_le_minimal hgJ
    have h1 := minterm_card le_rfl (h := g) hP
    refine le_trans ?_ h1
    have := count_cols P J 1 ?_
    · rw [mul_one, hJ] at this; exact_mod_cast this
    · intro v hv
      by_contra hc
      have h0 : {u | (u, v) ∈ P}.ncard = 0 := by
        have : ({u | (u, v) ∈ P}.ncard : ℝ) < 1 := not_le.1 hc
        have : {u | (u, v) ∈ P}.ncard < 1 := by exact_mod_cast this
        omega
      rw [Set.ncard_eq_zero (Set.toFinite _)] at h0
      have h2 := hfew (J.erase v) (by rw [Finset.card_erase_of_mem hv]; omega)
      have h3 := hmono (a := P) (b := {c | c.2 ∈ J.erase v}) (by
        rintro ⟨u, w⟩ hc2
        refine Finset.mem_erase.2 ⟨?_, hPJ hc2⟩
        rintro rfl
        exact (Set.eq_empty_iff_forall_notMem.1 h0 u) hc2)
      rw [hP.prop, h2] at h3; exact absurd h3 (by decide)
  · obtain ⟨J', hJ'J, hJ'⟩ := Finset.exists_subset_card_eq (s := J) (n := j - 1) (by omega)
    obtain ⟨N, hN, hNm⟩ := (Set.toFinite {X | g X = false}).exists_le_maximal (hfew J' (by omega))
    have hM : Minimal (fun X => dual g X = true) Nᶜ := by
      have hg0 : g N = false := hNm.prop
      refine ⟨by simp [dual, compl_compl, hg0], fun Y hY hYN => ?_⟩
      have h1 : g Yᶜ = false := by simpa [dual] using hY
      have h2 := hNm.le_of_ge h1 (by
        have := compl_le_compl hYN
        rwa [compl_compl] at this)
      have := compl_le_compl h2
      rwa [compl_compl] at this
    have h1 := minterm_card (R_dual g).le hM
    refine le_trans ?_ h1
    have := count_cols Nᶜ (Finset.univ \ J') 1 ?_
    · have e : (Finset.univ \ J').card = Fintype.card V - j + 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
      rw [mul_one, e] at this; exact_mod_cast this
    · intro v hv
      by_contra hc
      have h0 : {u | (u, v) ∈ Nᶜ}.ncard = 0 := by
        have : ({u | (u, v) ∈ Nᶜ}.ncard : ℝ) < 1 := not_le.1 hc
        have : {u | (u, v) ∈ Nᶜ}.ncard < 1 := by exact_mod_cast this
        omega
      rw [Set.ncard_eq_zero (Set.toFinite _)] at h0
      have hv' : v ∉ J' := (Finset.mem_sdiff.1 hv).2
      have h2 : g {c : U × V | c.2 ∈ insert v J'} = true := by
        rw [← hgJ]; apply cols_symm hprop
        rw [Finset.card_insert_of_notMem hv']; omega
      have h3 := hmono (a := {c : U × V | c.2 ∈ insert v J'}) (b := N) (by
        rintro ⟨u, w⟩ hc
        rcases Finset.mem_insert.1 hc with h | h
        · simp only at h; subst h
          by_contra hn
          exact (Set.eq_empty_iff_forall_notMem.1 h0 u) hn
        · exact hN h)
      rw [h2, show g N = false from hNm.prop] at h3; exact absurd h3 (by decide)

/-- `(q+1)/6 ≤ R(g)`: equation (1) without reference to the threshold. -/
theorem q_le_R {g : Set (U × V) → Bool}
    (hprop : IsBipartiteProperty g) (hmono : Monotone g) (hnt : IsNontrivial g) :
    Fintype.card V + 1 ≤ 6 * R g := by
  classical
  have hne : {k | ∃ J : Finset V, J.card = k ∧ g {c | c.2 ∈ J} = true}.Nonempty := by
    obtain ⟨⟨X, hX⟩, -⟩ := hnt
    refine ⟨_, Finset.univ, rfl, ?_⟩
    have := hmono (a := X) (b := {c : U × V | c.2 ∈ (Finset.univ : Finset V)}) (by intro c _; simp)
    rw [hX] at this; exact le_antisymm (Bool.le_true _) this
  obtain ⟨h1, h2, h3, h4⟩ := eq1_bound hprop hmono hnt (isLeast_csInf hne)
  omega

end Eq1
end RandAKR.Aux

open RandAKR

theorem solution {p q : ℕ} (g : Set (Fin p × Fin q) → Bool)
    (hprop : IsBipartiteProperty g) (hmono : Monotone g)
    (ρ : Restriction (Set (Fin p × Fin q))) (A : Finset (Fin p)) (B : Finset (Fin q))
    (hρ : IsSymmetric g ρ A B) (s : Bool)
    (A' : Finset (Fin p)) (hA' : A' ⊆ A) (B' : Finset (Fin q)) (hB' : B' ⊆ B)
    (H : Set (Fin p × Fin q)) (hH : H ⊆ ρ.free) (hneg : ¬ ρ.Accepts g s H)
    (hempty : Disjoint H (rect A' B'))
    (hinv : ∀ (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)),
      (∀ u, u ∉ A' → σ u = u) → (∀ v, v ∉ B' → τ v = v) → Prod.map σ τ '' H = H) :
    (∀ v ∈ B', ∀ K ⊆ A', ρ.Accepts g s (H ∪ rect K {v}) →
      (A'.card : ℝ) - 3 * R g / B'.card < K.card) ∧
    ∀ u ∈ A', ∀ K ⊆ B', ρ.Accepts g s (H ∪ rect {u} K) →
      (B'.card : ℝ) - 3 * R g / A'.card < K.card := by
  exact ⟨fun v hv K hK h => Aux.eq2_cols hmono hρ s hA' hB' hH hneg hinv hv hK h,
    fun u hu K hK h => Aux.eq2_rows hmono hρ s hA' hB' hH hneg hinv hu hK h⟩
