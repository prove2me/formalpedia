-- Prove2me | solution 1 for AHU.Automata.theorem_9_2
-- status  : ACCEPTED   (prove)
-- author  : @Zehao Jin
-- created : 2026-12-08T19:11:44.455461+00:00
-- url     : https://prove2.me/submissions/4420ea7b-e9f7-46c8-8e13-5800cf3b1163

import Mathlib
import Definitions.hex_b3.hex_d1.Def_AHU_Automata_Regex
import Definitions.hex_15.hex_f7.Def_AHU_Automata_NDFA

/-!
# Thompson's construction (Aho–Hopcroft–Ullman 1974, Theorem 9.2)

For every regular expression `α` we build, by structural recursion on `α`, an NDFA with a single
final state `s_f`, no transitions out of `s_f`, at most `2|α|` states and out-degree at most `2`
at every state, accepting exactly `α.matches'`.

State types: `Bool` for `∅`, `ε`, `a`; `(S₁ ⊕ S₂) ⊕ Bool` for `p + q`; `S₁ ⊕ S₂` for `p q`;
`S₁ ⊕ Bool` for `p*`.  Correctness is proved through an explicit path relation `Path`
equivalent to the book's `⊢*` (`language_eq`).
-/

namespace AHUThm92Aux

open AHU.Automata Computability

variable {I : Type}

/-- Paths: `Path M s u r` means that `M` can go from `s` to `r` while reading `u`. -/
inductive Path {S : Type} (M : NDFA I S) : S → List I → S → Prop
  | refl (s : S) : Path M s [] s
  | eps {s t : S} {u : List I} {r : S} : t ∈ M.δ s none → Path M t u r → Path M s u r
  | sym {s t : S} {a : I} {u : List I} {r : S} :
      t ∈ M.δ s (some a) → Path M t u r → Path M s (a :: u) r

section Paths

variable {S : Type} {M : NDFA I S}

theorem Path.trans {s t r : S} {u v : List I} (h1 : Path M s u t) (h2 : Path M t v r) :
    Path M s (u ++ v) r := by
  induction h1 with
  | refl => simpa using h2
  | eps h _ ih => exact .eps h (ih h2)
  | sym h _ ih => exact .sym h (ih h2)

theorem reaches_of_path {s t : S} {u : List I} (h : Path M s u t) (w' : List I) :
    M.Reaches (s, u ++ w') (t, w') := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | eps h _ ih => exact Relation.ReflTransGen.head (Or.inl ⟨h, rfl⟩) ih
  | sym h _ ih => exact Relation.ReflTransGen.head (Or.inr ⟨_, h, rfl⟩) ih

theorem path_of_reaches {p : S × List I} {t : S} {w' : List I}
    (h : M.Reaches p (t, w')) : ∃ u, p.2 = u ++ w' ∧ Path M p.1 u t := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], rfl, .refl t⟩
  | @head p q hmove _ ih =>
    obtain ⟨u, hu, hp⟩ := ih
    obtain ⟨s, w⟩ := p
    obtain ⟨s', w''⟩ := q
    simp only at hu hp ⊢
    rcases hmove with ⟨hs, rfl⟩ | ⟨a, hs, rfl⟩
    · exact ⟨u, hu, .eps hs hp⟩
    · exact ⟨a :: u, by simp [hu], .sym hs hp⟩

theorem language_eq {f : S} (hF : M.F = {f}) :
    M.language = {w | Path M M.s₀ w f} := by
  ext w
  simp only [NDFA.language, hF, Set.mem_singleton_iff, exists_eq_left]
  constructor
  · intro h
    obtain ⟨u, hu, hp⟩ := path_of_reaches h
    simp only [List.append_nil] at hu
    exact hu ▸ hp
  · intro h
    have := reaches_of_path h []
    simp only [List.append_nil] at this
    exact this

theorem Path.of_noOut {s r : S} {u : List I} (h : Path M s u r) (hs : ∀ a, M.δ s a = ∅) :
    u = [] ∧ r = s := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | eps ht _ => simp [hs] at ht
  | sym ht _ => simp [hs] at ht

theorem Path.out {s r : S} {u : List I} (h : Path M s u r) (hne : s ≠ r) (T : Set S)
    (hT : ∀ a t, t ∈ M.δ s a → a = none ∧ t ∈ T) : ∃ t ∈ T, Path M t u r := by
  cases h with
  | refl => exact absurd rfl hne
  | eps ht hp => exact ⟨_, (hT _ _ ht).2, hp⟩
  | sym ht hp => exact absurd (hT _ _ ht).1 (by simp)

theorem Path.map {S₁ : Type} {M₁ : NDFA I S₁} (e : S₁ → S)
    (hemb : ∀ x a y, y ∈ M₁.δ x a → e y ∈ M.δ (e x) a) {x y : S₁} {u : List I}
    (h : Path M₁ x u y) : Path M (e x) u (e y) := by
  induction h with
  | refl => exact .refl _
  | eps h _ ih => exact .eps (hemb _ _ _ h) ih
  | sym h _ ih => exact .sym (hemb _ _ _ h) ih

theorem Path.exit {S₁ : Type} {M₁ : NDFA I S₁} (e : S₁ → S) (f₁ : S₁)
    (hback : ∀ x a t, t ∈ M.δ (e x) a → x = f₁ ∨ ∃ y, y ∈ M₁.δ x a ∧ t = e y)
    {x : S₁} {u : List I} {r : S} (h : Path M (e x) u r) :
    (∃ y, r = e y ∧ Path M₁ x u y) ∨
      ∃ v w, u = v ++ w ∧ Path M₁ x v f₁ ∧ Path M (e f₁) w r := by
  generalize hs : e x = s at h
  induction h generalizing x with
  | refl s => exact Or.inl ⟨x, hs.symm, .refl x⟩
  | eps ht hp ih =>
    subst hs
    rcases hback _ _ _ ht with rfl | ⟨y, hy, rfl⟩
    · exact Or.inr ⟨[], _, rfl, .refl _, .eps ht hp⟩
    · rcases ih rfl with ⟨z, rfl, hz⟩ | ⟨v, w, rfl, hv, hw⟩
      · exact Or.inl ⟨z, rfl, .eps hy hz⟩
      · exact Or.inr ⟨v, w, rfl, .eps hy hv, hw⟩
  | sym ht hp ih =>
    subst hs
    rcases hback _ _ _ ht with rfl | ⟨y, hy, rfl⟩
    · exact Or.inr ⟨[], _, rfl, .refl _, .sym ht hp⟩
    · rcases ih rfl with ⟨z, rfl, hz⟩ | ⟨v, w, rfl, hv, hw⟩
      · exact Or.inl ⟨z, rfl, .sym hy hz⟩
      · exact Or.inr ⟨_ :: v, w, rfl, .sym hy hv, hw⟩

end Paths

/-! ### The gadget used to attach outgoing ε-edges to the final state of a component -/

section Lift

variable {S₁ S : Type}

open Classical in
/-- Transitions of a copy (via `e`) of `M₁` inside a bigger automaton, where the final state `f₁`
of `M₁` additionally gets ε-edges to the states in `T`. -/
noncomputable def lift (M₁ : NDFA I S₁) (f₁ : S₁) (e : S₁ → S) (T : Set S) (x : S₁)
    (a : Option I) : Set S :=
  if x = f₁ then (if a = none then T else ∅) else e '' M₁.δ x a

variable {M₁ : NDFA I S₁} {f₁ : S₁} {e : S₁ → S} {T : Set S}

theorem lift_back {x : S₁} {a : Option I} {t : S} (h : t ∈ lift M₁ f₁ e T x a) :
    x = f₁ ∨ ∃ y, y ∈ M₁.δ x a ∧ t = e y := by
  unfold lift at h
  by_cases hx : x = f₁
  · exact Or.inl hx
  · rw [if_neg hx] at h
    obtain ⟨y, hy, rfl⟩ := h
    exact Or.inr ⟨y, hy, rfl⟩

theorem lift_emb (hf : ∀ a, M₁.δ f₁ a = ∅) {x y : S₁} {a : Option I} (hy : y ∈ M₁.δ x a) :
    e y ∈ lift M₁ f₁ e T x a := by
  unfold lift
  by_cases hx : x = f₁
  · subst hx; simp [hf] at hy
  · rw [if_neg hx]; exact ⟨y, hy, rfl⟩

theorem lift_final {a : Option I} {t : S} (h : t ∈ lift M₁ f₁ e T f₁ a) : a = none ∧ t ∈ T := by
  unfold lift at h
  rw [if_pos rfl] at h
  split_ifs at h with ha
  · exact ⟨ha, h⟩
  · simp at h

theorem lift_final_mem {t : S} (h : t ∈ T) : t ∈ lift M₁ f₁ e T f₁ none := by
  unfold lift
  simp [h]

theorem lift_deg [Fintype I] (he : Function.Injective e) (hT : T.encard ≤ 2) {x : S₁}
    (hd : ∑ a : Option I, (M₁.δ x a).encard ≤ 2) :
    ∑ a : Option I, (lift M₁ f₁ e T x a).encard ≤ 2 := by
  unfold lift
  by_cases hx : x = f₁
  · simp only [if_pos hx]
    rw [Fintype.sum_option]
    simp [hT]
  · simp only [if_neg hx]
    simpa [he.encard_image] using hd

end Lift

theorem kstar_append {L : Language I} {u w : List I} (hu : u ∈ L) (hw : w ∈ L∗) :
    u ++ w ∈ L∗ := by
  rw [Language.mem_kstar] at hw ⊢
  obtain ⟨l, rfl, hl⟩ := hw
  refine ⟨u :: l, by simp, ?_⟩
  intro y hy
  rcases List.mem_cons.1 hy with rfl | hy
  · exact hu
  · exact hl y hy

/-! ### Base automata -/

/-- Automaton for `∅`. -/
def zeroM : NDFA I Bool := ⟨fun _ _ => ∅, false, {true}⟩

open Classical in
/-- Automaton for `ε`. -/
noncomputable def epsM : NDFA I Bool :=
  ⟨fun s a => if s = false ∧ a = none then {true} else ∅, false, {true}⟩

open Classical in
/-- Automaton for a letter `c`. -/
noncomputable def charM (c : I) : NDFA I Bool :=
  ⟨fun s a => if s = false ∧ a = some c then {true} else ∅, false, {true}⟩

theorem zero_lang (w : List I) : ¬ Path zeroM false w true := by
  intro h
  have := (h.of_noOut (fun _ => rfl)).2
  simp at this

theorem eps_lang (w : List I) : Path epsM false w true ↔ w = [] := by
  constructor
  · intro h
    obtain ⟨t, ht, hp⟩ := h.out (by simp) {true} (by
      intro a t ht
      cases a <;> simp_all [epsM])
    rw [Set.mem_singleton_iff] at ht
    subst ht
    exact (hp.of_noOut (fun a => by simp [epsM])).1
  · rintro rfl
    exact .eps (t := true) (by simp [epsM]) (.refl _)

theorem char_lang (c : I) (w : List I) : Path (charM c) false w true ↔ w = [c] := by
  constructor
  · intro h
    cases h with
    | eps ht hp => simp [charM] at ht
    | @sym _ t a u _ ht hp =>
      simp only [charM, true_and, Option.some.injEq] at ht
      split_ifs at ht with hac
      · rw [Set.mem_singleton_iff] at ht
        obtain ⟨-, hac⟩ := hac
        cases hac
        subst ht
        rw [(hp.of_noOut (fun a => by simp [charM])).1]
      · simp at ht
  · rintro rfl
    exact .sym (t := true) (by simp [charM]) (.refl _)

/-! ### Union -/

section Plus

variable {S₁ S₂ : Type}

/-- Thompson automaton for `p + q`. -/
noncomputable def plusM (M₁ : NDFA I S₁) (f₁ : S₁) (M₂ : NDFA I S₂) (f₂ : S₂) :
    NDFA I ((S₁ ⊕ S₂) ⊕ Bool) where
  δ := fun s a => match s, a with
    | .inr false, none => {.inl (.inl M₁.s₀), .inl (.inr M₂.s₀)}
    | .inr _, _ => ∅
    | .inl (.inl x), a => lift M₁ f₁ (fun y => .inl (.inl y)) {.inr true} x a
    | .inl (.inr x), a => lift M₂ f₂ (fun y => .inl (.inr y)) {.inr true} x a
  s₀ := .inr false
  F := {.inr true}

variable (M₁ : NDFA I S₁) (f₁ : S₁) (M₂ : NDFA I S₂) (f₂ : S₂)

theorem plusM_final (a : Option I) : (plusM M₁ f₁ M₂ f₂).δ (.inr true) a = ∅ := by
  cases a <;> rfl

theorem plus_lang (hf₁ : ∀ a, M₁.δ f₁ a = ∅) (hf₂ : ∀ a, M₂.δ f₂ a = ∅) (w : List I) :
    Path (plusM M₁ f₁ M₂ f₂) (.inr false) w (.inr true) ↔
      Path M₁ M₁.s₀ w f₁ ∨ Path M₂ M₂.s₀ w f₂ := by
  constructor
  · intro h
    obtain ⟨t, ht, hp⟩ := h.out (by simp) {.inl (.inl M₁.s₀), .inl (.inr M₂.s₀)} (by
      intro a t ht
      cases a with
      | none => exact ⟨rfl, ht⟩
      | some a => exact absurd ht (by simp [plusM]))
    rcases ht with rfl | ht
    · left
      rcases Path.exit (M₁ := M₁) (fun y => (Sum.inl (Sum.inl y) : (S₁ ⊕ S₂) ⊕ Bool)) f₁
          (fun x a t h => lift_back h) hp with ⟨y, hy, _⟩ | ⟨v, w', rfl, hv, hw⟩
      · simp at hy
      · obtain ⟨t, ht, hp'⟩ := hw.out (by simp) {.inr true} (fun a t h => lift_final (M₁ := M₁)
          (e := fun y => (Sum.inl (Sum.inl y) : (S₁ ⊕ S₂) ⊕ Bool)) (T := {.inr true}) h)
        rw [Set.mem_singleton_iff] at ht
        subst ht
        obtain ⟨rfl, -⟩ := hp'.of_noOut (plusM_final M₁ f₁ M₂ f₂)
        simpa using hv
    · rw [Set.mem_singleton_iff] at ht
      subst ht
      right
      rcases Path.exit (M₁ := M₂) (fun y => (Sum.inl (Sum.inr y) : (S₁ ⊕ S₂) ⊕ Bool)) f₂
          (fun x a t h => lift_back h) hp with ⟨y, hy, _⟩ | ⟨v, w', rfl, hv, hw⟩
      · simp at hy
      · obtain ⟨t, ht, hp'⟩ := hw.out (by simp) {.inr true} (fun a t h => lift_final (M₁ := M₂)
          (e := fun y => (Sum.inl (Sum.inr y) : (S₁ ⊕ S₂) ⊕ Bool)) (T := {.inr true}) h)
        rw [Set.mem_singleton_iff] at ht
        subst ht
        obtain ⟨rfl, -⟩ := hp'.of_noOut (plusM_final M₁ f₁ M₂ f₂)
        simpa using hv
  · rintro (h | h)
    · refine .eps (t := .inl (.inl M₁.s₀)) (by simp [plusM]) ?_
      have := (h.map (M := plusM M₁ f₁ M₂ f₂) (fun y => .inl (.inl y))
        (fun x a y hy => lift_emb hf₁ hy)).trans
        (Path.eps (t := .inr true) (lift_final_mem rfl) (.refl _))
      simpa using this
    · refine .eps (t := .inl (.inr M₂.s₀)) (by simp [plusM]) ?_
      have := (h.map (M := plusM M₁ f₁ M₂ f₂) (fun y => .inl (.inr y))
        (fun x a y hy => lift_emb hf₂ hy)).trans
        (Path.eps (t := .inr true) (lift_final_mem rfl) (.refl _))
      simpa using this

theorem plus_deg [Fintype I] (hd₁ : ∀ s, ∑ a : Option I, (M₁.δ s a).encard ≤ 2)
    (hd₂ : ∀ s, ∑ a : Option I, (M₂.δ s a).encard ≤ 2) (s : (S₁ ⊕ S₂) ⊕ Bool) :
    ∑ a : Option I, ((plusM M₁ f₁ M₂ f₂).δ s a).encard ≤ 2 := by
  rcases s with (x | x) | b
  · exact lift_deg (fun _ _ h => by simpa using h) (by simp) (hd₁ x)
  · exact lift_deg (fun _ _ h => by simpa using h) (by simp) (hd₂ x)
  · cases b
    · rw [Fintype.sum_option]
      simp only [plusM]
      simp [Set.encard_pair]
    · simp [plusM_final]

end Plus

/-! ### Concatenation -/

section Comp

variable {S₁ S₂ : Type}

/-- Thompson automaton for `p q`. -/
noncomputable def compM (M₁ : NDFA I S₁) (f₁ : S₁) (M₂ : NDFA I S₂) (f₂ : S₂) :
    NDFA I (S₁ ⊕ S₂) where
  δ := fun s a => match s with
    | .inl x => lift M₁ f₁ Sum.inl {.inr M₂.s₀} x a
    | .inr x => Sum.inr '' M₂.δ x a
  s₀ := .inl M₁.s₀
  F := {.inr f₂}

variable (M₁ : NDFA I S₁) (f₁ : S₁) (M₂ : NDFA I S₂) (f₂ : S₂)

theorem compM_final (hf₂ : ∀ a, M₂.δ f₂ a = ∅) (a : Option I) :
    (compM M₁ f₁ M₂ f₂).δ (.inr f₂) a = ∅ := by
  simp [compM, hf₂]

theorem comp_lang (hf₁ : ∀ a, M₁.δ f₁ a = ∅) (hf₂ : ∀ a, M₂.δ f₂ a = ∅) (w : List I) :
    Path (compM M₁ f₁ M₂ f₂) (.inl M₁.s₀) w (.inr f₂) ↔
      ∃ u, Path M₁ M₁.s₀ u f₁ ∧ ∃ v, Path M₂ M₂.s₀ v f₂ ∧ u ++ v = w := by
  constructor
  · intro h
    rcases Path.exit (M₁ := M₁) Sum.inl f₁ (fun x a t h => lift_back h) h with
      ⟨y, hy, _⟩ | ⟨u, w', rfl, hu, hw⟩
    · simp at hy
    obtain ⟨t, ht, hp⟩ := hw.out (by simp) {.inr M₂.s₀} (fun a t h => lift_final (M₁ := M₁)
      (e := (Sum.inl : S₁ → S₁ ⊕ S₂)) (T := {.inr M₂.s₀}) h)
    rw [Set.mem_singleton_iff] at ht
    subst ht
    refine ⟨u, hu, ?_⟩
    rcases Path.exit (M₁ := M₂) (M := compM M₁ f₁ M₂ f₂) Sum.inr f₂ (fun x a t h => by
        obtain ⟨y, hy, rfl⟩ := h
        exact Or.inr ⟨y, hy, rfl⟩) hp with ⟨y, hy, hp'⟩ | ⟨v, w'', rfl, hv, hw'⟩
    · cases hy
      exact ⟨w', hp', rfl⟩
    · obtain ⟨rfl, -⟩ := hw'.of_noOut (compM_final M₁ f₁ M₂ f₂ hf₂)
      exact ⟨v, hv, by simp⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    have h1 := hu.map (M := compM M₁ f₁ M₂ f₂) Sum.inl (fun x a y hy => lift_emb hf₁ hy)
    have h2 := hv.map (M := compM M₁ f₁ M₂ f₂) Sum.inr (fun x a y hy => ⟨y, hy, rfl⟩)
    exact h1.trans (.eps (t := .inr M₂.s₀) (lift_final_mem rfl) h2)

theorem comp_deg [Fintype I] (hd₁ : ∀ s, ∑ a : Option I, (M₁.δ s a).encard ≤ 2)
    (hd₂ : ∀ s, ∑ a : Option I, (M₂.δ s a).encard ≤ 2) (s : S₁ ⊕ S₂) :
    ∑ a : Option I, ((compM M₁ f₁ M₂ f₂).δ s a).encard ≤ 2 := by
  rcases s with x | x
  · exact lift_deg Sum.inl_injective (by simp) (hd₁ x)
  · simpa [compM, Sum.inr_injective.encard_image] using hd₂ x

end Comp

/-! ### Kleene star -/

section Star

variable {S₁ : Type}

/-- Thompson automaton for `p*`. -/
noncomputable def starM (M₁ : NDFA I S₁) (f₁ : S₁) : NDFA I (S₁ ⊕ Bool) where
  δ := fun s a => match s, a with
    | .inr false, none => {.inl M₁.s₀, .inr true}
    | .inr _, _ => ∅
    | .inl x, a => lift M₁ f₁ Sum.inl {.inl M₁.s₀, .inr true} x a
  s₀ := .inr false
  F := {.inr true}

variable (M₁ : NDFA I S₁) (f₁ : S₁)

/-- The language of a component, read from its start state to `f₁`. -/
def lang : Language I := {w | Path M₁ M₁.s₀ w f₁}

theorem starM_final (a : Option I) : (starM M₁ f₁).δ (.inr true) a = ∅ := by
  cases a <;> rfl

theorem star_inner {x : S₁} {u : List I} (h : Path (starM M₁ f₁) (.inl x) u (.inr true)) :
    ∃ v w, u = v ++ w ∧ Path M₁ x v f₁ ∧
      w ∈ (lang M₁ f₁)∗ := by
  generalize hs : (Sum.inl x : S₁ ⊕ Bool) = s at h
  generalize hr : (Sum.inr true : S₁ ⊕ Bool) = r at h
  induction h generalizing x with
  | refl => subst hs; cases hr
  | eps ht hp ih =>
    subst hs hr
    rcases lift_back ht with hx | ⟨y, hy, rfl⟩
    · subst x
      rcases (lift_final ht).2 with rfl | ht'
      · obtain ⟨v, w, rfl, hv, hw⟩ := ih rfl rfl
        exact ⟨[], _, rfl, .refl _, kstar_append hv hw⟩
      · rw [Set.mem_singleton_iff] at ht'
        subst ht'
        obtain ⟨rfl, -⟩ := hp.of_noOut (starM_final M₁ f₁)
        exact ⟨[], [], rfl, .refl _, ⟨[], rfl, by simp⟩⟩
    · obtain ⟨v, w, rfl, hv, hw⟩ := ih rfl rfl
      exact ⟨v, w, rfl, .eps hy hv, hw⟩
  | sym ht hp ih =>
    subst hs hr
    rcases lift_back ht with hx | ⟨y, hy, rfl⟩
    · subst x
      exact absurd (lift_final ht).1 (by simp)
    · obtain ⟨v, w, rfl, hv, hw⟩ := ih rfl rfl
      exact ⟨_ :: v, w, rfl, .sym hy hv, hw⟩

theorem star_tail (hf₁ : ∀ a, M₁.δ f₁ a = ∅) (l : List (List I))
    (hl : ∀ y ∈ l, Path M₁ M₁.s₀ y f₁) :
    Path (starM M₁ f₁) (.inl f₁) l.flatten (.inr true) := by
  induction l with
  | nil => exact .eps (t := .inr true) (lift_final_mem (by simp)) (.refl _)
  | cons y l ih =>
    refine .eps (t := .inl M₁.s₀) (lift_final_mem (by simp)) ?_
    rw [List.flatten_cons]
    exact ((hl y (by simp)).map (M := starM M₁ f₁) Sum.inl
      (fun x a y hy => lift_emb hf₁ hy)).trans (ih (fun z hz => hl z (by simp [hz])))

theorem star_lang (hf₁ : ∀ a, M₁.δ f₁ a = ∅) (w : List I) :
    Path (starM M₁ f₁) (.inr false) w (.inr true) ↔
      w ∈ (lang M₁ f₁)∗ := by
  constructor
  · intro h
    obtain ⟨t, ht, hp⟩ := h.out (by simp) {.inl M₁.s₀, .inr true} (by
      intro a t ht
      cases a with
      | none => exact ⟨rfl, ht⟩
      | some a => exact absurd ht (by simp [starM]))
    rcases ht with rfl | ht
    · obtain ⟨v, w, rfl, hv, hw⟩ := star_inner M₁ f₁ hp
      exact kstar_append hv hw
    · rw [Set.mem_singleton_iff] at ht
      subst ht
      obtain ⟨rfl, -⟩ := hp.of_noOut (starM_final M₁ f₁)
      exact ⟨[], rfl, by simp⟩
  · intro h
    obtain ⟨l, rfl, hl⟩ := Language.mem_kstar.1 h
    cases l with
    | nil => exact .eps (t := .inr true) (by simp [starM]) (.refl _)
    | cons y l =>
      refine .eps (t := .inl M₁.s₀) (by simp [starM]) ?_
      rw [List.flatten_cons]
      exact ((hl y (by simp)).map (M := starM M₁ f₁) Sum.inl
        (fun x a y hy => lift_emb hf₁ hy)).trans
        (star_tail M₁ f₁ hf₁ l (fun z hz => hl z (by simp [hz])))

theorem star_deg [Fintype I] (hd₁ : ∀ s, ∑ a : Option I, (M₁.δ s a).encard ≤ 2)
    (s : S₁ ⊕ Bool) :
    ∑ a : Option I, ((starM M₁ f₁).δ s a).encard ≤ 2 := by
  rcases s with x | b
  · exact lift_deg Sum.inl_injective (Set.encard_pair (by simp)).le (hd₁ x)
  · cases b
    · rw [Fintype.sum_option]
      simp only [starM]
      simp [Set.encard_pair]
    · simp [starM_final]

end Star

/-! ### Assembly -/

theorem main {I : Type} [Fintype I] (α : RegularExpression I) :
    ∃ (S : Type) (_ : Fintype S) (M : NDFA I S) (s_f : S),
      M.F = {s_f} ∧ M.language = α.matches' ∧
      Fintype.card S ≤ 2 * length α ∧
      (∀ a : Option I, M.δ s_f a = ∅) ∧
      ∀ s : S, ∑ a : Option I, (M.δ s a).encard ≤ 2 := by
  induction α with
  | zero =>
    refine ⟨Bool, inferInstance, zeroM, true, rfl, ?_, by simp [length], fun a => rfl,
      fun s => by simp [zeroM]⟩
    ext w
    rw [language_eq rfl]
    exact ⟨fun h => absurd h (zero_lang w), fun h => absurd h (by simp [RegularExpression.matches'])⟩
  | epsilon =>
    refine ⟨Bool, inferInstance, epsM, true, rfl, ?_, by simp [length], fun a => by simp [epsM],
      fun s => ?_⟩
    · ext w
      rw [language_eq rfl]
      exact (eps_lang w).trans (Language.mem_one w).symm
    · rw [Fintype.sum_option]
      cases s <;> simp [epsM]
  | char c =>
    refine ⟨Bool, inferInstance, charM c, true, rfl, ?_, by simp [length], fun a => by simp [charM],
      fun s => ?_⟩
    · ext w
      rw [language_eq rfl]
      exact (char_lang c w).trans Set.mem_singleton_iff.symm
    · classical
      cases s
      · calc ∑ a : Option I, ((charM c).δ false a).encard
            = ∑ a : Option I, if a = some c then (1 : ℕ∞) else 0 := by
              refine Finset.sum_congr rfl fun a _ => ?_
              by_cases ha : a = some c <;> simp [charM, ha]
          _ ≤ 2 := by simp
      · simp [charM]
  | plus p q ihp ihq =>
    obtain ⟨S₁, _, M₁, f₁, hF₁, hL₁, hc₁, hf₁, hd₁⟩ := ihp
    obtain ⟨S₂, _, M₂, f₂, hF₂, hL₂, hc₂, hf₂, hd₂⟩ := ihq
    refine ⟨_, inferInstance, plusM M₁ f₁ M₂ f₂, .inr true, rfl, ?_, ?_, plusM_final M₁ f₁ M₂ f₂,
      plus_deg M₁ f₁ M₂ f₂ hd₁ hd₂⟩
    · ext w
      rw [language_eq rfl, show (RegularExpression.plus p q).matches' = p.matches' + q.matches'
        from rfl, Language.mem_add, ← hL₁, ← hL₂, language_eq hF₁, language_eq hF₂]
      exact plus_lang M₁ f₁ M₂ f₂ hf₁ hf₂ w
    · simp only [Fintype.card_sum, Fintype.card_bool, length]
      omega
  | comp p q ihp ihq =>
    obtain ⟨S₁, _, M₁, f₁, hF₁, hL₁, hc₁, hf₁, hd₁⟩ := ihp
    obtain ⟨S₂, _, M₂, f₂, hF₂, hL₂, hc₂, hf₂, hd₂⟩ := ihq
    refine ⟨_, inferInstance, compM M₁ f₁ M₂ f₂, .inr f₂, rfl, ?_, ?_,
      compM_final M₁ f₁ M₂ f₂ hf₂, comp_deg M₁ f₁ M₂ f₂ hd₁ hd₂⟩
    · ext w
      rw [language_eq rfl, show (RegularExpression.comp p q).matches' = p.matches' * q.matches'
        from rfl, Language.mem_mul, ← hL₁, ← hL₂, language_eq hF₁, language_eq hF₂]
      exact comp_lang M₁ f₁ M₂ f₂ hf₁ hf₂ w
    · simp only [Fintype.card_sum, length]
      omega
  | star p ih =>
    obtain ⟨S₁, _, M₁, f₁, hF₁, hL₁, hc₁, hf₁, hd₁⟩ := ih
    refine ⟨_, inferInstance, starM M₁ f₁, .inr true, rfl, ?_, ?_, starM_final M₁ f₁,
      star_deg M₁ f₁ hd₁⟩
    · ext w
      rw [language_eq rfl, show (RegularExpression.star p).matches' = p.matches'∗ from rfl,
        ← hL₁, language_eq hF₁]
      exact star_lang M₁ f₁ hf₁ w
    · simp only [Fintype.card_sum, Fintype.card_bool, length]
      omega

end AHUThm92Aux

open AHU.Automata in
theorem solution {I : Type} [Fintype I] (α : RegularExpression I) :
    ∃ (S : Type) (_ : Fintype S) (M : NDFA I S) (s_f : S),
      M.F = {s_f} ∧ M.language = α.matches' ∧
      Fintype.card S ≤ 2 * length α ∧
      (∀ a : Option I, M.δ s_f a = ∅) ∧
      ∀ s : S, ∑ a : Option I, (M.δ s a).encard ≤ 2 :=
  AHUThm92Aux.main α
