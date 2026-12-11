-- Prove2me | solution 1 for RunIntersect.Facet.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @entmoot
-- created : 2026-12-11T02:03:02.224125+00:00
-- url     : https://prove2.me/submissions/7c28823a-eb12-4f37-8006-8bcf4443a8fd

import Mathlib
import Definitions.hex_2d.hex_28.Def_RunIntersect_Facet_Setting

namespace RunIntersect.Facet
namespace Sol

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {α : Type*} [DecidableEq α]

/-- A set `y` is covered by the earlier sets `A`: some member `z` of `A` contains every point
of `y` that lies in some member of `A`. -/
def Cond (A : List (Finset α)) (y : Finset α) : Prop :=
  ∃ z ∈ A, ∀ u ∈ y, (∃ s ∈ A, u ∈ s) → u ∈ z

/-- `OkP A S`: each element of `S`, placed after the sets `A` and the earlier elements of `S`,
is covered by one earlier set. The first element of a list is unconstrained. -/
def OkP : List (Finset α) → List (Finset α) → Prop
  | _, [] => True
  | A, y :: B => (A = [] ∨ Cond A y) ∧ OkP (A ++ [y]) B

theorem okP_nil (A : List (Finset α)) : OkP A [] := trivial

theorem okP_cons (A : List (Finset α)) (y : Finset α) (B : List (Finset α)) :
    OkP A (y :: B) ↔ (A = [] ∨ Cond A y) ∧ OkP (A ++ [y]) B := Iff.rfl

/-- Two lists have the same members. -/
def SameMem (A A' : List (Finset α)) : Prop := ∀ s, s ∈ A ↔ s ∈ A'

theorem cond_of_sameMem {A A' : List (Finset α)} (h : SameMem A A') {y : Finset α}
    (hc : Cond A y) : Cond A' y := by
  obtain ⟨z, hz, hu⟩ := hc
  refine ⟨z, (h z).1 hz, fun u hu' hex => hu u hu' ?_⟩
  obtain ⟨s, hs, hus⟩ := hex
  exact ⟨s, (h s).2 hs, hus⟩

theorem okP_congr (S : List (Finset α)) : ∀ {A A' : List (Finset α)}, SameMem A A' →
    OkP A S → OkP A' S := by
  induction S with
  | nil => intro A A' _ _; exact trivial
  | cons y B ih =>
    intro A A' h hOk
    rw [okP_cons] at hOk ⊢
    obtain ⟨hc, hB⟩ := hOk
    refine ⟨?_, ih ?_ hB⟩
    · rcases hc with hc | hc
      · left
        rcases A' with _ | ⟨a, A'⟩
        · rfl
        · exfalso
          have := (h a).2 (by simp)
          simp [hc] at this
      · right
        exact cond_of_sameMem h hc
    · intro s
      simp [h s]

theorem okP_append (B C : List (Finset α)) : ∀ (A : List (Finset α)),
    OkP A (B ++ C) ↔ OkP A B ∧ OkP (A ++ B) C := by
  induction B with
  | nil => intro A; simp [OkP]
  | cons y B ih =>
    intro A
    rw [List.cons_append, okP_cons, okP_cons, ih]
    simp only [List.append_assoc, List.singleton_append]
    tauto

theorem okP_single (A : List (Finset α)) (y : Finset α) :
    OkP A [y] ↔ (A = [] ∨ Cond A y) := by
  simp [OkP]

/-- Index form of `OkP`, matching the platform's `IsRIOrder`. -/
theorem okP_iff_idx : ∀ (B A : List (Finset α)), OkP A B ↔
    ∀ k (hk : k < B.length), (A ++ B.take k = [] ∨ Cond (A ++ B.take k) (B[k]'hk)) := by
  intro B
  induction B with
  | nil => intro A; simp [okP_nil]
  | cons y B ih =>
    intro A
    rw [okP_cons, ih]
    constructor
    · rintro ⟨h0, h1⟩ k hk
      cases k with
      | zero => simpa using h0
      | succ k =>
        have := h1 k (by simpa using hk)
        simpa [List.append_assoc] using this
    · intro h
      refine ⟨?_, ?_⟩
      · have h0' := h 0 (by simp)
        simpa using h0'
      · intro k hk
        have := h (k + 1) (by simpa using hk)
        simpa [List.append_assoc] using this

theorem filterMap_range_take (l : List (Finset α)) : ∀ k : ℕ,
    (List.range k).filterMap (fun i => l[i]?) = l.take k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.filterMap_append, ih, List.take_succ]
    simp only [List.filterMap_cons, List.filterMap_nil]
    rcases h : l[k]? with _ | b <;> simp

theorem mem_foldr_union (L : List (Finset α)) (u : α) :
    u ∈ L.foldr (· ∪ ·) (∅ : Finset α) ↔ ∃ s ∈ L, u ∈ s := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, or_comm]

theorem mem_prefixUnion_iff (l : List (Finset α)) (k : ℕ) (u : α) :
    u ∈ prefixUnion l k ↔ ∃ s ∈ l.take k, u ∈ s := by
  unfold prefixUnion
  rw [filterMap_range_take, mem_foldr_union]

/-- The platform's `IsRIOrder` is the index form of `OkP`. -/
theorem isRIOrder_iff_okP (l : List (Finset α)) : IsRIOrder l ↔ OkP [] l := by
  rw [okP_iff_idx]
  constructor
  · intro h k hk
    by_cases hk0 : k = 0
    · subst hk0; simp
    · right
      have hpos : 0 < k := Nat.pos_of_ne_zero hk0
      obtain ⟨j, hj, hsub⟩ := h k hk hpos
      refine ⟨l[j]'(by omega), ?_, ?_⟩
      · rw [List.mem_iff_getElem]
        exact ⟨j, by simp; omega, by simp [List.getElem_take]⟩
      · intro u hu hex
        have hu' : u ∈ prefixUnion l k := (mem_prefixUnion_iff l k u).2 (by simpa using hex)
        exact hsub (Finset.mem_inter.2 ⟨hu, hu'⟩)
  · intro h k hk hpos
    rcases h k hk with h1 | h1
    · exfalso
      have hlen : (l.take k).length = k := List.length_take_of_le (by omega)
      rw [List.nil_append] at h1
      rw [h1] at hlen
      simp at hlen
      omega
    · obtain ⟨z, hz, hcov⟩ := h1
      obtain ⟨i, hi, hzi⟩ := List.mem_iff_getElem.1 hz
      have hik : i < k := lt_of_lt_of_le hi (List.length_take_le _ _)
      refine ⟨i, hik, ?_⟩
      intro u hu
      rw [Finset.mem_inter] at hu
      obtain ⟨hu1, hu2⟩ := hu
      have hex : ∃ s ∈ l.take k, u ∈ s := (mem_prefixUnion_iff l k u).1 hu2
      have := hcov u hu1 (by simpa using hex)
      have hz' : l[i]'(by omega) = z := by simpa using hzi
      rw [hz']
      exact this

/-- Adding a set `f` to the earlier sets keeps `OkP`, when every point of `f` lying in a later
element already lies in some earlier member `w`. -/
theorem okP_insert (S : List (Finset α)) : ∀ (A : List (Finset α)) (w f : Finset α),
    w ∈ A → (∀ t ∈ S, ∀ u ∈ f, u ∈ t → u ∈ w) → OkP A S → OkP (A ++ [f]) S := by
  induction S with
  | nil => intro A w f _ _ _; exact trivial
  | cons y B ih =>
    intro A w f hw hS hOk
    rw [okP_cons] at hOk ⊢
    obtain ⟨hc, hB⟩ := hOk
    have hCA : Cond A y := by
      rcases hc with hc | hc
      · exact absurd hc (by rintro rfl; simp at hw)
      · exact hc
    refine ⟨Or.inr ?_, ?_⟩
    · obtain ⟨z, hz, hcov⟩ := hCA
      refine ⟨z, List.mem_append_left _ hz, fun u hu hex => hcov u hu ?_⟩
      obtain ⟨s, hs, hus⟩ := hex
      rcases List.mem_append.1 hs with hs | hs
      · exact ⟨s, hs, hus⟩
      · have hsf : s = f := by simpa using hs
        rw [hsf] at hus
        exact ⟨w, hw, hS y (by simp) u hus hu⟩
    · apply okP_congr B ?_ (ih (A ++ [y]) w f (by simp [hw])
        (fun t ht => hS t (List.mem_cons_of_mem _ ht)) hB)
      intro s
      simp only [List.mem_append, List.mem_singleton]
      tauto

/-- Removing from the earlier sets a set `f` that is contained in a set `g` still present. -/
theorem okP_del (f g : Finset α) (hfg : ∀ u ∈ f, u ∈ g) (S : List (Finset α)) :
    ∀ (A : List (Finset α)), g ∈ A → OkP (A ++ [f]) S → OkP A S := by
  induction S with
  | nil => intro A _ _; exact trivial
  | cons y B ih =>
    intro A hg hOk
    rw [okP_cons] at hOk ⊢
    obtain ⟨hc, hB⟩ := hOk
    have hCA : Cond A y := by
      rcases hc with hc | hc
      · exact absurd hc (by simp [List.append_eq_nil_iff])
      · obtain ⟨z, hz, hcov⟩ := hc
        by_cases hzA : z ∈ A
        · exact ⟨z, hzA, fun u hu hex => hcov u hu (by
            obtain ⟨s, hs, hus⟩ := hex
            exact ⟨s, List.mem_append_left _ hs, hus⟩)⟩
        · have hzf : z = f := by
            rcases List.mem_append.1 hz with hz | hz
            · exact absurd hz hzA
            · simpa using hz
          refine ⟨g, hg, fun u hu hex => ?_⟩
          have hu' := hcov u hu (by
            obtain ⟨s, hs, hus⟩ := hex
            exact ⟨s, List.mem_append_left _ hs, hus⟩)
          rw [hzf] at hu'
          exact hfg u hu'
    refine ⟨Or.inr hCA, ?_⟩
    exact ih (A ++ [y]) (by simp [hg])
      (okP_congr B (by intro s; simp only [List.mem_append, List.mem_singleton]; tauto) hB)

/-- Moving `f` (contained in `g`) to the position right after `g`. -/
theorem okP_move (g f : Finset α) (hfg : ∀ u ∈ f, u ∈ g) (T1 T2 : List (Finset α))
    (h : OkP [g] (T1 ++ f :: T2)) : OkP [g, f] (T1 ++ T2) := by
  rw [okP_append] at h
  obtain ⟨h1, h2⟩ := h
  rw [okP_cons] at h2
  obtain ⟨_, h3⟩ := h2
  rw [okP_append]
  refine ⟨?_, ?_⟩
  · have := okP_insert T1 [g] g f (by simp) (fun t _ u hu _ => hfg u hu) h1
    simpa using this
  · exact okP_congr T2 (by intro s; simp only [List.mem_append, List.mem_cons,
      List.mem_singleton, List.not_mem_nil]; tauto) h3

/-- Inserting `x` right after the occurrence `w` of an `OkP` list. -/
theorem okP_insert_after (P T : List (Finset α)) (w x : Finset α)
    (hH : OkP [] (P ++ w :: T)) (hw : ∀ t ∈ P ++ w :: T, ∀ u ∈ x, u ∈ t → u ∈ w) :
    OkP [] (P ++ w :: x :: T) := by
  rw [okP_append] at hH ⊢
  obtain ⟨h1, h2⟩ := hH
  refine ⟨h1, ?_⟩
  simp only [List.nil_append] at h2 ⊢
  rw [okP_cons] at h2 ⊢
  obtain ⟨hc, h3⟩ := h2
  refine ⟨hc, ?_⟩
  rw [okP_cons]
  refine ⟨Or.inr ?_, ?_⟩
  · refine ⟨w, by simp, fun u hu hex => ?_⟩
    obtain ⟨s, hs, hus⟩ := hex
    have hsH : s ∈ P ++ w :: T := by
      simp only [List.mem_append, List.mem_cons] at hs ⊢
      tauto
    exact hw s hsH u hu hus
  · exact okP_insert T (P ++ [w]) w x (by simp) (fun t ht => hw t (by simp [ht])) h3

/-- `x` is the last element of some running intersection ordering of `l`. -/
def IsLeafL (l : List (Finset α)) (x : Finset α) : Prop :=
  ∃ o : List (Finset α), o.Perm l ∧ OkP [] o ∧ o.getLast? = some x

/-- Every element `x` of a list of length at least two has a second leaf, distinct from `x`. -/
def LeafClaim (l : List (Finset α)) : Prop :=
  2 ≤ l.length → ∀ x, IsLeafL l x → ∃ y, IsLeafL l y ∧ y ∈ l.erase x

theorem getLast?_snoc_eq (L : List (Finset α)) (y : Finset α) : (L ++ [y]).getLast? = some y := by
  simp

theorem isLeafL_of_perm {l l' : List (Finset α)} {y : Finset α} (h : l.Perm l') :
    IsLeafL l y → IsLeafL l' y := by
  rintro ⟨o, ho, hOk, hl⟩
  exact ⟨o, ho.trans h, hOk, hl⟩

theorem leaf_last_decomp (o : List (Finset α)) (x : Finset α) (h : o.getLast? = some x) :
    ∃ o', o = o' ++ [x] := by
  have hne : o ≠ [] := by
    rintro rfl
    simp at h
  refine ⟨o.dropLast, ?_⟩
  have hx : o.getLast hne = x := by
    rw [List.getLast?_eq_getLast hne] at h
    exact Option.some.inj h
  rw [← hx]
  exact (List.dropLast_append_getLast hne).symm

theorem perm_erase_of_snoc (o' : List (Finset α)) (x : Finset α) (l : List (Finset α))
    (h : (o' ++ [x]).Perm l) : x ∈ l ∧ o'.Perm (l.erase x) := by
  have h1 : (x :: o').Perm l := (List.perm_append_singleton x o').symm.trans h
  refine ⟨h1.mem_iff.1 (by simp), ?_⟩
  have h2 := h1.erase x
  simpa using h2

theorem mem_erase_swap' (H : List (Finset α)) (w y : Finset α) (hw : w ∈ H)
    (hy : y ∈ H.erase w) : w ∈ H.erase y := by
  by_cases hwy : w = y
  · subst hwy
    exact hy
  · exact (List.mem_erase_of_ne hwy).2 hw

theorem leaf_in_erase (H : List (Finset α)) (w : Finset α) (hH : LeafClaim H)
    (hlen : 2 ≤ H.length) (hok : OkP [] H) : ∃ y, IsLeafL H y ∧ y ∈ H.erase w := by
  have hne : H ≠ [] := by
    rintro rfl
    simp at hlen
  have hleaf : IsLeafL H (H.getLast hne) :=
    ⟨H, List.Perm.refl _, hok, by rw [List.getLast?_eq_getLast hne]⟩
  by_cases hy : H.getLast hne ∈ H.erase w
  · exact ⟨_, hleaf, hy⟩
  · have hxw : H.getLast hne = w := by
      by_contra hc
      exact hy ((List.mem_erase_of_ne hc).2 (List.getLast_mem hne))
    rw [hxw] at hleaf
    exact hH hlen w hleaf

/-- Re-attaching `x` right after the witness `w` of the list `o'`. -/
theorem leaf_extend (o' : List (Finset α)) (x w y : Finset α) (hOk' : OkP [] o')
    (hwmem : w ∈ o') (hwp : ∀ t ∈ o', ∀ u ∈ x, u ∈ t → u ∈ w) (hy : IsLeafL o' y)
    (hyw : y ∈ o'.erase w) :
    IsLeafL (x :: o') y := by
  obtain ⟨oy, hoyp, hoyOk, hoyl⟩ := hy
  obtain ⟨oy', rfl⟩ := leaf_last_decomp oy y hoyl
  have hwoy : w ∈ oy' := by
    have hwm : w ∈ o'.erase y := mem_erase_swap' o' w y hwmem hyw
    exact (perm_erase_of_snoc oy' y o' hoyp).2.mem_iff.2 hwm
  obtain ⟨P, T', hsplit⟩ := List.append_of_mem hwoy
  rw [hsplit] at hoyOk hoyp
  have hOkH : OkP [] (P ++ w :: (T' ++ [y])) := by simpa using hoyOk
  have hoyp' : (P ++ w :: (T' ++ [y])).Perm o' := by simpa [List.append_assoc] using hoyp
  have hmemH : ∀ t ∈ P ++ w :: (T' ++ [y]), t ∈ o' := fun t ht => hoyp'.mem_iff.1 ht
  have hins := okP_insert_after P (T' ++ [y]) w x hOkH
    (fun t ht u hu hut => hwp t (hmemH t ht) u hu hut)
  refine ⟨P ++ w :: x :: (T' ++ [y]), ?_, hins, ?_⟩
  · have h1 : (P ++ w :: x :: (T' ++ [y])).Perm (x :: (P ++ w :: (T' ++ [y]))) := by
      have := List.perm_middle (l₁ := P ++ [w]) (l₂ := T' ++ [y]) (a := x)
      simpa using this
    exact h1.trans (List.Perm.cons x hoyp')
  · have heq : P ++ w :: x :: (T' ++ [y]) = (P ++ w :: x :: T') ++ [y] := by simp
    rw [heq]
    exact getLast?_snoc_eq _ y

theorem leaf_claim_all : ∀ n (l : List (Finset α)), l.length ≤ n → LeafClaim l := by
  intro n
  induction n with
  | zero =>
    intro l hl h2
    omega
  | succ n ih =>
    intro l hl
    by_cases hln : l.length ≤ n
    · exact ih l hln
    · intro h2 x hx
      obtain ⟨o, hop, hOk, hlast⟩ := hx
      obtain ⟨o', rfl⟩ := leaf_last_decomp o x hlast
      obtain ⟨hxmem, hperm⟩ := perm_erase_of_snoc o' x l hop
      have hxl : (x :: o').Perm l := (List.perm_append_singleton x o').symm.trans hop
      have hsplitOk := (okP_append o' [x] []).1 (by simpa using hOk)
      obtain ⟨hOk', hx'⟩ := hsplitOk
      rw [List.nil_append, okP_single] at hx'
      have hlen_l : l.length = n + 1 := by omega
      have hlen' : o'.length = n := by
        rw [hperm.length_eq, List.length_erase_of_mem hxmem]
        omega
      have hne' : o' ≠ [] := by
        rintro rfl
        simp at hlen'
        omega
      have hcond : Cond o' x := by
        rcases hx' with h | h
        · exact absurd h hne'
        · exact h
      obtain ⟨w, hwo, hwcov⟩ := hcond
      have hwp : ∀ t ∈ o', ∀ u ∈ x, u ∈ t → u ∈ w :=
        fun t ht u hu hut => hwcov u hu ⟨t, ht, hut⟩
      by_cases hn1 : n = 1
      · obtain ⟨v, hv⟩ := List.length_eq_one_iff.1 (by omega : o'.length = 1)
        have hwv : w = v := by simpa [hv] using hwo
        refine ⟨w, ⟨[x, w], ?_, ?_, rfl⟩, hperm.mem_iff.1 hwo⟩
        · have heq : [x, w] = x :: o' := by rw [hv, hwv]
          rw [heq]
          exact hxl
        · refine (okP_cons [] x [w]).2 ⟨Or.inl rfl, ?_⟩
          rw [List.nil_append]
          refine (okP_single [x] w).2 (Or.inr ⟨x, by simp, fun u hu hex => ?_⟩)
          obtain ⟨s, hs, hus⟩ := hex
          simp at hs
          subst hs
          exact hus
      · have hlen2 : 2 ≤ o'.length := by omega
        have hihl : LeafClaim o' := ih o' (by omega)
        obtain ⟨y, hyleaf, hyw⟩ := leaf_in_erase o' w hihl hlen2 hOk'
        have hxleaf := leaf_extend o' x w y hOk' hwo hwp hyleaf hyw
        exact ⟨y, isLeafL_of_perm hxl hxleaf, hperm.mem_iff.1 (List.mem_of_mem_erase hyw)⟩

theorem head_claim_all : ∀ n (l : List (Finset α)), l.length ≤ n → OkP [] l →
    ∀ f ∈ l, ∃ o : List (Finset α), o.Perm l ∧ OkP [] o ∧ o.head? = some f := by
  intro n
  induction n with
  | zero =>
    intro l hl _ f hf
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this] at hf
  | succ n ih =>
    intro l hl hOk f hf
    by_cases hle : l.length ≤ n
    · exact ih l hle hOk f hf
    · by_cases h1 : l.length = 1
      · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h1
        have hfa : f = a := by simpa using hf
        refine ⟨[a], List.Perm.refl _, ⟨Or.inl rfl, okP_nil _⟩, ?_⟩
        simp [hfa]
      · have hpos : 2 ≤ l.length := by
          have : 0 < l.length := List.length_pos_of_mem hf
          omega
        obtain ⟨g, hgleaf, hgerase⟩ := leaf_in_erase l f (leaf_claim_all _ l le_rfl) hpos hOk
        obtain ⟨og, hogp, hogOk, hoglast⟩ := hgleaf
        obtain ⟨og', rfl⟩ := leaf_last_decomp og g hoglast
        obtain ⟨hgmem, hogperm⟩ := perm_erase_of_snoc og' g l hogp
        have hOkog' : OkP [] og' := ((okP_append og' [g] []).1 hogOk).1
        have hcondg : Cond og' g := by
          have h3 := ((okP_append og' [g] []).1 hogOk).2
          rw [List.nil_append, okP_single] at h3
          rcases h3 with h3 | h3
          · exfalso
            have hfl : f ∈ l.erase g := by
              by_cases hfg : f = g
              · rw [hfg] at hgerase ⊢
                exact hgerase
              · exact (List.mem_erase_of_ne hfg).2 hf
            have : f ∈ og' := hogperm.mem_iff.2 hfl
            rw [h3] at this
            simp at this
          · exact h3
        have hfl : f ∈ l.erase g := by
          by_cases hfg : f = g
          · rw [hfg] at hgerase ⊢
            exact hgerase
          · exact (List.mem_erase_of_ne hfg).2 hf
        have hfog' : f ∈ og' := hogperm.mem_iff.2 hfl
        have hlen_og' : og'.length ≤ n := by
          have h4 := hogperm.length_eq
          rw [List.length_erase_of_mem hgmem] at h4
          omega
        obtain ⟨o', ho'p, ho'Ok, ho'h⟩ := ih og' hlen_og' hOkog' f hfog'
        have ho'ne : o' ≠ [] := by
          rintro rfl
          simp at ho'h
        have hcond_o' : Cond o' g :=
          cond_of_sameMem (fun s => ho'p.mem_iff.symm) hcondg
        refine ⟨o' ++ [g], ?_, ?_, ?_⟩
        · have p2 : (g :: o').Perm (g :: l.erase g) :=
            List.Perm.cons g (ho'p.trans hogperm)
          have p3 : (g :: l.erase g).Perm l := (List.perm_cons_erase hgmem).symm
          exact (List.perm_append_singleton g o').trans (p2.trans p3)
        · refine (okP_append o' [g] []).2 ⟨ho'Ok, ?_⟩
          rw [List.nil_append, okP_single]
          exact Or.inr hcond_o'
        · obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil ho'ne
          simpa using ho'h

theorem del_claim (l : List (Finset α)) (hOk : OkP [] l) (f f' : Finset α) (hf : f ∈ l)
    (hf' : f' ∈ l.erase f) (hsub : ∀ u ∈ f, u ∈ f') :
    ∃ o : List (Finset α), o.Perm (l.erase f) ∧ OkP [] o := by
  have hf'l : f' ∈ l := List.mem_of_mem_erase hf'
  obtain ⟨o, hop, hOko, hhead⟩ := head_claim_all _ l le_rfl hOk f' hf'l
  obtain ⟨T, rfl⟩ : ∃ T, o = f' :: T := by
    cases o with
    | nil => simp at hhead
    | cons a T =>
      have : a = f' := by simpa using hhead
      subst this
      exact ⟨T, rfl⟩
  have hl2 : l.Perm (f :: f' :: (l.erase f).erase f') :=
    (List.perm_cons_erase hf).trans (List.Perm.cons f (List.perm_cons_erase hf'))
  have hTmem : f ∈ T := by
    have hmem : f ∈ f' :: T := hop.mem_iff.2 hf
    by_cases hff : f = f'
    · have hT2 := hop.trans hl2
      rw [hff] at hT2 ⊢
      exact ((List.perm_cons f').1 hT2).mem_iff.2 (by simp)
    · exact (List.mem_cons.1 hmem).resolve_left hff
  obtain ⟨T1, T2, rfl⟩ := List.append_of_mem hTmem
  have hOkT : OkP [f'] (T1 ++ f :: T2) := by
    have := (okP_cons [] f' _).1 hOko
    simpa using this.2
  have hmv := okP_move f' f hsub T1 T2 hOkT
  have hdel := okP_del f f' hsub (T1 ++ T2) [f'] (List.mem_singleton_self _) hmv
  have hOkO : OkP [] (f' :: (T1 ++ T2)) :=
    (okP_cons [] f' _).2 ⟨Or.inl rfl, by simpa using hdel⟩
  have hX : (f :: f' :: (T1 ++ T2)).Perm l :=
    ((List.Perm.swap f' f _).trans (List.Perm.cons f' List.perm_middle.symm)).trans hop
  have hE := hX.erase f
  rw [List.erase_cons_head] at hE
  exact ⟨f' :: (T1 ++ T2), hE, hOkO⟩

end Sol

/-- Lemma 1, p. 1011 (platform statement). -/
theorem lemma_1 {α : Type*} [Fintype α] [DecidableEq α]
    (F : Multiset (Finset α)) (hF : HasRIP F) (h2 : 2 ≤ Multiset.card F) :
    (∃ f g : Finset α, ∃ R : Multiset (Finset α),
        F = f ::ₘ g ::ₘ R ∧ IsLeaf F f ∧ IsLeaf F g) ∧
    (∀ f ∈ F, ∃ l : List (Finset α),
        (l : Multiset (Finset α)) = F ∧ IsRIOrder l ∧ l.head? = some f) ∧
    (∀ f ∈ F, (∃ f' ∈ F.erase f, f ⊆ f') → HasRIP (F.erase f)) := by
  obtain ⟨l, hlF, hlI⟩ := hF
  subst hlF
  have hOk : Sol.OkP [] l := (Sol.isRIOrder_iff_okP l).1 hlI
  have hlen : 2 ≤ l.length := by simpa using h2
  refine ⟨?_, ?_, ?_⟩
  · have hne : l ≠ [] := by
      rintro rfl
      simp at hlen
    have hleafx : Sol.IsLeafL l (l.getLast hne) :=
      ⟨l, List.Perm.refl _, hOk, List.getLast?_eq_getLast hne⟩
    obtain ⟨y, hyleaf, hyerase⟩ :=
      Sol.leaf_claim_all _ l le_rfl hlen (l.getLast hne) hleafx
    refine ⟨l.getLast hne, y, ((l.erase (l.getLast hne)).erase y : List (Finset α)), ?_, ?_, ?_⟩
    · calc (l : Multiset (Finset α))
          = ((l.getLast hne :: l.erase (l.getLast hne) : List (Finset α)) : Multiset (Finset α)) :=
            Multiset.coe_eq_coe.2 (List.perm_cons_erase (List.getLast_mem hne))
        _ = (l.getLast hne) ::ₘ ((l.erase (l.getLast hne) : List (Finset α)) : Multiset (Finset α)) :=
            (Multiset.cons_coe _ _).symm
        _ = (l.getLast hne) ::ₘ (y ::ₘ (((l.erase (l.getLast hne)).erase y : List (Finset α)) :
              Multiset (Finset α))) := by
            congr 1
            exact (Multiset.coe_eq_coe.2 (List.perm_cons_erase hyerase)).trans
              (Multiset.cons_coe y _).symm
    · exact ⟨l, rfl, hlI, List.getLast?_eq_getLast hne⟩
    · obtain ⟨o, hop, hOko, hlasto⟩ := hyleaf
      exact ⟨o, Multiset.coe_eq_coe.2 hop, (Sol.isRIOrder_iff_okP o).2 hOko, hlasto⟩
  · intro f hf
    have hfl : f ∈ l := Multiset.mem_coe.1 hf
    obtain ⟨o, hop, hOko, hh⟩ := Sol.head_claim_all _ l le_rfl hOk f hfl
    exact ⟨o, Multiset.coe_eq_coe.2 hop, (Sol.isRIOrder_iff_okP o).2 hOko, hh⟩
  · rintro f hf ⟨f', hf', hsub⟩
    rw [Multiset.coe_erase] at hf' ⊢
    have hf'l : f' ∈ l.erase f := Multiset.mem_coe.1 hf'
    have hfl : f ∈ l := Multiset.mem_coe.1 hf
    obtain ⟨o, hop, hOko⟩ := Sol.del_claim l hOk f f' hfl hf'l (fun u hu => hsub hu)
    exact ⟨o, Multiset.coe_eq_coe.2 hop, (Sol.isRIOrder_iff_okP o).2 hOko⟩

end RunIntersect.Facet

open RunIntersect.Facet in
/-- Platform statement, submitted as `solution`. -/
theorem solution {α : Type*} [Fintype α] [DecidableEq α]
    (F : Multiset (Finset α)) (hF : HasRIP F) (h2 : 2 ≤ Multiset.card F) :
    (∃ f g : Finset α, ∃ R : Multiset (Finset α),
        F = f ::ₘ g ::ₘ R ∧ IsLeaf F f ∧ IsLeaf F g) ∧
    (∀ f ∈ F, ∃ l : List (Finset α),
        (l : Multiset (Finset α)) = F ∧ IsRIOrder l ∧ l.head? = some f) ∧
    (∀ f ∈ F, (∃ f' ∈ F.erase f, f ⊆ f') → HasRIP (F.erase f)) :=
  RunIntersect.Facet.lemma_1 F hF h2
