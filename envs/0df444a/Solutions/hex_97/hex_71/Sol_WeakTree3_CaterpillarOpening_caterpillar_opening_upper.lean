-- Prove2me | solution 1 for WeakTree3.CaterpillarOpening.caterpillar_opening_upper
-- status  : ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-11T17:05:08.433761+00:00
-- url     : https://prove2.me/submissions/10c7828b-c62a-43ce-8b8c-d78d504aba56

import Std
import Definitions.hex_23.hex_7d.Def_WeakTree3_definitions
import Definitions.hex_86.hex_86.Def_WeakTree3_branches
set_option linter.unusedSimpArgs false

/-!
Kernel-only proof of one opening-branch of the weak-tree(3) upper bound, faithfully
ported from the Dstty/weak-tree3 Lean repository (Giroux, arXiv:2601.19658). The
transitive module closure is inlined verbatim (modulo import lines). All claims are
proved in the kernel with `by decide` on small concrete facts and `omega`; there is
no `native_decide`, `sorry`, `admit`, or custom axiom.
-/

/-! === inline module TreeSemanticsReduction === -/
namespace WeakTree3

/-- Maximal vertex addresses, i.e. the leaves of the finite tree. -/
def IsLeaf (t : RootedTree) (x : Address) : Prop :=
  x ∈ t.vertices ∧ ∀ y ∈ t.vertices, Ancestor x y → x = y

/-- Each vertex lies on a path to a leaf. -/
theorem exists_leaf_above {t : RootedTree} {x : Address} (hx : x ∈ t.vertices) :
    ∃ y, IsLeaf t y ∧ Ancestor x y := by
  have list_max : ∀ (l : List Address) (z : Address), z ∈ l →
      ∃ y ∈ l, ∀ w ∈ l, w.length ≤ y.length := by
    intro l; induction l with
    | nil => simp
    | cons a l ih =>
      intro z hz
      cases l with
      | nil => exact ⟨a, by simp, by simp⟩
      | cons b l =>
        obtain ⟨y,hy,hy'⟩ := ih b List.mem_cons_self
        by_cases h : a.length ≤ y.length
        · refine ⟨y,List.mem_cons_of_mem _ hy,?_⟩
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hm
          · exact h
          · exact hy' w hm
        · refine ⟨a,List.mem_cons_self,?_⟩
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hm
          · exact Nat.le_refl _
          · exact Nat.le_trans (hy' _ hm) (by omega)
  let candidates := t.vertices.filter (fun y => decide (Ancestor x y))
  have hx' : x ∈ candidates := by simp [candidates,hx,ancestor_refl]
  obtain ⟨y,hy,hbest⟩ := list_max candidates x hx'
  have hym : y ∈ t.vertices ∧ Ancestor x y := by simpa [candidates] using hy
  refine ⟨y,⟨hym.1,?_⟩,hym.2⟩
  intro z hz h
  have hz' : z ∈ candidates := by simp [candidates,hz,ancestor_trans hym.2 h]
  exact ancestor_eq_of_length h (Nat.le_antisymm (ancestor_length h) (hbest _ hz'))

/-- The distinct leaves of a tree are incomparable. -/
theorem leaf_incomparable {t : RootedTree} {x y : Address} (hx : IsLeaf t x) (hy : IsLeaf t y)
    (hne : x ≠ y) : ¬ Ancestor x y := fun h => hne (hx.2 _ hy.1 h)

private theorem address_prefix_comparable {w z x : Address} (a : Ancestor w x) (b : Ancestor z x) :
    Ancestor w z ∨ Ancestor z w := List.prefix_or_prefix_of_prefix a b

/-- Given a meet of x and y and a meet of x and z, the shorter (if distinct)
    is also the meet of y and z. -/
theorem meet_three_of_strict {p q x y z : Address} (hxy : Meet p x y) (hxz : Meet q x z)
    (hpq : Ancestor p q) (hne : p ≠ q) : Meet p y z := by
  refine ⟨hxy.2.1, ancestor_trans hpq hxz.2.1,?_⟩
  intro r hry hrz
  rcases address_prefix_comparable hrz hxz.2.1 with hrq | hqr
  · exact hxy.2.2 _ (ancestor_trans hrq hxz.1) hry
  · have hqp := hxy.2.2 q hxz.1 (ancestor_trans hqr hry)
    exact (hne (ancestor_eq_of_length hpq (Nat.le_antisymm (ancestor_length hpq) (ancestor_length hqp)))).elim

/-- The three pairwise meets are either equal, or two are equal to a proper ancestor of the third. -/
theorem three_meets {x y z : Address} :
    (∃ p, Meet p x y ∧ Meet p x z ∧ Meet p y z) ∨
    (∃ p q, Meet p x y ∧ Meet p x z ∧ Meet q y z ∧ Ancestor p q ∧ p ≠ q) ∨
    (∃ p q, Meet p y x ∧ Meet p y z ∧ Meet q x z ∧ Ancestor p q ∧ p ≠ q) ∨
    (∃ p q, Meet p z x ∧ Meet p z y ∧ Meet q x y ∧ Ancestor p q ∧ p ≠ q) := by
  obtain ⟨p,hp⟩ := meet_exists x y
  obtain ⟨q,hq⟩ := meet_exists x z
  obtain ⟨r,hr⟩ := meet_exists y z
  by_cases he : p = q
  · subst q
    by_cases he' : p = r
    · subst r; exact Or.inl ⟨p,hp,hq,hr⟩
    · rcases address_prefix_comparable hp.2.1 hr.1 with hpr | hrp
      · exact Or.inr (Or.inl ⟨p,r,hp,hq,hr,hpr,he'⟩)
      · have h := meet_three_of_strict hr (meet_comm hp) hrp (Ne.symm he')
        have he := meet_unique h (meet_comm hq)
        exact (he' he.symm).elim
  · rcases address_prefix_comparable hp.1 hq.1 with hpq | hqp
    · have h := meet_three_of_strict hp hq hpq he
      exact Or.inr (Or.inr (Or.inl ⟨p,q,meet_comm hp,h,hq,hpq,he⟩))
    · have h := meet_three_of_strict hq hp hqp (Ne.symm he)
      exact Or.inr (Or.inr (Or.inr ⟨q,p,meet_comm hq,h,hp,hqp,Ne.symm he⟩))

private theorem embed_of_map {s t : RootedTree} (f : Address → Address)
    (hf : ∀ x ∈ s.vertices, f x ∈ t.vertices)
    (hi : ∀ x ∈ s.vertices, ∀ y ∈ s.vertices, f x = f y → x = y)
    (hm : ∀ w ∈ s.vertices, ∀ x ∈ s.vertices, ∀ y ∈ s.vertices, Meet w x y → Meet (f w) (f x) (f y)) :
    Embeds s t := by
  refine ⟨fun x => ⟨f x.val,hf _ x.property⟩,?_,?_⟩
  · intro x y h
    exact Subtype.ext (hi _ x.property _ y.property (congrArg (fun z : Node t => z.val) h))
  · intro w x y h
    exact hm _ w.property _ x.property _ y.property h

private theorem strictMeet_of_incomp {p x y : Address} (h : Meet p x y)
    (hxy : ¬ Ancestor x y) (hyx : ¬ Ancestor y x) : StrictMeet p x y := by
  refine ⟨h,?_,?_⟩
  · rintro rfl; exact hxy h.2.1
  · rintro rfl; exact hyx h.1

private theorem star_mem_reduction {x : Address} (h : x ∈ starTree.vertices) :
    x = [] ∨ x = [1] ∨ x = [2] ∨ x = [3] := by simpa [starTree] using h

private theorem meet_preserved_from_table (f : Address → Address) {p w x y : Address}
    (hm : Meet w x y) (h₀ : Meet p x y) (hf : Meet (f p) (f x) (f y)) :
    Meet (f w) (f x) (f y) := by rw [meet_unique hm h₀]; exact hf

/-- Three mutually incomparable descendants with a common pairwise meet contain a three-leaf star. -/
theorem star_embeds_of_meet3 {t : RootedTree} {p x y z : Address}
    (hp : p ∈ t.vertices) (hx : x ∈ t.vertices) (hy : y ∈ t.vertices) (hz : z ∈ t.vertices)
    (hxy : StrictMeet p x y) (hxz : StrictMeet p x z) (hyz : StrictMeet p y z) : Embeds starTree t := by
  let f : Address → Address
    | [1] => x
    | [2] => y
    | [3] => z
    | _ => p
  have epx := hxy.2.1
  have epy := hxy.2.2
  have epz := hxz.2.2
  have exy : x ≠ y := fun e => strictMeet_not_ancestor hxy (e ▸ ancestor_refl _)
  have exz : x ≠ z := fun e => strictMeet_not_ancestor hxz (e ▸ ancestor_refl _)
  have eyz : y ≠ z := fun e => strictMeet_not_ancestor hyz (e ▸ ancestor_refl _)
  apply embed_of_map f
  · intro u hu
    rcases star_mem_reduction hu with rfl | rfl | rfl | rfl <;> assumption
  · intro u hu v hv e
    rcases star_mem_reduction hu with rfl | rfl | rfl | rfl <;>
      rcases star_mem_reduction hv with rfl | rfl | rfl | rfl <;>
      first | rfl | exact (epx e).elim | exact (epy e).elim | exact (epz e).elim |
        exact (exy e).elim | exact (exz e).elim | exact (eyz e).elim |
        exact (epx e.symm).elim | exact (epy e.symm).elim | exact (epz e.symm).elim |
        exact (exy e.symm).elim | exact (exz e.symm).elim | exact (eyz e.symm).elim
  · intro w _ u hu v hv hm
    have table₁ : ∀ {i j : Nat}, i ≠ j → Meet ([] : Address) [i] [j] := fun he => meet_diverge (p:=[]) (l:=[]) (r:=[]) he
    rcases star_mem_reduction hu with rfl | rfl | rfl | rfl <;>
      rcases star_mem_reduction hv with rfl | rfl | rfl | rfl <;>
      first
      | exact meet_preserved_from_table f hm (meet_of_ancestor (ancestor_refl _)) (meet_of_ancestor (ancestor_refl _))
      | exact meet_preserved_from_table f hm (meet_of_ancestor (ancestor_nil _)) (meet_of_ancestor hxy.1.1)
      | exact meet_preserved_from_table f hm (meet_of_ancestor (ancestor_nil _)) (meet_of_ancestor hxy.1.2.1)
      | exact meet_preserved_from_table f hm (meet_of_ancestor (ancestor_nil _)) (meet_of_ancestor hxz.1.2.1)
      | exact meet_preserved_from_table f hm (meet_comm (meet_of_ancestor (ancestor_nil _))) (meet_comm (meet_of_ancestor hxy.1.1))
      | exact meet_preserved_from_table f hm (meet_comm (meet_of_ancestor (ancestor_nil _))) (meet_comm (meet_of_ancestor hxy.1.2.1))
      | exact meet_preserved_from_table f hm (meet_comm (meet_of_ancestor (ancestor_nil _))) (meet_comm (meet_of_ancestor hxz.1.2.1))
      | exact meet_preserved_from_table f hm (table₁ (by decide)) hxy.1
      | exact meet_preserved_from_table f hm (table₁ (by decide)) hxz.1
      | exact meet_preserved_from_table f hm (table₁ (by decide)) hyz.1
      | exact meet_preserved_from_table f hm (table₁ (by decide)) (meet_comm hxy.1)
      | exact meet_preserved_from_table f hm (table₁ (by decide)) (meet_comm hxz.1)
      | exact meet_preserved_from_table f hm (table₁ (by decide)) (meet_comm hyz.1)

private theorem comb_mem_reduction {x : Address} (h : x ∈ combTree.vertices) :
    x = [] ∨ x = [1] ∨ x = [2] ∨ x = [2,1] ∨ x = [2,2] := by simpa [combTree] using h

/-- An adjacent two-fork comb embeds into any tree witnessing the same branching pattern. -/
theorem comb_embeds_of_meets {t : RootedTree} {p q x y z : Address}
    (hp : p ∈ t.vertices) (hq : q ∈ t.vertices) (hx : x ∈ t.vertices)
    (hy : y ∈ t.vertices) (hz : z ∈ t.vertices)
    (hpxq : StrictMeet p x q) (hpxy : StrictMeet p x y) (hpxz : StrictMeet p x z)
    (hqyz : StrictMeet q y z) : Embeds combTree t := by
  let f : Address → Address
    | [1] => x
    | [2] => q
    | [2,1] => y
    | [2,2] => z
    | _ => p
  have epx := hpxq.2.1
  have epq := hpxq.2.2
  have epy := hpxy.2.2
  have epz := hpxz.2.2
  have eqy := hqyz.2.1
  have eqz := hqyz.2.2
  have neq_of_strict : ∀ {p x y}, StrictMeet p x y → x ≠ y :=
    fun h e => strictMeet_not_ancestor h (e ▸ ancestor_refl _)
  have exq := neq_of_strict hpxq
  have exy := neq_of_strict hpxy
  have exz := neq_of_strict hpxz
  have eyz := neq_of_strict hqyz
  apply embed_of_map f
  · intro u hu
    rcases comb_mem_reduction hu with rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro u hu v hv e
    rcases comb_mem_reduction hu with rfl | rfl | rfl | rfl | rfl <;>
      rcases comb_mem_reduction hv with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact (epx e).elim | exact (epq e).elim | exact (epy e).elim | exact (epz e).elim |
        exact (eqy e).elim | exact (eqz e).elim | exact (exq e).elim | exact (exy e).elim |
        exact (exz e).elim | exact (eyz e).elim |
        exact (epx e.symm).elim | exact (epq e.symm).elim | exact (epy e.symm).elim | exact (epz e.symm).elim |
        exact (eqy e.symm).elim | exact (eqz e.symm).elim | exact (exq e.symm).elim | exact (exy e.symm).elim |
        exact (exz e.symm).elim | exact (eyz e.symm).elim
  · intro w _ u hu v hv hm
    have table₁ : ∀ {i j : Nat} {l r : Address}, i ≠ j → Meet ([] : Address) (i::l) (j::r) :=
      fun he => meet_diverge (p:=[]) he
    have table₂ : ∀ {i : Nat}, Meet ([2] : Address) [2] [2,i] := fun {i} => meet_of_ancestor ⟨[i],rfl⟩
    have table₃ : Meet ([2] : Address) [2,1] [2,2] := meet_diverge (p:=[2]) (l:=[]) (r:=[]) (by decide : 1 ≠ 2)
    rcases comb_mem_reduction hu with rfl | rfl | rfl | rfl | rfl <;>
      rcases comb_mem_reduction hv with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact meet_preserved_from_table f hm (meet_of_ancestor (ancestor_refl _)) (meet_of_ancestor (ancestor_refl _))
      | exact meet_preserved_from_table f hm (meet_of_ancestor (ancestor_nil _)) (meet_of_ancestor hpxq.1.1)
      | exact meet_preserved_from_table f hm (meet_of_ancestor (ancestor_nil _)) (meet_of_ancestor hpxq.1.2.1)
      | exact meet_preserved_from_table f hm (meet_of_ancestor (ancestor_nil _)) (meet_of_ancestor hpxy.1.2.1)
      | exact meet_preserved_from_table f hm (meet_of_ancestor (ancestor_nil _)) (meet_of_ancestor hpxz.1.2.1)
      | exact meet_preserved_from_table f hm (meet_comm (meet_of_ancestor (ancestor_nil _))) (meet_comm (meet_of_ancestor hpxq.1.1))
      | exact meet_preserved_from_table f hm (meet_comm (meet_of_ancestor (ancestor_nil _))) (meet_comm (meet_of_ancestor hpxq.1.2.1))
      | exact meet_preserved_from_table f hm (meet_comm (meet_of_ancestor (ancestor_nil _))) (meet_comm (meet_of_ancestor hpxy.1.2.1))
      | exact meet_preserved_from_table f hm (meet_comm (meet_of_ancestor (ancestor_nil _))) (meet_comm (meet_of_ancestor hpxz.1.2.1))
      | exact meet_preserved_from_table f hm (table₁ (by decide)) hpxq.1
      | exact meet_preserved_from_table f hm (table₁ (by decide)) hpxy.1
      | exact meet_preserved_from_table f hm (table₁ (by decide)) hpxz.1
      | exact meet_preserved_from_table f hm (table₁ (by decide)) (meet_comm hpxq.1)
      | exact meet_preserved_from_table f hm (table₁ (by decide)) (meet_comm hpxy.1)
      | exact meet_preserved_from_table f hm (table₁ (by decide)) (meet_comm hpxz.1)
      | exact meet_preserved_from_table f hm table₂ (meet_of_ancestor hqyz.1.1)
      | exact meet_preserved_from_table f hm table₂ (meet_of_ancestor hqyz.1.2.1)
      | exact meet_preserved_from_table f hm (meet_comm table₂) (meet_comm (meet_of_ancestor hqyz.1.1))
      | exact meet_preserved_from_table f hm (meet_comm table₂) (meet_comm (meet_of_ancestor hqyz.1.2.1))
      | exact meet_preserved_from_table f hm table₃ hqyz.1
      | exact meet_preserved_from_table f hm (meet_comm table₃) (meet_comm hqyz.1)

private theorem comb_of_three_leaves {t : RootedTree} {p q x y z : Address}
    (hx : IsLeaf t x) (hy : IsLeaf t y) (hz : IsLeaf t z)
    (hne₁ : x ≠ y) (hne₂ : x ≠ z) (hne₃ : y ≠ z)
    (hxy : Meet p x y) (hxz : Meet p x z) (hyz : Meet q y z)
    (hpq : Ancestor p q) (hne : p ≠ q) : Embeds combTree t := by
  have hsxy := strictMeet_of_incomp hxy (leaf_incomparable hx hy hne₁) (leaf_incomparable hy hx (Ne.symm hne₁))
  have hsxz := strictMeet_of_incomp hxz (leaf_incomparable hx hz hne₂) (leaf_incomparable hz hx (Ne.symm hne₂))
  have hsyz := strictMeet_of_incomp hyz (leaf_incomparable hy hz hne₃) (leaf_incomparable hz hy (Ne.symm hne₃))
  have hpxq : Meet p x q := ⟨hxy.1,hpq,fun w hw hq => hxy.2.2 w hw (ancestor_trans hq hyz.1)⟩
  exact comb_embeds_of_meets (t.prefixClosed _ _ hx.1 hxy.1) (t.prefixClosed _ _ hy.1 hyz.1)
    hx.1 hy.1 hz.1 ⟨hpxq,hsxy.2.1,hne⟩ hsxy hsxz hsyz

/-- A tree with three distinct leaves contains at least one of the two opening trees. -/
theorem star_or_comb_of_three_leaves {t : RootedTree} {x y z : Address}
    (hx : IsLeaf t x) (hy : IsLeaf t y) (hz : IsLeaf t z)
    (hne₁ : x ≠ y) (hne₂ : x ≠ z) (hne₃ : y ≠ z) : Embeds starTree t ∨ Embeds combTree t := by
  rcases three_meets (x:=x) (y:=y) (z:=z) with ⟨p,hxy,hxz,hyz⟩ |
    ⟨p,q,hxy,hxz,hyz,hpq,hne⟩ | ⟨p,q,hyx,hyz,hxz,hpq,hne⟩ | ⟨p,q,hzx,hzy,hxy,hpq,hne⟩
  · exact Or.inl (star_embeds_of_meet3 (t.prefixClosed _ _ hx.1 hxy.1) hx.1 hy.1 hz.1
      (strictMeet_of_incomp hxy (leaf_incomparable hx hy hne₁) (leaf_incomparable hy hx (Ne.symm hne₁)))
      (strictMeet_of_incomp hxz (leaf_incomparable hx hz hne₂) (leaf_incomparable hz hx (Ne.symm hne₂)))
      (strictMeet_of_incomp hyz (leaf_incomparable hy hz hne₃) (leaf_incomparable hz hy (Ne.symm hne₃))))
  · exact Or.inr (comb_of_three_leaves hx hy hz hne₁ hne₂ hne₃ hxy hxz hyz hpq hne)
  · exact Or.inr (comb_of_three_leaves hy hx hz (Ne.symm hne₁) hne₃ hne₂ hyx hyz hxz hpq hne)
  · exact Or.inr (comb_of_three_leaves hz hx hy (Ne.symm hne₂) (Ne.symm hne₃) hne₁ hzx hzy hxy hpq hne)

private theorem nodup_subset_length {α : Type} [DecidableEq α] {l r : List α}
    (hl : l.Nodup) (hr : r.Nodup) (hs : l ⊆ r) : l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    have har := hs List.mem_cons_self
    have hsub : l ⊆ r.erase a := by
      intro x hx
      exact (hr.mem_erase_iff).2 ⟨fun e => (List.nodup_cons.mp hl).1 (e ▸ hx), hs (List.mem_cons_of_mem _ hx)⟩
    have hle := ih (List.nodup_cons.mp hl).2 (hr.erase _) hsub
    rw [List.length_erase_of_mem har] at hle
    have hpos : 0 < r.length := List.length_pos_of_mem har
    simp only [List.length_cons]
    omega

private theorem nodup_map_reduction {α β : Type} {l : List α} (f : α → β) (hl : l.Nodup)
    (hf : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.nodup_cons,List.map_cons,List.mem_map] at hl ⊢
    refine ⟨?_, ih hl.2 (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    rintro ⟨b,hb,e⟩
    have h := hf b (List.mem_cons_of_mem _ hb) a List.mem_cons_self e
    exact hl.1 (h ▸ hb)

private theorem nodup_append_reduction {α : Type} {l r : List α} (hl : l.Nodup) (hr : r.Nodup)
    (hd : ∀ x ∈ l, x ∈ r → False) : (l++r).Nodup := by
  induction l with
  | nil => exact hr
  | cons a l ih =>
    simp only [List.cons_append,List.nodup_cons] at hl ⊢
    refine ⟨?_,ih hl.2 (fun x hx => hd x (List.mem_cons_of_mem _ hx))⟩
    intro h; exact (List.mem_append.mp h).elim hl.1 (hd a List.mem_cons_self)

private theorem size_eq_of_vertex_sets {t : RootedTree} {l : List Address} (hl : l.Nodup)
    (h : ∀ x, x ∈ t.vertices ↔ x ∈ l) : t.vertices.length = l.length :=
  Nat.le_antisymm (nodup_subset_length t.nodup hl (fun _ hx => (h _).mp hx))
    (nodup_subset_length hl t.nodup (fun _ hx => (h _).mpr hx))

/-- A finite embedding between trees of equal size has an inverse embedding. -/
theorem embeds_reverse_of_size_eq {s t : RootedTree} (he : Embeds s t)
    (hlen : s.vertices.length = t.vertices.length) : Embeds t s := by
  classical
  obtain ⟨f,hi,hf⟩ := he
  let F : Address → Address := fun x => if hx : x ∈ s.vertices then (f ⟨x,hx⟩).val else []
  have hF (x : Node s) : F x.val = (f x).val := by simp [F,x.property]
  have hm : (s.vertices.map F).Nodup := by
    apply nodup_map_reduction F s.nodup
    intro x hx y hy e
    let a : Node s := ⟨x,hx⟩
    let b : Node s := ⟨y,hy⟩
    have e' : F a.val = F b.val := e
    rw [hF,hF] at e'
    exact congrArg (fun z : Node s => z.val) (hi a b (Subtype.ext e'))
  have hsub : s.vertices.map F ⊆ t.vertices := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    let a : Node s := ⟨y,hy⟩
    change F a.val ∈ t.vertices
    rw [hF]; exact (f a).property
  have hs : ∀ y : Node t, ∃ x, f x = y := by
    intro y
    by_cases hy : y.val ∈ s.vertices.map F
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hy
      let a : Node s := ⟨x,hx⟩
      refine ⟨a,Subtype.ext ?_⟩
      exact (hF a).symm.trans e
    · have hs' : s.vertices.map F ⊆ t.vertices.erase y.val := by
        intro x hx
        exact t.nodup.mem_erase_iff.mpr ⟨fun e => hy (e ▸ hx),hsub hx⟩
      have hle := nodup_subset_length hm (t.nodup.erase _) hs'
      rw [List.length_map, hlen,List.length_erase_of_mem y.property] at hle
      have hp := List.length_pos_of_mem y.property
      omega
  let g (y : Node t) : Node s := Classical.choose (hs y)
  have hfg (y : Node t) : f (g y) = y := Classical.choose_spec (hs y)
  refine ⟨g,?_,?_⟩
  · intro x y e; exact (hfg x).symm.trans ((congrArg f e).trans (hfg y))
  · intro w u v hw
    obtain ⟨p,hp⟩ := meet_exists (g u).val (g v).val
    let P : Node s := ⟨p,s.prefixClosed _ _ (g u).property hp.1⟩
    have hk := hf P (g u) (g v) hp
    rw [hfg,hfg] at hk
    have he := hi P (g w) (Subtype.ext ((meet_unique hk hw).trans
      (congrArg (fun x : Node t => x.val) (hfg w)).symm))
    have hp' : Meet P.val (g u).val (g v).val := hp
    simpa [he] using hp'

private theorem prefix_eq_take {x p : Address} (h : Ancestor x p) : x = p.take x.length :=
  List.prefix_iff_eq_take.mp h

private def path (p : Address) : List Address := (List.range (p.length+1)).map (fun i => p.take i)

private theorem path_mem (p x : Address) : x ∈ path p ↔ Ancestor x p := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact List.take_prefix _ _
  · intro h
    exact List.mem_map.mpr ⟨x.length,List.mem_range.mpr (by have h' := ancestor_length h; omega),(prefix_eq_take h).symm⟩

private theorem path_nodup (p : Address) : (path p).Nodup := by
  apply nodup_map_reduction _ List.nodup_range
  intro i hi j hj e
  have hik := List.mem_range.mp hi
  have hjk := List.mem_range.mp hj
  have hle := congrArg List.length e
  simp only [List.length_take,Nat.min_eq_left (by omega : i ≤ p.length),Nat.min_eq_left (by omega : j ≤ p.length)] at hle
  exact hle

private theorem size_of_one_leaf {t : RootedTree} {p : Address} (hp : IsLeaf t p)
    (h : ∀ x, IsLeaf t x → x = p) : t.vertices.length = p.length+1 := by
  have he := size_eq_of_vertex_sets (path_nodup p) (fun x => by
    rw [path_mem]
    refine ⟨?_,fun h => t.prefixClosed _ _ hp.1 h⟩
    intro hx
    obtain ⟨y,hy,hxy⟩ := exists_leaf_above hx
    simpa [h y hy] using hxy)
  simpa [path] using he

private def pathTail (p : Address) (k : Nat) : List Address :=
  (List.range (p.length-k)).map (fun i => p.take (k+1+i))

private theorem pathTail_mem {p x : Address} {k : Nat} :
    x ∈ pathTail p k ↔ Ancestor x p ∧ k < x.length := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have hi' := List.mem_range.mp hi
    refine ⟨List.take_prefix _ _,?_⟩
    simp [Nat.min_eq_left (by omega : k+1+i ≤ p.length)]; omega
  · rintro ⟨h,hlen⟩
    have hle := ancestor_length h
    apply List.mem_map.mpr
    refine ⟨x.length-k-1,List.mem_range.mpr (by omega),?_⟩
    rw [show k+1+(x.length-k-1)=x.length by omega]
    exact (prefix_eq_take h).symm

private theorem pathTail_nodup (p : Address) (k : Nat) : (pathTail p k).Nodup := by
  apply nodup_map_reduction _ List.nodup_range
  intro i hi j hj e
  have hik := List.mem_range.mp hi
  have hjk := List.mem_range.mp hj
  have hle := congrArg List.length e
  simp only [List.length_take,Nat.min_eq_left (by omega : k+1+i ≤ p.length),Nat.min_eq_left (by omega : k+1+j ≤ p.length)] at hle
  omega

private theorem size_of_two_leaves {t : RootedTree} {p q w : Address} (hp : IsLeaf t p) (hq : IsLeaf t q)
    (h : ∀ x, IsLeaf t x → x = p ∨ x = q) (hm : Meet w p q) :
    t.vertices.length = p.length+1+(q.length-w.length) := by
  have hn : (path p ++ pathTail q w.length).Nodup := by
    apply nodup_append_reduction (path_nodup _) (pathTail_nodup _ _)
    intro x hx hx'
    have hx₁ := (path_mem _ _).mp hx
    have hx₂ := pathTail_mem.mp hx'
    have hle := ancestor_length (hm.2.2 _ hx₁ hx₂.1)
    omega
  have he := size_eq_of_vertex_sets hn (fun x => by
    rw [List.mem_append,path_mem,pathTail_mem]
    refine ⟨?_,fun hx => hx.elim (fun k => t.prefixClosed _ _ hp.1 k) (fun k => t.prefixClosed _ _ hq.1 k.1)⟩
    intro hx
    obtain ⟨y,hy,hxy⟩ := exists_leaf_above hx
    rcases h y hy with rfl | rfl
    · exact Or.inl hxy
    · by_cases hle : w.length < x.length
      · exact Or.inr ⟨hxy,hle⟩
      · exact Or.inl (ancestor_trans (ancestor_of_prefix_length hxy hm.2.1 (by omega)) hm.1))
  simpa [path,pathTail] using he

/-- The canonical tree has the same size and admits embeddings in both directions. -/
def SameShape (s t : RootedTree) : Prop := s.vertices.length = t.vertices.length ∧ Embeds s t ∧ Embeds t s

/-- Canonical reduction for the standard opening, directly from the address semantics. -/
theorem standard_opening_shapes (t : RootedTree) (hs : ¬ Embeds starTree t) (hc : ¬ Embeds combTree t) :
    (∃ n, SameShape (chainTree n) t) ∨ (∃ d a b, b ≤ a ∧ SameShape (forkTree d a b) t) := by
  classical
  obtain ⟨p,hp,_⟩ := exists_leaf_above t.root
  by_cases h : ∃ q, IsLeaf t q ∧ p ≠ q
  · obtain ⟨q,hq,hpq⟩ := h
    have honly (x : Address) (hx : IsLeaf t x) : x = p ∨ x = q := by
      by_cases hpx : x = p
      · exact Or.inl hpx
      · by_cases hqx : x = q
        · exact Or.inr hqx
        · exact ((star_or_comb_of_three_leaves hp hq hx hpq (Ne.symm hpx) (Ne.symm hqx)).elim hs hc).elim
    have build (x y : Address) (hx : IsLeaf t x) (hy : IsLeaf t y) (hne : x ≠ y)
        (honly : ∀ z, IsLeaf t z → z = x ∨ z = y) (hle : y.length ≤ x.length) :
        ∃ d a b, b ≤ a ∧ SameShape (forkTree d a b) t := by
      obtain ⟨w,hw⟩ := meet_exists x y
      have hk := strictMeet_of_incomp hw (leaf_incomparable hx hy hne) (leaf_incomparable hy hx (Ne.symm hne))
      have hlt₁ : w.length < x.length := by
        have hle₁ := ancestor_length hw.1
        exact (Nat.lt_of_le_of_ne hle₁ (fun e => hk.2.1 (ancestor_eq_of_length hw.1 e)))
      have hlt₂ : w.length < y.length := by
        have hle₂ := ancestor_length hw.2.1
        exact (Nat.lt_of_le_of_ne hle₂ (fun e => hk.2.2 (ancestor_eq_of_length hw.2.1 e)))
      let a := x.length-w.length-1
      let b := y.length-w.length-1
      have hab : b ≤ a := by dsimp [a,b]; omega
      have hsz : (forkTree w.length a b).vertices.length = t.vertices.length := by
        rw [forkTree_size,size_of_two_leaves hx hy honly hw]
        dsimp [a,b]; omega
      have he : Embeds (forkTree w.length a b) t := by
        apply forkTree_embeds_of_witness
        exact ⟨w,x,y,t.prefixClosed _ _ hx.1 hw.1,hx.1,hy.1,hw,Nat.le_refl _,by dsimp [a]; omega,by dsimp [b]; omega⟩
      exact ⟨w.length,a,b,hab,hsz,he,embeds_reverse_of_size_eq he hsz⟩
    rcases Nat.le_total q.length p.length with hqp | hpq'
    · exact Or.inr (build p q hp hq hpq honly hqp)
    · exact Or.inr (build q p hq hp (Ne.symm hpq) (fun z hz => (honly z hz).symm) hpq')
  · have honly (x : Address) (hx : IsLeaf t x) : x = p := by
      by_cases e : x = p
      · exact e
      · exact (h ⟨x,hx,Ne.symm e⟩).elim
    have hsz : (chainTree p.length).vertices.length = t.vertices.length := by
      rw [chainTree_size,size_of_one_leaf hp honly]
    have he := chainTree_embeds_tree_iff.mpr ⟨p,hp.1,Nat.le_refl _⟩
    exact Or.inl ⟨p.length,hsz,he,embeds_reverse_of_size_eq he hsz⟩

theorem sameShape_embeds_iff {s t u v : RootedTree} (hs : SameShape s t) (hu : SameShape u v) :
    Embeds s u ↔ Embeds t v :=
  ⟨fun h => embeds_trans (embeds_trans hs.2.2 h) hu.2.1,
   fun h => embeds_trans (embeds_trans hs.2.1 h) hu.2.2⟩

/-- In the standard opening model, a chain embeds in a sorted fork exactly up to its height. -/
theorem chainTree_embeds_forkTree_iff {n t a b : Nat} (hab : b ≤ a) :
    Embeds (chainTree n) (forkTree t a b) ↔ n ≤ t+a+1 := by
  rw [chainTree_embeds_tree_iff]
  constructor
  · rintro ⟨x,hx,hl⟩
    rcases mem_forkTree.mp hx with ⟨i,hi,e⟩ | ⟨i,hi,e⟩ | ⟨i,hi,e⟩
    · rw [e,List.length_replicate] at hl; omega
    · rw [e,armAddr_length] at hl; omega
    · rw [e,armAddr_length] at hl; omega
  · intro h
    refine ⟨armAddr t 0 a,mem_forkTree.mpr (Or.inr (Or.inl ⟨a,Nat.le_refl _,rfl⟩)),?_⟩
    rw [armAddr_length]; omega

end WeakTree3

/-! === inline module CaterpillarOpening === -/
/-! The caterpillar reduction after the three-leaf star and the four-edge
balanced fork. Addresses measure depth in edges. -/
namespace WeakTree3.CaterpillarOpening

/-- A vertex of maximum depth. Its root path is a choice of spine. -/
def Deepest (t : RootedTree) (p : Address) : Prop :=
  p ∈ t.vertices ∧ ∀ x ∈ t.vertices, x.length ≤ p.length

/-- Every vertex outside the chosen spine is exactly one edge beyond its
attachment to the spine; no two extra leaves attach to the same vertex. -/
structure Spine (t : RootedTree) (p : Address) : Prop where
  deepest : Deepest t p
  side : ∀ x ∈ t.vertices, ¬ Ancestor x p →
    ∃ w, Meet w x p ∧ x.length = w.length + 1
  unique : ∀ {x y w}, x ∈ t.vertices → y ∈ t.vertices →
    ¬ Ancestor x p → ¬ Ancestor y p → Meet w x p → Meet w y p → x = y

private theorem strict_of_offSpine {t : RootedTree} {p x w : Address}
    (hp : Deepest t p) (hx : x ∈ t.vertices) (off : ¬ Ancestor x p)
    (hm : Meet w x p) : StrictMeet w x p := by
  refine ⟨hm, fun e => off (e ▸ hm.2.1), ?_⟩
  intro e
  subst w
  have he : p.length = x.length := Nat.le_antisymm (ancestor_length hm.1) (hp.2 x hx)
  have e := ancestor_eq_of_length hm.1 he
  exact off (e ▸ ancestor_refl p)

private theorem side_depth {t : RootedTree} {p x w : Address}
    (avoid : ¬ Embeds (forkTree 0 1 1) t) (hp : Deepest t p)
    (hx : x ∈ t.vertices) (off : ¬ Ancestor x p) (hm : Meet w x p) :
    x.length = w.length + 1 := by
  have hs := strict_of_offSpine hp hx off hm
  have hle := ancestor_length hm.1
  have he : w.length ≠ x.length := fun e => hs.2.1 (ancestor_eq_of_length hm.1 e)
  by_cases h : w.length + 2 ≤ x.length
  · exact False.elim (avoid (forkTree_embeds_of_witness
      ⟨w,x,p,t.prefixClosed _ _ hx hm.1,hx,hp.1,hm,by omega,by omega,
       by have := hp.2 x hx; omega⟩))
  · omega

private theorem side_unique {t : RootedTree} {p x y w : Address}
    (star : ¬ Embeds starTree t) (hp : Deepest t p)
    (hx : x ∈ t.vertices) (hy : y ∈ t.vertices)
    (hxm : Meet w x p) (hym : Meet w y p)
    (dx : x.length = w.length+1) (dy : y.length = w.length+1)
    (off : ¬ Ancestor x p) : x = y := by
  by_cases hxy : x = y
  · exact hxy
  · obtain ⟨z,hz⟩ := meet_exists x y
    have hwz := hz.2.2 w hxm.1 hym.1
    have hzlt : z.length < x.length := by
      have hle := ancestor_length hz.1
      by_cases hl : z.length = x.length
      · have ex := ancestor_eq_of_length hz.1 hl
        have ey := ancestor_eq_of_length hz.2.1 (by omega)
        exact (hxy (ex.symm.trans ey)).elim
      · omega
    have e : w = z := ancestor_eq_of_length hwz (by have := ancestor_length hwz; omega)
    subst z
    have hxp := strict_of_offSpine hp hx off hxm
    exact (star (star_embeds_of_meet3
      (t.prefixClosed _ _ hx hxm.1) hx hy hp.1
      ⟨hz, by intro e; rw [← e] at dx; omega, by intro e; rw [← e] at dy; omega⟩
      hxp ⟨hym, by intro e; rw [← e] at dy; omega, hxp.2.2⟩)).elim

/-- Precisely the structural shape needed after these two opening trees. -/
theorem spine_of_opening (t : RootedTree) (star : ¬ Embeds starTree t)
    (avoid : ¬ Embeds (forkTree 0 1 1) t) : ∃ p, Spine t p := by
  obtain ⟨p,hp,hd⟩ : ∃ p, Deepest t p := by
    have aux : ∀ xs : List Address, [] ∈ xs → ∃ p ∈ xs, ∀ x ∈ xs, x.length ≤ p.length := by
      intro xs h
      let p := xs.foldl (fun x y => if x.length < y.length then y else x) []
      have fold : ∀ (ys : List Address) (q : Address),
          ys.foldl (fun x y => if x.length < y.length then y else x) q ∈ q::ys ∧
          ∀ x ∈ q::ys, x.length ≤ (ys.foldl (fun x y => if x.length < y.length then y else x) q).length := by
        intro ys
        induction ys with
        | nil => simp
        | cons y ys ih =>
          intro q
          rw [List.foldl_cons]
          by_cases hqy : q.length < y.length
          · simp only [hqy, if_true]
            obtain ⟨hm, hmax⟩ := ih y
            exact ⟨List.mem_cons_of_mem _ hm, fun x hx => (List.mem_cons.mp hx).elim
              (fun e => e ▸ Nat.le_trans (Nat.le_of_lt hqy) (hmax y (by simp))) (hmax x)⟩
          · simp only [hqy, if_false]
            obtain ⟨hm, hmax⟩ := ih q
            refine ⟨?_, ?_⟩
            · rcases List.mem_cons.mp hm with e | e
              · exact List.mem_cons.mpr (Or.inl e)
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact hmax x (by simp)
              · rcases List.mem_cons.mp hx with rfl | hx
                · exact Nat.le_trans (Nat.le_of_not_gt hqy) (hmax q (by simp))
                · exact hmax x (List.mem_cons_of_mem _ hx)
      have hh := fold xs []
      exact ⟨p, (List.mem_cons.mp hh.1).elim (fun e => by simpa only [p, e] using h) id,
        fun x hx => hh.2 x (List.mem_cons_of_mem _ hx)⟩
    exact aux t.vertices t.root
  refine ⟨p, ⟨⟨hp,hd⟩, ?_, ?_⟩⟩
  · intro x hx off
    obtain ⟨w,hm⟩ := meet_exists x p
    exact ⟨w,hm,side_depth avoid ⟨hp,hd⟩ hx off hm⟩
  · intro x y w hx hy offx offy hmx hmy
    exact side_unique star ⟨hp,hd⟩ hx hy hmx hmy
      (side_depth avoid ⟨hp,hd⟩ hx offx hmx) (side_depth avoid ⟨hp,hd⟩ hy offy hmy) offx

end WeakTree3.CaterpillarOpening

/-! === inline module CaterpillarOpeningCoordinates === -/
namespace WeakTree3.CaterpillarOpening

/-- An extra leaf attached at spine depth `d`. -/
def ForkAt (t : RootedTree) (p : Address) (d : Nat) : Prop :=
  ∃ x ∈ t.vertices, ¬ Ancestor x p ∧ x.length = d + 1

theorem side_meet {t : RootedTree} {p x : Address} (h : Spine t p)
    (hx : x ∈ t.vertices) (off : ¬ Ancestor x p) :
    Meet (p.take (x.length-1)) x p := by
  obtain ⟨w,hw,hd⟩ := h.side x hx off
  have e : x.length-1 = w.length := by omega
  rw [e, ← List.prefix_iff_eq_take.mp hw.2.1]
  exact hw

theorem side_same_depth {t : RootedTree} {p x y : Address} (h : Spine t p)
    (hx : x ∈ t.vertices) (hy : y ∈ t.vertices)
    (offx : ¬ Ancestor x p) (offy : ¬ Ancestor y p) (he : x.length = y.length) : x = y := by
  apply h.unique hx hy offx offy (side_meet h hx offx)
  rw [he]
  exact side_meet h hy offy

theorem fork_depth_lt {t : RootedTree} {p : Address} (h : Spine t p) {d : Nat}
    (hd : ForkAt t p d) : d < p.length := by
  obtain ⟨x,hx,_,hxd⟩ := hd
  have := h.deepest.2 x hx
  omega

/-- A side vertex cannot be an ancestor of any other vertex. -/
theorem side_isLeaf {t : RootedTree} {p x : Address} (h : Spine t p)
    (hx : x ∈ t.vertices) (off : ¬ Ancestor x p) : IsLeaf t x := by
  refine ⟨hx, ?_⟩
  intro y hy hxy
  by_cases hon : Ancestor y p
  · exact (off (ancestor_trans hxy hon)).elim
  · obtain ⟨w,hw,hd⟩ := h.side y hy hon
    have hle := ancestor_length hxy
    by_cases he : x.length = y.length
    · exact ancestor_eq_of_length hxy he
    · have hw' : Ancestor x w := ancestor_of_prefix_length hxy hw.1 (by omega)
      exact (off (ancestor_trans hw' hw.2.1)).elim

/-- The spine vertex at the attachment depth of `x`, or `x` itself on-spine. -/
def attachment (p x : Address) : Nat := if Ancestor x p then x.length else x.length-1

theorem attachment_le {t : RootedTree} {p x : Address} (h : Spine t p) (hx : x ∈ t.vertices) :
    attachment p x ≤ p.length := by
  unfold attachment
  split
  · exact ancestor_length ‹_›
  · have := h.deepest.2 x hx; omega

theorem prefix_attachment {t : RootedTree} {p x : Address} (h : Spine t p) (hx : x ∈ t.vertices) :
    Ancestor (p.take (attachment p x)) x := by
  unfold attachment
  split
  · rw [← List.prefix_iff_eq_take.mp ‹Ancestor x p›]; exact ancestor_refl _
  · exact (side_meet h hx ‹_›).1

theorem attachment_eq_spine {t : RootedTree} {p x : Address} (h : Spine t p) (hx : x ∈ t.vertices)
    {z : Address} (hz : Ancestor z p) :
    Ancestor z x ↔ z.length ≤ attachment p x := by
  constructor
  · intro hz'
    unfold attachment
    split
    · exact ancestor_length hz'
    · have hh := (side_meet h hx ‹¬ Ancestor x p›).2.2 z hz' hz
      have hl := ancestor_length hh
      simpa [List.length_take, Nat.min_eq_left (show x.length-1 ≤ p.length from
         Nat.le_trans (Nat.sub_le _ _) (h.deepest.2 x hx))] using hl
  · intro hle
    rw [List.prefix_iff_eq_take.mp hz]
    exact ancestor_trans (List.take_prefix_take_left hle) (prefix_attachment h hx)

/-- Two distinct vertices have the spine vertex at the smaller attachment depth as their meet. -/
theorem meet_of_coords {t : RootedTree} {p x y : Address} (h : Spine t p)
    (hx : x ∈ t.vertices) (hy : y ∈ t.vertices) (hne : x ≠ y) :
    Meet (p.take (min (attachment p x) (attachment p y))) x y := by
  let k := min (attachment p x) (attachment p y)
  have hk : k ≤ p.length := Nat.le_trans (Nat.min_le_left _ _) (attachment_le h hx)
  have on : Ancestor (p.take k) p := List.take_prefix _ _
  have len : (p.take k).length = k := by simp [Nat.min_eq_left hk]
  refine ⟨(attachment_eq_spine h hx on).mpr (by rw [len]; exact Nat.min_le_left _ _),
    (attachment_eq_spine h hy on).mpr (by rw [len]; exact Nat.min_le_right _ _), ?_⟩
  intro a ax ay
  have am := t.prefixClosed _ _ hx ax
  have on' : Ancestor a p := by
    by_cases ha : Ancestor a p
    · exact ha
    · have al := side_isLeaf h am ha
      exact (hne ((al.2 x hx ax).symm.trans (al.2 y hy ay))).elim
  have ha : a.length ≤ k := Nat.le_min.mpr ⟨(attachment_eq_spine h hx on').mp ax,
    (attachment_eq_spine h hy on').mp ay⟩
  rw [List.prefix_iff_eq_take.mp on']
  exact List.take_prefix_take_left ha

/-- A monotone matching of spine depths and fork positions gives a genuine tree embedding. -/
theorem embeds_of_spine_match {s t : RootedTree} {p q : Address} (hs : Spine s p) (ht : Spine t q)
    (f : Nat → Nat) (strict : ∀ {i j}, i ≤ p.length → j ≤ p.length → i < j → f i < f j)
    (bound : ∀ i ≤ p.length, f i ≤ q.length)
    (forks : ∀ i, ForkAt s p i → ForkAt t q (f i)) : Embeds s t := by
  classical
  let model (x : Node s) : Prop := Ancestor x.val p
  have model_iff (x : Node s) : model x ↔ Ancestor x.val p := Iff.rfl
  have exists_target (x : Node s) (off : ¬ model x) :
      ∃ y ∈ t.vertices, ¬ Ancestor y q ∧ y.length = f (attachment p x.val)+1 := by
    change ¬ Ancestor x.val p at off
    have hpos : 0 < x.val.length := by
      by_cases he : x.val = []
      · exact (off (he ▸ ancestor_nil p)).elim
      · exact List.length_pos_iff.mpr he
    apply forks
    refine ⟨x.val,x.property,off,?_⟩
    simp only [attachment, if_neg off]; omega
  let out (x : Node s) : Node t := if on : model x then
    ⟨q.take (f x.val.length), t.prefixClosed _ _ ht.deepest.1 (List.take_prefix _ _)⟩
    else ⟨Classical.choose (exists_target x on), (Classical.choose_spec (exists_target x on)).1⟩
  have on_iff (x : Node s) : Ancestor (out x).val q ↔ model x := by
    by_cases h : model x
    · constructor
      · intro _; exact h
      · intro _
        simp only [out, dif_pos h]
        exact List.take_prefix _ _
    · simp [out,h,(Classical.choose_spec (exists_target x h)).2.1]
  have attach (x : Node s) : attachment q (out x).val = f (attachment p x.val) := by
    by_cases h : model x
    · have hin := (on_iff x).mpr h
      unfold attachment
      rw [if_pos hin, if_pos ((model_iff x).mp h)]
      simp [out,h,Nat.min_eq_left (bound _ (ancestor_length h))]
    · have hout := fun hh => h ((on_iff x).mp hh)
      unfold attachment
      have ho := fun hh => h ((model_iff x).mpr hh)
      rw [if_neg hout, if_neg ho]
      have he := (Classical.choose_spec (exists_target x h)).2.2
      have rhs : attachment p x.val = x.val.length - 1 := if_neg ho
      have hout' : (out x).val = Classical.choose (exists_target x h) := by
        simp only [out, dif_neg h]
      rw [hout', ← rhs, he, Nat.add_sub_cancel]
  have f_inj (i j : Nat) (hi : i ≤ p.length) (hj : j ≤ p.length) (e : f i = f j) : i = j := by
    by_cases hij : i < j
    · have := strict hi hj hij; omega
    · by_cases hji : j < i
      · have := strict hj hi hji; omega
      · omega
  have out_inj (x y : Node s) (he : out x = out y) : x = y := by
    have e : attachment p x.val = attachment p y.val := f_inj _ _ (attachment_le hs x.property)
      (attachment_le hs y.property) (by rw [← attach, ← attach, he])
    have iff : model x ↔ model y := by rw [← on_iff, ← on_iff,he]
    apply Subtype.ext
    by_cases hx : model x
    · have hy := iff.mp hx
      have he' : x.val.length = y.val.length := by simpa [attachment,(model_iff x).mp hx,(model_iff y).mp hy] using e
      exact ancestor_eq_of_length (ancestor_of_prefix_length hx hy (Nat.le_of_eq he')) he'
    · have hy := fun hh => hx (iff.mpr hh)
      have hpos (z : Node s) (hz : ¬ model z) : 0 < z.val.length := by
        apply List.length_pos_iff.mpr
        intro e; exact hz ((model_iff z).mpr (e ▸ ancestor_nil p))
      have he' : x.val.length = y.val.length := by
        have hx' := fun hh => hx ((model_iff x).mpr hh)
        have hy' := fun hh => hy ((model_iff y).mpr hh)
        simp only [attachment, if_neg hx', if_neg hy'] at e
        have := hpos x hx
        have := hpos y hy
        omega
      exact side_same_depth hs x.property y.property hx hy he'
  refine ⟨out,out_inj,?_⟩
  intro w x y he
  by_cases hxy : x = y
  · subst y
    have hw : w = x := Subtype.ext (meet_unique he (meet_of_ancestor (ancestor_refl _)))
    subst w
    exact meet_of_ancestor (ancestor_refl _)
  · have e := meet_unique he (meet_of_coords hs x.property y.property (fun e => hxy (Subtype.ext e)))
    let k := min (attachment p x.val) (attachment p y.val)
    have hk : k ≤ p.length := Nat.le_trans (Nat.min_le_left _ _) (attachment_le hs x.property)
    have hw : model w := by
      change Ancestor w.val p
      rw [show w.val = p.take k from e]
      exact List.take_prefix _ _
    have wl : w.val.length = k := by rw [e]; simp [k,Nat.min_eq_left hk]
    have fm : f k = min (f (attachment p x.val)) (f (attachment p y.val)) := by
      have hx := attachment_le hs x.property
      have hy := attachment_le hs y.property
      let a := attachment p x.val
      let b := attachment p y.val
      change f (min a b) = min (f a) (f b)
      have mono (i j : Nat) (hi : i ≤ p.length) (hj : j ≤ p.length) (hij : i ≤ j) : f i ≤ f j := by
        rcases Nat.lt_or_eq_of_le hij with hl | rfl
        · exact Nat.le_of_lt (strict hi hj hl)
        · exact Nat.le_refl _
      rcases Nat.le_total a b with hab | hba
      · rw [Nat.min_eq_left hab, Nat.min_eq_left (mono _ _ hx hy hab)]
      · rw [Nat.min_eq_right hba, Nat.min_eq_right (mono _ _ hy hx hba)]
    have eout : (out w).val = q.take (min (attachment q (out x).val) (attachment q (out y).val)) := by
      rw [attach, attach, ← fm]
      simp [out,hw,wl]
    rw [eout]
    exact meet_of_coords ht (out x).property (out y).property (fun e => hxy (out_inj _ _ (Subtype.ext e)))

end WeakTree3.CaterpillarOpening

/-! === inline module CaterpillarOpeningSize === -/
namespace WeakTree3.CaterpillarOpening

/-- The extra-leaf depths, with one entry per fork; their order is immaterial. -/
def forkDepths (t : RootedTree) (p : Address) : List Nat :=
  (t.vertices.filter (fun x => decide (¬ Ancestor x p))).map (fun x => x.length-1)

theorem mem_forkDepths {t : RootedTree} {p : Address} {d : Nat} :
    d ∈ forkDepths t p ↔ ForkAt t p d := by
  simp only [forkDepths, List.mem_map, List.mem_filter, decide_eq_true_eq, ForkAt]
  constructor
  · rintro ⟨x,⟨hx,ho⟩,he⟩
    have hpos : 0 < x.length := List.length_pos_iff.mpr (fun e => ho (e ▸ ancestor_nil p))
    exact ⟨x,hx,ho,by omega⟩
  · rintro ⟨x,hx,ho,he⟩
    exact ⟨x,⟨hx,ho⟩,by omega⟩

private theorem nodup_map_on {α β : Type} {l : List α} (f : α → β) (hl : l.Nodup)
    (hf : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.nodup_cons,List.map_cons,List.mem_map] at hl ⊢
    refine ⟨?_, ih hl.2 (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    rintro ⟨b,hb,e⟩
    have h := hf b (List.mem_cons_of_mem _ hb) a List.mem_cons_self e
    exact hl.1 (h ▸ hb)

theorem forkDepths_nodup {t : RootedTree} {p : Address} (h : Spine t p) : (forkDepths t p).Nodup := by
  apply nodup_map_on _ (t.nodup.filter _)
  intro x hx y hy e
  simp only [List.mem_filter,decide_eq_true_eq] at hx hy
  have hpos (z : Address) (hz : ¬ Ancestor z p) : 0 < z.length :=
    List.length_pos_iff.mpr (fun e => hz (e ▸ ancestor_nil p))
  have := hpos x hx.2
  have := hpos y hy.2
  exact side_same_depth h hx.1 hy.1 hx.2 hy.2 (by omega)

private theorem length_of_nodup_same {α : Type} [DecidableEq α] {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (h : ∀ x, x ∈ xs ↔ x ∈ ys) : xs.length = ys.length := by
  have aux : ∀ (l r : List α), l.Nodup → r.Nodup → l ⊆ r → l.length ≤ r.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro r hl hr hs
      have har := hs List.mem_cons_self
      have hsub : l ⊆ r.erase a := by
        intro x hx
        exact (hr.mem_erase_iff).mpr ⟨fun e => (List.nodup_cons.mp hl).1 (e ▸ hx), hs (List.mem_cons_of_mem _ hx)⟩
      have hle := ih _ (List.nodup_cons.mp hl).2 (hr.erase _) hsub
      rw [List.length_erase_of_mem har] at hle
      have hpos : 0 < r.length := List.length_pos_of_mem har
      simp only [List.length_cons]
      omega
  exact Nat.le_antisymm (aux _ _ hx hy (fun _ h' => (h _).mp h'))
    (aux _ _ hy hx (fun _ h' => (h _).mpr h'))

/-- Size is spine length in vertices, plus the number of fork attachments. -/
theorem size_eq {t : RootedTree} {p : Address} (h : Spine t p) :
    t.vertices.length = p.length + 1 + (forkDepths t p).length := by
  let on := t.vertices.filter (fun x => decide (Ancestor x p))
  let path := (List.range (p.length+1)).map (fun n => p.take n)
  have path_nodup : path.Nodup := by
    apply nodup_map_on _ List.nodup_range
    intro x hx y hy he
    have lx := List.mem_range.mp hx
    have ly := List.mem_range.mp hy
    have len := congrArg List.length he
    simpa only [List.length_take, Nat.min_eq_left (Nat.lt_succ_iff.mp lx),
      Nat.min_eq_left (Nat.lt_succ_iff.mp ly)] using len
  have eqmem (x : Address) : x ∈ on ↔ x ∈ path := by
    simp only [on, path, List.mem_filter, decide_eq_true_eq, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨hx,hxp⟩
      exact ⟨x.length,by have := ancestor_length hxp; omega,(List.prefix_iff_eq_take.mp hxp).symm⟩
    · rintro ⟨n,hn,rfl⟩
      have hp := List.take_prefix n p
      exact ⟨t.prefixClosed _ _ h.deepest.1 hp,hp⟩
  have hel := length_of_nodup_same (t.nodup.filter _) path_nodup eqmem
  have pl : path.length = p.length+1 := by simp [path]
  rw [pl] at hel
  have splitLen : ∀ xs : List Address, (xs.filter (fun x => decide (Ancestor x p))).length +
      (xs.filter (fun x => decide (¬ Ancestor x p))).length = xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => by_cases e : Ancestor x p <;> simp [e] at * <;> omega
  have e := splitLen t.vertices
  change on.length + _ = _ at e
  rw [hel] at e
  simpa [forkDepths] using e.symm

end WeakTree3.CaterpillarOpening

/-! === inline module CaterpillarOpeningCanonical === -/
namespace WeakTree3.CaterpillarOpening

/-- Caterpillar with a zero-address spine and a one-edge side leaf at each listed depth. -/
def canonical (n : Nat) (ds : List Nat) (nd : ds.Nodup) (lt : ∀ d ∈ ds, d < n) : RootedTree where
  vertices := line n ++ ds.map (fun d => armAddr d 0 0)
  nodup := by
    have ns : (ds.map (fun d => armAddr d 0 0)).Nodup := by
      induction ds with
      | nil => simp
      | cons d xs ih =>
        apply List.nodup_cons.mpr
        refine ⟨?_, ih (List.nodup_cons.mp nd).2 (fun i hi => lt i (by simp [hi]))⟩
        intro hm
        obtain ⟨i,hi,e⟩ := List.mem_map.mp hm
        have le := congrArg List.length e
        simp only [armAddr_length] at le
        have eq : i = d := by omega
        exact (List.nodup_cons.mp nd).1 (eq ▸ hi)
    have hd : ∀ a ∈ line n, a ∉ ds.map (fun d => armAddr d 0 0) := by
      intro a ha hb
      obtain ⟨i,_,e⟩ := mem_line.mp ha
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp hb
      have hon : Ancestor (armAddr d 0 0) (Z i) := e ▸ ancestor_refl _
      obtain ⟨k,_,h⟩ := ancestor_Z_iff.mp hon
      have hn : 1 ∈ armAddr d 0 0 := by simp [armAddr]
      rw [h] at hn
      simp at hn
    have aux : ∀ (xs ys : List Address), xs.Nodup → ys.Nodup → (∀ a ∈ xs, a ∉ ys) → (xs++ys).Nodup := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        intro ys hn hy hd'
        refine List.nodup_cons.mpr ⟨?_,ih ys (List.nodup_cons.mp hn).2 hy (fun a ha => hd' a (by simp [ha]))⟩
        intro hx
        exact (List.mem_append.mp hx).elim (List.nodup_cons.mp hn).1 (hd' x List.mem_cons_self)
    exact aux _ _ (line_nodup n) ns hd
  root := List.mem_append.mpr (Or.inl (mem_line.mpr ⟨0,by omega,rfl⟩))
  prefixClosed := by
    intro u v hv h
    rcases List.mem_append.mp hv with hon | hoff
    · obtain ⟨i,hi,rfl⟩ := mem_line.mp hon
      obtain ⟨j,hj,rfl⟩ := ancestor_Z_iff.mp h
      exact List.mem_append.mpr (Or.inl (mem_line.mpr ⟨j,by omega,rfl⟩))
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hoff
      rcases ancestor_arm_split h with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
      · exact List.mem_append.mpr (Or.inl (mem_line.mpr ⟨j,by have := lt d hd; omega,rfl⟩))
      · have e : j = 0 := by omega
        subst j
        exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨d,hd,rfl⟩))

private theorem off_canon {d n : Nat} : ¬ Ancestor (armAddr d 0 0) (Z n) := by
  intro h
  obtain ⟨k,_,eq⟩ := ancestor_Z_iff.mp h
  have hn : 1 ∈ armAddr d 0 0 := by simp [armAddr]
  rw [eq] at hn
  simp at hn

@[simp] theorem mem_canonical {n ds nd lt x} : x ∈ (canonical n ds nd lt).vertices ↔
    (∃ i, i ≤ n ∧ x = Z i) ∨ (∃ d ∈ ds, x = armAddr d 0 0) := by
  simp only [canonical, List.mem_append, mem_line, List.mem_map]
  constructor
  · rintro (h | ⟨d,hd,rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨d,hd,rfl⟩
  · rintro (h | ⟨d,hd,rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨d,hd,rfl⟩

@[simp] theorem canonical_size (n ds nd lt) : (canonical n ds nd lt).vertices.length = n+1+ds.length := by
  simp [canonical]

private theorem canonical_sideMeet {d n : Nat} (hd : d < n) :
    Meet (Z d) (armAddr d 0 0) (Z n) := by
  have he : Z n = Z d ++ 0 :: Z (n-d-1) := by
    have hn : n = d + (1+(n-d-1)) := by omega
    calc
      Z n = Z (d + (1+(n-d-1))) := congrArg Z hn
      _ = Z d ++ 0 :: Z (n-d-1) := by
        change List.replicate (d + (1+(n-d-1))) 0 = _
        rw [← List.replicate_append_replicate]
        rw [Nat.add_comm 1 (n-d-1), List.replicate_succ]
  rw [he]
  exact meet_diverge (by decide)

/-- The indicated zero path realizes the canonical coordinates. -/
theorem canonical_spine (n ds nd lt) : Spine (canonical n ds nd lt) (Z n) := by
  refine ⟨⟨mem_canonical.mpr (Or.inl ⟨n,Nat.le_refl _,rfl⟩),?_⟩,?_,?_⟩
  · intro x hx
    rcases mem_canonical.mp hx with ⟨i,hi,rfl⟩ | ⟨d,hd,rfl⟩
    · simpa using hi
    · simpa using Nat.succ_le_of_lt (lt d hd)
  · intro x hx off
    rcases mem_canonical.mp hx with ⟨i,hi,rfl⟩ | ⟨d,hd,rfl⟩
    · exact (off (Z_ancestor_Z_iff.mpr hi)).elim
    · exact ⟨Z d,canonical_sideMeet (lt d hd),by simp⟩
  · intro x y w hx hy offx offy hmx hmy
    rcases mem_canonical.mp hx with ⟨i,hi,rfl⟩ | ⟨d,hd,rfl⟩
    · exact (offx (Z_ancestor_Z_iff.mpr hi)).elim
    rcases mem_canonical.mp hy with ⟨i,hi,rfl⟩ | ⟨e,he,rfl⟩
    · exact (offy (Z_ancestor_Z_iff.mpr hi)).elim
    have h1 := meet_unique hmx (canonical_sideMeet (lt d hd))
    have h2 := meet_unique hmy (canonical_sideMeet (lt e he))
    have h3 := congrArg List.length (h1.symm.trans h2)
    have : d = e := by simpa using h3
    rw [this]

@[simp] theorem canonical_forkAt {n ds nd lt d} : ForkAt (canonical n ds nd lt) (Z n) d ↔ d ∈ ds := by
  constructor
  · rintro ⟨x,hx,hoff,hlen⟩
    rcases mem_canonical.mp hx with ⟨i,hi,rfl⟩ | ⟨e,he,rfl⟩
    · exact (hoff (Z_ancestor_Z_iff.mpr hi)).elim
    · have eq : e = d := by simpa using hlen
      exact eq ▸ he
  · intro hd
    exact ⟨armAddr d 0 0,mem_canonical.mpr (Or.inr ⟨d,hd,rfl⟩),off_canon,by simp⟩

/-- The chosen spine and fork depths describe an actual tree without changing
its size or either direction of embeddability. -/
theorem sameShape_canonical {t : RootedTree} {p : Address} (h : Spine t p) :
    SameShape (canonical p.length (forkDepths t p) (forkDepths_nodup h)
      (fun _ hd => fork_depth_lt h (mem_forkDepths.mp hd))) t := by
  let s := canonical p.length (forkDepths t p) (forkDepths_nodup h)
      (fun _ hd => fork_depth_lt h (mem_forkDepths.mp hd))
  have hs : Spine s (Z p.length) := canonical_spine _ _ _ _
  have he : Embeds s t := embeds_of_spine_match hs h id
    (fun _ _ hlt => hlt) (fun i hi => by simpa using hi)
    (fun _ hi => mem_forkDepths.mp (canonical_forkAt.mp hi))
  have hsize : s.vertices.length = t.vertices.length := by rw [size_eq h]; exact canonical_size _ _ _ _
  exact ⟨hsize,he,embeds_reverse_of_size_eq he hsize⟩

/-- A smaller third move may be enlarged by adding a unary stem above it.
This preserves the star and balanced-fork exclusions (both are characterized
by their forbidden branching patterns). The size and both embedding facts
are provided as separate lemmas below. -/
def extendSpine (n k : Nat) (ds : List Nat) (nd : ds.Nodup) (lt : ∀ d ∈ ds, d < n) : RootedTree :=
  canonical (n+k) (ds.map (fun d => d+k))
    (by
      induction ds with
      | nil => simp
      | cons d xs ih =>
        refine List.nodup_cons.mpr ⟨?_,ih (List.nodup_cons.mp nd).2 (fun d hd => lt d (by simp [hd]))⟩
        intro h
        obtain ⟨x,hx,e⟩ := List.mem_map.mp h
        have eq : x = d := by dsimp at e; omega
        exact (List.nodup_cons.mp nd).1 (eq ▸ hx))
    (by rintro _ hx; obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx; have := lt d hd; omega)

@[simp] theorem extendSpine_size (n k ds nd lt) :
    (extendSpine n k ds nd lt).vertices.length = (canonical n ds nd lt).vertices.length + k := by
  simp [extendSpine]; omega

theorem embeds_extendSpine (n k ds nd lt) : Embeds (canonical n ds nd lt) (extendSpine n k ds nd lt) := by
  apply embeds_of_spine_match (p := Z n) (q := Z (n+k)) (canonical_spine _ _ _ _)
    (canonical_spine _ _ _ _) (fun d => d+k)
  · intro i j _ _ h; omega
  · intro i hi
    simp at hi ⊢; omega
  · intro i hi
    have hm := canonical_forkAt.mp hi
    apply canonical_forkAt.mpr
    exact List.mem_map.mpr ⟨i,hm,rfl⟩

end WeakTree3.CaterpillarOpening

/-! === inline module CaterpillarOpeningNormalize === -/
namespace WeakTree3.CaterpillarOpening

private theorem coords_of_strictMeet {t : RootedTree} {p w x y : Address} (h : Spine t p)
    (hx : x ∈ t.vertices) (hy : y ∈ t.vertices) (hm : StrictMeet w x y) :
    Ancestor w p ∧ w.length = min (attachment p x) (attachment p y) := by
  have hxy : x ≠ y := by
    intro e
    subst y
    exact hm.2.1 (meet_unique hm.1 (meet_of_ancestor (ancestor_refl _)))
  have e := meet_unique hm.1 (meet_of_coords h hx hy hxy)
  rw [e]
  exact ⟨List.take_prefix _ _, by
    simp [Nat.min_eq_left (Nat.le_trans (Nat.min_le_left _ _) (attachment_le h hx))]⟩

theorem strictMeet_side_length {t : RootedTree} {p w x y : Address} (h : Spine t p)
    (hx : x ∈ t.vertices) (hy : y ∈ t.vertices) (hm : StrictMeet w x y) :
    ((¬ Ancestor x p) ∧ x.length = w.length+1) ∨
    ((¬ Ancestor y p) ∧ y.length = w.length+1) := by
  have orient {u v : Address} (hu : u ∈ t.vertices) (hv : v ∈ t.vertices)
      (hs : StrictMeet w u v) (hle : attachment p u ≤ attachment p v) :
      (¬ Ancestor u p) ∧ u.length = w.length+1 := by
    have len := (coords_of_strictMeet h hu hv hs).2
    rw [Nat.min_eq_left hle] at len
    by_cases on : Ancestor u p
    · simp only [attachment,if_pos on] at len
      exact (hs.2.1 (ancestor_eq_of_length hs.1.1 len)).elim
    · have hpos : 0 < u.length := List.length_pos_iff.mpr (fun e => on (e ▸ ancestor_nil p))
      simp only [attachment,if_neg on] at len
      exact ⟨on,by omega⟩
  rcases Nat.le_total (attachment p x) (attachment p y) with hl | hl
  · exact Or.inl (orient hx hy hm hl)
  · exact Or.inr (orient hy hx (strictMeet_comm hm) hl)

/-- Any spine of this kind rules out the balanced fork (two branches of depth two). -/
theorem avoids_balanced {t : RootedTree} {p : Address} (h : Spine t p) :
    ¬ Embeds (forkTree 0 1 1) t := by
  intro he
  obtain ⟨w,x,y,_,hx,hy,hm,_,hxl,hyl⟩ := forkTree_embeds_witness_iff.mp he
  have hs : StrictMeet w x y := ⟨hm, by intro e; rw [e] at hxl; omega,
    by intro e; rw [e] at hyl; omega⟩
  rcases strictMeet_side_length h hx hy hs with ⟨_,e⟩ | ⟨_,e⟩ <;> omega

/-- Three branches cannot diverge at a single vertex of a caterpillar. -/
theorem avoids_star {t : RootedTree} {p : Address} (h : Spine t p) : ¬ Embeds starTree t := by
  rintro ⟨f,fi,hmeet⟩
  let r : Node starTree := ⟨[],starTree.root⟩
  let a : Node starTree := ⟨[1], by decide⟩
  let b : Node starTree := ⟨[2], by decide⟩
  let c : Node starTree := ⟨[3], by decide⟩
  have makeMeet {u v : Node starTree} (hru : r ≠ u) (hrv : r ≠ v)
      (hm : Meet r.val u.val v.val) : StrictMeet (f r).val (f u).val (f v).val :=
      ⟨hmeet _ _ _ hm, fun e => hru (fi _ _ (Subtype.ext e)), fun e => hrv (fi _ _ (Subtype.ext e))⟩
  have ab : StrictMeet (f r).val (f a).val (f b).val := makeMeet (by decide) (by decide) (meet_diverge (p:=[]) (by decide))
  have ac : StrictMeet (f r).val (f a).val (f c).val := makeMeet (by decide) (by decide) (meet_diverge (p:=[]) (by decide))
  have bc : StrictMeet (f r).val (f b).val (f c).val := makeMeet (by decide) (by decide) (meet_diverge (p:=[]) (by decide))
  have off {u v : Node t} (hm : StrictMeet (f r).val u.val v.val)
      (len : u.val.length = (f r).val.length+1) : ¬ Ancestor u.val p →
        Meet (f r).val u.val p := by
    intro hoff
    obtain ⟨w,hw,hlen⟩ := h.side u.val u.property hoff
    have hw' : w = (f r).val := by
      have on := (coords_of_strictMeet h u.property v.property hm).1
      have hs := ancestor_of_prefix_length hw.2.1 on (by omega)
      exact ancestor_eq_of_length hs (by omega)
    simpa [hw'] using hw
  have atMost {u v z : Node t} (huv : StrictMeet (f r).val u.val v.val)
      (huz : StrictMeet (f r).val u.val z.val) (hvz : StrictMeet (f r).val v.val z.val)
      (hu : (¬ Ancestor u.val p) ∧ u.val.length = (f r).val.length+1)
      (hv : (¬ Ancestor v.val p) ∧ v.val.length = (f r).val.length+1) : False := by
    have e := h.unique u.property v.property hu.1 hv.1 (off huz hu.2 hu.1) (off hvz hv.2 hv.1)
    exact (strictMeet_not_ancestor huv) (e ▸ ancestor_refl _)
  rcases strictMeet_side_length h (f a).property (f b).property ab with ha | hb
  · rcases strictMeet_side_length h (f b).property (f c).property bc with hb | hc
    · exact atMost ab ac bc ha hb
    · exact atMost ac ab (strictMeet_comm bc) ha hc
  · rcases strictMeet_side_length h (f a).property (f c).property ac with ha | hc
    · exact atMost ab ac bc ha hb
    · exact atMost bc (strictMeet_comm ab) (strictMeet_comm ac) hb hc

/-- Normalize the third move to size six without weakening either previous exclusion. -/
theorem normalize_third (t : RootedTree) (hsize : t.vertices.length ≤ 6)
    (hstar : ¬ Embeds starTree t) (hfork : ¬ Embeds (forkTree 0 1 1) t) :
    ∃ s, s.vertices.length = 6 ∧ Embeds t s ∧ ¬ Embeds starTree s ∧
      ¬ Embeds (forkTree 0 1 1) s := by
  obtain ⟨p,hp⟩ := spine_of_opening t hstar hfork
  let n := p.length
  let ds := forkDepths t p
  have nd := forkDepths_nodup hp
  have lt : ∀ d ∈ ds, d < n := fun _ hd => fork_depth_lt hp (mem_forkDepths.mp hd)
  let k := 6 - t.vertices.length
  let s := extendSpine n k ds nd lt
  have hs : Spine s (Z (n+k)) := canonical_spine _ _ _ _
  have same : SameShape (canonical n ds nd lt) t := sameShape_canonical hp
  refine ⟨s,?_,embeds_trans same.2.2 (embeds_extendSpine _ _ _ _ _),avoids_star hs,avoids_balanced hs⟩
  change (extendSpine n k ds nd lt).vertices.length = 6
  rw [extendSpine_size, same.1]
  dsimp [k]
  omega

end WeakTree3.CaterpillarOpening

/-! === inline module CaterpillarOpeningCases === -/
namespace WeakTree3.CaterpillarOpening

/-- Encode the fork set by a bit mask. With three or more forks, later
arguments can reason directly with the attachment list instead. -/
def positions (n : Nat) (mask : Nat) : List Nat :=
  (List.range n).filter (fun i => mask.testBit i)

@[simp] theorem positions_mem {n mask i : Nat} : i ∈ positions n mask ↔ i < n ∧ mask.testBit i = true := by
  simp [positions]

/-- Binary choices for each spine position. -/
def forkSets : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (forkSets n).flatMap fun ds => [ds,ds++[n]]

theorem forkSets_mem_bounds {n : Nat} {ds : List Nat} (h : ds ∈ forkSets n) :
    ds.Nodup ∧ ∀ i ∈ ds, i < n := by
  induction n generalizing ds with
  | zero => simp [forkSets] at h; simp [h]
  | succ n ih =>
    obtain ⟨xs,hx,e⟩ := List.mem_flatMap.mp h
    obtain ⟨nd,lt⟩ := ih hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at e
    rcases e with rfl | rfl
    · exact ⟨nd,fun i hi => Nat.lt.step (lt i hi)⟩
    · refine ⟨?_,?_⟩
      · have appendEnd : ∀ (ys : List Nat), ys.Nodup → n ∉ ys → (ys++[n]).Nodup := by
          intro ys
          induction ys with
          | nil => simp
          | cons y ys ih =>
            intro hnd hn
            simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_singleton]
            exact ⟨fun e => e.elim (List.nodup_cons.mp hnd).1
              (fun e => hn (e ▸ List.mem_cons_self)),
              ih (List.nodup_cons.mp hnd).2 (fun hm => hn (List.mem_cons_of_mem _ hm))⟩
        exact appendEnd _ nd (fun hm => Nat.lt_irrefl _ (lt n hm))
      · intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · exact Nat.lt.step (lt i hi)
        · have he : i = n := List.mem_singleton.mp hi
          omega

theorem exists_forkSet {n : Nat} (P : Nat → Prop) [DecidablePred P] :
    ∃ ds ∈ forkSets n, ∀ i, i ∈ ds ↔ i < n ∧ P i := by
  induction n with
  | zero => exact ⟨[],by simp [forkSets],by simp⟩
  | succ n ih =>
    obtain ⟨ds,hm,hi⟩ := ih
    by_cases hp : P n
    · refine ⟨ds++[n],List.mem_flatMap.mpr ⟨ds,hm,by simp⟩,?_⟩
      intro i
      rw [List.mem_append, List.mem_singleton, hi i]
      constructor
      · rintro (h | rfl)
        · exact ⟨Nat.lt.step h.1,h.2⟩
        · exact ⟨Nat.lt_succ_self _,hp⟩
      · intro h
        by_cases e : i = n
        · exact Or.inr e
        · exact Or.inl ⟨by omega,h.2⟩
    · refine ⟨ds,List.mem_flatMap.mpr ⟨ds,hm,by simp⟩,?_⟩
      intro i
      rw [hi i]
      constructor
      · exact fun h => ⟨Nat.lt.step h.1,h.2⟩
      · intro h
        refine ⟨?_,h.2⟩
        by_cases e : i = n
        · exact (hp (e ▸ h.2)).elim
        · omega

/-- Build a shape-equivalent canonical model with attachment positions in
ascending spine order. `forkSets_mem_bounds` carries the valid-position data. -/
theorem exists_canonical_sorted (t : RootedTree) (p : Address) (hp : Spine t p) :
    ∃ ds, ∃ h : ds ∈ forkSets p.length,
      SameShape (canonical p.length ds (forkSets_mem_bounds h).1 (forkSets_mem_bounds h).2) t ∧
        (∀ i, i ∈ ds ↔ ForkAt t p i) := by
  classical
  obtain ⟨ds,hm,eq⟩ := exists_forkSet (n := p.length) (ForkAt t p)
  let s := canonical p.length ds (forkSets_mem_bounds hm).1 (forkSets_mem_bounds hm).2
  have hs : Spine s (Z p.length) := canonical_spine _ _ _ _
  have same (i : Nat) : ForkAt s (Z p.length) i ↔ ForkAt t p i :=
    canonical_forkAt.trans ((eq i).trans ⟨And.right,fun h => ⟨fork_depth_lt hp h,h⟩⟩)
  have he : Embeds s t := embeds_of_spine_match hs hp id (fun _ _ h => h)
    (fun _ h => by simpa using h) (fun i h => (same i).mp h)
  have hf : Embeds t s := embeds_of_spine_match hp hs id (fun _ _ h => h)
    (fun _ h => by simpa) (fun i h => (same i).mpr h)
  have le_of_Embeds {a b : RootedTree} (h : Embeds a b) : a.vertices.length ≤ b.vertices.length := by
    obtain ⟨f,fi,_⟩ := h
    let xs := a.vertices.attach.map f
    let ys := b.vertices.attach
    have hx : xs.Nodup := by
      have aux : ∀ l : List (Node a), l.Nodup → (l.map f).Nodup := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          intro hn
          refine List.nodup_cons.mpr ⟨?_,ih (List.nodup_cons.mp hn).2⟩
          intro hm
          obtain ⟨y,hy,e⟩ := List.mem_map.mp hm
          exact (List.nodup_cons.mp hn).1 (fi _ _ e ▸ hy)
      have proj_inj : ∀ (l : List (Node a)), (l.map Subtype.val).Nodup → l.Nodup := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          intro h
          refine List.nodup_cons.mpr ⟨?_,ih (List.nodup_cons.mp h).2⟩
          intro hx
          exact (List.nodup_cons.mp h).1 (List.mem_map_of_mem hx)
      apply aux
      apply proj_inj
      simpa using a.nodup
    have hs' : xs ⊆ ys := by intro x _; exact List.mem_attach _ _
    have le : xs.length ≤ ys.length := by
      have aux : ∀ ys zs : List (Node b), ys.Nodup → ys ⊆ zs → ys.length ≤ zs.length := by
        intro ys
        induction ys with
        | nil => simp
        | cons y ys ih =>
          intro zs hn sub
          have hy := sub List.mem_cons_self
          have sm : ys ⊆ zs.erase y := by
            intro z hz
            apply (List.mem_erase_of_ne (by intro e; exact (List.nodup_cons.mp hn).1 (e ▸ hz))).2
            exact sub (List.mem_cons_of_mem _ hz)
          have hsmall := ih _ (List.nodup_cons.mp hn).2 sm
          rw [List.length_erase_of_mem hy] at hsmall
          have hp := List.length_pos_of_mem hy
          simp only [List.length_cons]
          omega
      exact aux _ _ hx hs'
    simpa [xs,ys] using le
  exact ⟨ds,hm,⟨Nat.le_antisymm (le_of_Embeds he) (le_of_Embeds hf),he,hf⟩,
    fun i => (eq i).trans ⟨And.right,fun h => ⟨fork_depth_lt hp h,h⟩⟩⟩

/-- The eight legal normalized caterpillar codes (height in edges and fork positions). -/
def normalizedCodes : List (Nat × List Nat) :=
  [(5, []), (4,[0]), (4,[1]), (4,[2]), (4,[3]), (3,[0,1]), (3,[0,2]), (3,[1,2])]

private theorem normalizeCheck : (List.range 6).all (fun n => (forkSets n).all (fun ds =>
    decide (n+1+ds.length = 6 → (n,ds) ∈ normalizedCodes))) = true := by decide

theorem mem_normalizedCodes {n ds} (h : ds ∈ forkSets n) (hs : n+1+ds.length = 6) :
    (n,ds) ∈ normalizedCodes := by
  have hn : n ∈ List.range 6 := List.mem_range.mpr (by omega)
  have a := List.all_eq_true.mp normalizeCheck n hn
  have b := List.all_eq_true.mp a ds h
  exact (of_decide_eq_true b) hs

/-- Classify the actual normalized third move into the eight canonical cases. -/
theorem classify_third (t : RootedTree) (hsize : t.vertices.length = 6)
    (hstar : ¬ Embeds starTree t) (hfork : ¬ Embeds (forkTree 0 1 1) t) :
    ∃ n ds, ∃ h : ds ∈ forkSets n, (n,ds) ∈ normalizedCodes ∧
      SameShape (canonical n ds (forkSets_mem_bounds h).1 (forkSets_mem_bounds h).2) t := by
  obtain ⟨p,hp⟩ := spine_of_opening t hstar hfork
  obtain ⟨ds,hm,h,_⟩ := exists_canonical_sorted t p hp
  have hs := h.1
  rw [canonical_size,hsize] at hs
  exact ⟨p.length,ds,hm,mem_normalizedCodes hm hs,h⟩

end WeakTree3.CaterpillarOpening

/-! === inline module RowCharging === -/
/-! A generic row/exception charging bound with a budget growing by one
per move. Row covers may overlap: the input `row` assigns each move to just
one row, or to the exceptional moves. Ranks start at zero. -/
namespace WeakTree3.RowCharging

universe u v
variable {α : Type u} {ρ : Type v}


/-- `none` is an exceptional move; `some r` assigns the move to row `r`. -/
def exceptions (row : α → Option ρ) (xs : List α) : Nat :=
  (xs.filter fun x => (row x).isNone).length

/-- Along the history, earlier moves of the same row have larger rank. -/
def RowStrict (row : α → Option ρ) (rank : α → Nat) (xs : List α) : Prop :=
  xs.Pairwise fun x y => ∀ r, row x = some r → row y = some r → rank y < rank x

private theorem fits_filter_credit (size : α → Nat) (keep : α → Bool)
    {B : Nat} {xs : List α} (hf : Fits size B xs) :
    Fits size (B + (xs.filter fun x => !(keep x)).length) (xs.filter keep) := by
  induction xs generalizing B with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := hf
    have hind := ih ht
    cases h : keep x with
    | false => simpa [h, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hind
    | true =>
      simp only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, if_false, if_true]
      exact ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hind⟩

private theorem filter_lengths (keep : α → Bool) (xs : List α) :
    (xs.filter keep).length + (xs.filter fun x => !(keep x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : keep x <;> simp [h] <;> omega

private theorem descending_length (rank : α → Nat) (xs : List α) (k : Nat)
    (hs : xs.Pairwise fun x y => rank y < rank x) (hk : ∀ x ∈ xs, rank x < k) :
    xs.length ≤ k := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hhead, ht⟩ := List.pairwise_cons.mp hs
    have htail := ih (rank x) ht hhead
    have hx := hk x (by simp)
    simp only [List.length_cons]
    omega

/-- If at most `E` moves are exceptional, and every other move is assigned to a
row in `rows`, the final next budget is at most `(B+E) * 2^rows.length`.
Each rank need only be less than the size of the move to which it is assigned.
The list of rows need not be duplicate-free (duplicates only weaken the bound). -/
theorem final_budget_le [DecidableEq ρ] (size rank : α → Nat)
    (row : α → Option ρ) (rows : List ρ) (xs : List α) (B E : Nat)
    (hf : Fits size B xs) (hst : RowStrict row rank xs)
    (hcover : ∀ x ∈ xs, ∀ r, row x = some r → r ∈ rows)
    (hrank : ∀ x ∈ xs, ∀ r, row x = some r → rank x < size x)
    (hexc : exceptions row xs ≤ E) :
    B + xs.length ≤ (B+E) * 2^rows.length := by
  match xs with
  | [] =>
    have h : 1 ≤ 2^rows.length := Nat.pow_pos (by decide)
    simpa using calc
      B ≤ B+E := by omega
      _ = (B+E)*1 := by simp
      _ ≤ (B+E)*2^rows.length := Nat.mul_le_mul_left _ h
  | x :: xt =>
    have hx := hf.1
    have hfit := hf.2
    obtain ⟨hhead, hpair⟩ := List.pairwise_cons.mp hst
    cases he : row x with
    | none =>
      have hcount : 1 + exceptions row xt ≤ E := by
        simpa [exceptions, he, Nat.add_comm] using hexc
      have hrec := final_budget_le size rank row rows xt (B+1) (E-1) hfit hpair
        (fun y hy => hcover y (by simp [hy]))
        (fun y hy => hrank y (by simp [hy])) (by omega)
      have hB : B+1+(E-1) = B+E := by omega
      simpa [List.length_cons, hB, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec
    | some r =>
      -- Charge the whole first row now and delete it from the remaining history.
      -- Fits is preserved after raising the starting budget by the deleted count.
      let keep : α → Bool := fun y => decide (row y ≠ some r)
      let ys := (x::xt).filter keep
      let charged := ((x::xt).filter fun y => !(keep y)).length
      have hmem := hcover x (by simp) r he
      have hrows := List.length_erase_of_mem hmem
      have hrowspos := List.length_pos_of_mem hmem
      have hcharge : charged ≤ B := by
        have hp : (xt.filter (fun y => !(keep y))).Pairwise (fun a b => rank b < rank a) := by
          let p : α → Bool := fun y => !(keep y)
          have hi : xt.Pairwise (fun a b => p a = true → p b = true → rank b < rank a) := by
            apply hpair.imp
            intro a b hab ha hb
            exact hab r (by simpa [p, keep] using ha) (by simpa [p, keep] using hb)
          simpa [p] using (List.pairwise_filter (p := p)).mpr hi
        have hbelow : ∀ y ∈ xt.filter (fun y => !(keep y)), rank y < rank x := by
          intro y hy
          obtain ⟨hy, hrow⟩ := List.mem_filter.mp hy
          exact hhead y hy r he (by simpa [keep] using hrow)
        have ht := descending_length rank _ (rank x) hp hbelow
        have hr := hrank x (by simp) r he
        have hc : charged = 1 + (xt.filter (fun y => !(keep y))).length := by
          simp [charged, keep, he, Nat.add_comm]
        omega
      have hycover : ∀ y ∈ ys, ∀ s, row y = some s → s ∈ rows.erase r := by
        intro y hy s hs
        obtain ⟨hy, hk⟩ := List.mem_filter.mp hy
        have hne : s ≠ r := by simpa [keep, hs] using hk
        exact (List.mem_erase_of_ne hne).2 (hcover y hy s hs)
      have hyrank : ∀ y ∈ ys, ∀ s, row y = some s → rank y < size y :=
        fun y hy => hrank y (List.mem_filter.mp hy).1
      have hyexc : exceptions row ys ≤ E := by
        have hs : ys.Sublist (x::xt) := List.filter_sublist
        exact Nat.le_trans (hs.filter (fun y => (row y).isNone)).length_le hexc
      have hyfit : Fits size (B+charged) ys := fits_filter_credit size keep hf
      have hyst : RowStrict row rank ys := List.Pairwise.filter _ hst
      have hrec := final_budget_le size rank row (rows.erase r) ys (B+charged) E
        hyfit hyst hycover hyrank hyexc
      have hsum : ys.length + charged = (x::xt).length := filter_lengths keep _
      have hpow : 2^rows.length = 2 * 2^(rows.erase r).length := by
        have hlen : rows.length = (rows.erase r).length+1 := by omega
        rw [hlen, Nat.pow_succ, Nat.mul_comm]
      calc
        B + (x::xt).length = B + charged + ys.length := by omega
        _ ≤ (B+charged+E)*2^(rows.erase r).length := hrec
        _ ≤ (2*(B+E))*2^(rows.erase r).length := Nat.mul_le_mul_right _ (by omega)
        _ = (B+E)*2^rows.length := by rw [hpow]; ac_rfl
termination_by (rows.length, xs.length)
decreasing_by
  · simp_wf
    omega
  · simp_wf
    omega

/-- Derive strict row descent from a bad history: within a row, nondecreasing
rank would imply an embedding (or any other forbidden forward relation). -/
theorem rowStrict_of_bad (row : α → Option ρ) (rank : α → Nat) (embeds : α → α → Prop)
    {xs : List α} (hbad : xs.Pairwise fun x y => ¬ embeds x y)
    (hrow : ∀ x y r, row x = some r → row y = some r → rank x ≤ rank y → embeds x y) :
    RowStrict row rank xs :=
  hbad.imp (fun h r hx hy => Nat.lt_of_not_ge (fun hle => h (hrow _ _ r hx hy hle)))

private theorem length_le_cover [DecidableEq α] {xs ys : List α}
    (hn : xs.Nodup) (hc : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xt ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hn
    have hm := hc x (by simp)
    have hb := ih (ys := ys.erase x) ht (fun y hy =>
      (List.mem_erase_of_ne (by intro he; exact hx (he ▸ hy))).2 (hc y (by simp [hy])))
    have hl := List.length_erase_of_mem hm
    have hpos := List.length_pos_of_mem hm
    simp only [List.length_cons]
    omega

/-- Bound the exceptional count by an explicit point cover. This only needs
uniqueness of the exceptional subsequence. -/
theorem exceptions_le_cover [DecidableEq α] (row : α → Option ρ) (xs points : List α)
    (hn : (xs.filter fun x => (row x).isNone).Nodup)
    (hc : ∀ x ∈ xs, row x = none → x ∈ points) :
    exceptions row xs ≤ points.length :=
  length_le_cover hn (fun x hx =>
    let ⟨hm, he⟩ := List.mem_filter.mp hx
    hc x hm (by simpa using he))

/-- Row/point cover form of the bound. Reflexivity of the forbidden relation
makes the bad history duplicate-free, so each exceptional point is charged
at most once. This is the form used in the opening analyses. -/
theorem final_budget_le_of_cover [DecidableEq α] [DecidableEq ρ]
    (size rank : α → Nat) (row : α → Option ρ) (embeds : α → α → Prop)
    (rows : List ρ) (points xs : List α) (B : Nat)
    (hf : Fits size B xs) (hbad : xs.Pairwise fun x y => ¬ embeds x y)
    (hrefl : ∀ x, embeds x x)
    (hrow : ∀ x y r, row x = some r → row y = some r → rank x ≤ rank y → embeds x y)
    (hcover : ∀ x ∈ xs, ∀ r, row x = some r → r ∈ rows)
    (hrank : ∀ x ∈ xs, ∀ r, row x = some r → rank x < size x)
    (hpoints : ∀ x ∈ xs, row x = none → x ∈ points) :
    B + xs.length ≤ (B+points.length) * 2^rows.length := by
  have hnodup : xs.Nodup := hbad.imp (by
    intro x y h he
    subst y
    exact h (hrefl x))
  exact final_budget_le size rank row rows xs B points.length hf
    (rowStrict_of_bad row rank embeds hbad hrow) hcover hrank
    (exceptions_le_cover row xs points (List.Pairwise.filter _ hnodup) hpoints)

end WeakTree3.RowCharging

/-! === inline module CaterpillarOpeningSingle === -/
namespace WeakTree3.CaterpillarOpening

/-- A remaining fork at depth `i` with sufficient remaining height witnesses
an embedding of the normalized one-fork opening `(4,[k])`. -/
theorem single_embeds_of_position {t : RootedTree} {p : Address} (ht : Spine t p)
    {k : Nat} (hk : k < 4) {i : Nat} (hi : ForkAt t p i)
    (lo : k ≤ i) (room : 4-k ≤ p.length-i) :
    Embeds (canonical 4 [k] (by simp) (by simpa using hk)) t := by
  refine embeds_of_spine_match (canonical_spine 4 [k] _ _) ht
    (fun d => d+(i-k)) ?_ ?_ ?_
  · intro x y _ _ h
    omega
  · intro d hd
    simp only [List.length_replicate] at hd
    omega
  · intro d hd
    have h : d = k := List.mem_singleton.mp (canonical_forkAt.mp hd)
    subst d
    simpa [Nat.add_sub_of_le lo] using hi

/-- All surviving attachments lie either above the fixed threshold, or in
one of the last `3-k` slots of the spine. -/
theorem surviving_position {t : RootedTree} {p : Address} (ht : Spine t p)
    {k : Nat} (hk : k < 4)
    (avoid : ¬ Embeds (canonical 4 [k] (by simp) (by simpa using hk)) t)
    {i : Nat} (hi : ForkAt t p i) : i < k ∨ p.length-i-1 < 3-k := by
  have hlt := fork_depth_lt ht hi
  by_cases he : i < k
  · exact Or.inl he
  · apply Or.inr
    by_cases hr : 4-k ≤ p.length-i
    · exact (avoid (single_embeds_of_position ht hk hi (by omega) hr)).elim
    · omega

private theorem head_options_length (n : Nat) : (forkSets n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : ∀ xs : List (List Nat), (xs.flatMap (fun ds => [ds,ds++[n]])).length = 2*xs.length := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs hx => simp [hx]; omega
    simp only [forkSets, h, ih, Nat.pow_succ]
    omega

/-- A row is determined by the fixed-depth and the tip-relative fork set.
This uniform choice handles all four values of `k`. -/
def singleRows (k : Nat) : List (List Nat × List Nat) :=
  (forkSets k).flatMap fun early => (forkSets (3-k)).map fun late => (early,late)

private theorem singleRows_length {k : Nat} (hk : k < 4) : (singleRows k).length = 8 := by
  have h : ∀ xs : List (List Nat),
      (xs.flatMap (fun early => (forkSets (3-k)).map fun late => (early,late))).length =
      xs.length * (forkSets (3-k)).length := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih, Nat.add_mul, Nat.add_comm]
  rw [singleRows,h,head_options_length,head_options_length,← Nat.pow_add]
  have e : k + (3-k) = 3 := by omega
  rw [e]

theorem embeds_of_single_row {s t : RootedTree} {p q : Address}
    (hs : Spine s p) (ht : Spine t q) (k : Nat) {n N : Nat}
    (hn : n = p.length) (hN : N = q.length) (le : n ≤ N)
    (survive : ∀ i, ForkAt s p i → i < k ∨ n-i-1 < 3-k)
    (early : ∀ i, i < k → ForkAt s p i → ForkAt t q i)
    (late : ∀ i, i < 3-k → i < n → ForkAt s p (n-i-1) → ForkAt t q (N-i-1)) :
    Embeds s t := by
  let f (i : Nat) := if i < k then i else i+(N-n)
  refine embeds_of_spine_match hs ht f ?_ ?_ ?_
  · intro i j _ _ hij
    dsimp [f]
    split <;> split <;> omega
  · intro i hi
    dsimp [f]
    split <;> omega
  · intro i hi
    by_cases h : i < k
    · simpa [f,h] using early i h hi
    · have hLate := (survive i hi).resolve_left h
      have hlt := fork_depth_lt hs hi
      have e : n-(n-i-1)-1 = i := by omega
      have e' : N-(n-i-1)-1 = f i := by simp [f,h]; omega
      exact e' ▸ late (n-i-1) hLate (by omega) (e.symm ▸ hi)

/-- For a list of real trees with fixed spines and a single-fork exclusion,
the row estimate is just eight binary signature combinations. -/
theorem single_tail_upper (k : Nat) (hk : k < 4) (xs : List RootedTree)
    (spines : ∀ t ∈ xs, ∃ p, Spine t p)
    (avoid : ∀ t ∈ xs, ¬ Embeds (canonical 4 [k] (by simp) (by simpa using hk)) t)
    (bad : xs.Pairwise fun x y => ¬ Embeds x y)
    (fits : RowCharging.Fits (fun t => t.vertices.length) 7 xs) :
    7 + xs.length ≤ 1792 := by
  classical
  let ι := {x // x ∈ xs}
  let ys : List ι := xs.attach
  let p (t : ι) := Classical.choose (spines t.val t.property)
  have spine (t : ι) : Spine t.val (p t) := Classical.choose_spec (spines t.val t.property)
  let n (t : ι) := (p t).length
  let earlyProp (t : ι) := ForkAt t.val (p t)
  let lateProp (t : ι) (i : Nat) := i < n t ∧ ForkAt t.val (p t) (n t-i-1)
  let early (t : ι) := Classical.choose (exists_forkSet (n := k) (earlyProp t))
  let late (t : ι) := Classical.choose (exists_forkSet (n := 3-k) (lateProp t))
  have hearly (t : ι) := Classical.choose_spec (exists_forkSet (n := k) (earlyProp t))
  have hlate (t : ι) := Classical.choose_spec (exists_forkSet (n := 3-k) (lateProp t))
  let row (t : ι) : Option (List Nat × List Nat) := some (early t, late t)
  have f : RowCharging.Fits (fun (t : ι) => t.val.vertices.length) 7 ys := by
    have aux : ∀ {α β : Type} (g : α → β) (s : β → Nat) (B : Nat) (l : List α),
        RowCharging.Fits s B (l.map g) → RowCharging.Fits (fun a => s (g a)) B l := by
      intro α β g s B l h
      induction l generalizing B with
      | nil => trivial
      | cons a l ih => exact ⟨h.1,ih (B+1) h.2⟩
    apply aux (α := ι) (β := RootedTree) Subtype.val (fun t => t.vertices.length) 7 ys
    rw [show ys.map Subtype.val = xs from List.attach_map_subtype_val xs]
    exact fits
  have b : ys.Pairwise (fun x y => ¬ Embeds x.val y.val) := by
    have bm : (ys.map Subtype.val).Pairwise (fun x y => ¬ Embeds x y) := by simpa [ys] using bad
    exact List.pairwise_map.mp bm
  have rel : RowCharging.RowStrict row n ys := by
    apply RowCharging.rowStrict_of_bad row n (fun x y : ι => Embeds x.val y.val) b
    intro x y r hx hy hn
    have ec : early x = early y ∧ late x = late y := by
      have eq : row x = row y := hx.trans hy.symm
      exact Prod.mk.inj (Option.some.inj eq)
    apply embeds_of_single_row (spine x) (spine y) k rfl rfl hn
    · exact fun _ h => surviving_position (spine x) hk (avoid x.val x.property) h
    · intro i hi h
      have hm := ((hearly x).2 i).mpr ⟨hi,h⟩
      change i ∈ early x at hm
      rw [ec.1] at hm
      exact (((hearly y).2 i).mp hm).2
    · intro i hi en h
      have hm := ((hlate x).2 i).mpr ⟨hi,en,h⟩
      change i ∈ late x at hm
      rw [ec.2] at hm
      exact (((hlate y).2 i).mp hm).2.2
  have hout := RowCharging.final_budget_le (fun (x : ι) => x.val.vertices.length) n row
    (singleRows k) ys 7 0 f rel
    (by
      intro x _ r h
      have e : (early x,late x) = r := Option.some.inj h
      subst r
      exact List.mem_flatMap.mpr ⟨early x,(hearly x).1,List.mem_map.mpr ⟨late x,(hlate x).1,rfl⟩⟩)
    (by
      intro x _ _ _
      have sz := size_eq (spine x)
      dsimp [n]
      omega)
    (by simp [RowCharging.exceptions,row])
  rw [singleRows_length hk] at hout
  have hlen : ys.length = xs.length := List.length_attach
  rw [hlen] at hout
  exact hout

end WeakTree3.CaterpillarOpening

/-! === inline module CaterpillarOpeningDouble === -/
namespace WeakTree3.CaterpillarOpening

/-- Coordinates `(x,y,z)` encode the two fork depths `x,x+y+1`, and
`z` additional edges after the mandatory final spine edge. -/
def double (x y z : Nat) : RootedTree :=
  canonical (x+y+z+2) [x,x+y+1] (by simp; omega) (by
    intro d hd
    simp at hd
    rcases hd with rfl | rfl <;> omega)

@[simp] theorem double_size (x y z : Nat) : (double x y z).vertices.length = 5+x+y+z := by
  simp [double]; omega

/-- Match two forks with no decrease in pre-fork stem, between-fork gap,
or terminal arm length. -/
theorem double_embeds_of_positions {t : RootedTree} {p : Address} (ht : Spine t p)
    {x y z i j : Nat} (hi : ForkAt t p i) (hj : ForkAt t p j)
    (stem : x ≤ i) (gap : y+1 ≤ j-i) (tip : z+1 ≤ p.length-j) : Embeds (double x y z) t := by
  let f (d : Nat) := if d < x+y+1 then d+(i-x) else d+(j-(x+y+1))
  apply embeds_of_spine_match (canonical_spine _ _ _ _) ht f
  · intro d e _ _ he
    dsimp [f]
    split <;> split <;> omega
  · intro d hd
    simp only [List.length_replicate] at hd
    dsimp [f]
    split <;> omega
  · intro d hd
    have h : d = x ∨ d = x+y+1 := by
      simpa using canonical_forkAt.mp hd
    rcases h with e | e
    · subst d
      have e : f x = i := by simp [f,show x < x+y+1 by omega]; omega
      rwa [e]
    · subst d
      have e : f (x+y+1) = j := by simp [f]; omega
      rwa [e]

theorem double_embeds_mono {x y z X Y Zc : Nat} (hx : x ≤ X) (hy : y ≤ Y) (hz : z ≤ Zc) :
    Embeds (double x y z) (double X Y Zc) := by
  apply double_embeds_of_positions (canonical_spine _ _ _ _) (i := X) (j := X+Y+1)
  · exact canonical_forkAt.mpr (by simp)
  · exact canonical_forkAt.mpr (by simp)
  · exact hx
  · omega
  · simp only [List.length_replicate]
    omega

/-- Any three ordered forks realize each of the three normalized two-fork
codes: use the first fork as spare stem, gap, or terminal length. -/
theorem unit_double_rules_out_three {t : RootedTree} {p : Address} (ht : Spine t p)
    {x y z a b c : Nat} (sum : x+y+z = 1) (ha : ForkAt t p a) (hb : ForkAt t p b)
    (hc : ForkAt t p c) (hab : a < b) (hbc : b < c) : Embeds (double x y z) t := by
  have htip := fork_depth_lt ht hc
  by_cases hx : x = 1
  · exact double_embeds_of_positions ht hb hc (by omega) (by omega) (by omega)
  · by_cases hy : y = 1
    · exact double_embeds_of_positions ht ha hc (by omega) (by omega) (by omega)
    · exact double_embeds_of_positions ht ha hb (by omega) (by omega) (by omega)

end WeakTree3.CaterpillarOpening

/-! === inline module CaterpillarOpeningModels === -/
namespace WeakTree3.CaterpillarOpening

inductive Model where
  | chain (h : Nat)
  | single (x z : Nat)
  | pair (x y z : Nat)
  deriving DecidableEq

/-- The one-fork code uses zero-based stem and extra tip after the mandatory side branch. -/
def single (x z : Nat) : RootedTree :=
  canonical (x+z+1) [x] (by simp) (by intro i hi; have e := List.mem_singleton.mp hi; omega)

def Model.tree : Model → RootedTree
  | .chain h => chainTree h
  | .single x z => CaterpillarOpening.single x z
  | .pair x y z => double x y z

def Model.height : Model → Nat
  | .chain h => h
  | .single x z => x+z+1
  | .pair x y z => x+y+z+2

def Model.size (m : Model) := m.tree.vertices.length

@[simp] theorem single_size (x z : Nat) : (single x z).vertices.length = x+z+3 := by
  simp [single]

theorem canonical_chain_same (n : Nat) : SameShape (canonical n [] (by simp) (by simp)) (chainTree n) := by
  have h : Embeds (canonical n [] (by simp) (by simp)) (chainTree n) :=
    embeds_of_vertex_subset (fun x hx => by simpa [canonical,chainTree] using hx)
  have sz : (canonical n [] (by simp) (by simp)).vertices.length = (chainTree n).vertices.length := by simp
  exact ⟨sz,h,embeds_reverse_of_size_eq h sz⟩

@[simp] theorem model_size_chain (h : Nat) : (Model.chain h).size = h+1 := by simp [Model.size,Model.tree]
@[simp] theorem model_size_single (x z : Nat) : (Model.single x z).size = x+z+3 := by simp [Model.size,Model.tree]
@[simp] theorem model_size_pair (x y z : Nat) : (Model.pair x y z).size = 5+x+y+z := by simp [Model.size,Model.tree]

theorem chain_embeds_model {h : Nat} {m : Model} (hle : h ≤ m.height) : Embeds (chainTree h) m.tree := by
  apply chainTree_embeds_tree_iff.mpr
  cases m with
  | chain H => exact ⟨Z H,mem_line.mpr ⟨H,Nat.le_refl _,rfl⟩,by simpa [Model.height] using hle⟩
  | single X Zc =>
    refine ⟨Z (X+Zc+1),?_,by simpa [Model.height] using hle⟩
    simp [Model.tree,single]
  | pair X Y Zc =>
    refine ⟨Z (X+Y+Zc+2),?_,by simpa [Model.height] using hle⟩
    simp [Model.tree,double]

theorem single_embeds_of_coords {t : RootedTree} {p : Address} (hp : Spine t p)
    {x z i : Nat} (hi : ForkAt t p i) (hx : x ≤ i) (hz : z+1 ≤ p.length-i) :
    Embeds (single x z) t := by
  apply embeds_of_spine_match (canonical_spine _ _ _ _) hp (fun d => d+(i-x))
  · intro a b _ _ h; omega
  · intro a ha
    simp only [List.length_replicate] at ha
    omega
  · intro d hd
    have hd' : d = x := List.mem_singleton.mp (canonical_forkAt.mp hd)
    subst d
    simpa [Nat.add_sub_of_le hx] using hi

theorem single_embeds_mono {x z X Zc : Nat} (hx : x ≤ X) (hz : z ≤ Zc) : Embeds (single x z) (single X Zc) := by
  apply single_embeds_of_coords (canonical_spine _ _ _ _) (i := X)
  · exact canonical_forkAt.mpr (by simp)
  · exact hx
  · simp only [List.length_replicate]; omega

theorem single_embeds_double_first {x z X Y Zc : Nat} (hx : x ≤ X) (hz : z ≤ Y+Zc+1) :
    Embeds (single x z) (double X Y Zc) := by
  apply single_embeds_of_coords (canonical_spine _ _ _ _) (i := X)
  · exact canonical_forkAt.mpr (by simp)
  · exact hx
  · simp only [List.length_replicate]; omega

theorem single_embeds_double_second {x z X Y Zc : Nat} (hx : x ≤ X+Y+1) (hz : z ≤ Zc) :
    Embeds (single x z) (double X Y Zc) := by
  apply single_embeds_of_coords (canonical_spine _ _ _ _) (i := X+Y+1)
  · exact canonical_forkAt.mpr (by simp)
  · exact hx
  · simp only [List.length_replicate]; omega

private theorem forkSet_pairwise {n ds} (h : ds ∈ forkSets n) : ds.Pairwise (· < ·) := by
  induction n generalizing ds with
  | zero => simp [forkSets] at h; subst ds; simp
  | succ n ih =>
    obtain ⟨ys,hy,hd⟩ := List.mem_flatMap.mp h
    simp at hd
    rcases hd with rfl | rfl
    · exact ih hy
    · apply List.pairwise_append.mpr
      exact ⟨ih hy,by simp,fun a ha b hb => by
        have e : b = n := List.mem_singleton.mp hb
        rw [e]
        exact (forkSets_mem_bounds hy).2 a ha⟩

/-- The two-fork opening disallows three or more side leaves. Every remaining
tree thus admits one of the three coordinate models. -/
theorem modeled_after_double {t : RootedTree} {p : Address} (hp : Spine t p)
    {x y z : Nat} (sum : x+y+z=1) (avoid : ¬ Embeds (double x y z) t) :
    ∃ m : Model, SameShape m.tree t := by
  obtain ⟨ds,hd,hs,hfork⟩ := exists_canonical_sorted t p hp
  have sorted := forkSet_pairwise hd
  have bounds := (forkSets_mem_bounds hd).2
  rcases ds with _ | ⟨a,ds⟩
  · let s := canonical p.length [] (by simp) (by simp)
    have hc := canonical_chain_same p.length
    exact ⟨.chain p.length,hc.1.symm.trans hs.1,embeds_trans hc.2.2 hs.2.1,embeds_trans hs.2.2 hc.2.1⟩
  · rcases ds with _ | ⟨b,ds⟩
    · have hdn := bounds a (by simp)
      let c := p.length-a-1
      have e : p.length = a+c+1 := by dsimp [c]; omega
      have hf : SameShape (single a c) t := by
        unfold single
        simpa only [← e] using hs
      exact ⟨.single a c,hf⟩
    · rcases ds with _ | ⟨c,ds⟩
      · have hab := (List.pairwise_cons.mp sorted).1 b (by simp)
        have hbn := bounds b (by simp)
        let u := b-a-1
        let v := p.length-b-1
        have e : a+u+1 = b := by dsimp [u]; omega
        have ee : a+u+v+2 = p.length := by dsimp [u,v]; omega
        have hf : SameShape (double a u v) t := by
          unfold double
          simp only [e,ee]
          exact hs
        exact ⟨.pair a u v,hf⟩
      · have hab := (List.pairwise_cons.mp sorted).1 b (by simp)
        have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 c (by simp)
        exact (avoid (unit_double_rules_out_three hp sum ((hfork a).mp (by simp)) ((hfork b).mp (by simp))
          ((hfork c).mp (by simp)) hab hbc)).elim

end WeakTree3.CaterpillarOpening

/-! === inline module CaterpillarOpeningDoubleBound === -/
namespace WeakTree3.CaterpillarOpening

private abbrev Below (p q : Model) := Embeds p.tree q.tree
private abbrev Fits := RowCharging.Fits Model.size
private abbrev Bad (xs : List Model) := xs.Pairwise (fun p q => ¬ Below p q)

private theorem refl (m : Model) : Below m m := ⟨id,fun _ _ h => h,fun _ _ _ h => h⟩

private theorem width_after_double {x y z a b c} (hs : x+y+z=1)
    (avoid : ¬ Embeds (double x y z) (double a b c)) :
    (x=1 ∧ a=0) ∨ (y=1 ∧ b=0) ∨ (z=1 ∧ c=0) := by
  by_cases hx : x=1
  · exact Or.inl ⟨hx,by
      by_cases ha : a=0
      · exact ha
      · exact (avoid (double_embeds_mono (by omega) (by omega) (by omega))).elim⟩
  · by_cases hy : y=1
    · exact Or.inr (Or.inl ⟨hy,by
        by_cases hb : b=0
        · exact hb
        · exact (avoid (double_embeds_mono (by omega) (by omega) (by omega))).elim⟩)
    · exact Or.inr (Or.inr ⟨by omega,by
        by_cases hc : c=0
        · exact hc
        · exact (avoid (double_embeds_mono (by omega) (by omega) (by omega))).elim⟩)

/-- Delete the fixed zero coordinate selected by the opening. -/
def pairCoord (x y a b c : Nat) : Nat × Nat := if x=1 then (b,c) else if y=1 then (a,c) else (a,b)

theorem pairCoord_mono {x y z a b c A B C : Nat} (hs : x+y+z=1)
    (ha : ¬ Embeds (double x y z) (double a b c)) (hA : ¬ Embeds (double x y z) (double A B C))
    (hl : (pairCoord x y a b c).1 ≤ (pairCoord x y A B C).1)
    (hr : (pairCoord x y a b c).2 ≤ (pairCoord x y A B C).2) :
    Embeds (double a b c) (double A B C) := by
  have h1 := width_after_double hs ha
  have h2 := width_after_double hs hA
  by_cases hx : x = 1
  · simp [pairCoord,hx] at hl hr
    exact double_embeds_mono (by omega) hl hr
  · by_cases hy : y = 1
    · simp [pairCoord,hx,hy] at hl hr
      exact double_embeds_mono hl (by omega) hr
    · simp [pairCoord,hx,hy] at hl hr
      exact double_embeds_mono hl hr (by omega)

/-- A surviving pair that has not received a one-fork pivot has a small
one-dimensional cover once a pivot pair has been played. -/
theorem pair_after_pair {x y z a b c A B C : Nat} (hs : x+y+z=1)
    (hp : ¬ Embeds (double x y z) (double a b c)) (hq : ¬ Embeds (double x y z) (double A B C))
    (bad : ¬ Embeds (double a b c) (double A B C)) :
    (pairCoord x y A B C).1 < (pairCoord x y a b c).1 ∨
    (pairCoord x y A B C).2 < (pairCoord x y a b c).2 := by
  by_cases hl : (pairCoord x y A B C).1 < (pairCoord x y a b c).1
  · exact Or.inl hl
  · by_cases hr : (pairCoord x y A B C).2 < (pairCoord x y a b c).2
    · exact Or.inr hr
    · exact (bad (pairCoord_mono hs hp hq (by omega) (by omega))).elim

private def coveringRow (p : Nat × Nat) (q : Nat × Nat) : Bool × Nat :=
  if q.1 < p.1 then (false,q.1) else (true,q.2)

private def coveringRank (p : Nat × Nat) (q : Nat × Nat) : Nat :=
  if q.1 < p.1 then q.2 else q.1

private def covers (p : Nat × Nat) : List (Bool × Nat) :=
  (List.range p.1).map (fun i => (false,i)) ++ (List.range p.2).map (fun i => (true,i))

@[simp] private theorem covers_length (p : Nat × Nat) : (covers p).length = p.1+p.2 := by simp [covers]

private theorem coveringRow_mem {p q : Nat × Nat} (h : q.1 < p.1 ∨ q.2 < p.2) : coveringRow p q ∈ covers p := by
  by_cases e : q.1 < p.1
  · simp [coveringRow,covers,e]
  · have er := h.resolve_left e
    simp [coveringRow,covers,e,er]

private theorem coveringRow_mono {p q r : Nat × Nat}
    (hr : coveringRow p q = coveringRow p r) (hk : coveringRank p q ≤ coveringRank p r) :
    q.1 ≤ r.1 ∧ q.2 ≤ r.2 := by
  by_cases hq : q.1 < p.1 <;> by_cases ht : r.1 < p.1 <;>
    simp [coveringRow,coveringRank,hq,ht] at hr hk ⊢ <;> omega

/-- A tail consisting solely of pairs cannot prolong the switch past 32
once a pair has been played at budget 7. -/
theorem pair_phase_upper {x y z a b c : Nat} (hs : x+y+z=1)
    (pivot : ¬ Embeds (double x y z) (double a b c)) (fitPivot : 5+a+b+c ≤ 7)
    (xs : List Model) (fit : Fits 8 xs) (bad : Bad xs)
    (allowed : ∀ m ∈ xs, ∃ A B C, m = .pair A B C ∧
      ¬ Embeds (double x y z) m.tree ∧ ¬ Embeds (double a b c) m.tree) :
    8+xs.length ≤ 32 := by
  classical
  let P := pairCoord x y a b c
  let pos (m : Model) := match m with | .pair A B C => pairCoord x y A B C | _ => (0,0)
  let ι := {m // m ∈ xs}
  let ys : List ι := xs.attach
  let row (m : ι) : Option (Bool × Nat) := some (coveringRow P (pos m.val))
  let rank (m : ι) : Nat := coveringRank P (pos m.val)
  have fit' : RowCharging.Fits (fun m : ι => m.val.size) 8 ys := by
    have aux : ∀ {α β : Type} (g : α → β) (s : β → Nat) (B : Nat) (l : List α),
        RowCharging.Fits s B (l.map g) → RowCharging.Fits (fun a => s (g a)) B l := by
      intro α β g s B l h
      induction l generalizing B with
      | nil => trivial
      | cons a l ih => exact ⟨h.1,ih (B+1) h.2⟩
    apply aux (α := ι) (β := Model) Subtype.val Model.size 8 ys
    rw [show ys.map Subtype.val = xs from List.attach_map_subtype_val xs]
    exact fit
  have bad' : ys.Pairwise (fun p q => ¬ Below p.val q.val) := by
    have hm : (ys.map Subtype.val).Pairwise (fun p q => ¬ Below p q) := by simpa [ys] using bad
    exact List.pairwise_map.mp hm
  have pos_mono (m n : ι) (hr : row m = row n) (hk : rank m ≤ rank n) : Below m.val n.val := by
    obtain ⟨A,B,C,mEq,mgood,_⟩ := allowed m.val m.property
    obtain ⟨D,E,F,nEq,ngood,_⟩ := allowed n.val n.property
    have hm := coveringRow_mono (Option.some.inj hr) hk
    change Embeds m.val.tree n.val.tree
    rw [mEq,nEq]
    change Embeds (double A B C) (double D E F)
    have h : pos m.val = pairCoord x y A B C := by rw [mEq]
    have h' : pos n.val = pairCoord x y D E F := by rw [nEq]
    rw [h,h'] at hm
    rw [mEq] at mgood
    rw [nEq] at ngood
    exact pairCoord_mono hs mgood ngood hm.1 hm.2
  have bound := RowCharging.final_budget_le (fun m : ι => m.val.size) rank row (covers P) ys 8 0 fit'
    (RowCharging.rowStrict_of_bad row rank (fun m n : ι => Below m.val n.val) bad'
      (fun m n _ hm hn h => pos_mono m n (hm.trans hn.symm) h)) ?_ ?_ ?_
  · have e : ys.length = xs.length := List.length_attach
    rw [e,covers_length] at bound
    have hP : P.1+P.2 ≤ 2 := by
      dsimp [P,pairCoord]
      split
      · omega
      · split <;> omega
    have hn : 2^(P.1+P.2) ≤ 2^2 := Nat.pow_le_pow_right (by decide) hP
    omega
  · intro m _ r he
    have e : coveringRow P (pos m.val) = r := Option.some.inj he
    subst r
    obtain ⟨A,B,C,em,hgood,havoid⟩ := allowed m.val m.property
    have hm : pos m.val = pairCoord x y A B C := by rw [em]
    rw [em] at hgood havoid
    rw [hm]
    exact coveringRow_mem (pair_after_pair hs pivot hgood havoid)
  · intro m _ _ _
    obtain ⟨A,B,C,em,_,_⟩ := allowed m.val m.property
    have h : pos m.val = pairCoord x y A B C := by rw [em]
    dsimp [rank]
    rw [h,em,model_size_pair]
    unfold coveringRank pairCoord
    repeat' split
    all_goals dsimp <;> omega
  · simp [RowCharging.exceptions,row]

/-- A one-fork pivot always cuts the one-fork plane into rows. -/
theorem single_after_single {x z X Zc : Nat}
    (h : ¬ Embeds (single x z) (single X Zc)) : X < x ∨ Zc < z := by
  by_cases hx : X < x
  · exact Or.inl hx
  · by_cases hz : Zc < z
    · exact Or.inr hz
    · exact (h (single_embeds_mono (by omega) (by omega))).elim

/-- When a one-fork pivot goes first at B=7, the pair plane can be cut
using the second fork if the original opening fixed the stem, and the
first fork otherwise. Threshold sums are bounded by the pivot size. -/
theorem pair_after_single {x y z u v a b c : Nat} (hs : x+y+z=1)
    (avoid : ¬ Embeds (double x y z) (double a b c))
    (bad : ¬ Embeds (single u v) (double a b c)) :
    let P := if x=1 then (u-1,v) else (u,v-1)
    let Q := pairCoord x y a b c
    Q.1 < P.1 ∨ Q.2 < P.2 := by
  have hc := width_after_double hs avoid
  by_cases hx : x=1
  · simp [hx,pairCoord]
    by_cases h1 : b < u-1
    · exact Or.inl h1
    · by_cases h2 : c < v
      · exact Or.inr h2
      · exact (bad (single_embeds_double_second (by omega) (by omega))).elim
  · by_cases hy : y=1
    · simp [hx,hy,pairCoord]
      by_cases h1 : a < u
      · exact Or.inl h1
      · by_cases h2 : c < v-1
        · exact Or.inr h2
        · exact (bad (single_embeds_double_first (by omega) (by omega))).elim
    · simp [hx,hy,pairCoord]
      by_cases h1 : a < u
      · exact Or.inl h1
      · by_cases h2 : b < v-1
        · exact Or.inr h2
        · exact (bad (single_embeds_double_first (by omega) (by omega))).elim

private def mixedRow (x y : Nat) (P Q : Nat × Nat) : Model → Option (Option (Bool × (Bool × Nat)))
  | .chain _ => some none
  | .single a b => some (some (false,coveringRow P (a,b)))
  | .pair a b c => some (some (true,coveringRow Q (pairCoord x y a b c)))

private def mixedRank (x y : Nat) (P Q : Nat × Nat) : Model → Nat
  | .chain h => h
  | .single a b => coveringRank P (a,b)
  | .pair a b c => coveringRank Q (pairCoord x y a b c)

private def mixedRows (P Q : Nat × Nat) : List (Option (Bool × (Bool × Nat))) :=
  none :: (covers P).map (fun p => some (false,p)) ++ (covers Q).map (fun q => some (true,q))

/-- Combine the grid cuts for the single- and two-fork families with the chain row. -/
theorem mixed_tail_upper {x y z : Nat} (hs : x+y+z=1) (P Q : Nat × Nat)
    (B : Nat) (xs : List Model) (fit : Fits B xs) (bad : Bad xs)
    (avoid : ∀ m ∈ xs, ¬ Embeds (double x y z) m.tree)
    (hP : ∀ a b, Model.single a b ∈ xs → a < P.1 ∨ b < P.2)
    (hQ : ∀ a b c, Model.pair a b c ∈ xs → (pairCoord x y a b c).1 < Q.1 ∨ (pairCoord x y a b c).2 < Q.2) :
    B + xs.length ≤ B*2^(1+(P.1+P.2)+(Q.1+Q.2)) := by
  classical
  let row := mixedRow x y P Q
  let rank := mixedRank x y P Q
  let rows := mixedRows P Q
  have strict : RowCharging.RowStrict row rank xs := by
    have aux {ms : List Model} (hb : Bad ms) (ha : ∀ m ∈ ms, ¬ Embeds (double x y z) m.tree) :
        RowCharging.RowStrict row rank ms := by
      induction ms with
      | nil => exact .nil
      | cons m ms ih =>
        obtain ⟨hbm,hbt⟩ := List.pairwise_cons.mp hb
        have hat := fun n hn => ha n (List.mem_cons_of_mem _ hn)
        have ham := ha m List.mem_cons_self
        apply List.pairwise_cons.mpr
        refine ⟨?_,ih hbt hat⟩
        intro n hn r hm hr
        have hb := hbm n hn
        have han := hat n hn
        apply Nat.lt_of_not_ge
        intro hl
        have eq := hm.trans hr.symm
        cases m <;> cases n <;> simp [row,mixedRow,rank,mixedRank] at eq hl
        · exact hb (chainTree_embeds_iff.mpr hl)
        · have h := coveringRow_mono eq hl
          exact hb (single_embeds_mono h.1 h.2)
        · have h := coveringRow_mono eq hl
          exact hb (pairCoord_mono hs ham han h.1 h.2)
    exact aux bad avoid
  have endb := RowCharging.final_budget_le Model.size rank row rows xs B 0 fit strict ?_ ?_ ?_
  · simpa [rows,mixedRows,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using endb
  · intro m hm r hr
    cases m with
    | chain h =>
      simp [row,mixedRow] at hr
      subst r
      simp [rows,mixedRows]
    | single a b =>
      simp [row,mixedRow] at hr
      subst r
      have h := coveringRow_mem (p := P) (q := (a,b)) (hP a b hm)
      simp [rows,mixedRows,h]
    | pair a b c =>
      simp [row,mixedRow] at hr
      subst r
      have h := coveringRow_mem (hQ a b c hm)
      simp [rows,mixedRows,h]
  · intro m _ r _
    cases m <;> simp only [rank,mixedRank,model_size_chain,model_size_single,model_size_pair]
    · omega
    · unfold coveringRank
      split <;> dsimp <;> omega
    · unfold coveringRank pairCoord
      repeat' split
      all_goals dsimp <;> omega
  · unfold RowCharging.exceptions
    have h : xs.filter (fun m => (row m).isNone) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro m _
      cases m <;> simp [row,mixedRow]
    simp [h]

private theorem fits_append {B : Nat} {xs ys : List Model} (h : Fits B (xs++ys)) :
    Fits B xs ∧ Fits (B+xs.length) ys := by
  induction xs generalizing B with
  | nil => exact ⟨trivial,by simpa using h⟩
  | cons x xs ih =>
    have hh := ih h.2
    exact ⟨⟨h.1,hh.1⟩,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh.2⟩

private theorem first_nonpair (xs : List Model) :
    (∀ m ∈ xs, ∃ a b c, m = .pair a b c) ∨
    ∃ pre p post, xs = pre++p::post ∧
      (∀ m ∈ pre, ∃ a b c, m = .pair a b c) ∧ (∀ a b c, p ≠ .pair a b c) := by
  induction xs with
  | nil => exact Or.inl (by simp)
  | cons x xs ih =>
    cases x with
    | chain h => exact Or.inr ⟨[],.chain h,xs,rfl,by simp,by simp⟩
    | single a b => exact Or.inr ⟨[],.single a b,xs,rfl,by simp,by simp⟩
    | pair a b c =>
      rcases ih with ih | ⟨pre,p,post,rfl,hp,hn⟩
      · apply Or.inl
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨a,b,c,rfl⟩
        · exact ih m hm
      · exact Or.inr ⟨.pair a b c :: pre,p,post,rfl,fun m hm => (List.mem_cons.mp hm).elim
          (fun e => ⟨a,b,c,e⟩) (hp m),hn⟩

private theorem bad_nodup {xs : List Model} (h : Bad xs) : xs.Nodup :=
  h.imp (fun h e => by subst e; exact h (refl _))

private theorem nodup_cover {xs ys : List Model} (hn : xs.Nodup) (h : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ha := h List.mem_cons_self
    have he := ih (ys := ys.erase a) (List.nodup_cons.mp hn).2 (by
      intro x hx
      exact (List.mem_erase_of_ne (by intro e; exact (List.nodup_cons.mp hn).1 (e ▸ hx))).mpr
        (h (List.mem_cons_of_mem _ hx)))
    rw [List.length_erase_of_mem ha] at he
    have := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

private def smallModels (n : Nat) : List Model :=
  (List.range n).map Model.chain ++
    (List.range n).flatMap (fun a => (List.range n).map (fun b => .single a b)) ++
    (List.range n).flatMap (fun a => (List.range n).flatMap (fun b => (List.range n).map (fun c => .pair a b c)))

private theorem smallModels_mem {m : Model} {n : Nat} (h : m.height < n) : m ∈ smallModels n := by
  unfold smallModels
  cases m with
  | chain a =>
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨a,List.mem_range.mpr h,rfl⟩))))
  | single a b =>
    simp only [Model.height] at h
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
      ⟨a,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨b,List.mem_range.mpr (by omega),rfl⟩⟩))))
  | pair a b c =>
    simp only [Model.height] at h
    exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
      ⟨a,List.mem_range.mpr (by omega), List.mem_flatMap.mpr
        ⟨b,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨c,List.mem_range.mpr (by omega),rfl⟩⟩⟩))

private theorem flat_length_const {α β : Type} (xs : List α) (f : α → List β)
    (n : Nat) (hh : ∀ a, (f a).length = n) : (xs.flatMap f).length = xs.length*n := by
  induction xs with
  | nil => simp
  | cons a as ih => simp [ih, hh, Nat.add_mul, Nat.add_comm]

private theorem small_length : (smallModels 32).length = 33824 := by
  unfold smallModels
  rw [List.length_append, List.length_append, List.length_map, List.length_range,
      flat_length_const (n := 32), flat_length_const (n := 1024)]
  · decide
  · intro a
    rw [flat_length_const (n := 32)]
    · decide
    · intro b; simp
  · intro a; simp

private theorem chain_after_upper {h : Nat} (hle : h ≤ 32) (xs : List Model)
    (bad : Bad (.chain h :: xs)) : xs.length ≤ 33824 := by
  have hb := List.pairwise_cons.mp bad
  have hsub : xs ⊆ smallModels 32 := by
    intro m hm
    apply smallModels_mem
    have hlt : m.height < h := by
      by_cases h' : m.height < h
      · exact h'
      · exact (hb.1 m hm (chain_embeds_model (by omega))).elim
    omega
  simpa [small_length] using nodup_cover (bad_nodup hb.2) hsub

/-- A generous bound for the two-fork branch of the normalized caterpillar
case. No exact optimization is needed to rule out this opening. -/
theorem double_models_upper {x y z : Nat} (hs : x+y+z=1) (xs : List Model)
    (fit : Fits 7 xs) (bad : Bad xs) (avoid : ∀ m ∈ xs, ¬ Embeds (double x y z) m.tree) :
    7 + xs.length ≤ 1099511627776 := by
  cases xs with
  | nil => decide
  | cons m xs =>
    obtain ⟨hfit,ft⟩ := fit
    obtain ⟨prev,bt⟩ := List.pairwise_cons.mp bad
    have avo := fun n hn => avoid n (List.mem_cons_of_mem _ hn)
    cases m with
    | chain h =>
      have hh : h ≤ 32 := by rw [model_size_chain] at hfit; omega
      have := chain_after_upper hh xs bad
      simp only [List.length_cons]; omega
    | single a b =>
      let Q := if x=1 then (a-1,b) else (a,b-1)
      have hQ : Q.1+Q.2 ≤ 4 := by
        rw [model_size_single] at hfit
        dsimp [Q]
        split <;> dsimp <;> omega
      have hP : a+b ≤ 4 := by rw [model_size_single] at hfit; omega
      have hb := mixed_tail_upper hs (a,b) Q 8 xs ft bt avo
        (fun _ _ hm => single_after_single (prev _ hm))
        (fun _ _ _ hm => pair_after_single hs (avo _ hm) (prev _ hm))
      have hp : 2^(1+(a+b)+(Q.1+Q.2)) ≤ 2^9 := Nat.pow_le_pow_right (by decide) (by omega)
      simp only [List.length_cons]
      dsimp at hb
      omega
    | pair a b c =>
      have hfit' : 5+a+b+c ≤ 7 := by simpa using hfit
      have first := avoid (.pair a b c) List.mem_cons_self
      rcases first_nonpair xs with pairs | ⟨pre,p,post,he,hpre,hn⟩
      · have h := pair_phase_upper hs first hfit' xs ft bt (fun n h => by
          obtain ⟨A,B,C,hn⟩ := pairs n h
          exact ⟨A,B,C,hn,avo n h,prev n h⟩)
        simp only [List.length_cons]; omega
      · subst xs
        have f := fits_append ft
        have hp : Bad pre := (List.pairwise_append.mp bt).1
        have ht := (List.pairwise_append.mp bt).2.1
        have hmid := pair_phase_upper hs first hfit' pre f.1 hp (fun n h => by
          obtain ⟨A,B,C,hn⟩ := hpre n h
          have hn' : n ∈ pre ++ p :: post := List.mem_append_left _ h
          exact ⟨A,B,C,hn,avo n hn',prev n hn'⟩)
        have htail := (List.pairwise_cons.mp ht).2
        have cross := (List.pairwise_cons.mp ht).1
        have hhfit := f.2.1
        have rest := f.2.2
        let Q := pairCoord x y a b c
        have qsize : Q.1+Q.2 ≤ 2 := by
          dsimp [Q,pairCoord]
          split
          · omega
          · split <;> omega
        cases p with
        | pair A B C => exact (hn A B C rfl).elim
        | chain h =>
          rw [model_size_chain] at hhfit
          have h := chain_after_upper (show h ≤ 32 by omega) post ht
          simp only [List.length_cons,List.length_append]
          omega
        | single u v =>
          rw [model_size_single] at hhfit
          have h := mixed_tail_upper hs (u,v) Q (8+pre.length+1) post rest htail
            (fun n hm => avo n (List.mem_append_right _ (List.mem_cons_of_mem _ hm)))
            (fun _ _ hm => single_after_single (cross _ hm))
            (fun _ _ _ hm => by
              have hm' : _ ∈ pre ++ Model.single u v :: post := List.mem_append_right _ (List.mem_cons_of_mem _ hm)
              exact pair_after_pair hs first (avo _ hm') (prev _ hm'))
          have ex : 2^(1+(u+v)+(Q.1+Q.2)) ≤ 2^32 := Nat.pow_le_pow_right (by decide) (by omega)
          have he : (8+pre.length+1)*2^(1+(u+v)+(Q.1+Q.2)) ≤ 33*2^32 :=
            Nat.mul_le_mul (by omega) ex
          have bound : 33*2^32 ≤ 1099511627776 := by decide
          simp only [Prod.fst, Prod.snd] at h
          simp only [List.length_cons,List.length_append]
          omega

end WeakTree3.CaterpillarOpening

/-! === inline module CaterpillarOpeningUpper === -/
namespace WeakTree3.CaterpillarOpening

private theorem sameShape_refl (t : RootedTree) : SameShape t t :=
  ⟨rfl, ⟨id,fun _ _ h => h,fun _ _ _ h => h⟩, ⟨id,fun _ _ h => h,fun _ _ _ h => h⟩⟩

private theorem embeds_self (t : RootedTree) : Embeds t t := (sameShape_refl t).2.1

private theorem lift_models (xs : List RootedTree) (B : Nat)
    (fits : RowCharging.Fits (fun t => t.vertices.length) B xs)
    (bad : xs.Pairwise fun x y => ¬ Embeds x y)
    (model : ∀ t ∈ xs, ∃ m : Model, SameShape m.tree t) (opening : RootedTree)
    (avoid : ∀ t ∈ xs, ¬ Embeds opening t) :
    ∃ ms : List Model, ms.length = xs.length ∧ RowCharging.Fits Model.size B ms ∧
      (ms.Pairwise fun a b => ¬ Embeds a.tree b.tree) ∧ (∀ a ∈ ms, ¬ Embeds opening a.tree) := by
  classical
  let ι := {t // t ∈ xs}
  let ys : List ι := xs.attach
  let get (t : ι) := Classical.choose (model t.val t.property)
  have spec (t : ι) : SameShape (get t).tree t.val := Classical.choose_spec (model t.val t.property)
  have lens : (ys.map get).length = xs.length := (List.length_map (f := get)).trans List.length_attach
  refine ⟨ys.map get,lens,?_,?_,?_⟩
  · have aux : ∀ (l : List ι) (b : Nat),
        RowCharging.Fits (fun t : RootedTree => t.vertices.length) b (l.map Subtype.val) →
        RowCharging.Fits Model.size b (l.map get) := by
      intro l
      induction l with
      | nil => simp [RowCharging.Fits]
      | cons a l ih =>
        intro b fit
        exact ⟨Nat.le_trans (Nat.le_of_eq (spec a).1) fit.1,ih (b+1) fit.2⟩
    apply aux ys B
    rw [show ys.map Subtype.val = xs from List.attach_map_subtype_val xs]
    exact fits
  · have bmap : (ys.map Subtype.val).Pairwise (fun x y => ¬ Embeds x y) := by
      rw [show ys.map Subtype.val = xs from List.attach_map_subtype_val xs]
      exact bad
    apply List.pairwise_map.mpr
    exact (List.pairwise_map.mp bmap).imp (fun h he => h ((sameShape_embeds_iff (spec _) (spec _)).mp he))
  · intro a ha he
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
    exact avoid t.val t.property (embeds_trans he (spec t).2.1)

private theorem double_tail_upper {x y z : Nat} (hs : x+y+z=1) (xs : List RootedTree)
    (spines : ∀ t ∈ xs, ∃ p, Spine t p) (avoid : ∀ t ∈ xs, ¬ Embeds (double x y z) t)
    (bad : xs.Pairwise fun x y => ¬ Embeds x y)
    (fits : RowCharging.Fits (fun t => t.vertices.length) 7 xs) :
    7 + xs.length ≤ 1099511627776 := by
  have model (t : RootedTree) (ht : t ∈ xs) : ∃ m : Model, SameShape m.tree t := by
    obtain ⟨p,hp⟩ := spines t ht
    exact modeled_after_double hp hs (avoid t ht)
  obtain ⟨ms,hlen,hfit,hbad,havoid⟩ := lift_models xs 7 fits bad model _ avoid
  rw [← hlen]
  exact double_models_upper hs ms hfit hbad havoid

private theorem bounded_forkSets_mem {K n : Nat} {ds : List Nat}
    (hn : n < K) (hd : ds ∈ forkSets n) : (n,ds) ∈ (List.range K).flatMap (fun n => (forkSets n).map (fun ds => (n,ds))) :=
  List.mem_flatMap.mpr ⟨n,List.mem_range.mpr hn,List.mem_map.mpr ⟨ds,hd,rfl⟩⟩

private theorem length_cover {xs ys : List (Nat × List Nat)} (hn : xs.Nodup) (h : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ha := h List.mem_cons_self
    have he := ih (ys := ys.erase a) (List.nodup_cons.mp hn).2 (by
      intro x hx
      exact (List.mem_erase_of_ne (by intro e; exact (List.nodup_cons.mp hn).1 (e ▸ hx))).mpr
        (h (List.mem_cons_of_mem _ hx)))
    rw [List.length_erase_of_mem ha] at he
    have := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

/-- The six-vertex chain forbids height five or greater; an explicit cover
on the finitely many remaining caterpillar codes bounds the tail. -/
theorem chain_tail_upper (xs : List RootedTree)
    (spines : ∀ t ∈ xs, ∃ p, Spine t p) (avoid : ∀ t ∈ xs, ¬ Embeds (chainTree 5) t)
    (bad : xs.Pairwise fun x y => ¬ Embeds x y) : xs.length ≤ 31 := by
  classical
  let ι := {x // x ∈ xs}
  let ys : List ι := xs.attach
  let p (t : ι) := Classical.choose (spines t.val t.property)
  have spine (t : ι) : Spine t.val (p t) := Classical.choose_spec (spines t.val t.property)
  let cs (t : ι) := Classical.choose (exists_canonical_sorted t.val (p t) (spine t))
  have hm (t : ι) : cs t ∈ forkSets (p t).length := Classical.choose (Classical.choose_spec
    (exists_canonical_sorted t.val (p t) (spine t)))
  have hs (t : ι) : SameShape (canonical (p t).length (cs t) (forkSets_mem_bounds (hm t)).1
      (forkSets_mem_bounds (hm t)).2) t.val := (Classical.choose_spec (Classical.choose_spec
    (exists_canonical_sorted t.val (p t) (spine t)))).1
  let code (t : ι) := ((p t).length,cs t)
  have pb : ys.Pairwise (fun x y => ¬ Embeds x.val y.val) := by
    have bm : (ys.map Subtype.val).Pairwise (fun x y => ¬ Embeds x y) := by simpa [ys] using bad
    exact List.pairwise_map.mp bm
  have eq_embed (x y : ι) (he : code x = code y) : Embeds x.val y.val := by
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    change (p x).length = (p y).length at h1
    change cs x = cs y at h2
    have hh : (canonical (p x).length (cs x) (forkSets_mem_bounds (hm x)).1 (forkSets_mem_bounds (hm x)).2).vertices ⊆
      (canonical (p y).length (cs y) (forkSets_mem_bounds (hm y)).1 (forkSets_mem_bounds (hm y)).2).vertices := by
      intro a ha
      apply mem_canonical.mpr
      have h := mem_canonical.mp ha
      rw [h1,h2] at h
      exact h
    exact (sameShape_embeds_iff (hs x) (hs y)).mp (embeds_of_vertex_subset hh)
  have nd : (ys.map code).Nodup := by
    apply List.pairwise_map.mpr
    exact pb.imp (fun h he => h (eq_embed _ _ he))
  let point := (List.range 5).flatMap (fun n => (forkSets n).map (fun ds => (n,ds)))
  have le : (ys.map code).length ≤ point.length := length_cover nd (by
    intro c hc
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hc
    apply bounded_forkSets_mem _ (hm t)
    by_cases h : (p t).length < 5
    · exact h
    · exact (avoid t.val t.property (chainTree_embeds_tree_iff.mpr
        ⟨p t,(spine t).deepest.1,by omega⟩)).elim)
  have hlen : point.length = 31 := by decide
  have h : ys.length = xs.length := List.length_attach
  rw [List.length_map,h,hlen] at le
  exact le

private theorem same_shape_params {n m : Nat} {ds es : List Nat} {nd lt nd' lt'}
    (hn : n=m) (hd : ds=es) : SameShape (canonical n ds nd lt) (canonical m es nd' lt') := by
  subst m
  subst es
  exact sameShape_refl _

/-- Upper bound on the whole caterpillar continuation, from budget six. -/
theorem caterpillar_opening_upper (xs : List RootedTree)
    (sAvoid : ∀ t ∈ xs, ¬ Embeds starTree t)
    (fAvoid : ∀ t ∈ xs, ¬ Embeds (forkTree 0 1 1) t)
    (bad : xs.Pairwise fun x y => ¬ Embeds x y)
    (fits : RowCharging.Fits (fun t => t.vertices.length) 6 xs) :
    6 + xs.length ≤ 1099511627776 := by
  cases xs with
  | nil => decide
  | cons p xs =>
    obtain ⟨hf,hfits⟩ := fits
    obtain ⟨cross,hbad⟩ := List.pairwise_cons.mp bad
    have star t (hm : t ∈ xs) := sAvoid t (List.mem_cons_of_mem _ hm)
    have fork t (hm : t ∈ xs) := fAvoid t (List.mem_cons_of_mem _ hm)
    have spines t (hm : t ∈ xs) := spine_of_opening t (star t hm) (fork t hm)
    obtain ⟨s,hsize,he,hs,hf⟩ := normalize_third p hf (sAvoid p List.mem_cons_self) (fAvoid p List.mem_cons_self)
    obtain ⟨n,ds,hm,hcases,hshape⟩ := classify_third s hsize hs hf
    have av t (ht : t ∈ xs) : ¬ Embeds
        (canonical n ds (forkSets_mem_bounds hm).1 (forkSets_mem_bounds hm).2) t := by
      intro h
      exact cross t ht (embeds_trans he (embeds_trans hshape.2.2 h))
    have bound_chain (hn : n=5) (hd : ds=[]) : 7+xs.length ≤ 1099511627776 := by
      have hsh := same_shape_params (nd := (forkSets_mem_bounds hm).1) (lt := (forkSets_mem_bounds hm).2)
        (nd' := by simp) (lt' := by simp) hn hd
      have chain := canonical_chain_same 5
      have hb := chain_tail_upper xs spines (fun t ht h => av t ht (embeds_trans hsh.2.1 (embeds_trans chain.2.1 h))) hbad
      omega
    have bound_single {k : Nat} (hk : k<4) (hn : n=4) (hd : ds=[k]) : 7+xs.length ≤ 1099511627776 := by
      have hsh := same_shape_params (nd := (forkSets_mem_bounds hm).1) (lt := (forkSets_mem_bounds hm).2)
        (nd' := by simp) (lt' := by simpa using hk) hn hd
      have hb := single_tail_upper k hk xs spines (fun t ht h => av t ht (embeds_trans hsh.2.1 h)) hbad hfits
      omega
    have bound_double {x y z : Nat} (hxyz : x+y+z=1) (hn : n=x+y+z+2) (hd : ds=[x,x+y+1]) :
        7+xs.length ≤ 1099511627776 := by
      apply double_tail_upper hxyz xs spines _ hbad hfits
      intro t ht he
      apply av t ht
      apply embeds_trans _ he
      change Embeds (canonical n ds _ _) (canonical (x+y+z+2) [x,x+y+1] _ _)
      exact (same_shape_params hn hd).2.1
    suffices h : 7+xs.length ≤ 1099511627776 by
      simp only [List.length_cons]
      omega
    simp [normalizedCodes,List.mem_cons,Prod.mk.injEq] at hcases
    rcases hcases with h | h | h | h | h | h | h | h
    · exact bound_chain h.1 h.2
    · exact bound_single (k := 0) (by decide) h.1 h.2
    · exact bound_single (k := 1) (by decide) h.1 h.2
    · exact bound_single (k := 2) (by decide) h.1 h.2
    · exact bound_single (k := 3) (by decide) h.1 h.2
    · exact bound_double (x := 0) (y := 0) (z := 1) (by decide) h.1 h.2
    · exact bound_double (x := 0) (y := 1) (z := 0) (by decide) h.1 h.2
    · exact bound_double (x := 1) (y := 0) (z := 0) (by decide) h.1 h.2

end WeakTree3.CaterpillarOpening

theorem solution (xs : List WeakTree3.RootedTree)
    (sAvoid : ∀ t ∈ xs, ¬ WeakTree3.Embeds WeakTree3.starTree t)
    (fAvoid : ∀ t ∈ xs, ¬ WeakTree3.Embeds (WeakTree3.forkTree 0 1 1) t)
    (bad : xs.Pairwise fun x y => ¬ WeakTree3.Embeds x y)
    (fits : WeakTree3.RowCharging.Fits (fun t => t.vertices.length) 6 xs) :
    6 + xs.length ≤ 1099511627776 := by
  exact WeakTree3.CaterpillarOpening.caterpillar_opening_upper xs sAvoid fAvoid bad fits
