-- Prove2me | solution 1 for WeakTree3.StarSmallOpenings.after_root_fork_upper
-- status  : ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-11T17:05:05.999177+00:00
-- url     : https://prove2.me/submissions/04cba4ab-ce3f-47d2-b217-8fc9f6173d1e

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

/-! === inline module FirstOpening === -/
/-! The first two opening classifications in the prefix-closed address model. -/
namespace WeakTree3

private theorem opening_nodup_length {xs ys : List Address} (hx : xs.Nodup) (hy : ys.Nodup)
    (hsub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ha := hsub List.mem_cons_self
    have hxs : xs ⊆ ys.erase a := by
      intro b hb
      exact (hy.mem_erase_iff).2 ⟨fun e => (List.nodup_cons.mp hx).1 (e ▸ hb),
        hsub (List.mem_cons_of_mem _ hb)⟩
    have h := ih (List.nodup_cons.mp hx).2 (hy.erase _) hxs
    have hp := List.length_pos_of_mem ha
    rw [List.length_erase_of_mem ha] at h
    simp only [List.length_cons]
    omega

private theorem opening_map_nodup {l : List Address} (f : Address → Address) (hl : l.Nodup)
    (hf : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.nodup_cons,List.map_cons,List.mem_map] at hl ⊢
    refine ⟨?_, ih hl.2 (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx)
      y (List.mem_cons_of_mem _ hy))⟩
    rintro ⟨b,hb,e⟩
    exact hl.1 ((hf b (List.mem_cons_of_mem _ hb) a List.mem_cons_self e) ▸ hb)

/-- An injection on address-tree vertices cannot decrease vertex count. -/
theorem size_le_of_embeds {s t : RootedTree} (h : Embeds s t) :
    s.vertices.length ≤ t.vertices.length := by
  obtain ⟨f,hi,_⟩ := h
  let F : Address → Address := fun x => if hx : x ∈ s.vertices then (f ⟨x,hx⟩).val else []
  have hF (x : Node s) : F x.val = (f x).val := by simp [F,x.property]
  have hnodup : (s.vertices.map F).Nodup := by
    apply opening_map_nodup F s.nodup
    intro x hx y hy e
    let a : Node s := ⟨x,hx⟩
    let b : Node s := ⟨y,hy⟩
    change F a.val = F b.val at e
    rw [hF,hF] at e
    exact congrArg Subtype.val (hi a b (Subtype.ext e))
  have hsub : s.vertices.map F ⊆ t.vertices := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    let a : Node s := ⟨y,hy⟩
    change F a.val ∈ t.vertices
    rw [hF]
    exact (f a).property
  simpa only [List.length_map] using opening_nodup_length hnodup t.nodup hsub

/-- The first-move extension options, all of size four. `forkTree` counts
arm lengths minus one, so `forkTree 0 1 0` has arm lengths two and one. -/
def FirstOpening.Choices (t : RootedTree) : Prop :=
  t = chainTree 3 ∨ t = forkTree 0 1 0 ∨ t = forkTree 1 0 0 ∨ t = starTree

theorem FirstOpening.choices_size {t : RootedTree} (h : Choices t) : t.vertices.length = 4 := by
  rcases h with rfl | rfl | rfl | rfl <;> simp

/-- Every first move is covered by one of the four size-four openings. -/
theorem FirstOpening.cover (t : RootedTree) (hle : t.vertices.length ≤ 4) :
    ∃ s, Choices s ∧ Embeds t s := by
  by_cases hstar : Embeds starTree t
  · have hl := size_le_of_embeds hstar
    rw [starTree_size] at hl
    exact ⟨starTree, Or.inr (Or.inr (Or.inr rfl)),
      embeds_reverse_of_size_eq hstar (by rw [starTree_size]; omega)⟩
  have hcomb : ¬ Embeds combTree t := by
    intro h
    have hl := size_le_of_embeds h
    rw [combTree_size] at hl
    omega
  rcases standard_opening_shapes t hstar hcomb with ⟨n,hs⟩ | ⟨d,a,b,hab,hs⟩
  · have hl := hs.1
    rw [chainTree_size] at hl
    exact ⟨chainTree 3, Or.inl rfl, embeds_trans hs.2.2 (chainTree_embeds_iff.mpr (by omega))⟩
  · have hl := hs.1
    rw [forkTree_size] at hl
    by_cases hd : d = 0
    · exact ⟨forkTree 0 1 0, Or.inr (Or.inl rfl), embeds_trans hs.2.2
        ((forkTree_embeds_iff hab (by decide)).mpr ⟨by omega,by omega,by omega⟩)⟩
    · exact ⟨forkTree 1 0 0, Or.inr (Or.inr (Or.inl rfl)), embeds_trans hs.2.2
        ((forkTree_embeds_iff hab (by decide)).mpr ⟨by omega,by omega,by omega⟩)⟩

/-- If the first move has size four already, this classification preserves
size and the original tree embeds both ways with its representative. -/
theorem FirstOpening.exact (t : RootedTree) (he : t.vertices.length = 4) :
    ∃ s, Choices s ∧ SameShape s t := by
  obtain ⟨s,hc,h⟩ := cover t (by omega)
  have hl := (choices_size hc).trans he.symm
  exact ⟨s, hc, hl, embeds_reverse_of_size_eq h hl.symm, h⟩

/-- Second moves following the star, listed at maximal budget five. -/
def FirstOpening.AfterStar (t : RootedTree) : Prop :=
  t = combTree ∨ t = chainTree 4 ∨ t = forkTree 0 2 0 ∨ t = forkTree 0 1 1 ∨
  t = forkTree 1 1 0 ∨ t = forkTree 2 0 0

theorem FirstOpening.afterStar_size {t : RootedTree} (h : AfterStar t) : t.vertices.length = 5 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem FirstOpening.afterStar_avoids_star {t : RootedTree} (h : AfterStar t) :
    ¬ Embeds starTree t := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_starTree_embeds_combTree
  · exact not_starTree_embeds_chainTree
  all_goals exact not_starTree_embeds_forkTree

/-- Every legal second move after the star extends to a legal opening of full
budget, including the standard comb case. -/
theorem FirstOpening.afterStar_cover (t : RootedTree) (hle : t.vertices.length ≤ 5)
    (hstar : ¬ Embeds starTree t) : ∃ s, AfterStar s ∧ Embeds t s := by
  by_cases hcomb : Embeds combTree t
  · have hl := size_le_of_embeds hcomb
    rw [combTree_size] at hl
    exact ⟨combTree, Or.inl rfl, embeds_reverse_of_size_eq hcomb (by rw [combTree_size]; omega)⟩
  rcases standard_opening_shapes t hstar hcomb with ⟨n,hs⟩ | ⟨d,a,b,hab,hs⟩
  · have hl := hs.1
    rw [chainTree_size] at hl
    exact ⟨chainTree 4, Or.inr (Or.inl rfl), embeds_trans hs.2.2
      (chainTree_embeds_iff.mpr (by omega))⟩
  · have hl := hs.1
    rw [forkTree_size] at hl
    by_cases h₂ : 2 ≤ d
    · exact ⟨forkTree 2 0 0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
        embeds_trans hs.2.2 ((forkTree_embeds_iff hab (by decide)).mpr
          ⟨by omega,by omega,by omega⟩)⟩
    · by_cases h₁ : d = 1
      · exact ⟨forkTree 1 1 0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
          embeds_trans hs.2.2 ((forkTree_embeds_iff hab (by decide)).mpr
            ⟨by omega,by omega,by omega⟩)⟩
      · by_cases hb : b = 0
        · exact ⟨forkTree 0 2 0, Or.inr (Or.inr (Or.inl rfl)),
            embeds_trans hs.2.2 ((forkTree_embeds_iff hab (by decide)).mpr
              ⟨by omega,by omega,by omega⟩)⟩
        · exact ⟨forkTree 0 1 1, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
            embeds_trans hs.2.2 ((forkTree_embeds_iff hab (by decide)).mpr
              ⟨by omega,by omega,by omega⟩)⟩

theorem FirstOpening.afterStar_exact (t : RootedTree) (he : t.vertices.length = 5)
    (hstar : ¬ Embeds starTree t) : ∃ s, AfterStar s ∧ SameShape s t := by
  obtain ⟨s,hc,h⟩ := afterStar_cover t (by omega) hstar
  have hl := (afterStar_size hc).trans he.symm
  exact ⟨s, hc, hl, embeds_reverse_of_size_eq h hl.symm, h⟩

/-- A legal extension of the first move leaves the entire old tail legal. -/
theorem FirstOpening.replace_head {s t : RootedTree} {tail : List RootedTree}
    (h : Embeds s t) (bad : (s :: tail).Pairwise fun p q => ¬ Embeds p q) :
    (t :: tail).Pairwise fun p q => ¬ Embeds p q := by
  obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp bad
  exact List.pairwise_cons.mpr ⟨fun q hq htq => hhead q hq (embeds_trans h htq), htail⟩

/-- Normalize the first two positions without changing the length or the tail.
Nonstar starts need only have their first position normalized. Star starts
also have their second position normalized to one of the six full-budget moves. -/
theorem FirstOpening.classify_two (p q : RootedTree) (tail : List RootedTree)
    (hp : p.vertices.length ≤ 4) (hq : q.vertices.length ≤ 5)
    (bad : (p :: q :: tail).Pairwise fun s t => ¬ Embeds s t) :
    (∃ p', (p' = chainTree 3 ∨ p' = forkTree 0 1 0 ∨ p' = forkTree 1 0 0) ∧
      (p' :: q :: tail).Pairwise (fun s t => ¬ Embeds s t)) ∨
    ∃ q', AfterStar q' ∧ (starTree :: q' :: tail).Pairwise (fun s t => ¬ Embeds s t) := by
  obtain ⟨p', hp', hpp'⟩ := cover p hp
  have hb := replace_head hpp' bad
  rcases hp' with h | h | h | rfl
  · exact Or.inl ⟨p', Or.inl h, hb⟩
  · exact Or.inl ⟨p', Or.inr (Or.inl h), hb⟩
  · exact Or.inl ⟨p', Or.inr (Or.inr h), hb⟩
  · obtain ⟨hs, hqt⟩ := List.pairwise_cons.mp hb
    obtain ⟨q', hq', hqq'⟩ := afterStar_cover q hq (hs q List.mem_cons_self)
    refine Or.inr ⟨q', hq', List.pairwise_cons.mpr ⟨?_, replace_head hqq' hqt⟩⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact afterStar_avoids_star hq'
    · exact hs t (List.mem_cons_of_mem _ ht)

end WeakTree3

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

/-! === inline module StarSmallOpenings === -/
namespace WeakTree3.StarSmallOpenings

/-- The star exclusion forces at most two distinct immediate children. -/
theorem no_three_children {t : RootedTree} (hs : ¬ Embeds starTree t) {p : Address}
    {i j k : Nat} (hi : p ++ [i] ∈ t.vertices) (hj : p ++ [j] ∈ t.vertices)
    (hk : p ++ [k] ∈ t.vertices) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : False := by
  have hp := t.prefixClosed _ _ hi (List.prefix_append p [i])
  apply hs (star_embeds_of_meet3 hp hi hj hk ?_ ?_ ?_)
  all_goals exact ⟨meet_diverge (l:=[]) (r:=[]) (by assumption),
    by intro h; have := congrArg List.length h; simp at this,
    by intro h; have := congrArg List.length h; simp at this⟩

noncomputable def bit (t : RootedTree) (p : Address) (i : Nat) : Nat := by
  classical
  exact if ∃ j, j < i ∧ p ++ [j] ∈ t.vertices then 1 else 0

private theorem bit_bound (t : RootedTree) (p : Address) (i : Nat) : bit t p i ≤ 1 := by
  unfold bit
  split <;> omega

private theorem bit_ne_of_lt {t : RootedTree} (hs : ¬ Embeds starTree t) {p : Address}
    {i j : Nat} (hi : p ++ [i] ∈ t.vertices) (hj : p ++ [j] ∈ t.vertices)
    (hij : i < j) : bit t p i ≠ bit t p j := by
  classical
  have h₁ : ¬ ∃ k, k < i ∧ p ++ [k] ∈ t.vertices := by
    rintro ⟨k, hki, hk⟩
    exact no_three_children hs hk hi hj (by omega) (by omega) (by omega)
  have h₂ : ∃ k, k < j ∧ p ++ [k] ∈ t.vertices := ⟨i, hij, hi⟩
  simp [bit, h₁, h₂]

private theorem bit_ne {t : RootedTree} (hs : ¬ Embeds starTree t) {p : Address}
    {i j : Nat} (hi : p ++ [i] ∈ t.vertices) (hj : p ++ [j] ∈ t.vertices)
    (hij : i ≠ j) : bit t p i ≠ bit t p j := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact bit_ne_of_lt hs hi hj h
  · exact Ne.symm (bit_ne_of_lt hs hj hi h)

noncomputable def encodeFrom (t : RootedTree) (p : Address) : Address → Address
  | [] => []
  | i :: xs => bit t p i :: encodeFrom t (p ++ [i]) xs

noncomputable def encode (t : RootedTree) (x : Address) : Address := encodeFrom t [] x

private theorem encodeFrom_append (t : RootedTree) (p x y : Address) :
    encodeFrom t p (x ++ y) = encodeFrom t p x ++ encodeFrom t (p ++ x) y := by
  induction x generalizing p with
  | nil => simp [encodeFrom]
  | cons i xs ih => simp [encodeFrom, ih, List.append_assoc]

private theorem encode_append (t : RootedTree) (x y : Address) :
    encode t (x ++ y) = encode t x ++ encodeFrom t x y := by
  simpa [encode] using encodeFrom_append t [] x y

private theorem encodeFrom_length (t : RootedTree) (p x : Address) :
    (encodeFrom t p x).length = x.length := by
  induction x generalizing p with
  | nil => rfl
  | cons i xs ih => simp [encodeFrom, ih]

@[simp] theorem encode_length (t : RootedTree) (x : Address) : (encode t x).length = x.length :=
  encodeFrom_length t [] x

private theorem encodeFrom_bit (t : RootedTree) (p x : Address) :
    ∀ b ∈ encodeFrom t p x, b ≤ 1 := by
  induction x generalizing p with
  | nil => simp [encodeFrom]
  | cons i xs ih =>
    simp only [encodeFrom, List.mem_cons]
    rintro b (rfl | hb)
    · exact bit_bound _ _ _
    · exact ih _ _ hb

theorem encode_binary (t : RootedTree) (x : Address) : ∀ b ∈ encode t x, b ≤ 1 :=
  encodeFrom_bit t [] x

private theorem encode_ancestor (t : RootedTree) {x y : Address} (h : Ancestor x y) :
    Ancestor (encode t x) (encode t y) := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨encodeFrom t x z, (encode_append t x z).symm⟩

private theorem split_meet {w x y : Address} (h : StrictMeet w x y) :
    ∃ i j xs ys, i ≠ j ∧ x = w ++ i :: xs ∧ y = w ++ j :: ys := by
  obtain ⟨xs, hx⟩ := h.1.1
  obtain ⟨ys, hy⟩ := h.1.2.1
  cases xs with
  | nil => exact False.elim (h.2.1 (by simpa using hx))
  | cons i xs =>
    cases ys with
    | nil => exact False.elim (h.2.2 (by simpa using hy))
    | cons j ys =>
      refine ⟨i,j,xs,ys,?_,hx.symm,hy.symm⟩
      intro he
      subst j
      have hpre := h.1.2.2 (w ++ [i]) ⟨xs, by simpa using hx⟩ ⟨ys, by simpa using hy⟩
      have hlen := ancestor_length hpre
      simp at hlen
      omega

private theorem encode_meet {t : RootedTree} (hs : ¬ Embeds starTree t) {w x y : Address}
    (hx : x ∈ t.vertices) (hy : y ∈ t.vertices) (hm : Meet w x y) :
    Meet (encode t w) (encode t x) (encode t y) := by
  by_cases h₁ : w = x
  · subst x
    exact meet_of_ancestor (encode_ancestor t hm.2.1)
  by_cases h₂ : w = y
  · subst y
    exact meet_comm (meet_of_ancestor (encode_ancestor t hm.1))
  obtain ⟨i,j,xs,ys,hij,rfl,rfl⟩ := split_meet ⟨hm,h₁,h₂⟩
  have hi := t.prefixClosed _ _ hx (show Ancestor (w++[i]) (w++i::xs) from ⟨xs, by simp⟩)
  have hj := t.prefixClosed _ _ hy (show Ancestor (w++[j]) (w++j::ys) from ⟨ys, by simp⟩)
  rw [encode_append, encode_append]
  exact meet_diverge (bit_ne hs hi hj hij)

private theorem encode_inj {t : RootedTree} (hs : ¬ Embeds starTree t) {x y : Address}
    (hx : x ∈ t.vertices) (hy : y ∈ t.vertices) (he : encode t x = encode t y) : x = y := by
  obtain ⟨w, hw⟩ := meet_exists x y
  have hm := encode_meet hs hx hy hw
  rw [he] at hm
  have hw' := meet_unique hm (meet_of_ancestor (ancestor_refl _))
  have hl : w.length = y.length := by simpa only [encode_length] using congrArg List.length hw'
  have hl' : x.length = y.length := by simpa only [encode_length] using congrArg List.length he
  exact (ancestor_eq_of_length hw.1 (hl.trans hl'.symm)).symm.trans
    (ancestor_eq_of_length hw.2.1 hl)

private theorem encode_reflects_ancestor {t : RootedTree} (hs : ¬ Embeds starTree t) {x y : Address}
    (hx : x ∈ t.vertices) (hy : y ∈ t.vertices) (he : Ancestor (encode t x) (encode t y)) : Ancestor x y := by
  obtain ⟨w,hw⟩ := meet_exists x y
  have e := meet_unique (encode_meet hs hx hy hw) (meet_of_ancestor he)
  have hmp := t.prefixClosed _ _ hx hw.1
  have h := encode_inj hs hmp hx e
  simpa [h] using hw.2.1

private theorem embed_refl (t : RootedTree) : Embeds t t :=
  ⟨id, fun _ _ e => e, fun _ _ _ h => h⟩

/-- Encoding trees and recovering a common ancestor of the encoded points. -/
noncomputable def normalize (t : RootedTree) (hs : ¬ Embeds starTree t) : RootedTree where
  vertices := t.vertices.map (encode t)
  nodup := by
    change (t.vertices.map (encode t)).Pairwise (fun x y => x ≠ y)
    rw [List.pairwise_map]
    exact t.nodup.imp_of_mem (fun hx hy hn he => hn (encode_inj hs hx hy he))
  root := List.mem_map.mpr ⟨[], t.root, rfl⟩
  prefixClosed := by
    intro u v hv huv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    let w := x.take u.length
    have hl : u.length ≤ x.length := by simpa only [encode_length] using ancestor_length huv
    have hw : Ancestor w x := List.take_prefix _ _
    refine List.mem_map.mpr ⟨w,t.prefixClosed _ _ hx hw,?_⟩
    apply ancestor_eq_of_length (ancestor_of_prefix_length (encode_ancestor t hw) huv (by simp [w, Nat.min_le_left]))
    simp [w, Nat.min_eq_left hl]

/-- The encoding is a size-preserving embedding both ways. -/
theorem normalize_shape (t : RootedTree) (hs : ¬ Embeds starTree t) : SameShape (normalize t hs) t := by
  have hlen : (normalize t hs).vertices.length = t.vertices.length := List.length_map _
  have he : Embeds t (normalize t hs) := by
    let f (x : Node t) : Node (normalize t hs) := ⟨encode t x.val,List.mem_map.mpr ⟨x.val,x.property,rfl⟩⟩
    refine ⟨f,fun x y e => Subtype.ext (encode_inj hs x.property y.property (congrArg Subtype.val e)),?_⟩
    intro w x y hm
    exact encode_meet hs x.property y.property hm
  exact ⟨hlen, embeds_reverse_of_size_eq he hlen.symm, he⟩

/-- All binary addresses of length at most `d`, including the root. -/
def addresses : Nat → List Address
  | 0 => [[]]
  | d+1 => [] :: (addresses d).map (0 :: ·) ++ (addresses d).map (1 :: ·)

theorem mem_addresses (d : Nat) (x : Address) : x ∈ addresses d ↔
    x.length ≤ d ∧ ∀ a ∈ x, a ≤ 1 := by
  induction d generalizing x with
  | zero => cases x <;> simp [addresses]
  | succ d ih =>
    cases x with
    | nil => simp [addresses]
    | cons a x =>
      simp only [addresses, List.mem_cons, List.mem_append, List.mem_map, List.cons_ne_nil,
        false_or, List.cons.injEq, List.length_cons]
      constructor
      · intro h
        rcases h with ⟨w,hw,ha,rfl⟩ | ⟨w,hw,ha,rfl⟩ <;> subst a <;>
          refine ⟨Nat.succ_le_succ ((ih _).mp hw).1, ?_⟩ <;>
          intro b hb <;> rcases hb with rfl | hb <;> first | decide | exact ((ih _).mp hw).2 b hb
      · rintro ⟨hlen,h⟩
        have ha := h a (Or.inl rfl)
        have hx : x ∈ addresses d := (ih x).mpr ⟨by omega, fun b hb => h b (Or.inr hb)⟩
        have h' : a = 0 ∨ a = 1 := by omega
        rcases h' with rfl | rfl
        · exact Or.inl ⟨x,hx,rfl,rfl⟩
        · exact Or.inr ⟨x,hx,rfl,rfl⟩

/-- Boolean membership vectors of a fixed length. -/
def vectors : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (vectors n).map (false :: ·) ++ (vectors n).map (true :: ·)

theorem mem_vectors {n : Nat} {xs : List Bool} : xs ∈ vectors n ↔ xs.length = n := by
  induction n generalizing xs with
  | zero => simp [vectors]
  | succ n ih =>
    cases xs with
    | nil => simp [vectors]
    | cons b xs => cases b <;> simp [vectors, ih]

theorem length_vectors (n : Nat) : (vectors n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [vectors, ih, Nat.pow_succ, Nat.mul_two]

private theorem map_agree_of_mem {α β : Type} (f g : α → β) {u : List α}
    (he : u.map f = u.map g) {x : α} (hx : x ∈ u) : f x = g x := by
  induction u with
  | nil => simp at hx
  | cons a u ih =>
    obtain ⟨ea,eu⟩ := List.cons.inj he
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ea
    · exact ih eu hx

private theorem embeds_of_subset {s t : RootedTree} (h : s.vertices ⊆ t.vertices) : Embeds s t := by
  refine ⟨fun x => ⟨x.val,h x.property⟩, ?_, fun _ _ _ k => k⟩
  intro x y e
  exact Subtype.ext (congrArg (fun z : Node t => z.val) e)

noncomputable def shallowCode (t : RootedTree) (hs : ¬ Embeds starTree t) : List Bool :=
  (addresses 3).map (fun a => decide (a ∈ (normalize t hs).vertices))

private theorem normalized_bound (t : RootedTree) (hs : ¬ Embeds starTree t)
    (hc : ¬ Embeds (chainTree 4) t) {a : Address} (ha : a ∈ (normalize t hs).vertices) :
    a ∈ addresses 3 := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  have hl : x.length < 4 := by
    exact Nat.lt_of_not_ge (fun h => hc (chainTree_embeds_tree_iff.mpr ⟨x,hx,h⟩))
  exact (mem_addresses _ _).mpr ⟨by simpa only [encode_length] using (show x.length ≤ 3 by omega), encode_binary _ _⟩

private theorem shallowCode_eq_embeds {s t : RootedTree}
    (hs : ¬ Embeds starTree s) (ht : ¬ Embeds starTree t)
    (hsc : ¬ Embeds (chainTree 4) s) (e : shallowCode s hs = shallowCode t ht) : Embeds s t := by
  apply (sameShape_embeds_iff (normalize_shape s hs) (normalize_shape t ht)).mp
  apply embeds_of_subset
  intro a ha
  have h := map_agree_of_mem _ _ e (normalized_bound s hs hsc ha)
  exact of_decide_eq_true (h.symm.trans (decide_eq_true ha))

private theorem nodup_length_subset {α : Type} [DecidableEq α] {xs ys : List α} (hn : xs.Nodup)
    (hsub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xt ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hn
    have hm := hsub (List.mem_cons_self : x ∈ x :: xt)
    have hb := ih ht (ys := ys.erase x) (fun y hy =>
      (List.mem_erase_of_ne (by intro he; exact hx (he ▸ hy))).mpr (hsub (List.mem_cons_of_mem _ hy)))
    have hl := List.length_erase_of_mem hm
    have hp := List.length_pos_of_mem hm
    simp only [List.length_cons]
    omega

/-- The tail after the star and the five-vertex chain is bounded independently of its budgets. -/
theorem after_chain_upper (xs : List RootedTree)
    (hbad : (starTree :: chainTree 4 :: xs).Pairwise (fun s t => ¬ Embeds s t)) :
    6 + xs.length ≤ 32774 := by
  have hstar := (List.pairwise_cons.mp hbad).1
  have hchain := (List.pairwise_cons.mp (List.pairwise_cons.mp hbad).2).1
  have htail := (List.pairwise_cons.mp (List.pairwise_cons.mp hbad).2).2
  let code (x : {s // s ∈ xs}) := shallowCode x.val (hstar _ (List.mem_cons_of_mem _ x.property))
  let codes := xs.attach.map code
  have hnod : codes.Nodup := by
    change (xs.attach.map code).Pairwise (fun a b => a ≠ b)
    rw [List.pairwise_map]
    have hd : xs.attach.Pairwise (fun a b => ¬ Embeds a.val b.val) := by
      have h : (xs.attach.map Subtype.val).Pairwise (fun a b => ¬ Embeds a b) := by simpa using htail
      exact List.pairwise_map.mp h
    refine hd.imp ?_
    intro a b he eq
    exact he (shallowCode_eq_embeds _ _ (hchain a.val a.property) eq)
  have hlen := nodup_length_subset (ys := vectors 15) hnod (by
    intro a ha
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    apply mem_vectors.mpr
    change ((addresses 3).map _).length = 15
    rw [List.length_map]
    decide)
  simp [codes, length_vectors] at hlen
  omega

/-- A vertex with two distinct immediate children. -/
def Branch (t : RootedTree) (w : Address) : Prop :=
  ∃ i j : Nat, i ≠ j ∧ w ++ [i] ∈ t.vertices ∧ w ++ [j] ∈ t.vertices

private theorem branch_of_strictMeet {t : RootedTree} {w x y : Address}
    (hx : x ∈ t.vertices) (hy : y ∈ t.vertices) (hm : StrictMeet w x y) : Branch t w := by
  obtain ⟨i,j,p,q,hij,rfl,rfl⟩ := split_meet hm
  exact ⟨i,j,hij, t.prefixClosed _ _ hx ⟨p, by simp⟩, t.prefixClosed _ _ hy ⟨q, by simp⟩⟩

private theorem min_branch {t : RootedTree} (h : ∃ p, Branch t p) :
    ∃ w, Branch t w ∧ ∀ p, Branch t p → w.length ≤ p.length := by
  let A (n : Nat) := ∃ w, Branch t w ∧ w.length = n
  have ex : ∃ n, A n := by obtain ⟨p,hp⟩ := h; exact ⟨p.length,p,hp,rfl⟩
  exact Nat.strongRecOn (motive := fun n => A n → ∃ w, Branch t w ∧ ∀ p, Branch t p → w.length ≤ p.length)
    (Classical.choose ex) (fun n ih hn => by
      by_cases hlt : ∃ j, j < n ∧ A j
      · obtain ⟨j,hj,hAj⟩ := hlt
        exact ih j hj hAj
      · obtain ⟨w,hw,rfl⟩ := hn
        exact ⟨w,hw,fun p hp => Nat.le_of_not_gt (fun ht => hlt ⟨p.length,ht,p,hp,rfl⟩)⟩)
    (Classical.choose_spec ex)

private theorem branch_mem {t : RootedTree} {w : Address} (h : Branch t w) : w ∈ t.vertices := by
  obtain ⟨i,_,_,hi,_⟩ := h
  exact t.prefixClosed _ _ hi (List.prefix_append _ _)

private theorem comparable_of_min_branch {t : RootedTree} {w x : Address}
    (hw : Branch t w) (hmin : ∀ p, Branch t p → w.length ≤ p.length) (hx : x ∈ t.vertices) :
    Ancestor x w ∨ Ancestor w x := by
  classical
  by_cases h : Ancestor x w ∨ Ancestor w x
  · exact h
  · obtain ⟨m, hm⟩ := meet_exists w x
    have e₁ : m ≠ w := fun e => h (Or.inr (e ▸ hm.2.1))
    have e₂ : m ≠ x := fun e => h (Or.inl (e ▸ hm.1))
    have hle := hmin _ (branch_of_strictMeet (branch_mem hw) hx ⟨hm,e₁,e₂⟩)
    have hb := ancestor_length hm.1
    exact False.elim (e₁ (ancestor_eq_of_length hm.1 (by omega)))

private theorem suffix_short {t : RootedTree} {w : Address} (hw : Branch t w)
    (hf : ¬ Embeds (forkTree 0 2 0) t) {u : Address} (hu : w ++ u ∈ t.vertices) : u.length ≤ 2 := by
  -- For a long suffix choose one of the two children in the other branch.
  cases u with
  | nil => simp
  | cons k v =>
    by_cases h : (k::v).length ≤ 2
    · exact h
    · obtain ⟨i,j,hij,hi,hj⟩ := hw
      have hb (l : Nat) (hl : l ≠ k) (hm : w ++ [l] ∈ t.vertices) : False := by
        apply hf (forkTree_embeds_of_witness ?_)
        exact ⟨w,w++k::v,w++[l],t.prefixClosed _ _ hm (List.prefix_append _ _), hu,hm,
          meet_diverge (l:=v) (r:=[]) (Ne.symm hl), Nat.zero_le _,by simp at h ⊢; omega,by simp⟩
      by_cases e : i = k
      · exact False.elim (hb j (by omega) hj)
      · exact False.elim (hb i e hi)

structure Core (t : RootedTree) where
  stem : Address
  mem : stem ∈ t.vertices
  comparable : ∀ x ∈ t.vertices, Ancestor x stem ∨ Ancestor stem x

/-- Embedding truncated stem paths and preserving an entire suffix above the pivot. -/
private theorem core_embeds {s t : RootedTree} (c : Core s) (d : Core t)
    (hle : c.stem.length ≤ d.stem.length)
    (hcore : ∀ u, c.stem ++ u ∈ s.vertices → d.stem ++ u ∈ t.vertices) : Embeds s t := by
  let F (x : Address) : Address := if x.length < c.stem.length then d.stem.take x.length
    else d.stem ++ x.drop c.stem.length
  have Fbelow {x : Address} (hx : x.length < c.stem.length) : F x = d.stem.take x.length := by
    simp [F,hx]
  have Fabove (u : Address) : F (c.stem ++ u) = d.stem ++ u := by
    have h : ¬ (c.stem ++ u).length < c.stem.length := by simp
    rw [show F (c.stem ++ u) = _ from if_neg h]
    simp [List.drop_left]
  have Flen (x : Address) : (F x).length =
      if x.length < c.stem.length then x.length else d.stem.length + (x.length - c.stem.length) := by
    by_cases h : x.length < c.stem.length
    · simp [F,h,Nat.min_eq_left (show x.length ≤ d.stem.length by omega)]
    · simp [F,h]
  have Fmem {x : Address} (hx : x ∈ s.vertices) : F x ∈ t.vertices := by
    rcases c.comparable x hx with h | h
    · by_cases hl : x.length < c.stem.length
      · rw [Fbelow hl]
        exact t.prefixClosed _ _ d.mem (List.take_prefix _ _)
      · have hh := ancestor_length h
        have e := ancestor_eq_of_length h (by omega)
        subst x
        simpa [F] using d.mem
    · obtain ⟨u,rfl⟩ := h
      rw [Fabove]
      exact hcore _ hx
  have atOrAbove {x : Address} (hx : x ∈ s.vertices) (hl : c.stem.length ≤ x.length) : Ancestor c.stem x := by
    rcases c.comparable x hx with h | h
    · have hh := ancestor_length h
      rw [ancestor_eq_of_length h (by omega)]
      exact ancestor_refl _
    · exact h
  have Fanc {x y : Address} (hx : x ∈ s.vertices) (hy : y ∈ s.vertices)
      (hxy : Ancestor x y) : Ancestor (F x) (F y) := by
    have hl := ancestor_length hxy
    by_cases hy' : y.length < c.stem.length
    · rw [Fbelow (by omega : x.length < c.stem.length), Fbelow hy']
      exact List.take_prefix_take_left hl
    · obtain ⟨u,rfl⟩ := atOrAbove hy (by omega)
      rw [Fabove]
      by_cases hx' : x.length < c.stem.length
      · rw [Fbelow hx']
        exact ancestor_trans (List.take_prefix _ _) (List.prefix_append _ _)
      · obtain ⟨v,rfl⟩ := atOrAbove hx (by omega)
        rw [Fabove]
        exact ancestor_append_cancel.mpr (ancestor_append_cancel.mp hxy)
  have Finj {x y : Address} (hx : x ∈ s.vertices) (hy : y ∈ s.vertices) (e : F x = F y) : x = y := by
    have el := congrArg List.length e
    rw [Flen x, Flen y] at el
    split at el <;> split at el
    · have hx' : Ancestor x c.stem := (c.comparable x hx).resolve_right (fun h => by
        have := ancestor_length h; omega)
      have hy' : Ancestor y c.stem := (c.comparable y hy).resolve_right (fun h => by
        have := ancestor_length h; omega)
      exact ancestor_eq_of_length (ancestor_of_prefix_length hx' hy' (by omega)) el
    · omega
    · omega
    · rcases c.comparable x hx with hx' | hx'
      · have hxe := ancestor_eq_of_length hx' (by have := ancestor_length hx'; omega)
        have hye : y = c.stem := by
          rcases c.comparable y hy with hy' | hy'
          · exact ancestor_eq_of_length hy' (by have := ancestor_length hx'; omega)
          · exact (ancestor_eq_of_length hy' (by have := ancestor_length hx'; omega)).symm
        exact hxe.trans hye.symm
      · rcases c.comparable y hy with hy' | hy'
        · have hye := ancestor_eq_of_length hy' (by have := ancestor_length hy'; omega)
          have hxe := ancestor_eq_of_length hx' (by have := ancestor_length hy'; omega)
          exact hxe.symm.trans hye.symm
        · obtain ⟨u,rfl⟩ := hx'
          obtain ⟨v,rfl⟩ := hy'
          rw [Fabove,Fabove] at e
          rw [List.append_cancel_left e]
  refine ⟨fun x => ⟨F x.val,Fmem x.property⟩,
    fun x y e => Subtype.ext (Finj x.property y.property (congrArg (fun z : Node t => z.val) e)), ?_⟩
  intro w x y hm
  change Meet (F w.val) (F x.val) (F y.val)
  by_cases h₁ : w.val = x.val
  · rw [h₁] at hm ⊢
    exact meet_of_ancestor (Fanc x.property y.property hm.2.1)
  by_cases h₂ : w.val = y.val
  · rw [h₂] at hm ⊢
    exact meet_comm (meet_of_ancestor (Fanc y.property x.property hm.1))
  have hx : Ancestor c.stem x.val := (c.comparable x.val x.property).resolve_left (fun hx => by
    rcases c.comparable y.val y.property with hy | hy
    · rcases Nat.le_total x.val.length y.val.length with h | h
      · exact strictMeet_not_ancestor ⟨hm,h₁,h₂⟩ (ancestor_of_prefix_length hx hy h)
      · exact strictMeet_not_ancestor (strictMeet_comm ⟨hm,h₁,h₂⟩) (ancestor_of_prefix_length hy hx h)
    · exact strictMeet_not_ancestor ⟨hm,h₁,h₂⟩ (ancestor_trans hx hy))
  have hy : Ancestor c.stem y.val := (c.comparable y.val y.property).resolve_left (fun hy =>
    strictMeet_not_ancestor (strictMeet_comm ⟨hm,h₁,h₂⟩) (ancestor_trans hy hx))
  have hw := hm.2.2 _ hx hy
  obtain ⟨p,hp⟩ := hw
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  change Meet (F w.val) (F x.val) (F y.val)
  rw [← hp, ← hu, ← hv, Fabove, Fabove, Fabove]
  rw [← hp, ← hu, ← hv] at hm
  exact meet_prepend ⟨ancestor_append_cancel.mp hm.1, ancestor_append_cancel.mp hm.2.1,
    fun z hz₁ hz₂ => ancestor_append_cancel.mp (hm.2.2 (c.stem++z)
        (ancestor_append_cancel.mpr hz₁) (ancestor_append_cancel.mpr hz₂))⟩

private theorem comparable_if_no_branch {t : RootedTree} (h : ¬ ∃ p, Branch t p)
    {x y : Address} (hx : x ∈ t.vertices) (hy : y ∈ t.vertices) : Ancestor x y ∨ Ancestor y x := by
  obtain ⟨w, hw⟩ := meet_exists x y
  by_cases e₁ : w = x
  · exact Or.inl (e₁ ▸ hw.2.1)
  by_cases e₂ : w = y
  · exact Or.inr (e₂ ▸ hw.1)
  exact False.elim (h ⟨w,branch_of_strictMeet hx hy ⟨hw,e₁,e₂⟩⟩)

noncomputable def coreChoice (t : RootedTree) : Core t := by
  classical
  by_cases h : ∃ p, Branch t p
  · let w := Classical.choose (min_branch h)
    let hw := Classical.choose_spec (min_branch h)
    exact ⟨w,branch_mem hw.1,fun _ hx => comparable_of_min_branch hw.1 hw.2 hx⟩
  · let w := Classical.choose (exists_leaf_above t.root)
    let hw := Classical.choose_spec (exists_leaf_above t.root)
    exact ⟨w,hw.1.1,fun _ hx => comparable_if_no_branch h hx hw.1.1⟩

private theorem coreChoice_branch {t : RootedTree} (h : ∃ p, Branch t p) : Branch t (coreChoice t).stem := by
  classical
  simpa [coreChoice, h] using (Classical.choose_spec (min_branch h)).1

private theorem coreChoice_leaf {t : RootedTree} (h : ¬ ∃ p, Branch t p) : IsLeaf t (coreChoice t).stem := by
  classical
  simpa [coreChoice, h] using (Classical.choose_spec (exists_leaf_above t.root)).1

private theorem child_bits {t : RootedTree} (bin : ∀ x ∈ t.vertices, ∀ b ∈ x, b ≤ 1)
    {w : Address} (hw : Branch t w) : w ++ [0] ∈ t.vertices ∧ w ++ [1] ∈ t.vertices := by
  obtain ⟨i,j,hij,hi,hj⟩ := hw
  have hb₁ := bin _ hi i (by simp)
  have hb₂ := bin _ hj j (by simp)
  have he : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨hi,hj⟩
  · exact ⟨hj,hi⟩

private theorem normalize_binary {t : RootedTree} (hs : ¬ Embeds starTree t) :
    ∀ x ∈ (normalize t hs).vertices, ∀ b ∈ x, b ≤ 1 := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  exact encode_binary _ _

private def deepTwo : List Address := [[0,0], [0,1], [1,0], [1,1]]

private theorem mem_deepTwo {x : Address} (hl : x.length = 2) (hb : ∀ i ∈ x, i ≤ 1) : x ∈ deepTwo := by
  cases x with
  | nil => simp at hl
  | cons a x => cases x with
    | nil => simp at hl
    | cons b xs =>
      have e : xs = [] := by simpa using hl
      subst xs
      have ha := hb a (by simp)
      have hb' := hb b (by simp)
      have h₁ : a = 0 ∨ a = 1 := by omega
      have h₂ : b = 0 ∨ b = 1 := by omega
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> decide

noncomputable def coreCode (t : RootedTree) : Option (List Bool) := by
  classical
  exact if ∃ p, Branch t p then some (deepTwo.map fun u => decide ((coreChoice t).stem ++ u ∈ t.vertices)) else none

private def coreRows : List (Option (List Bool)) := none :: (vectors 4).map some

private theorem coreCode_mem (t : RootedTree) : coreCode t ∈ coreRows := by
  classical
  unfold coreCode
  split
  · simp only [coreRows,List.mem_cons,List.mem_map]
    exact Or.inr ⟨_,mem_vectors.mpr (List.length_map _),rfl⟩
  · exact List.mem_cons_self

private theorem coreCode_embeds {s t : RootedTree}
    (bin : ∀ x ∈ t.vertices, ∀ b ∈ x, b ≤ 1)
    (binS : ∀ x ∈ s.vertices, ∀ b ∈ x, b ≤ 1)
    (hs : ¬ Embeds (forkTree 0 2 0) s)
    (h : coreCode s = coreCode t) (hl : (coreChoice s).stem.length ≤ (coreChoice t).stem.length) :
    Embeds s t := by
  classical
  apply core_embeds (coreChoice s) (coreChoice t) hl
  intro u hu
  by_cases hb : ∃ p, Branch s p
  · have ht : ∃ p, Branch t p := by
      by_cases hc : ∃ p, Branch t p
      · exact hc
      · simp [coreCode,hb,hc] at h
    have hv := suffix_short (coreChoice_branch hb) hs hu
    have hbi : ∀ i ∈ u, i ≤ 1 := fun i hi => binS _ hu i (List.mem_append.mpr (Or.inr hi))
    by_cases h₂ : u.length = 2
    · have hu' := mem_deepTwo h₂ hbi
      simp only [coreCode, if_pos hb, if_pos ht, Option.some.injEq] at h
      have e := map_agree_of_mem _ _ h hu'
      exact of_decide_eq_true (e.symm.trans (decide_eq_true hu))
    · cases u with
      | nil => simpa using (coreChoice t).mem
      | cons i us =>
        have e : us = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hv h₂; omega)
        subst us
        have hy := hbi i (by simp)
        have hi : i = 0 ∨ i = 1 := by omega
        rcases hi with rfl | rfl
        · exact (child_bits bin (coreChoice_branch ht)).1
        · exact (child_bits bin (coreChoice_branch ht)).2
  · have hw := coreChoice_leaf hb
    have he := hw.2 _ hu (List.prefix_append _ _)
    have he' := congrArg List.length he
    have hn : u = [] := List.length_eq_zero_iff.mp (by simp only [List.length_append] at he'; omega)
    subst u
    simpa using (coreChoice t).mem

/-- The tail after the star and root fork with arms three and one. The coarse
17 rows (16 binary grandchild masks and the chains) are more than enough. -/
theorem after_root_fork_upper (xs : List RootedTree)
    (hbad : (starTree :: forkTree 0 2 0 :: xs).Pairwise (fun s t => ¬ Embeds s t))
    (hfit : RowCharging.Fits (fun t : RootedTree => t.vertices.length) 6 xs) :
    6 + xs.length ≤ 786432 := by
  classical
  have hstar := (List.pairwise_cons.mp hbad).1
  have hf := (List.pairwise_cons.mp (List.pairwise_cons.mp hbad).2).1
  have htail := (List.pairwise_cons.mp (List.pairwise_cons.mp hbad).2).2
  let norm (x : {s // s ∈ xs}) := normalize x.val (hstar _ (List.mem_cons_of_mem _ x.property))
  have shape (x : {s // s ∈ xs}) : SameShape (norm x) x.val := normalize_shape _ _
  let size (x : {s // s ∈ xs}) := x.val.vertices.length
  let rank (x : {s // s ∈ xs}) := (coreChoice (norm x)).stem.length
  let row (x : {s // s ∈ xs}) : Option (Option (List Bool)) := some (coreCode (norm x))
  have hb : xs.attach.Pairwise (fun a b => ¬ Embeds a.val b.val) := by
    have h : (xs.attach.map Subtype.val).Pairwise (fun a b => ¬ Embeds a b) := by simpa using htail
    exact List.pairwise_map.mp h
  have hFit : RowCharging.Fits size 6 xs.attach := by
    have eq : xs.attach.map (fun x => x.val) = xs := List.attach_map_subtype_val xs
    have aux {α β : Type} (size : β → Nat) (f : α → β) (B : Nat) (ys : List α) :
        RowCharging.Fits size B (ys.map f) → RowCharging.Fits (fun x => size (f x)) B ys := by
      induction ys generalizing B with
      | nil => simp [RowCharging.Fits]
      | cons x ys ih => exact fun h => ⟨h.1,ih _ h.2⟩
    exact aux _ Subtype.val _ _ (eq.symm ▸ hfit)
  have hr (x y : {s // s ∈ xs}) (r : Option (List Bool))
      (hx : row x = some r) (hy : row y = some r) (hl : rank x ≤ rank y) : Embeds x.val y.val := by
    have hc : coreCode (norm x) = coreCode (norm y) :=
      Option.some.inj (hx.trans hy.symm)
    have hx' : ¬ Embeds (forkTree 0 2 0) (norm x) := fun h => hf _ x.property (embeds_trans h (shape x).2.1)
    exact (sameShape_embeds_iff (shape x) (shape y)).mp
      (coreCode_embeds (normalize_binary _) (normalize_binary _) hx' hc hl)
  have hRank (x : {s // s ∈ xs}) : rank x < size x := by
    have h := size_le_of_embeds (chainTree_embeds_tree_iff.mpr
      ⟨(coreChoice (norm x)).stem, (coreChoice (norm x)).mem, Nat.le_refl _⟩ :
      Embeds (chainTree (rank x)) (norm x))
    rw [chainTree_size, (shape x).1] at h
    exact h
  have hl := RowCharging.final_budget_le_of_cover size rank row
    (fun a b => Embeds a.val b.val) coreRows [] xs.attach 6 hFit hb (fun _ => embed_refl _) hr
    (fun x _ r h => by have e : coreCode (norm x) = r := Option.some.inj h; rw [← e]; exact coreCode_mem _)
    (fun x _ _ _ => hRank x) (fun x _ h => by simp [row] at h)
  have hrows : 6 * 2 ^ coreRows.length = 786432 := by decide
  simp only [List.length_nil, Nat.add_zero, List.length_attach, hrows] at hl
  exact hl

end WeakTree3.StarSmallOpenings

theorem solution (xs : List WeakTree3.RootedTree)
    (hbad : (WeakTree3.starTree :: WeakTree3.forkTree 0 2 0 :: xs).Pairwise (fun s t => ¬ WeakTree3.Embeds s t))
    (hfit : WeakTree3.RowCharging.Fits (fun t : WeakTree3.RootedTree => t.vertices.length) 6 xs) :
    6 + xs.length ≤ 786432 := by
  exact WeakTree3.StarSmallOpenings.after_root_fork_upper xs hbad hfit
