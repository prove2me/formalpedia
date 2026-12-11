-- Prove2me | solution 1 for WeakTree3.PartitionOpening.spider_length_le
-- status  : ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-11T17:05:01.525139+00:00
-- url     : https://prove2.me/submissions/589fd01f-29e1-48d7-8c37-204b5fc5225f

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

/-! === inline module PartitionOpening === -/
/-! Transfer the two non-star openings to a relaxed partition game. -/
namespace WeakTree3.PartitionOpening

open List

inductive Mode where
  | shallow
  | spider
  deriving DecidableEq

def avoids (mode : Mode) (t : RootedTree) : Prop :=
  match mode with
  | .shallow => ¬ Embeds (chainTree 3) t
  | .spider => ¬ Embeds (forkTree 1 0 0) t

/-- Suffixes after the first child label. -/
def branchList (t : RootedTree) (i : Nat) : List Address :=
  t.vertices.filterMap fun
    | [] => none
    | j :: xs => if i = j then some xs else none

@[simp] theorem mem_branchList {t : RootedTree} {i : Nat} {a : Address} :
    a ∈ branchList t i ↔ i :: a ∈ t.vertices := by
  simp only [branchList, List.mem_filterMap]
  constructor
  · rintro ⟨x,hx,h⟩
    cases x with
    | nil => simp at h
    | cons j xs =>
      by_cases hij : i = j
      · simp [hij] at h; simpa [hij,h] using hx
      · simp [hij] at h
  · intro h
    exact ⟨i::a,h,by simp⟩

private theorem nodup_branchList (t : RootedTree) (i : Nat) : (branchList t i).Nodup := by
  unfold branchList
  apply t.nodup.filterMap _
  · intro x y hxy a hx b hy
    cases x with
    | nil => simp at hx
    | cons j xs =>
      cases y with
      | nil => simp at hy
      | cons k ys =>
        by_cases h : i = j <;> by_cases h' : i = k <;> simp_all

def branch (t : RootedTree) (i : Nat) (hi : [i] ∈ t.vertices) : RootedTree where
  vertices := branchList t i
  nodup := nodup_branchList t i
  root := mem_branchList.mpr hi
  prefixClosed := by
    intro a b hb hab
    apply mem_branchList.mpr
    exact t.prefixClosed _ _ (mem_branchList.mp hb) (by
      simpa only [List.cons_append, List.nil_append] using (ancestor_append_cancel (p := [i])).mpr hab)

/-- Every branch has depth at most one in the height-bounded mode. -/
theorem branch_depth {t : RootedTree} (h : avoids .shallow t)
    {i : Nat} {a : Address} (ha : a ∈ branchList t i) : a.length ≤ 1 := by
  have hia := mem_branchList.mp ha
  by_cases hl : a.length ≤ 1
  · exact hl
  · exact False.elim (h (chainTree_embeds_tree_iff.mpr ⟨i :: a,hia,by simp; omega⟩))

/-- In the spider mode each child branch is totally ordered by ancestry. -/
theorem branch_linear {t : RootedTree} (h : avoids .spider t)
    {i : Nat} {a b : Address} (ha : a ∈ branchList t i) (hb : b ∈ branchList t i) :
    Ancestor a b ∨ Ancestor b a := by
  obtain ⟨w,hw⟩ := meet_exists a b
  by_cases hwa : w = a
  · exact Or.inl (hwa ▸ hw.2.1)
  by_cases hwb : w = b
  · exact Or.inr (hwb ▸ hw.1)
  have hua : w.length < a.length := Nat.lt_of_le_of_ne (ancestor_length hw.1)
    (fun e => hwa (ancestor_eq_of_length hw.1 e))
  have hub : w.length < b.length := Nat.lt_of_le_of_ne (ancestor_length hw.2.1)
    (fun e => hwb (ancestor_eq_of_length hw.2.1 e))
  have hm : Meet (i::w) (i::a) (i::b) := meet_prepend (p := [i]) hw
  exact False.elim (h (forkTree_embeds_of_witness
    ⟨i::w,i::a,i::b,t.prefixClosed _ _ (mem_branchList.mp ha) hm.1,
      mem_branchList.mp ha,mem_branchList.mp hb,hm,by simp,by simp; omega,by simp; omega⟩))

private theorem nodup_subset_length {α : Type} [DecidableEq α] {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hs : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp hx
    have hay := hs List.mem_cons_self
    have hsub : xs ⊆ ys.erase a := by
      intro x h
      exact hy.mem_erase_iff.mpr ⟨fun e => ha (e ▸ h), hs (List.mem_cons_of_mem _ h)⟩
    have h := ih hn (hy.erase _) hsub
    rw [List.length_erase_of_mem hay] at h
    have := List.length_pos_of_mem hay
    simp only [List.length_cons]
    omega

/-- A root-preserving embedding, stated separately for grafting child subtrees. -/
structure RootEmbedding (s t : RootedTree) where
  f : Node s → Node t
  inj : ∀ u v, f u = f v → u = v
  root : (f ⟨[],s.root⟩).val = []
  lca : ∀ w u v, Meet w.val u.val v.val → Meet (f w).val (f u).val (f v).val

theorem RootEmbedding.embeds {s t : RootedTree} (f : RootEmbedding s t) : Embeds s t :=
  ⟨f.f,f.inj,f.lca⟩

private theorem choose_indices {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α} (h : a ∈ l) :
    ∃ i : Fin l.length, l.get i = a := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact ⟨⟨0,by simp⟩,rfl⟩
    · obtain ⟨i,hi⟩ := ih hm
      exact ⟨⟨i.val+1,Nat.succ_lt_succ i.isLt⟩,hi⟩

private theorem get_inj {α : Type} {l : List α} (hn : l.Nodup) (i j : Fin l.length)
    (he : l.get i = l.get j) : i = j := by
  apply Fin.ext
  by_cases e : i.val = j.val
  · exact e
  have h := List.pairwise_iff_getElem.mp hn
  rcases Nat.lt_or_gt_of_ne e with hlt | hgt
  · exact False.elim (h _ _ i.isLt j.isLt hlt he)
  · exact False.elim (h _ _ j.isLt i.isLt hgt he.symm)

private theorem nonroot_mem_erase {t : RootedTree} {a : Address} :
    a ∈ t.vertices.erase [] ↔ a ≠ [] ∧ a ∈ t.vertices := t.nodup.mem_erase_iff

private theorem nonroot_count (t : RootedTree) :
    (t.vertices.erase []).length + 1 = t.vertices.length := by
  rw [List.length_erase_of_mem t.root]
  have := List.length_pos_of_mem t.root
  omega

/-- Two finite stars compare by cardinality with their roots fixed. -/
noncomputable def shallowEmbedding (s t : RootedTree)
    (hs : ∀ u ∈ s.vertices, u.length ≤ 1) (ht : ∀ u ∈ t.vertices, u.length ≤ 1)
    (hsize : s.vertices.length ≤ t.vertices.length) : RootEmbedding s t := by
  classical
  let ix (u : Node s) (hu : u.val ≠ []) : Fin (s.vertices.erase []).length :=
    Classical.choose (choose_indices (nonroot_mem_erase.mpr ⟨hu,u.property⟩))
  have ix_get (u : Node s) (hu : u.val ≠ []) : (s.vertices.erase []).get (ix u hu) = u.val :=
    Classical.choose_spec (choose_indices (nonroot_mem_erase.mpr ⟨hu,u.property⟩))
  let iy (u : Node s) (hu : u.val ≠ []) : Fin (t.vertices.erase []).length :=
    ⟨(ix u hu).val,by have := (ix u hu).isLt; have := nonroot_count s; have := nonroot_count t; omega⟩
  have iy_mem (u : Node s) (hu : u.val ≠ []) : (t.vertices.erase []).get (iy u hu) ∈ t.vertices.erase [] :=
    List.get_mem _ _
  let f (u : Node s) : Node t := if hu : u.val = [] then ⟨[],t.root⟩ else
    ⟨(t.vertices.erase []).get (iy u hu),(nonroot_mem_erase.mp (iy_mem u hu)).2⟩
  have fn (u : Node s) (hu : u.val ≠ []) : (f u).val ≠ [] := by
    simpa [f,hu] using (nonroot_mem_erase.mp (iy_mem u hu)).1
  have inj (u v : Node s) (e : f u = f v) : u = v := by
    have e' := congrArg Subtype.val e
    by_cases hu : u.val = [] <;> by_cases hv : v.val = []
    · exact Subtype.ext (hu.trans hv.symm)
    · exact False.elim (fn v hv (by simpa [f,hu] using e'.symm))
    · exact False.elim (fn u hu (by simpa [f,hv] using e'))
    · have hget : (t.vertices.erase []).get (iy u hu) = (t.vertices.erase []).get (iy v hv) := by
        simpa [f,hu,hv] using e'
      have hiy := get_inj (t.nodup.erase _) _ _ hget
      have hix := congrArg (fun i : Fin (t.vertices.erase []).length => i.val) hiy
      have hix : ix u hu = ix v hv := Fin.ext hix
      exact Subtype.ext ((ix_get u hu).symm.trans ((congrArg (s.vertices.erase []).get hix).trans (ix_get v hv)))
  refine ⟨f,inj,by simp [f],?_⟩
  intro w u v hm
  by_cases huv : u = v
  · subst v
    have hwu := meet_unique hm (meet_of_ancestor (ancestor_refl u.val))
    have e : w = u := Subtype.ext hwu
    subst w
    exact meet_of_ancestor (ancestor_refl _)
  · have hw : w.val = [] := by
      by_cases hw : w.val = []
      · exact hw
      · have hl : 1 ≤ w.val.length := List.length_pos_iff.mpr hw
        have hu := ancestor_length hm.1
        have hv := ancestor_length hm.2.1
        have hsu := hs u.val u.property
        have hsv := hs v.val v.property
        have e₁ := ancestor_eq_of_length hm.1 (by omega)
        have e₂ := ancestor_eq_of_length hm.2.1 (by omega)
        exact False.elim (huv (Subtype.ext (e₁.symm.trans e₂)))
    have hwu : (f w).val = [] := by simp [f,hw]
    rw [hwu]
    refine ⟨ancestor_nil _,ancestor_nil _,?_⟩
    intro p hp hq
    by_cases he : p = []
    · exact he ▸ ancestor_refl _
    · have hl : 1 ≤ p.length := List.length_pos_iff.mpr he
      have hp' := ancestor_length hp
      have hq' := ancestor_length hq
      have htu := ht _ (f u).property
      have htv := ht _ (f v).property
      have e₁ := ancestor_eq_of_length hp (by omega)
      have e₂ := ancestor_eq_of_length hq (by omega)
      exact False.elim (huv (inj u v (Subtype.ext (e₁.symm.trans e₂))))

private theorem chain_shape_of_linear (s : RootedTree)
    (hs : ∀ u ∈ s.vertices, ∀ v ∈ s.vertices, Ancestor u v ∨ Ancestor v u) :
    ∃ p ∈ s.vertices, ∀ u, u ∈ s.vertices ↔ Ancestor u p := by
  obtain ⟨p,hp,_⟩ := exists_leaf_above s.root
  refine ⟨p,hp.1,fun u => ⟨?_,fun hu => s.prefixClosed u p hp.1 hu⟩⟩
  intro hu
  rcases hs u hu p hp.1 with h | h
  · exact h
  · exact hp.2 u hu h ▸ ancestor_refl p

private def path (p : Address) : List Address := (List.range (p.length+1)).map p.take

private theorem mem_path (p u : Address) : u ∈ path p ↔ Ancestor u p := by
  constructor
  · rintro h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact List.take_prefix _ _
  · intro h
    exact List.mem_map.mpr ⟨u.length,List.mem_range.mpr (by have := ancestor_length h; omega),
      (List.prefix_iff_eq_take.mp h).symm⟩

private theorem nodup_map_on {α β : Type} {l : List α} (hn : l.Nodup) (f : α → β)
    (hf : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp hn
    refine List.nodup_cons.mpr ⟨?_,ih hn (fun x hx y hy =>
      hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    intro h
    obtain ⟨x,hx,h⟩ := List.mem_map.mp h
    exact ha (hf x (List.mem_cons_of_mem _ hx) a List.mem_cons_self h ▸ hx)

private theorem path_nodup (p : Address) : (path p).Nodup := by
  apply nodup_map_on List.nodup_range
  intro i hi j hj e
  have hi' : i ≤ p.length := by have := List.mem_range.mp hi; omega
  have hj' : j ≤ p.length := by have := List.mem_range.mp hj; omega
  simpa only [List.length_take,Nat.min_eq_left hi',Nat.min_eq_left hj'] using congrArg List.length e

private theorem card_of_path {s : RootedTree} {p : Address} (h : ∀ u, u ∈ s.vertices ↔ Ancestor u p) :
    s.vertices.length = p.length+1 := by
  have hl : (path p).length = p.length+1 := by simp [path]
  rw [← hl]
  exact Nat.le_antisymm
    (nodup_subset_length s.nodup (path_nodup p) (fun x hx => (mem_path p x).mpr ((h x).mp hx)))
    (nodup_subset_length (path_nodup p) s.nodup (fun x hx => (h x).mpr ((mem_path p x).mp hx)))

/-- Two finite rooted paths compare by cardinality with their roots fixed. -/
noncomputable def spiderEmbedding (s t : RootedTree)
    (hs : ∀ u ∈ s.vertices, ∀ v ∈ s.vertices, Ancestor u v ∨ Ancestor v u)
    (ht : ∀ u ∈ t.vertices, ∀ v ∈ t.vertices, Ancestor u v ∨ Ancestor v u)
    (hsize : s.vertices.length ≤ t.vertices.length) : RootEmbedding s t := by
  classical
  let p := Classical.choose (chain_shape_of_linear s hs)
  let q := Classical.choose (chain_shape_of_linear t ht)
  have hp := (Classical.choose_spec (chain_shape_of_linear s hs)).2
  have hq := (Classical.choose_spec (chain_shape_of_linear t ht)).2
  have hpq : p.length ≤ q.length := by
    dsimp [p,q]
    rw [card_of_path hp,card_of_path hq] at hsize
    omega
  have hn (u : Node s) : u.val.length ≤ q.length :=
    Nat.le_trans (ancestor_length ((hp u.val).mp u.property)) hpq
  let f (u : Node s) : Node t := ⟨q.take u.val.length,(hq _).mpr (List.take_prefix _ _)⟩
  have hf (u : Node s) : (f u).val.length = u.val.length := by
    simp only [f,List.length_take,Nat.min_eq_left (hn u)]
  have fmap {u v : Node s} (h : Ancestor u.val v.val) : Ancestor (f u).val (f v).val :=
    ancestor_of_prefix_length (List.take_prefix _ _) (List.take_prefix _ _) (by
      rw [hf,hf]; exact ancestor_length h)
  refine ⟨f,?_,rfl,?_⟩
  · intro u v e
    have h := congrArg (fun (a : Node t) => a.val.length) e
    change (f u).val.length = (f v).val.length at h
    rw [hf,hf] at h
    exact Subtype.ext (ancestor_eq_of_length
      (ancestor_of_prefix_length ((hp u.val).mp u.property) ((hp v.val).mp v.property) (by omega)) h)
  · intro w u v h
    rcases hs u.val u.property v.val v.property with huv | hvu
    · have e : w = u := Subtype.ext (meet_unique h (meet_of_ancestor huv))
      subst w
      exact meet_of_ancestor (fmap huv)
    · have e : w = v := Subtype.ext (meet_unique h (meet_comm (meet_of_ancestor hvu)))
      subst w
      exact meet_comm (meet_of_ancestor (fmap hvu))

theorem head_child {t : RootedTree} {i : Nat} {a : Address} (h : i::a ∈ t.vertices) :
    [i] ∈ t.vertices := t.prefixClosed _ _ h ⟨a,rfl⟩

/-- Sort the distinct child labels by decreasing branch size. -/
def children (t : RootedTree) : List Nat :=
  (t.vertices.filterMap fun
    | [i] => some i
    | _ => none).mergeSort (fun i j => (branchList t j).length ≤ (branchList t i).length)

@[simp] theorem mem_children {t : RootedTree} {i : Nat} :
    i ∈ children t ↔ [i] ∈ t.vertices := by
  unfold children
  rw [List.mem_mergeSort]
  constructor
  · intro hi
    obtain ⟨u,hu,he⟩ := List.mem_filterMap.mp hi
    cases u with
    | nil => simp at he
    | cons j u =>
      cases u with
      | nil => simpa [show j = i from Option.some.inj he] using hu
      | cons k u => simp at he
  · exact fun hi => List.mem_filterMap.mpr ⟨[i],hi,rfl⟩

private theorem children_nodup (t : RootedTree) : (children t).Nodup := by
  unfold children
  apply (List.mergeSort_perm _ _).symm.nodup
  apply t.nodup.filterMap _
  intro x y hxy a ha b hb
  cases x with
  | nil => simp at ha
  | cons i xs =>
    cases xs with
    | cons j xs => simp at ha
    | nil =>
      cases y with
      | nil => simp at hb
      | cons j ys =>
        cases ys with
        | cons k ys => simp at hb
        | nil => simp_all

/-- The partition: nonzero child-subtree sizes, in nonincreasing order. -/
def partition (t : RootedTree) : List Nat := (children t).map fun i => (branchList t i).length

theorem partition_pos (t : RootedTree) : ∀ a ∈ partition t, 1 ≤ a := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  exact List.length_pos_of_mem (mem_branchList.mpr (mem_children.mp hi))

theorem partition_sorted (t : RootedTree) : (partition t).Pairwise (fun a b => b ≤ a) := by
  rw [partition,List.pairwise_map]
  apply List.Pairwise.imp (fun h => of_decide_eq_true h)
  unfold children
  apply List.pairwise_mergeSort
  · intro a b c h k
    exact decide_eq_true (Nat.le_trans (of_decide_eq_true k) (of_decide_eq_true h))
  · intro a b
    rcases Nat.le_total (branchList t a).length (branchList t b).length with h | h
    · simp [h]
    · simp [h]

private theorem append_nodup {α : Type} {xs ys : List α} (hx : xs.Nodup) (hy : ys.Nodup)
    (hd : ∀ x ∈ xs, x ∈ ys → False) : (xs++ys).Nodup := by
  induction xs with
  | nil => exact hy
  | cons a xs ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp hx
    refine List.nodup_cons.mpr ⟨?_,ih hn (fun x h => hd x (List.mem_cons_of_mem _ h))⟩
    intro h; exact (List.mem_append.mp h).elim ha (hd a List.mem_cons_self)

private def flattenBranches (t : RootedTree) (ids : List Nat) : List Address :=
  ids.flatMap fun i => (branchList t i).map (List.cons i)

private theorem mem_flattenBranches {t : RootedTree} {ids : List Nat} {x : Address} :
    x ∈ flattenBranches t ids ↔ ∃ i ∈ ids, ∃ a, i::a = x ∧ i::a ∈ t.vertices := by
  simp only [flattenBranches,List.mem_flatMap,List.mem_map,mem_branchList]
  constructor
  · rintro ⟨i,hi,a,ha,e⟩; exact ⟨i,hi,a,e,ha⟩
  · rintro ⟨i,hi,a,e,ha⟩; exact ⟨i,hi,a,ha,e⟩

private theorem flattenBranches_nodup (t : RootedTree) (ids : List Nat) (hn : ids.Nodup) :
    (flattenBranches t ids).Nodup := by
  induction ids with
  | nil => simp [flattenBranches]
  | cons i ids ih =>
    obtain ⟨hi,hrest⟩ := List.nodup_cons.mp hn
    refine append_nodup (nodup_map_on (nodup_branchList t i) _ (fun _ _ _ _ e => (List.cons.inj e).2)) (ih hrest) ?_
    intro x hx hx'
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,b,e,_⟩ := mem_flattenBranches.mp hx'
    exact hi ((List.cons.inj e).1 ▸ hj)

/-- No nodes are counted twice; every nonroot node belongs to one branch. -/
theorem partition_weight (t : RootedTree) : (partition t).sum+1 = t.vertices.length := by
  let l := [] :: flattenBranches t (children t)
  have hn : l.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, flattenBranches_nodup t _ (children_nodup t)⟩
    intro h
    obtain ⟨i,_,a,e,_⟩ := mem_flattenBranches.mp h
    simp at e
  have he (x : Address) : x ∈ l ↔ x ∈ t.vertices := by
    constructor
    · intro h
      rcases List.mem_cons.mp h with rfl | h
      · exact t.root
      · obtain ⟨i,_,a,e,hm⟩ := mem_flattenBranches.mp h
        exact e ▸ hm
    · intro h
      cases x with
      | nil => exact List.mem_cons_self
      | cons i a =>
        exact List.mem_cons_of_mem _ (mem_flattenBranches.mpr ⟨i,mem_children.mpr (head_child h),a,rfl,h⟩)
  have hl : l.length = t.vertices.length := Nat.le_antisymm
    (nodup_subset_length hn t.nodup (fun x h => (he x).mp h))
    (nodup_subset_length t.nodup hn (fun x h => (he x).mpr h))
  have sum_len : ∀ ids : List Nat,
      (flattenBranches t ids).length = (ids.map fun i => (branchList t i).length).sum := by
    intro ids; induction ids with
    | nil => rfl
    | cons i ids ih =>
      change ((branchList t i).map (List.cons i) ++ flattenBranches t ids).length = _
      simp [ih]
  simpa [l,partition,sum_len] using hl

private theorem suffix_eq_of_cons_ancestor {i j : Nat} {a b : Address}
    (h : Ancestor (i::a) (j::b)) : i = j ∧ Ancestor a b := List.cons_prefix_cons.mp h

private def localNode (t : RootedTree) (i : Nat) (a : Address) (ha : i::a ∈ t.vertices) :
    Node (branch t i (head_child ha)) := ⟨a,mem_branchList.mpr ha⟩

/-- Graft embeddings of branches under distinct target children. -/
noncomputable def graft (s t : RootedTree)
    (label : {i : Nat // [i] ∈ s.vertices} → {i : Nat // [i] ∈ t.vertices})
    (inj_label : ∀ i j, label i = label j → i = j)
    (g : ∀ i, RootEmbedding (branch s i.val i.property) (branch t (label i).val (label i).property)) :
    RootEmbedding s t := by
  let f (u : Node s) : Node t := match u with
    | ⟨[],_⟩ => ⟨[],t.root⟩
    | ⟨i::a,ha⟩ =>
      let I := ⟨i,head_child ha⟩
      let y := (g I).f (localNode s i a ha)
      ⟨(label I).val :: y.val, mem_branchList.mp y.property⟩
  refine ⟨f,?_,rfl,?_⟩
  · rintro ⟨(_ | ⟨i,a⟩),ha⟩ ⟨(_ | ⟨j,b⟩),hb⟩ h
    · rfl
    · have hv := congrArg Subtype.val h; simp [f] at hv
    · have hv := congrArg Subtype.val h; simp [f] at hv
    · have hv : (label ⟨i,head_child ha⟩).val :: ((g ⟨i,head_child ha⟩).f (localNode s i a ha)).val =
          (label ⟨j,head_child hb⟩).val :: ((g ⟨j,head_child hb⟩).f (localNode s j b hb)).val :=
        congrArg Subtype.val h
      have eqj : i = j := congrArg Subtype.val (inj_label _ _ (Subtype.ext (List.cons.inj hv).1))
      subst j
      have ea := (g ⟨i,head_child ha⟩).inj _ _ (Subtype.ext (List.cons.inj hv).2)
      exact Subtype.ext (congrArg (fun z : Node (branch s i (head_child ha)) => i::z.val) ea)
  · rintro ⟨(_ | ⟨k,c⟩),hc⟩ ⟨(_ | ⟨i,a⟩),ha⟩ ⟨(_ | ⟨j,b⟩),hb⟩ h
    · exact meet_of_ancestor (ancestor_refl _)
    · exact meet_of_ancestor (ancestor_nil _)
    · exact meet_comm (meet_of_ancestor (ancestor_nil _))
    · by_cases he : i = j
      · subst j
        have bad : Ancestor [i] [] := h.2.2 _ ⟨a,rfl⟩ ⟨b,rfl⟩
        have := ancestor_length bad
        simp at this
      · have hi : (label ⟨i,head_child ha⟩).val ≠ (label ⟨j,head_child hb⟩).val :=
          fun e => he (congrArg Subtype.val (inj_label _ _ (Subtype.ext e)))
        exact meet_diverge (p := []) hi
    · have bad : Ancestor (k::c) [] := h.1
      have := ancestor_length bad; simp at this
    · have bad : Ancestor (k::c) [] := h.1
      have := ancestor_length bad; simp at this
    · have bad : Ancestor (k::c) [] := h.2.1
      have := ancestor_length bad; simp at this
    · obtain ⟨hi,ha'⟩ := suffix_eq_of_cons_ancestor h.1
      obtain ⟨hj,hb'⟩ := suffix_eq_of_cons_ancestor h.2.1
      subst i; subst j
      have hm : Meet c a b := by
        refine ⟨ha',hb',?_⟩
        intro x hx hy
        exact (suffix_eq_of_cons_ancestor (h.2.2 (k::x)
          (List.cons_prefix_cons.mpr ⟨rfl,hx⟩) (List.cons_prefix_cons.mpr ⟨rfl,hy⟩))).2
      exact meet_prepend (p := [(label ⟨k,head_child hc⟩).val])
        ((g ⟨k,head_child hc⟩).lca (localNode s k c hc) (localNode s k a ha) (localNode s k b hb) hm)

/-- Rankwise comparison, treating absent coordinates as zero. -/
structure LE (xs ys : List Nat) : Prop where
  length : xs.length ≤ ys.length
  rank : ∀ i (hi : i < xs.length), xs[i] ≤ ys[i]'(Nat.lt_of_lt_of_le hi length)

private theorem branch_le_of_get {s t : RootedTree} (h : LE (partition s) (partition t))
    (i : Fin (children s).length) :
    (branchList s ((children s).get i)).length ≤
      (branchList t ((children t).get ⟨i.val,by simpa [partition] using Nat.lt_of_lt_of_le i.isLt (show (children s).length ≤ (children t).length by simpa [partition] using h.length)⟩)).length := by
  have hi : i.val < (partition s).length := by simp [partition, i.isLt]
  simpa [partition] using h.rank i.val hi

/-- Rankwise comparison is sufficient for embedding in either opening class;
this uses no assumption that a genuine embedding has to fix the root. -/
theorem partition_embeds {mode : Mode} {s t : RootedTree} (hs : avoids mode s) (ht : avoids mode t)
    (h : LE (partition s) (partition t)) : Embeds s t := by
  classical
  have len : (children s).length ≤ (children t).length := by simpa [partition] using h.length
  let ix (i : {i : Nat // [i] ∈ s.vertices}) : Fin (children s).length :=
    Classical.choose (choose_indices (mem_children.mpr i.property))
  have hix (i : {i : Nat // [i] ∈ s.vertices}) : (children s).get (ix i) = i.val :=
    Classical.choose_spec (choose_indices (mem_children.mpr i.property))
  let iy (i : {i : Nat // [i] ∈ s.vertices}) : Fin (children t).length :=
    ⟨(ix i).val,Nat.lt_of_lt_of_le (ix i).isLt len⟩
  let label (i : {i : Nat // [i] ∈ s.vertices}) : {i : Nat // [i] ∈ t.vertices} :=
    ⟨(children t).get (iy i),mem_children.mp (List.get_mem _ _)⟩
  have inj_label : ∀ i j, label i = label j → i = j := by
    intro i j e
    have he : (children t).get (iy i) = (children t).get (iy j) := congrArg Subtype.val e
    have hj := congrArg (fun k : Fin (children t).length => k.val) (get_inj (children_nodup t) _ _ he)
    have hj' : ix i = ix j := Fin.ext hj
    exact Subtype.ext ((hix i).symm.trans ((congrArg (children s).get hj').trans (hix j)))
  apply RootEmbedding.embeds (graft s t label inj_label _)
  intro i
  have hle : (branchList s i.val).length ≤ (branchList t (label i).val).length := by
    have hh := branch_le_of_get h (ix i)
    rw [hix] at hh
    exact hh
  cases mode with
  | shallow => exact shallowEmbedding _ _ (fun _ ha => branch_depth hs ha) (fun _ hb => branch_depth ht hb) hle
  | spider =>
    exact spiderEmbedding _ _ (fun _ ha _ hb => branch_linear hs (i := i.val) ha hb)
      (fun _ ha _ hb => branch_linear ht (i := (label i).val) ha hb) hle

end WeakTree3.PartitionOpening

/-! === inline module PartitionOpeningNormalize === -/
namespace WeakTree3.PartitionOpening

/-- Data of a sorted partition with no zero parts. -/
def Valid (p : List Nat) : Prop :=
  (∀ x ∈ p, 1 ≤ x) ∧ p.Pairwise (fun x y => y ≤ x)

theorem partition_valid (t : RootedTree) : Valid (partition t) :=
  ⟨partition_pos t,partition_sorted t⟩

theorem LE.refl (p : List Nat) : LE p p := ⟨Nat.le_refl _,fun _ _ => Nat.le_refl _⟩

theorem LE.trans {p q r : List Nat} (hpq : LE p q) (hqr : LE q r) : LE p r where
  length := Nat.le_trans hpq.length hqr.length
  rank i hi := Nat.le_trans (hpq.rank i hi) (hqr.rank i (Nat.lt_of_lt_of_le hi hpq.length))

theorem le_append (p q : List Nat) : LE p (p++q) where
  length := by simp
  rank i hi := by simp [List.getElem_append_left hi]

theorem le_nil (p : List Nat) : LE [] p := ⟨by simp,by simp⟩

theorem not_le_cons_nil (x : Nat) (p : List Nat) : ¬ LE (x::p) [] := by
  intro h; simpa using h.length

theorem le_cons_iff {x y : Nat} {p q : List Nat} : LE (x::p) (y::q) ↔ x ≤ y ∧ LE p q := by
  constructor
  · intro h
    exact ⟨h.rank 0 (by simp), ⟨by simpa using h.length,fun i hi => h.rank (i+1) (by simpa using Nat.succ_lt_succ hi)⟩⟩
  · rintro ⟨h,h'⟩
    refine ⟨by simpa using h'.length,fun i hi => ?_⟩
    cases i with
    | zero => exact h
    | succ i => exact h'.rank i (by simpa using hi)

instance decLE (p q : List Nat) : Decidable (LE p q) :=
  match p,q with
  | [], q => isTrue (le_nil q)
  | x::p, [] => isFalse (not_le_cons_nil x p)
  | _::p, _::q =>
    let _ := decLE p q
    decidable_of_iff _ le_cons_iff.symm

/-- Pad with singleton parts to reach an exact admissible weight. -/
def padOnes (W : Nat) (p : List Nat) := p ++ List.replicate (W-p.sum) 1

theorem padOnes_valid {W : Nat} {p : List Nat} (hp : Valid p) : Valid (padOnes W p) := by
  rcases hp with ⟨hpos,hsorted⟩
  refine ⟨?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hpos x h
    · have hx : x = 1 := List.eq_of_mem_replicate h
      simp [hx]
  · apply List.pairwise_append.mpr
    refine ⟨hsorted,?_,?_⟩
    · apply List.pairwise_iff_getElem.mpr
      simp
    · intro x hx y hy
      rw [List.eq_of_mem_replicate hy]
      exact hpos x hx

theorem sum_append (p q : List Nat) : (p++q).sum = p.sum+q.sum := by
  induction p with
  | nil => simp
  | cons a p ih => simp [ih,Nat.add_assoc]

theorem sum_replicate_one (n : Nat) : (List.replicate n 1).sum = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,ih,Nat.add_comm]

theorem padOnes_sum {W : Nat} {p : List Nat} (hW : p.sum ≤ W) : (padOnes W p).sum = W := by
  simp [padOnes,sum_append,sum_replicate_one]; omega

theorem le_padOnes (W : Nat) (p : List Nat) : LE p (padOnes W p) := le_append _ _

/-- The five alternatives, in the order used by the proof. -/
def secondPartitions : List (List Nat) := [[4],[3,1],[2,2],[2,1,1],[1,1,1,1]]

theorem parts_weight_le_of_positive {p : List Nat} (hp : ∀ x ∈ p, 1 ≤ x) : p.length ≤ p.sum := by
  induction p with
  | nil => simp
  | cons a p ih =>
    have ha := hp a List.mem_cons_self
    have hl := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons,List.sum_cons]
    omega

private theorem valid_tail {a : Nat} {p : List Nat} (h : Valid (a::p)) : Valid p :=
  ⟨fun x hx => h.1 x (List.mem_cons_of_mem _ hx),(List.pairwise_cons.mp h.2).2⟩

private theorem weight_four (p : List Nat) (hp : Valid p) (hs : p.sum = 4) : p ∈ secondPartitions := by
  have hlen := parts_weight_le_of_positive hp.1
  have hlen' : p.length ≤ 4 := by omega
  rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e,p⟩⟩⟩⟩⟩
  · simp at hs
  · have e : a = 4 := by simpa using hs
    simp [secondPartitions,e]
  · have ha := hp.1 a (by simp)
    have hb := hp.1 b (by simp)
    have hba := (List.pairwise_cons.mp hp.2).1 b (by simp)
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at hs
    have e : (a=3 ∧ b=1) ∨ (a=2 ∧ b=2) := by omega
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [secondPartitions]
  · have ha := hp.1 a (by simp)
    have hb := hp.1 b (by simp)
    have hc := hp.1 c (by simp)
    have hab := (List.pairwise_cons.mp hp.2).1 b (by simp)
    have hbc := (List.pairwise_cons.mp (valid_tail hp).2).1 c (by simp)
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at hs
    have e : a=2 ∧ b=1 ∧ c=1 := by omega
    obtain ⟨rfl,rfl,rfl⟩ := e
    simp [secondPartitions]
  · have ha := hp.1 a (by simp)
    have hb := hp.1 b (by simp)
    have hc := hp.1 c (by simp)
    have hd := hp.1 d (by simp)
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at hs
    have e : a=1 ∧ b=1 ∧ c=1 ∧ d=1 := by omega
    obtain ⟨rfl,rfl,rfl,rfl⟩ := e
    simp [secondPartitions]
  · simp at hlen'

/-- In the relaxed partition game this normalization preserves the budget
and makes every previously legal tail still legal. -/
theorem second_normalize (p : List Nat) (hp : Valid p) (hW : p.sum ≤ 4) :
    ∃ q ∈ secondPartitions, LE p q :=
  ⟨padOnes 4 p,weight_four _ (padOnes_valid hp) (padOnes_sum hW),le_padOnes 4 p⟩

theorem normalize_rooted_second (t : RootedTree) (hs : t.vertices.length ≤ 5) :
    ∃ q ∈ secondPartitions, LE (partition t) q := by
  apply second_normalize _ (partition_valid t)
  have := partition_weight t
  omega

end WeakTree3.PartitionOpening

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

/-! === inline module PartitionOpeningUpper === -/
namespace WeakTree3.PartitionOpening

open List

def weightSize (p : List Nat) : Nat := 1+p.sum
abbrev Fits := RowCharging.Fits weightSize
abbrev Bad (ps : List (List Nat)) := ps.Pairwise (fun p q => ¬ LE p q)
abbrev Survives (p : List Nat) (ps : List (List Nat)) := ∀ q ∈ ps, ¬ LE p q
abbrev AllValid (ps : List (List Nat)) := ∀ q ∈ ps, Valid q

/-- Keep the formulation reusable across the opening cases. -/
noncomputable def assignRow {ρ : Type} [DecidableEq ρ] (rows : List ρ)
    (inRow : ρ → List Nat → Prop) (p : List Nat) : Option ρ :=
  letI := Classical.propDecidable
  rows.find? (fun r => decide (inRow r p))

private theorem mem_assignRow {ρ : Type} [DecidableEq ρ] (rows : List ρ)
    (inRow : ρ → List Nat → Prop) (p : List Nat) {r : ρ}
    (h : assignRow rows inRow p = some r) : r ∈ rows ∧ inRow r p := by
  classical
  change rows.find? (fun x => decide (inRow x p)) = some r at h
  exact ⟨List.mem_of_find?_eq_some h, of_decide_eq_true (List.find?_some (p := fun x => decide (inRow x p)) h)⟩

private theorem not_mem_assignRow {ρ : Type} [DecidableEq ρ] (rows : List ρ)
    (inRow : ρ → List Nat → Prop) (p : List Nat)
    (h : assignRow rows inRow p = none) (r : ρ) (hr : r ∈ rows) : ¬ inRow r p := by
  classical
  change rows.find? (fun x => decide (inRow x p)) = none at h
  simpa using List.find?_eq_none.mp h r hr

/-- Arbitrary overlapping rows plus an explicit finite exception cover. The rank
is one less than the vertex budget at a point in a row. -/
theorem upper_of_cover {ρ : Type} [DecidableEq ρ] (rows : List ρ)
    (inRow : ρ → List Nat → Prop) (rank : List Nat → Nat) (points ps : List (List Nat)) (B : Nat)
    (hfit : Fits B ps) (hbad : Bad ps)
    (hcomp : ∀ x y r, inRow r x → inRow r y → rank x ≤ rank y → LE x y)
    (hrank : ∀ x ∈ ps, rank x ≤ x.sum)
    (hcover : ∀ p ∈ ps, p ∈ points ∨ ∃ r ∈ rows, inRow r p) :
    B+ps.length ≤ (B+points.length)*2^rows.length := by
  let row := assignRow rows inRow
  apply RowCharging.final_budget_le_of_cover weightSize rank row LE rows points ps B hfit hbad LE.refl
  · intro x y r hx hy hr
    exact hcomp x y r (mem_assignRow _ _ _ hx).2 (mem_assignRow _ _ _ hy).2 hr
  · intro x _ r hx
    exact (mem_assignRow _ _ _ hx).1
  · intro x hx _ _
    have := hrank x hx
    simp only [weightSize]; omega
  · intro p hp h
    rcases hcover p hp with e | ⟨r,hr,he⟩
    · exact e
    · exact False.elim (not_mem_assignRow _ _ _ h r hr he)

theorem fits_append_iff (B : Nat) (pre suf : List (List Nat)) :
    Fits B (pre++suf) ↔ Fits B pre ∧ Fits (B+pre.length) suf := by
  induction pre generalizing B with
  | nil => simp [RowCharging.Fits]
  | cons p pre ih =>
    change (_ ∧ Fits (B+1) (pre++suf)) ↔ (_ ∧ Fits (B+1) pre) ∧ _
    rw [ih]
    have h : B+1+pre.length = B+(p::pre).length := by simp; omega
    rw [h]
    exact and_assoc.symm

theorem split_first {α : Type} (P : α → Prop) [DecidablePred P] (xs : List α) :
    (∀ x ∈ xs, ¬ P x) ∨ ∃ pre p suf, xs = pre++p::suf ∧ P p ∧ ∀ x ∈ pre, ¬ P x := by
  induction xs with
  | nil => exact Or.inl (by simp)
  | cons x xs ih =>
    by_cases hx : P x
    · exact Or.inr ⟨[],x,xs,rfl,hx,by simp⟩
    · rcases ih with h | ⟨pre,p,suf,rfl,hp,hpre⟩
      · exact Or.inl (by simpa using And.intro hx h)
      · exact Or.inr ⟨x::pre,p,suf,rfl,hp,by simpa using And.intro hx hpre⟩

theorem le_replicate_one_iff (n m : Nat) : LE (List.replicate n 1) (List.replicate m 1) ↔ n ≤ m := by
  constructor
  · intro h; simpa using h.length
  · intro h; exact ⟨by simpa using h,by simp⟩

theorem le_replicate_one_to {p : List Nat} (hp : Valid p) (n : Nat) (h : n ≤ p.length) :
    LE (List.replicate n 1) p := by
  refine ⟨by simpa using h,?_⟩
  intro i hi
  have h' : i < p.length := Nat.lt_of_lt_of_le (by simpa using hi) h
  simpa using hp.1 (p[i]'h') (List.getElem_mem h')

theorem valid_positive_head {p : List Nat} {a : Nat} (h : Valid (a::p)) : 1 ≤ a := h.1 _ List.mem_cons_self

theorem valid_descends {p : List Nat} {a : Nat} (h : Valid (a::p)) : ∀ x ∈ p, x ≤ a :=
  (List.pairwise_cons.mp h.2).1

theorem valid_tail' {a : Nat} {p : List Nat} (h : Valid (a::p)) : Valid p :=
  ⟨fun x hx => h.1 x (List.mem_cons_of_mem _ hx),(List.pairwise_cons.mp h.2).2⟩

theorem replicate_one_of_all {p : List Nat} (h : ∀ a ∈ p, a = 1) : p = List.replicate p.length 1 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have ha := h a List.mem_cons_self
    have hh := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons,List.replicate_succ,ha]
    exact congrArg (List.cons 1) hh

/-- Rank is always within the total weight. -/
theorem part_le_sum {p : List Nat} {a : Nat} (ha : a ∈ p) : a ≤ p.sum := by
  induction p with
  | nil => simp at ha
  | cons x p ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · simp
    · have := ih h; simp only [List.sum_cons]; omega

/-- `[]` terminates the bad sequence. Its position adds at most one move. -/
theorem stop_empty {ps : List (List Nat)} (h : Bad ([]::ps)) : ps = [] := by
  cases ps with
  | nil => rfl
  | cons p ps => exact False.elim ((List.pairwise_cons.mp h).1 _ List.mem_cons_self (le_nil p))

end WeakTree3.PartitionOpening

/-! === inline module PartitionOpeningUpperShort === -/
namespace WeakTree3.PartitionOpening

open List

private theorem le_singleton_iff (a : Nat) (p : List Nat) :
    LE [a] p ↔ ∃ x xs, p = x::xs ∧ a ≤ x := by
  cases p with
  | nil => simp [not_le_cons_nil]
  | cons x xs => simp [le_cons_iff,le_nil]

private theorem le_two_iff (a b : Nat) (p : List Nat) :
    LE [a,b] p ↔ ∃ x y xs, p = x::y::xs ∧ a ≤ x ∧ b ≤ y := by
  cases p with
  | nil => simp [not_le_cons_nil]
  | cons x xs =>
    cases xs <;> simp [le_cons_iff,le_nil,not_le_cons_nil, and_assoc]

private theorem le_three_iff (a b c : Nat) (p : List Nat) :
    LE [a,b,c] p ↔ ∃ x y z xs, p = x::y::z::xs ∧ a ≤ x ∧ b ≤ y ∧ c ≤ z := by
  cases p with
  | nil => simp [not_le_cons_nil]
  | cons x xs => simp [le_cons_iff,le_two_iff,eq_comm,and_assoc,and_left_comm]

private theorem le_replicate_same (n m a : Nat) (h : n ≤ m) : LE (replicate n a) (replicate m a) :=
  ⟨by simpa using h,by simp⟩

private theorem le_all_ones_tail {x y n m : Nat} (hxy : x ≤ y) (hnm : n ≤ m) :
    LE (x::replicate n 1) (y::replicate m 1) := le_cons_iff.mpr ⟨hxy,le_replicate_same n m 1 hnm⟩

private theorem under22 {p : List Nat} (hv : Valid p) (h : ¬ LE [2,2] p) :
    p = [] ∨ ∃ x n, p = x::replicate n 1 := by
  cases p with
  | nil => exact Or.inl rfl
  | cons x xs =>
    right
    refine ⟨x,xs.length,congrArg (List.cons x) (replicate_one_of_all ?_)⟩
    intro a ha
    have ha' := hv.1 a (List.mem_cons_of_mem _ ha)
    cases xs with
    | nil => simp at ha
    | cons y ys =>
      have hy := hv.1 y (by simp)
      have hyx := valid_descends hv y (by simp)
      have hy1 : y = 1 := by
        by_cases hh : 2 ≤ y
        · exact False.elim (h ((le_two_iff 2 2 _).mpr ⟨x,y,ys,rfl,by omega,hh⟩))
        · omega
      have hay : a ≤ y := by
        rcases List.mem_cons.mp ha with rfl | ha
        · exact Nat.le_refl _
        · exact valid_descends (valid_tail' hv) a ha
      omega

private inductive Row22 where
  | first (a : Nat)
  | tail (n : Nat)
  deriving DecidableEq

private def inRow22 : Row22 → List Nat → Prop
  | .first a,p => ∃ n, p = a::replicate n 1
  | .tail n,p => ∃ a, p = a::replicate n 1

private theorem comp22 (x y : List Nat) (r : Row22) (hx : inRow22 r x)
    (hy : inRow22 r y) (h : x.sum ≤ y.sum) : LE x y := by
  cases r <;> rcases hx with ⟨i,rfl⟩ <;> rcases hy with ⟨j,rfl⟩ <;>
    simp [sum_replicate_one] at h <;> exact le_all_ones_tail (by omega) (by omega)

/-- The `[2,2]` case needs at most four unbounded rows after the next move. -/
theorem after22 (ps : List (List Nat)) (hf : Fits 6 ps) (hb : Bad ps)
    (hv : AllValid ps) (hs : Survives [2,2] ps) : 6+ps.length ≤ 1000000000000 := by
  cases ps with
  | nil => decide
  | cons p ps =>
    have hp := hv p List.mem_cons_self
    rcases under22 hp (hs p List.mem_cons_self) with rfl | ⟨a,n,rfl⟩
    · rw [stop_empty hb]; decide
    have hFit : weightSize (a::replicate n 1) ≤ 6 ∧ Fits 7 ps := hf
    have ha := valid_positive_head hp
    have hb' := List.pairwise_cons.mp hb
    let rows := ((List.range' 1 (a-1)).map Row22.first) ++ ((List.range n).map Row22.tail)
    have hrows : rows.length ≤ 4 := by
      have hF := hFit.1
      simp [rows,weightSize,sum_replicate_one] at hF ⊢
      omega
    have bound := upper_of_cover rows inRow22 List.sum [[]] ps 7 hFit.2 hb'.2 comp22
      (fun _ _ => Nat.le_refl _) (by
        intro q hq
        rcases under22 (hv q (List.mem_cons_of_mem _ hq)) (hs q (List.mem_cons_of_mem _ hq)) with rfl | ⟨x,m,rfl⟩
        · exact Or.inl (by simp)
        · have hx := valid_positive_head (hv _ (List.mem_cons_of_mem _ hq))
          by_cases hxa : x < a
          · refine Or.inr ⟨.first x,List.mem_append_left _ (List.mem_map.mpr ⟨x,?_,rfl⟩),⟨m,rfl⟩⟩
            exact List.mem_range'_1.mpr ⟨hx,by omega⟩
          · have hm : m < n := by
              apply Nat.lt_of_not_ge
              intro hnm
              exact hb'.1 _ hq (le_all_ones_tail (by omega) hnm)
            exact Or.inr ⟨.tail m,by simp [rows,hm],⟨x,rfl⟩⟩)
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hrows
    have := Nat.mul_le_mul_left 8 hpow
    simp at bound
    simp only [List.length_cons]
    omega

private theorem under211 {p : List Nat} (hv : Valid p) (h : ¬ LE [2,1,1] p) :
    (∃ n, p = replicate n 1) ∨ (∃ a, p = [a]) ∨ ∃ a b, p = [a,b] := by
  cases p with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons a p =>
    cases p with
    | nil => exact Or.inr (Or.inl ⟨a,rfl⟩)
    | cons b p =>
      cases p with
      | nil => exact Or.inr (Or.inr ⟨a,b,rfl⟩)
      | cons c p =>
        have ha : a = 1 := by
          have := valid_positive_head hv
          by_cases ha : 2 ≤ a
          · exact False.elim (h ((le_three_iff _ _ _ _).mpr ⟨a,b,c,p,rfl,ha,hv.1 b (by simp),hv.1 c (by simp)⟩))
          · omega
        left
        refine ⟨_,replicate_one_of_all ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hm
        · exact ha
        · have := valid_descends hv z hm
          have := hv.1 z hz
          omega

private inductive Row211 where
  | ones
  | onePart
  | first (a : Nat)
  | second (b : Nat)
  deriving DecidableEq

private def inRow211 : Row211 → List Nat → Prop
  | .ones,p => ∃ n, p = replicate n 1
  | .onePart,p => ∃ a, p = [a]
  | .first a,p => ∃ b, p = [a,b]
  | .second b,p => ∃ a, p = [a,b]

private theorem comp211 (x y : List Nat) (r : Row211) (hx : inRow211 r x)
    (hy : inRow211 r y) (h : x.sum ≤ y.sum) : LE x y := by
  cases r <;> rcases hx with ⟨i,rfl⟩ <;> rcases hy with ⟨j,rfl⟩
  · exact (le_replicate_one_iff _ _).mpr (by simpa [sum_replicate_one] using h)
  · exact le_cons_iff.mpr ⟨by simpa using h,le_nil _⟩
  · exact le_cons_iff.mpr ⟨Nat.le_refl _,le_cons_iff.mpr ⟨by simp at h; omega,le_nil _⟩⟩
  · exact le_cons_iff.mpr ⟨by simp at h; omega,le_cons_iff.mpr ⟨Nat.le_refl _,le_nil _⟩⟩

private theorem bound_ones_or_onePart (ps : List (List Nat)) (hf : Fits 6 ps) (hb : Bad ps)
    (hc : ∀ p ∈ ps, inRow211 .ones p ∨ inRow211 .onePart p) : 6+ps.length ≤ 24 := by
  have hh := upper_of_cover [Row211.ones,.onePart] inRow211 List.sum [] ps 6 hf hb comp211
    (fun _ _ => Nat.le_refl _) (by
      intro p hp
      exact Or.inr ((hc p hp).elim (fun h => ⟨.ones,by simp,h⟩) (fun h => ⟨.onePart,by simp,h⟩)))
  exact hh

/-- The `[2,1,1]` case has a short prefix before entering the two-part plane. -/
theorem after211 (ps : List (List Nat)) (hf : Fits 6 ps) (hb : Bad ps)
    (hv : AllValid ps) (hs : Survives [2,1,1] ps) : 6+ps.length ≤ 1000000000000 := by
  classical
  let pivot (p : List Nat) := ∃ a b, p = [a,b]
  have prefix_cov {pre : List (List Nat)} (hsub : ∀ p ∈ pre, p ∈ ps)
      (hn : ∀ p ∈ pre, ¬ pivot p) : ∀ p ∈ pre, inRow211 .ones p ∨ inRow211 .onePart p := by
    intro p hp
    exact (under211 (hv p (hsub p hp)) (hs p (hsub p hp))).elim Or.inl (fun h => h.elim Or.inr
      (fun he => False.elim (hn p hp he)))
  rcases split_first pivot ps with h | ⟨pre,p,suf,eq,hp,hpre⟩
  · have := bound_ones_or_onePart ps hf hb (prefix_cov (fun _ h => h) h)
    omega
  · obtain ⟨a,b,rfl⟩ := hp
    have hFit := (fits_append_iff _ _ _).mp (eq ▸ hf)
    have hBad := List.pairwise_append.mp (eq ▸ hb)
    have hpre' := bound_ones_or_onePart pre hFit.1 hBad.1
      (prefix_cov (fun p hp => eq.symm ▸ List.mem_append_left _ hp) hpre)
    let M := 6+pre.length
    have m24 : M ≤ 24 := hpre'
    have hFit' : weightSize [a,b] ≤ M ∧ Fits (M+1) suf := hFit.2
    have hb' := List.pairwise_cons.mp hBad.2.1
    have hpos := hv [a,b] (eq.symm ▸ List.mem_append_right _ List.mem_cons_self)
    have asize : 1+a+b ≤ M := by simpa [weightSize,Nat.add_assoc] using hFit'.1
    let rows := [Row211.ones,.onePart] ++ (range' 1 (a-1)).map Row211.first ++ (range' 1 (b-1)).map Row211.second
    have hr : rows.length ≤ 23 := by
      have ha := hpos.1 a (by simp)
      have hb := hpos.1 b (by simp)
      simp [rows]; omega
    have ub := upper_of_cover rows inRow211 List.sum [] suf (M+1) hFit'.2 hb'.2 comp211
      (fun _ _ => Nat.le_refl _) (by
        intro q hq
        have hq' : q ∈ ps := eq.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq)
        have hvalid := hv q hq'
        apply Or.inr
        rcases under211 hvalid (hs q hq') with h | h | ⟨x,y,rfl⟩
        · exact ⟨.ones,by simp [rows],h⟩
        · exact ⟨.onePart,by simp [rows],h⟩
        · have hx := hvalid.1 x (by simp)
          have hy := hvalid.1 y (by simp)
          by_cases hxa : x < a
          · exact ⟨.first x,by simp [rows,List.mem_range'_1]; omega,⟨y,rfl⟩⟩
          · have hyb : y < b := Nat.lt_of_not_ge (fun h => hb'.1 _ hq ((le_two_iff _ _ _).mpr ⟨x,y,[],rfl,by omega,h⟩))
            exact ⟨.second y,by simp [rows,List.mem_range'_1]; omega,⟨x,rfl⟩⟩)
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hr
    have ub' : M+1+suf.length ≤ 25*2^23 := by
      have ha : M+1+([] : List (List Nat)).length ≤ 25 := by
        change M+1+0 ≤ 25
        omega
      exact Nat.le_trans ub (Nat.mul_le_mul ha hpow)
    rw [eq,List.length_append,List.length_cons]
    dsimp [M] at ub'
    omega

end WeakTree3.PartitionOpening

/-! === inline module PartitionOpeningUpperCoordinates === -/
namespace WeakTree3.PartitionOpening

open List

/-- Number of parts at least the given threshold. -/
def countGE (n : Nat) (p : List Nat) := (p.filter (fun x => n ≤ x)).length

@[simp] theorem countGE_nil (k : Nat) : countGE k [] = 0 := rfl
@[simp] theorem countGE_cons (k a : Nat) (p : List Nat) :
    countGE k (a::p) = if k ≤ a then 1+countGE k p else countGE k p := by
  by_cases h : k ≤ a <;> simp [countGE,h,Nat.add_comm]

theorem countGE_length {p : List Nat} {k : Nat} (h : ∀ a ∈ p, k ≤ a) : countGE k p = p.length := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have ha := h a List.mem_cons_self
    rw [countGE_cons,if_pos ha,ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp [Nat.add_comm]

theorem countGE_zero {p : List Nat} {k : Nat} (h : ∀ a ∈ p, a < k) : countGE k p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have ha := h a List.mem_cons_self
    rw [countGE_cons,if_neg (by omega),ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem countGE_antitone (p : List Nat) {a b : Nat} (h : a ≤ b) : countGE b p ≤ countGE a p := by
  induction p with
  | nil => simp
  | cons x p ih =>
    simp only [countGE_cons]
    by_cases ha : a ≤ x <;> by_cases hb : b ≤ x <;> simp [ha,hb] <;> omega

theorem countGE_le_of_LE {p q : List Nat} (h : LE p q) (k : Nat) : countGE k p ≤ countGE k q := by
  induction p generalizing q with
  | nil => simp
  | cons a p ih =>
    cases q with
    | nil => exact False.elim (not_le_cons_nil _ _ h)
    | cons b q =>
      obtain ⟨hab,hpq⟩ := le_cons_iff.mp h
      have hi := ih hpq
      simp only [countGE_cons]
      by_cases ha : k ≤ a <;> by_cases hb : k ≤ b <;> simp [ha,hb] <;> omega

theorem LE_of_countGE {p q : List Nat} (hp : Valid p) (hq : Valid q)
    (h : ∀ k, countGE k p ≤ countGE k q) : LE p q := by
  induction p generalizing q with
  | nil => exact le_nil _
  | cons a p ih =>
    cases q with
    | nil =>
      have ha := valid_positive_head hp
      have hh := h 1
      simp [countGE_cons,ha] at hh
    | cons b q =>
      have hab : a ≤ b := by
        by_cases hh : a ≤ b
        · exact hh
        · have hz : countGE a (b::q) = 0 := countGE_zero (by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · omega
            · have := valid_descends hq x hx; omega)
          have hh' := h a
          simp [countGE_cons,hz] at hh'
      apply le_cons_iff.mpr
      refine ⟨hab,ih (valid_tail' hp) (valid_tail' hq) ?_⟩
      intro k
      by_cases hk : k ≤ a
      · have hk' : k ≤ b := by omega
        have hh := h k
        simpa [countGE_cons,hk,hk'] using hh
      · rw [countGE_zero (fun x hx => by have := valid_descends hp x hx; omega)]
        exact Nat.zero_le _

theorem countGE_weight_three {p : List Nat} (hp : Valid p) (h : ∀ a ∈ p, a ≤ 3) :
    p.sum = countGE 3 p + countGE 2 p + p.length := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have hi := ih (valid_tail' hp) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := valid_positive_head hp
    have ha' := h a List.mem_cons_self
    have ha'' : a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases ha'' with rfl | rfl | rfl <;> simp [hi,countGE_cons] <;> omega

def capped (cap : Nat) (p : List Nat) := ∀ x ∈ p, x ≤ cap

theorem le_iff_counts_three {p q : List Nat} (hp : Valid p) (hq : Valid q)
    (hc : capped 3 p) : LE p q ↔
      countGE 3 p ≤ countGE 3 q ∧ countGE 2 p ≤ countGE 2 q ∧ p.length ≤ q.length := by
  constructor
  · intro h
    exact ⟨countGE_le_of_LE h 3,countGE_le_of_LE h 2,h.length⟩
  · rintro ⟨h3,h2,hl⟩
    apply LE_of_countGE hp hq
    intro k
    match k with
    | 0 | 1 => rw [countGE_length (fun x hx => by have := hp.1 x hx; omega),
        countGE_length (fun x hx => by have := hq.1 x hx; omega)]; exact hl
    | 2 => exact h2
    | 3 => exact h3
    | k+4 => rw [countGE_zero (fun x hx => by have := hc x hx; omega)]; exact Nat.zero_le _

theorem countGE_lt_two_excludes_three {p : List Nat} (h : countGE 3 p = 0) : capped 2 p := by
  induction p with
  | nil => simp [capped]
  | cons a p ih =>
    have ha : a ≤ 2 := by
      by_cases he : 3 ≤ a
      · simp [countGE_cons,he] at h
      · omega
    have hf : countGE 3 p = 0 := by simpa [countGE_cons,show ¬ 3 ≤ a by omega] using h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact ih hf x hx

theorem capped_after_single {p : List Nat} (hp : Valid p) (h : ¬ LE [4] p) : capped 3 p := by
  cases p with
  | nil => simp [capped]
  | cons a p =>
    have ha : a ≤ 3 := by
      apply Nat.le_of_not_gt
      intro ha
      exact h (le_cons_iff.mpr ⟨ha,le_nil _⟩)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact Nat.le_trans (valid_descends hp x hx) ha

/-- Bounded-rank parameterization, used to materialize finite point covers. -/
def histPartition (x y z : Nat) : List Nat :=
  replicate x 3 ++ replicate (y-x) 2 ++ replicate (z-y) 1

theorem reconstruct_three (p : List Nat) (hp : Valid p) (hc : capped 3 p) :
    p = histPartition (countGE 3 p) (countGE 2 p) p.length := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have hp' := valid_tail' hp
    have hc' : capped 3 p := fun x hx => hc x (List.mem_cons_of_mem _ hx)
    have hi := ih hp' hc'
    have ha := valid_positive_head hp
    have ha' := hc a List.mem_cons_self
    have h13 := countGE_antitone p (show 2 ≤ 3 by decide)
    have h2l : countGE 2 p ≤ p.length := Nat.le_trans (countGE_antitone p (show 1 ≤ 2 by decide))
      (Nat.le_of_eq (countGE_length hp'.1))
    have ea : a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases ea with rfl | rfl | rfl
    · have hs2 := countGE_zero (k := 2) (fun x hx => by have := valid_descends hp x hx; omega)
      have hs3 := countGE_zero (k := 3) (fun x hx => by have := valid_descends hp x hx; omega)
      simp [histPartition,countGE_cons,hs2,hs3] at hi ⊢
      exact congrArg (List.cons 1) hi
    · have hs3 := countGE_zero (k := 3) (fun x hx => by have := valid_descends hp x hx; omega)
      simp [histPartition,countGE_cons,hs3,show p.length+1-(1+countGE 2 p) = p.length-countGE 2 p by omega,
        show 1+countGE 2 p = countGE 2 p+1 by omega] at hi ⊢
      exact congrArg (List.cons 2) hi
    · simp [histPartition,countGE_cons,show p.length+1-(1+countGE 2 p) = p.length-countGE 2 p by omega,
        show (1+countGE 2 p)-(countGE 3 p+1) = countGE 2 p-countGE 3 p by omega,
        show 1+countGE 3 p = countGE 3 p+1 by omega] at hi ⊢
      exact congrArg (List.cons 3) hi

end WeakTree3.PartitionOpening

/-! === inline module PartitionOpeningUpperThreeOne === -/
namespace WeakTree3.PartitionOpening

open List

private inductive Row31 where
  | onePart
  | hist (y : Nat)
  deriving DecidableEq

private def inRow31 : Row31 → List Nat → Prop
  | .onePart,p => ∃ a, p = [a]
  | .hist y,p => Valid p ∧ capped 2 p ∧ countGE 2 p = y

private theorem comp31 (x y : List Nat) (r : Row31) (hx : inRow31 r x)
    (hy : inRow31 r y) (h : x.sum ≤ y.sum) : LE x y := by
  cases r with
  | onePart =>
    rcases hx with ⟨a,rfl⟩
    rcases hy with ⟨b,rfl⟩
    exact le_cons_iff.mpr ⟨by simpa using h,le_nil _⟩
  | hist k =>
    rcases hx with ⟨vx,cx,hx⟩
    rcases hy with ⟨vy,cy,hy⟩
    have cx' : capped 3 x := fun a ha => Nat.le_trans (cx a ha) (by decide)
    have cy' : capped 3 y := fun a ha => Nat.le_trans (cy a ha) (by decide)
    have zx := countGE_zero (k := 3) (fun a ha => by have := cx a ha; omega)
    have zy := countGE_zero (k := 3) (fun a ha => by have := cy a ha; omega)
    have sx := countGE_weight_three vx cx'
    have sy := countGE_weight_three vy cy'
    exact (le_iff_counts_three vx vy cx').mpr ⟨by omega,by omega,by omega⟩

private theorem under31_large {p : List Nat} (hv : Valid p) (hs : ¬ LE [3,1] p)
    (hn : ¬ capped 2 p) : ∃ a, 3 ≤ a ∧ p = [a] := by
  cases p with
  | nil => exact False.elim (hn (by simp [capped]))
  | cons a p =>
    have h : 3 ≤ a := by
      by_cases ha : 3 ≤ a
      · exact ha
      · exfalso; apply hn
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · have := valid_descends hv x hx; omega
    cases p with
    | nil => exact ⟨a,h,rfl⟩
    | cons b p =>
      exact False.elim (hs (le_cons_iff.mpr ⟨h,le_cons_iff.mpr ⟨hv.1 b (by simp),le_nil _⟩⟩))

private theorem allLarge31_bound (ps : List (List Nat)) (hf : Fits 6 ps) (hb : Bad ps)
    (hc : ∀ p ∈ ps, ∃ a, 3 ≤ a ∧ p=[a]) : ps.length ≤ 3 := by
  classical
  have pp (p : List Nat) (hp : p ∈ ps) : p ∈ [[3],[4],[5]] := by
    obtain ⟨a,ha,rfl⟩ := hc p hp
    cases ps with
    | nil => simp at hp
    | cons q ps =>
      have hf' : weightSize q ≤ 6 := hf.1
      obtain ⟨b,hb',rfl⟩ := hc q List.mem_cons_self
      simp [weightSize] at hf'
      have hab : a ≤ b := by
        rcases List.mem_cons.mp hp with he | hp
        · simp_all
        · by_cases h : a ≤ b
          · exact h
          · exact False.elim ((List.pairwise_cons.mp hb).1 _ hp (le_cons_iff.mpr ⟨by omega,le_nil _⟩))
      have h : a=3 ∨ a=4 ∨ a=5 := by omega
      rcases h with rfl | rfl | rfl <;> simp
  have h := upper_of_cover ([] : List Unit) (fun _ _ => False) (fun _ => 0)
    [[3],[4],[5]] ps 6 hf hb (by simp) (by simp) (fun p hp => Or.inl (pp p hp))
  simp at h
  omega

private def points31 : List (List Nat) :=
  (List.range 9).flatMap fun z => (List.range 9).map fun y => histPartition 0 y z

private theorem points31_length : points31.length = 81 := by decide

/-- The `[3,1]` cut leaves large singleton partitions or parts of size at most two. -/
theorem after31 (ps : List (List Nat)) (hf : Fits 6 ps) (hb : Bad ps)
    (hv : AllValid ps) (hs : Survives [3,1] ps) : 6+ps.length ≤ 1000000000000 := by
  classical
  rcases split_first (capped 2) ps with hnone | ⟨pre,p,suf,eq,hp,hpre⟩
  · have h := allLarge31_bound ps hf hb (fun p hm => under31_large (hv p hm) (hs p hm) (hnone p hm))
    omega
  · have hfit := (fits_append_iff _ _ _).mp (eq ▸ hf)
    have hbad := List.pairwise_append.mp (eq ▸ hb)
    have hp' : pre.length ≤ 3 := allLarge31_bound pre hfit.1 hbad.1 (fun q hq => by
      have hq' : q ∈ ps := eq.symm ▸ List.mem_append_left _ hq
      exact under31_large (hv q hq') (hs q hq') (hpre q hq))
    let M := 6+pre.length
    have hM : M ≤ 9 := by dsimp [M]; omega
    have hF : weightSize p ≤ M ∧ Fits (M+1) suf := hfit.2
    have hpv := hv p (eq.symm ▸ List.mem_append_right _ List.mem_cons_self)
    have hp3 : capped 3 p := fun a ha => Nat.le_trans (hp a ha) (by decide)
    have hp0 := countGE_zero (k := 3) (fun a ha => by have := hp a ha; omega)
    have plen := parts_weight_le_of_positive hpv.1
    have pweight := countGE_weight_three hpv hp3
    have py : countGE 2 p ≤ 8 := by
      have h := hF.1
      simp only [weightSize] at h
      omega
    have pz : p.length ≤ 8 := by
      have h := hF.1
      simp only [weightSize] at h
      omega
    let rows := Row31.onePart :: (range 8).map Row31.hist
    have ub := upper_of_cover rows inRow31 List.sum points31 suf (M+1)
      hF.2 (List.pairwise_cons.mp hbad.2.1).2 comp31 (fun _ _ => Nat.le_refl _) (by
        intro q hq
        have hq' : q ∈ ps := eq.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq)
        have hqv := hv q hq'
        by_cases hq2 : capped 2 q
        · have hq3 : capped 3 q := fun _ ha => Nat.le_trans (hq2 _ ha) (by decide)
          have hq0 := countGE_zero (k := 3) (fun a ha => by have := hq2 a ha; omega)
          by_cases hy : countGE 2 q < countGE 2 p
          · exact Or.inr ⟨.hist (countGE 2 q),by simp [rows]; omega,⟨hqv,hq2,rfl⟩⟩
          · have hz : q.length < p.length := by
              apply Nat.lt_of_not_ge
              intro hz
              exact (List.pairwise_cons.mp hbad.2.1).1 q hq
                ((le_iff_counts_three hpv hqv hp3).mpr ⟨by omega,by omega,hz⟩)
            have hy' : countGE 2 q ≤ q.length := Nat.le_trans
              (countGE_antitone q (show 1 ≤ 2 by decide)) (Nat.le_of_eq (countGE_length hqv.1))
            apply Or.inl
            rw [reconstruct_three q hqv hq3,hq0]
            exact List.mem_flatMap.mpr ⟨q.length,List.mem_range.mpr (by omega),
              List.mem_map.mpr ⟨countGE 2 q,List.mem_range.mpr (by omega),rfl⟩⟩
        · obtain ⟨a,_,eq⟩ := under31_large hqv (hs q hq') hq2
          exact Or.inr ⟨.onePart,by simp [rows],⟨a,eq⟩⟩)
    have hr : rows.length = 9 := rfl
    rw [points31_length,hr] at ub
    rw [eq,List.length_append,List.length_cons]
    dsimp [M] at ub hM
    omega

end WeakTree3.PartitionOpening

/-! === inline module PartitionOpeningUpperFour === -/
namespace WeakTree3.PartitionOpening

open List

private abbrev X := countGE 3
private abbrev Y := countGE 2
private abbrev Z := @List.length Nat

private theorem hist_bounds {p : List Nat} (v : Valid p) : X p ≤ Y p ∧ Y p ≤ Z p :=
  ⟨countGE_antitone p (by decide : 2 ≤ 3),
    Nat.le_trans (countGE_antitone p (by decide : 1 ≤ 2)) (Nat.le_of_eq (countGE_length v.1))⟩

private def histRow (r : Nat × Nat) (p : List Nat) : Prop :=
  Valid p ∧ capped 3 p ∧ X p = r.1 ∧ Y p = r.2

private theorem compHist (p q : List Nat) (r : Nat × Nat) (hp : histRow r p)
    (hq : histRow r q) (h : p.sum ≤ q.sum) : LE p q := by
  obtain ⟨vp,cp,xp,yp⟩ := hp
  obtain ⟨vq,cq,xq,yq⟩ := hq
  have sp := countGE_weight_three vp cp
  have sq := countGE_weight_three vq cq
  apply (le_iff_counts_three vp vq cp).mpr
  change X p ≤ X q ∧ Y p ≤ Y q ∧ Z p ≤ Z q
  change p.sum = X p+Y p+Z p at sp
  change q.sum = X q+Y q+Z q at sq
  exact ⟨by omega,by omega,by omega⟩

private def box (a b c : Nat) : List (List Nat) :=
  (range a).flatMap fun x => (range b).flatMap fun y => (range c).map (histPartition x y)

private theorem box_mem {p : List Nat} (v : Valid p) (c3 : capped 3 p) {a b c : Nat}
    (hx : X p < a) (hy : Y p < b) (hz : Z p < c) : p ∈ box a b c := by
  unfold box
  exact List.mem_flatMap.mpr ⟨X p,List.mem_range.mpr hx,
    List.mem_flatMap.mpr ⟨Y p,List.mem_range.mpr hy,
      List.mem_map.mpr ⟨Z p,List.mem_range.mpr hz,(reconstruct_three p v c3).symm⟩⟩⟩

private theorem box_len (a b c : Nat) : (box a b c).length = a*b*c := by
  unfold box
  have h {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
      (hh : ∀ x ∈ xs, (f x).length = k) : (xs.flatMap f).length = xs.length*k := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul,
        hh x List.mem_cons_self,ih (fun z hz => hh z (List.mem_cons_of_mem _ hz))]
      omega
  rw [h _ _ (b*c)]
  · simp [Nat.mul_assoc]
  · intro x hx
    rw [h _ _ c]
    · simp
    · simp

private theorem capped_pad {p : List Nat} (c : capped 3 p) : capped 3 (padOnes 5 p) := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact c a h
  · simp [List.eq_of_mem_replicate h]

private theorem p5_types {p : List Nat} (v : Valid p) (c : capped 3 p) (w : p.sum = 5) :
    (X p = 0 ∧ Y p ≤ 2 ∧ Z p ≤ 5) ∨ (X p = 1 ∧ Y p = 1 ∧ Z p = 3) ∨
      (X p = 1 ∧ Y p = 2 ∧ Z p = 2) := by
  obtain ⟨h1,h2⟩ := hist_bounds v
  have s := countGE_weight_three v c
  change p.sum = X p+Y p+Z p at s
  omega

private theorem phase4_pos_cover {p m : List Nat} (v : Valid p) (c : capped 3 p)
    (vm : Valid m) (cm : capped 3 m) (avoid : ¬ LE m p) (hx : 0 < X p)
    (hM : (X m=1 ∧ Y m=1 ∧ Z m=3) ∨ (X m=1 ∧ Y m=2 ∧ Z m=2)) :
    p ∈ box 3 3 3 ∨ histRow (1,1) p := by
  have forbid : ¬ (X m ≤ X p ∧ Y m ≤ Y p ∧ Z m ≤ Z p) :=
    fun h => avoid ((le_iff_counts_three vm v cm).mpr h)
  obtain ⟨h1,h2⟩ := hist_bounds v
  by_cases h : Z p < 3
  · exact Or.inl (box_mem v c (by omega) (by omega) h)
  · exact Or.inr ⟨v,c,by rcases hM with h' | h' <;> omega,by rcases hM with h' | h' <;> omega⟩

private theorem phase4_zero_bound (m : List Nat) (vm : Valid m) (cm : capped 3 m)
    (hM : (X m=1 ∧ Y m=1 ∧ Z m=3) ∨ (X m=1 ∧ Y m=2 ∧ Z m=2))
    (ps : List (List Nat)) (hf : Fits 7 ps) (hb : Bad ps) (hv : AllValid ps)
    (cap : ∀ p ∈ ps, capped 3 p) (avoid : Survives m ps) : 7+ps.length ≤ 100000000000000 := by
  classical
  let posPrefix := fun p : List Nat => 0 < X p
  have prefixBound {pre : List (List Nat)} (hsub : ∀ p ∈ pre, p ∈ ps)
      (hpre : ∀ p ∈ pre, posPrefix p) (hfit : Fits 7 pre) (hbad : Bad pre) : 7+pre.length ≤ 68 := by
    have h := upper_of_cover [(1,1)] histRow List.sum (box 3 3 3) pre 7 hfit hbad compHist
      (fun _ _ => Nat.le_refl _) (by
        intro p hp
        exact (phase4_pos_cover (hv _ (hsub _ hp)) (cap _ (hsub _ hp)) vm cm
          (avoid _ (hsub _ hp)) (hpre _ hp) hM).elim Or.inl (fun hr => Or.inr ⟨(1,1),by simp,hr⟩))
    rw [box_len] at h
    exact h
  rcases split_first (fun p : List Nat => X p = 0) ps with h | ⟨pre,p,suf,eq,hp,hpre⟩
  · have h' := prefixBound (fun _ h => h) (fun p hp => Nat.pos_of_ne_zero (h p hp)) hf hb
    omega
  · have hFit := (fits_append_iff _ _ _).mp (eq ▸ hf)
    have hBad := List.pairwise_append.mp (eq ▸ hb)
    have preB := prefixBound (fun p h => eq.symm ▸ List.mem_append_left _ h)
      (fun p h => Nat.pos_of_ne_zero (hpre p h)) hFit.1 hBad.1
    let M := 7+pre.length
    have m68 : M ≤ 68 := preB
    have hFit' : weightSize p ≤ M ∧ Fits (M+1) suf := hFit.2
    have hp' : p ∈ ps := eq.symm ▸ List.mem_append_right _ List.mem_cons_self
    have vp := hv p hp'
    have cp := cap p hp'
    have hpW := countGE_weight_three vp cp
    change p.sum = X p+Y p+Z p at hpW
    have hpS := hFit'.1
    change 1+p.sum ≤ M at hpS
    have py : Y p ≤ 33 := by
      have h := (hist_bounds vp).2
      omega
    have pz : Z p ≤ 67 := by omega
    let rows := (1,1) :: (range 33).map (Prod.mk 0)
    have ub := upper_of_cover rows histRow List.sum (box 3 3 3 ++ box 1 68 68) suf (M+1) hFit'.2
      (List.pairwise_cons.mp hBad.2.1).2 compHist (fun _ _ => Nat.le_refl _) (by
        intro q hq
        have hq' : q ∈ ps := eq.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq)
        have vq := hv q hq'
        have cq := cap q hq'
        by_cases hq0 : X q = 0
        · by_cases hy : Y q < Y p
          · exact Or.inr ⟨(0,Y q),by simp [rows]; omega,⟨vq,cq,hq0,rfl⟩⟩
          · have hz : Z q < Z p := Nat.lt_of_not_ge (fun hz => (List.pairwise_cons.mp hBad.2.1).1 _ hq
              ((le_iff_counts_three vp vq cp).mpr ⟨by change X p ≤ X q; omega,by change Y p ≤ Y q; omega,hz⟩))
            exact Or.inl (List.mem_append_right _ (box_mem vq cq (by omega)
              (by have := (hist_bounds vq).2; omega) (by omega)))
        · rcases phase4_pos_cover vq cq vm cm (avoid q hq') (Nat.pos_of_ne_zero hq0) hM with h | h
          · exact Or.inl (List.mem_append_left _ h)
          · exact Or.inr ⟨(1,1),by simp [rows],h⟩)
    have ub' : M+1+suf.length ≤ 100000000000000 := by
      simp only [List.length_append,box_len] at ub
      have rlen : rows.length = 34 := rfl
      rw [rlen] at ub
      have : (M+1+(3*3*3+1*68*68))*2^34 ≤ 100000000000000 := by omega
      exact Nat.le_trans ub this
    rw [eq,List.length_append,List.length_cons]
    dsimp [M] at ub'
    omega

/-- Bound the `[4]` opening by normalizing budget-6 to weight five. -/
theorem after4 (ps : List (List Nat)) (hf : Fits 6 ps) (hb : Bad ps)
    (hv : AllValid ps) (hs : Survives [4] ps) : 6+ps.length ≤ 100000000000000 := by
  cases ps with
  | nil => decide
  | cons p ps =>
    have hp := hv p List.mem_cons_self
    have hc := capped_after_single hp (hs p List.mem_cons_self)
    let m := padOnes 5 p
    have hm := padOnes_valid (W := 5) hp
    have cm := capped_pad hc
    have hw : m.sum = 5 := by
      apply padOnes_sum
      have hh : weightSize p ≤ 6 := hf.1
      simp only [weightSize] at hh
      omega
    have hbad := List.pairwise_cons.mp hb
    have havoid : Survives m ps := fun q hq e => hbad.1 _ hq ((le_padOnes _ _).trans e)
    have vp : AllValid ps := fun q hq => hv q (List.mem_cons_of_mem _ hq)
    have cap : ∀ q ∈ ps, capped 3 q := fun q hq => capped_after_single (vp q hq) (hs q (List.mem_cons_of_mem _ hq))
    have hM' := p5_types hm cm hw
    change ((X m = 0 ∧ Y m ≤ 2 ∧ Z m ≤ 5) ∨ (X m=1 ∧ Y m=1 ∧ Z m=3) ∨ (X m=1 ∧ Y m=2 ∧ Z m=2)) at hM'
    rcases hM' with ⟨hm0,hmy,hmz⟩ | hM
    · let rows := [(0,0),(0,1),(1,1)]
      have ub := upper_of_cover rows histRow List.sum (box 5 5 5) ps 7 hf.2 hbad.2 compHist
        (fun _ _ => Nat.le_refl _) (by
          intro q hq
          have vq := vp q hq
          have cq := cap q hq
          obtain ⟨hxy,hyz⟩ := hist_bounds vq
          by_cases h : Z q < Z m
          · exact Or.inl (box_mem vq cq (by omega) (by omega) (by omega))
          · have hh : Y q < Y m := Nat.lt_of_not_ge (fun hh => havoid q hq
                ((le_iff_counts_three hm vq cm).mpr ⟨by change X m ≤ X q; omega,hh,by change Z m ≤ Z q; omega⟩))
            have hr : (X q=0 ∧ Y q=0) ∨ (X q=0 ∧ Y q=1) ∨ (X q=1 ∧ Y q=1) := by omega
            apply Or.inr
            rcases hr with ⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩
            · exact ⟨(0,0),by decide,⟨vq,cq,hx,hy⟩⟩
            · exact ⟨(0,1),by decide,⟨vq,cq,hx,hy⟩⟩
            · exact ⟨(1,1),by decide,⟨vq,cq,hx,hy⟩⟩)
      rw [box_len] at ub
      change 7+ps.length ≤ (7+5*5*5)*2^3 at ub
      simp only [List.length_cons]
      omega
    · have ub := phase4_zero_bound m hm cm hM ps hf.2 hbad.2 vp cap havoid
      simp only [List.length_cons]
      omega

end WeakTree3.PartitionOpening

/-! === inline module PartitionOpeningUpperOnes === -/
namespace WeakTree3.PartitionOpening

open List

private def parts (a b c : Nat) : List Nat :=
  if c>0 then [a,b,c] else if b>0 then [a,b] else if a>0 then [a] else []

private theorem parts_sum {a b c : Nat} (_hab : b ≤ a) (_hbc : c ≤ b) :
    (parts a b c).sum = a+b+c := by
  unfold parts
  split <;> rename_i h
  · simp [Nat.add_assoc]
  · split <;> rename_i h'
    · have : c = 0 := by omega
      simp [this]
    · have : b = 0 ∧ c = 0 := by omega
      split <;> simp_all <;> omega

private theorem parts_le {a b c x y z : Nat} (_hab : b ≤ a) (_hbc : c ≤ b)
    (hx : a ≤ x) (hy : b ≤ y) (hz : c ≤ z) : LE (parts a b c) (parts x y z) := by
  by_cases hc : 0 < c
  · have hz' : 0 < z := by omega
    simp [parts,hc,hz',le_cons_iff,le_nil,hx,hy,hz]
  by_cases hb : 0 < b
  · have hy' : 0 < y := by omega
    by_cases hz' : 0 < z <;> simp [parts,hc,hb,hz',hy',le_cons_iff,le_nil,hx,hy]
  by_cases ha : 0 < a
  · have hx' : 0 < x := by omega
    by_cases hz' : 0 < z <;> by_cases hy' : 0 < y <;> simp [parts,hc,hb,ha,hz',hy',hx',le_cons_iff,le_nil,hx]
  · simp [parts,hc,hb,ha,le_nil]

private theorem as_parts {p : List Nat} (hv : Valid p) (hl : p.length ≤ 3) :
    ∃ a b c, b ≤ a ∧ c ≤ b ∧ p = parts a b c := by
  rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d,p⟩⟩⟩⟩
  · exact ⟨0,0,0,by decide,by decide,rfl⟩
  · exact ⟨a,0,0,Nat.zero_le _,Nat.zero_le _,by simp [parts,Nat.lt_of_lt_of_le (by decide : 0 < 1) (hv.1 a (by simp))]⟩
  · exact ⟨a,b,0,valid_descends hv b (by simp),Nat.zero_le _,by simp [parts,Nat.lt_of_lt_of_le (by decide : 0 < 1) (hv.1 b (by simp))]⟩
  · exact ⟨a,b,c,valid_descends hv b (by simp),valid_descends (valid_tail' hv) c (by simp),
      by simp [parts,Nat.lt_of_lt_of_le (by decide : 0 < 1) (hv.1 c (by simp))]⟩
  · simp at hl

private theorem length_three {p : List Nat} (hv : Valid p) (hs : ¬ LE [1,1,1,1] p) : p.length ≤ 3 := by
  by_cases h : 4 ≤ p.length
  · exact False.elim (hs (le_replicate_one_to hv 4 h))
  · omega

private inductive Orow where
  | byBC (b c : Nat)
  | byA (a : Nat)
  deriving DecidableEq

private def inOrow : Orow → List Nat → Prop
  | .byBC b c,p => ∃ a, b ≤ a ∧ c ≤ b ∧ p = parts a b c
  | .byA a,p => ∃ b, b ≤ a ∧ p = parts a b 0

private theorem compO (p q : List Nat) (r : Orow) (hp : inOrow r p)
    (hq : inOrow r q) (h : p.sum ≤ q.sum) : LE p q := by
  cases r with
  | byBC b c =>
    rcases hp with ⟨a,hab,hbc,rfl⟩
    rcases hq with ⟨x,hxb,_,rfl⟩
    rw [parts_sum hab hbc,parts_sum hxb hbc] at h
    exact parts_le hab hbc (by omega) (Nat.le_refl _) (Nat.le_refl _)
  | byA a =>
    rcases hp with ⟨b,hab,rfl⟩
    rcases hq with ⟨y,hay,rfl⟩
    rw [parts_sum hab (Nat.zero_le _),parts_sum hay (Nat.zero_le _)] at h
    exact parts_le hab (Nat.zero_le _) (Nat.le_refl _) (by omega) (Nat.le_refl _)

private def cube (n : Nat) : List (List Nat) :=
  (range n).flatMap fun a => (range n).flatMap fun b => (range n).map (parts a b)

private theorem cube_mem {a b c n : Nat} (ha : a < n) (hb : b ≤ a) (hc : c ≤ b) :
    parts a b c ∈ cube n :=
  List.mem_flatMap.mpr ⟨a,List.mem_range.mpr ha,List.mem_flatMap.mpr ⟨b,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨c,List.mem_range.mpr (by omega),rfl⟩⟩⟩

private theorem cover_all {M : Nat} (ps : List (List Nat)) (hf : Fits M ps) (hb : Bad ps)
    (hs : ∀ q ∈ ps, (∃ a b c, b ≤ a ∧ c ≤ b ∧ q=parts a b c ∧ a < 5) ∨
      ∃ r ∈ ([Orow.byBC 0 0,.byBC 1 0,.byBC 1 1]), inOrow r q) :
    M+ps.length ≤ (M+125)*2^3 := by
  have h := upper_of_cover [Orow.byBC 0 0,.byBC 1 0,.byBC 1 1] inOrow List.sum (cube 5) ps M hf hb compO
    (fun _ _ => Nat.le_refl _) (by
      intro q hq
      rcases hs q hq with ⟨a,b,c,hab,hbc,rfl,ha⟩ | hr
      · exact Or.inl (cube_mem ha hab hbc)
      · exact Or.inr hr)
  exact h

private theorem parts_len_split (a b c : Nat) (_h : b ≤ a) (_h' : c ≤ b) :
    (parts a b c).length ≤ 2 ↔ c = 0 := by
  unfold parts
  by_cases hc : 0 < c
  · simp [hc,show c ≠ 0 by omega]
  · have : c = 0 := by omega
    by_cases hb : 0 < b <;> by_cases ha : 0 < a <;> simp [hc,hb,ha,this]

private theorem planeBound (ps : List (List Nat)) (hf : Fits 7 ps) (hb : Bad ps)
    (hshape : ∀ q ∈ ps, ∃ a b c, b ≤ a ∧ c ≤ b ∧ q=parts a b c)
    (hcase : (∀ q ∈ ps, ∀ a b c, b ≤ a → c ≤ b → q=parts a b c → 0 < c → a ≤ 2) ∨
             (∀ q ∈ ps, ∀ a b c, b ≤ a → c ≤ b → q=parts a b c → 0 < c → b=1 ∧ c=1)) :
    7+ps.length ≤ 100000000000000 := by
  have pre_bound (pre : List (List Nat)) (fi : Fits 7 pre) (ba : Bad pre)
      (mem : ∀ q ∈ pre, q ∈ ps) (three : ∀ q ∈ pre, 2 < q.length) : 7+pre.length ≤ 34 := by
    rcases hcase with hcase | hcase
    · have ub := upper_of_cover ([] : List Orow) inOrow List.sum (cube 3) pre 7 fi ba compO
        (fun _ _ => Nat.le_refl _) (by
          intro p hp
          obtain ⟨a,b,c,hb,hc,rfl⟩ := hshape p (mem p hp)
          have hc' : 0 < c := by
            have hlen := three (parts a b c) hp
            by_cases h0 : c=0
            · have := (parts_len_split a b c hb hc).mpr h0; omega
            · omega
          exact Or.inl (cube_mem (by have := hcase _ (mem _ hp) a b c hb hc rfl hc'; omega) hb hc))
      exact ub
    · have ub := upper_of_cover [Orow.byBC 1 1] inOrow List.sum [] pre 7 fi ba compO
        (fun _ _ => Nat.le_refl _) (by
          intro p hp
          obtain ⟨a,b,c,hb,hc,rfl⟩ := hshape p (mem p hp)
          have hc' : 0 < c := by
            have hlen := three (parts a b c) hp
            by_cases h0 : c=0
            · have := (parts_len_split a b c hb hc).mpr h0; omega
            · omega
          obtain ⟨rfl,rfl⟩ := hcase _ (mem _ hp) a b c hb hc rfl hc'
          exact Or.inr ⟨.byBC 1 1,by simp,⟨a,hb,hc,rfl⟩⟩)
      exact Nat.le_trans ub (by decide)
  rcases split_first (fun p : List Nat => p.length ≤ 2) ps with hn | ⟨pre,p,suf,eq,hp,hpre⟩
  · have h := pre_bound ps hf hb (fun _ h => h) (fun p h => Nat.lt_of_not_ge (hn p h))
    omega
  · have hfit := (fits_append_iff _ _ _).mp (eq ▸ hf)
    have hbad := List.pairwise_append.mp (eq ▸ hb)
    have hpre' := pre_bound pre hfit.1 hbad.1 (fun p h => eq.symm ▸ List.mem_append_left _ h)
      (fun p h => Nat.lt_of_not_ge (hpre p h))
    let M := 7+pre.length
    have m34 : M ≤ 34 := hpre'
    obtain ⟨a,b,c,hab,hbc,rfl⟩ := hshape p (eq.symm ▸ List.mem_append_right _ List.mem_cons_self)
    have hc0 := (parts_len_split a b c hab hbc).mp hp
    subst c
    have fit' : weightSize (parts a b 0) ≤ M ∧ Fits (M+1) suf := hfit.2
    have hF := fit'.1
    simp [weightSize,parts_sum hab (Nat.zero_le _)] at hF
    let rows := Orow.byBC 1 1 :: (range a).map Orow.byA ++ (range b).map (fun y => Orow.byBC y 0)
    have hr : rows.length ≤ 34 := by simp [rows]; omega
    have ub := upper_of_cover rows inOrow List.sum (cube 3) suf (M+1) fit'.2
      (List.pairwise_cons.mp hbad.2.1).2 compO (fun _ _ => Nat.le_refl _) (by
        intro q hq
        have hq' : q ∈ ps := eq.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq)
        obtain ⟨x,y,z,hxy,hyz,rfl⟩ := hshape q hq'
        by_cases hz : z=0
        · subst z
          by_cases hxa : x < a
          · exact Or.inr ⟨.byA x,by simp [rows,hxa],⟨y,hxy,rfl⟩⟩
          · have hyb : y < b := Nat.lt_of_not_ge (fun h => (List.pairwise_cons.mp hbad.2.1).1 _ hq
                (parts_le hab (Nat.zero_le _) (by omega) h (Nat.le_refl _)))
            exact Or.inr ⟨.byBC y 0,by simp [rows,hyb],⟨x,hxy,Nat.zero_le _,rfl⟩⟩
        · have hz' : 0 < z := by omega
          rcases hcase with hcase | hcase
          · exact Or.inl (cube_mem (by have := hcase _ hq' x y z hxy hyz rfl hz'; omega) hxy hyz)
          · obtain ⟨rfl,rfl⟩ := hcase _ hq' x y z hxy hyz rfl hz'
            exact Or.inr ⟨.byBC 1 1,by simp [rows],⟨x,hxy,hyz,rfl⟩⟩)
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hr
    have hbound : M+1+suf.length ≤ 62*2^34 := by
      have hlen : (cube 3).length = 27 := rfl
      rw [hlen] at ub
      exact Nat.le_trans ub (Nat.mul_le_mul (by omega) hpow)
    rw [eq,List.length_append,List.length_cons]
    dsimp [M] at hbound
    omega

private theorem weight5_types {a b c : Nat} (hab : b ≤ a) (hbc : c ≤ b) (h : a+b+c=5) :
    (a=5 ∧ b=0 ∧ c=0) ∨ (a=4 ∧ b=1 ∧ c=0) ∨ (a=3 ∧ b=2 ∧ c=0) ∨
    (a=3 ∧ b=1 ∧ c=1) ∨ (a=2 ∧ b=2 ∧ c=1) := by omega

private theorem pad_ones_first (p : List Nat) (hv : Valid p) (hl : p.length ≤ 3) (hs : p.sum ≤ 5) :
    ∃ a b c, b ≤ a ∧ c ≤ b ∧ a+b+c=5 ∧ LE p (parts a b c) := by
  obtain ⟨a,b,c,hab,hbc,rfl⟩ := as_parts hv hl
  rw [parts_sum hab hbc] at hs
  exact ⟨a+(5-(a+b+c)),b,c,by omega,hbc,by omega,parts_le hab hbc (by omega) (Nat.le_refl _) (Nat.le_refl _)⟩

/-- The four-ones cut bounds the length of every remaining partition by three. -/
theorem after1111 (ps : List (List Nat)) (hf : Fits 6 ps) (hb : Bad ps)
    (hv : AllValid ps) (hs : Survives [1,1,1,1] ps) : 6+ps.length ≤ 100000000000000 := by
  cases ps with
  | nil => decide
  | cons p ps =>
    have vp := hv p List.mem_cons_self
    have pl := length_three vp (hs p List.mem_cons_self)
    have pw : p.sum ≤ 5 := by
      have hh : weightSize p ≤ 6 := hf.1
      simp only [weightSize] at hh; omega
    obtain ⟨a,b,c,hab,hbc,hw,hp⟩ := pad_ones_first p vp pl pw
    have hB := List.pairwise_cons.mp hb
    have hsurv : Survives (parts a b c) ps := fun q hq h => hB.1 q hq (hp.trans h)
    have hshape (q : List Nat) (hq : q ∈ ps) : ∃ x y z, y ≤ x ∧ z ≤ y ∧ q=parts x y z := by
      have hq' := List.mem_cons_of_mem p hq
      exact as_parts (hv q hq') (length_three (hv q hq') (hs q hq'))
    have cut (q : List Nat) (hq : q ∈ ps) (x y z : Nat) (he : q=parts x y z) : ¬ (a ≤ x ∧ b ≤ y ∧ c ≤ z) :=
      fun h => hsurv q hq (he ▸ parts_le hab hbc h.1 h.2.1 h.2.2)
    suffices h : 7+ps.length ≤ 100000000000000 by
      simp only [List.length_cons]
      omega
    rcases weight5_types hab hbc hw with h | h | h | h | h
    · have bnd := cover_all ps hf.2 hB.2 (by
        intro q hq
        obtain ⟨x,y,z,hxy,hyz,he⟩ := hshape q hq
        have hh := cut q hq x y z he
        exact Or.inl ⟨x,y,z,hxy,hyz,he,by omega⟩)
      exact Nat.le_trans bnd (by decide)
    · have bnd := cover_all ps hf.2 hB.2 (by
        intro q hq
        obtain ⟨x,y,z,hxy,hyz,he⟩ := hshape q hq
        have hh := cut q hq x y z he
        by_cases hx : x < 5
        · exact Or.inl ⟨x,y,z,hxy,hyz,he,hx⟩
        · have e : y=0 ∧ z=0 := by omega
          obtain ⟨rfl,rfl⟩ := e
          exact Or.inr ⟨.byBC 0 0,by simp,⟨x,hxy,hyz,he⟩⟩)
      exact Nat.le_trans bnd (by decide)
    · have bnd := cover_all ps hf.2 hB.2 (by
        intro q hq
        obtain ⟨x,y,z,hxy,hyz,he⟩ := hshape q hq
        have hh := cut q hq x y z he
        by_cases hx : x < 5
        · exact Or.inl ⟨x,y,z,hxy,hyz,he,hx⟩
        · have e : (y=0 ∧ z=0) ∨ (y=1 ∧ z=0) ∨ (y=1 ∧ z=1) := by omega
          rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact Or.inr ⟨.byBC 0 0,by simp,⟨x,hxy,hyz,he⟩⟩
          · exact Or.inr ⟨.byBC 1 0,by simp,⟨x,hxy,hyz,he⟩⟩
          · exact Or.inr ⟨.byBC 1 1,by simp,⟨x,hxy,hyz,he⟩⟩)
      exact Nat.le_trans bnd (by decide)
    · apply planeBound ps hf.2 hB.2 hshape
      left
      intro q hq x y z hxy hyz he hz
      have hh := cut q hq x y z he
      omega
    · apply planeBound ps hf.2 hB.2 hshape
      right
      intro q hq x y z hxy hyz he hz
      have hh := cut q hq x y z he
      omega

end WeakTree3.PartitionOpening

/-! === inline module PartitionOpeningUpperActual === -/
namespace WeakTree3.PartitionOpening

/-- The uniform bound covers every normalization of the budget-five move. -/
theorem model_upper (ps : List (List Nat)) (hf : Fits 5 ps) (hb : Bad ps) (hv : AllValid ps) :
    5+ps.length ≤ 100000000000000 := by
  cases ps with
  | nil => decide
  | cons p ps =>
    have hpv := hv p List.mem_cons_self
    have hpS : p.sum ≤ 4 := by
      have h : weightSize p ≤ 5 := hf.1
      simp only [weightSize] at h
      omega
    obtain ⟨q,hq,hpq⟩ := second_normalize p hpv hpS
    have hp' := List.pairwise_cons.mp hb
    have hsurv : Survives q ps := fun x h he => hp'.1 x h (hpq.trans he)
    have hv' : AllValid ps := fun x h => hv x (List.mem_cons_of_mem _ h)
    have h : 6+ps.length ≤ 100000000000000 := by
      simp only [secondPartitions,List.mem_cons,List.mem_nil_iff,false_or,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact after4 ps hf.2 hp'.2 hv' hsurv
      · exact Nat.le_trans (after31 ps hf.2 hp'.2 hv' hsurv) (by decide)
      · exact Nat.le_trans (after22 ps hf.2 hp'.2 hv' hsurv) (by decide)
      · exact Nat.le_trans (after211 ps hf.2 hp'.2 hv' hsurv) (by decide)
      · exact after1111 ps hf.2 hp'.2 hv' hsurv
    simp only [List.length_cons]
    omega

private theorem fits_map (ts : List RootedTree) (B : Nat)
    (hf : RowCharging.Fits (fun t : RootedTree => t.vertices.length) B ts) : Fits B (ts.map partition) := by
  induction ts generalizing B with
  | nil => trivial
  | cons t ts ih =>
    change weightSize (partition t) ≤ B ∧ Fits (B+1) (ts.map partition)
    exact ⟨by have hw := partition_weight t; have ht := hf.1; change t.vertices.length ≤ B at ht; simp only [weightSize]; omega,
      ih (B+1) hf.2⟩

private theorem bad_map (mode : Mode) (ts : List RootedTree)
    (ha : ∀ t ∈ ts, avoids mode t) (hb : ts.Pairwise (fun p q => ¬ Embeds p q)) :
    Bad (ts.map partition) := by
  induction ts with
  | nil => exact List.Pairwise.nil
  | cons p ts ih =>
    have hb' := List.pairwise_cons.mp hb
    have hap := ha p List.mem_cons_self
    have ha' : ∀ q ∈ ts, avoids mode q := fun q hq => ha q (List.mem_cons_of_mem _ hq)
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih ha' hb'.2⟩
    intro q hq h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    exact hb'.1 r hr (partition_embeds hap (ha' r hr) h)

/-- Bound the actual tail when every tree avoids the specified opening. -/
theorem tail_upper (mode : Mode) (ts : List RootedTree)
    (hf : RowCharging.Fits (fun t : RootedTree => t.vertices.length) 5 ts)
    (ha : ∀ t ∈ ts, avoids mode t) (hb : ts.Pairwise (fun p q => ¬ Embeds p q)) :
    5+ts.length ≤ 100000000000000 := by
  simpa only [List.length_map] using model_upper (ts.map partition) (fits_map ts 5 hf) (bad_map mode ts ha hb)
    (fun x hx => by obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx; exact partition_valid t)

/-- Full list bound for the four-node chain opening. -/
theorem chain_length_le (ts : List RootedTree)
    (fit : RowCharging.Fits (fun t : RootedTree => t.vertices.length) 5 ts)
    (bad : (chainTree 3 :: ts).Pairwise (fun p q => ¬ Embeds p q)) :
    (chainTree 3 :: ts).length ≤ 100000000000000 := by
  have h := List.pairwise_cons.mp bad
  have h' := tail_upper .shallow ts fit h.1 h.2
  simp only [List.length_cons]
  omega

/-- Full list bound for the unary root over a cherry. -/
theorem spider_length_le (ts : List RootedTree)
    (fit : RowCharging.Fits (fun t : RootedTree => t.vertices.length) 5 ts)
    (bad : (forkTree 1 0 0 :: ts).Pairwise (fun p q => ¬ Embeds p q)) :
    (forkTree 1 0 0 :: ts).length ≤ 100000000000000 := by
  have h := List.pairwise_cons.mp bad
  have h' := tail_upper .spider ts fit h.1 h.2
  simp only [List.length_cons]
  omega

#print axioms chain_length_le
#print axioms spider_length_le

end WeakTree3.PartitionOpening

theorem solution (ts : List WeakTree3.RootedTree)
    (fit : WeakTree3.RowCharging.Fits (fun t : WeakTree3.RootedTree => t.vertices.length) 5 ts)
    (bad : (WeakTree3.forkTree 1 0 0 :: ts).Pairwise (fun p q => ¬ WeakTree3.Embeds p q)) :
    (WeakTree3.forkTree 1 0 0 :: ts).length ≤ 100000000000000 := by
  exact WeakTree3.PartitionOpening.spider_length_le ts fit bad
