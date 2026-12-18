-- Prove2me | solution 1 for Prove2MeMinimalExtendableDegreeCount.all_orders_counterexamples
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T20:07:43.925165+00:00
-- url     : https://prove2.me/submissions/40e396a8-0c7e-4030-911e-85c6a36bf2eb

import Definitions.hex_08.hex_af.Def_Prove2MeMinimalExtendableDegreeCount

/-
MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Adapted from https://github.com/1337isnot1337/solved-conjectures
(commit 523f5e19c44cc03b583527c1ba16bd55fa7207d7), files:
lean/Conjectures/MallikDegreeGraphs.lean, lean/Conjectures/MallikDegreeFamily.lean, lean/Conjectures/MallikDegreeHall.lean, lean/Conjectures/MallikDegreeExtendable.lean, lean/Conjectures/MallikDegreeObstruction.lean, lean/Conjectures/MallikDegreeHighDeletion.lean, lean/Conjectures/MallikDegreeLowDeletion.lean, lean/Conjectures/MallikDegreeCounts.lean, lean/Conjectures/MallikDegreeSimpleGraph.lean, lean/Conjectures/MallikDegreeEdgeMatchings.lean, lean/Conjectures/MallikDegreeCounterfamily.lean, lean/Conjectures/MallikDegreeSubgraphs.lean, lean/Conjectures/MallikDegreePerfect.lean, lean/Conjectures/MallikDegreeLiteral.lean, lean/Conjectures/MallikDegreeTheorems.lean.
Changes: files concatenated (module headers removed), toolchain fixes, bridge to platform definitions.
-/

-- Compatibility lemmas for names removed from the current toolchain.
theorem ite_eq_left {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := if_neg h
theorem dite_eq_left {α : Sort*} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : c) :
    dite c a b = a h := dif_pos h
theorem dite_eq_right {α : Sort*} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : ¬ c) :
    dite c a b = b h := dif_neg h

-- from Conjectures.MallikDegreeGraphs.lean

/-! Literal balanced bipartite graphs, partial matchings and perfect
matchings as bijections between the two parts. -/

namespace MallikDegree

variable {α : Type*}

def across (R : α → α → Prop) : Sum α α → Sum α α → Prop
  | .inl x,.inr y => R x y
  | .inr y,.inl x => R x y
  | _,_ => False

def graph (R : α → α → Prop) : SimpleGraph (Sum α α) where
  Adj := across R
  symm := ⟨by intro a b h; cases a <;> cases b <;> exact h⟩
  loopless := ⟨by intro a; cases a <;> simp [across]⟩

def deleted (R : α → α → Prop) (x y : α) : α → α → Prop :=
  fun a b => R a b ∧ (a≠x ∨ b≠y)

def Extends (R : α → α → Prop) (k : ℕ) : Prop :=
  ∀ (u v : Fin k ↪ α), (∀ i,R (u i) (v i)) →
    ∃ f : Equiv.Perm α, (∀ x,R x (f x)) ∧ ∀ i,f (u i)=v i

def Extendable [Fintype α] (R : α → α → Prop) (k : ℕ) : Prop :=
  (graph R).Connected ∧ 2*k+2≤2*Fintype.card α ∧
    (∃ u v : Fin k ↪ α,∀ i,R (u i) (v i)) ∧ Extends R k

def Minimal [Fintype α] (R : α → α → Prop) (k : ℕ) : Prop :=
  Extendable R k ∧ ∀ x y, R x y → ¬Extendable (deleted R x y) k

noncomputable def neighbors [Fintype α] (R : α → α → Prop) (X : Finset α) : Finset α := by
  classical
  exact Finset.univ.filter fun y => ∃ x∈X,R x y

theorem mem_neighbors [Fintype α] {R : α → α → Prop} {X : Finset α} {y : α} :
    y∈neighbors R X ↔ ∃ x∈X,R x y := by classical simp [neighbors]

def Expands [Fintype α] (R : α → α → Prop) (k : ℕ) : Prop :=
  ∀ X : Finset α, X.Nonempty → X.card+k≤Fintype.card α → X.card+k≤(neighbors R X).card

def occupied {k : ℕ} (u : Fin k ↪ α) : Finset α := Finset.univ.map u

theorem mem_occupied {k : ℕ} (u : Fin k ↪ α) (i : Fin k) : u i∈occupied u :=
  Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem occupied_card {k : ℕ} (u : Fin k ↪ α) : (occupied u).card=k := by simp [occupied]

noncomputable def indexEquiv {k : ℕ} (u : Fin k ↪ α) : Fin k ≃ occupied u :=
  Equiv.ofBijective (fun i => ⟨u i,mem_occupied u i⟩)
    ⟨fun _ _ eq => u.injective (congrArg Subtype.val eq),by
      intro y
      obtain ⟨i,_,eq⟩ := Finset.mem_map.mp y.property
      exact ⟨i,Subtype.ext eq⟩⟩

theorem indexEquiv_val {k : ℕ} (u : Fin k ↪ α) (i : Fin k) : ((indexEquiv u i : occupied u) : α)=u i := rfl

end MallikDegree
-- from Conjectures.MallikDegreeFamily.lean

/-! Two complete off-diagonal blocks and two partial diagonal matchings.
The number of neighbors is computed for every subset of a part. -/

namespace MallikDegree

variable {H L : Type*} [DecidableEq H]

def family (D : Finset H) : H ⊕ L → H ⊕ L → Prop
  | .inl h,.inl j => h=j ∧ h∈D
  | .inr a,.inr b => a=b
  | _,_ => True

omit [DecidableEq H] in
theorem family_symm (D : Finset H) (x y : H ⊕ L) : family D x y ↔ family D y x := by
  cases x <;> cases y <;> simp [family,eq_comm]
  grind

omit [DecidableEq H] in
theorem exists_mem_sum (X : Finset (H ⊕ L)) (p : H ⊕ L → Prop) :
    (∃ a∈X,p a) ↔ (∃ h∈X.toLeft,p (.inl h)) ∨ (∃ l∈X.toRight,p (.inr l)) := by
  constructor
  · rintro ⟨h|l,mem,ok⟩
    · exact Or.inl ⟨h,Finset.mem_toLeft.mpr mem,ok⟩
    · exact Or.inr ⟨l,Finset.mem_toRight.mpr mem,ok⟩
  · rintro (⟨h,mem,ok⟩|⟨l,mem,ok⟩)
    · exact ⟨.inl h,Finset.mem_toLeft.mp mem,ok⟩
    · exact ⟨.inr l,Finset.mem_toRight.mp mem,ok⟩

variable [Fintype H] [Fintype L]

theorem family_neighbors (D : Finset H) (X : Finset (H ⊕ L)) :
    neighbors (family D) X=
      (if X.toRight.Nonempty then Finset.univ else X.toLeft∩D).disjSum
      (if X.toLeft.Nonempty then Finset.univ else X.toRight) := by
  classical
  ext y
  rw [mem_neighbors,exists_mem_sum]
  cases y with
  | inl h =>
    rw [Finset.inl_mem_disjSum]
    by_cases nonempty : X.toRight.Nonempty
    · obtain ⟨l,mem⟩ := nonempty
      simp only [show X.toRight.Nonempty from ⟨l,mem⟩,ite_true,Finset.mem_univ,iff_true]
      exact Or.inr ⟨l,mem,trivial⟩
    · have empty := Finset.not_nonempty_iff_eq_empty.mp nonempty
      simp [empty,family]
  | inr l =>
    rw [Finset.inr_mem_disjSum]
    by_cases nonempty : X.toLeft.Nonempty
    · obtain ⟨h,mem⟩ := nonempty
      simp only [show X.toLeft.Nonempty from ⟨h,mem⟩,ite_true,Finset.mem_univ,iff_true]
      exact Or.inl ⟨h,mem,trivial⟩
    · have empty := Finset.not_nonempty_iff_eq_empty.mp nonempty
      simp [empty,family]

omit [Fintype L] in
theorem high_subset_count (D A : Finset H) :
    A.card≤(A∩D).card+(Fintype.card H-D.card) := by
  classical
  have sub : A \ D⊆Finset.univ \ D := Finset.sdiff_subset_sdiff_left D (Finset.subset_univ _)
  have bound := Finset.card_le_card sub
  have total := Finset.card_sdiff_add_card_inter A D
  have whole := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D)
  rw [Finset.card_univ] at whole
  omega

theorem family_expands (D : Finset H) (balance : D.card+Fintype.card L=2*Fintype.card H)
    (X : Finset (H ⊕ L)) (hx : X.Nonempty) (size : X.card+Fintype.card H≤Fintype.card (H ⊕ L)) :
    X.card+Fintype.card H≤(neighbors (family D) X).card := by
  rw [family_neighbors,Finset.card_disjSum]
  have parts := X.card_toLeft_add_card_toRight
  have occupied := Finset.card_pos.mpr hx
  simp only [Fintype.card_sum] at size
  by_cases left : X.toLeft.Nonempty <;> by_cases right : X.toRight.Nonempty
  · simpa [left,right] using size
  · have empty := Finset.not_nonempty_iff_eq_empty.mp right
    simp only [left,right,ite_false,ite_true,Finset.card_univ]
    have limit := high_subset_count D X.toLeft
    have bd : D.card≤Fintype.card H := Finset.card_le_univ _
    rw [empty,Finset.card_empty,add_zero] at parts
    omega
  · have empty := Finset.not_nonempty_iff_eq_empty.mp left
    simp only [left,right,ite_true,ite_false,Finset.card_univ]
    rw [empty,Finset.card_empty,zero_add] at parts
    omega
  · have l := Finset.not_nonempty_iff_eq_empty.mp left
    have r := Finset.not_nonempty_iff_eq_empty.mp right
    simp [l,r] at parts
    omega

end MallikDegree
-- from Conjectures.MallikDegreeHall.lean

/-! Prove the direction of the bipartite expansion criterion used here by
removing a prescribed matching and applying Hall to the remaining vertices. -/

namespace MallikDegree

variable {α : Type*} [Fintype α]

theorem residual_hall {R : α → α → Prop} {k : ℕ} (expands : Expands R k)
    (u v : Fin k ↪ α) :
    ∃ f : {x : α // x∉occupied u} ≃ {x : α // x∉occupied v},∀ (a : {x : α // x∉occupied u}),R a.val (f a).val := by
  classical
  let A := occupied u
  let B := occupied v
  let left := Function.Embedding.subtype (fun x : α => x∉A)
  let right := Function.Embedding.subtype (fun x : α => x∉B)
  let rel (x : {a : α // a∉A}) (y : {a : α // a∉B}) := R x.val y.val
  have hall (X : Finset {a : α // a∉A}) :
      X.card≤(Finset.univ.filter fun y => ∃ x∈X,rel x y).card := by
    by_cases nonempty : X.Nonempty
    · let Z := X.map left
      have rem : Z⊆Finset.univ \ A := by
        intro a mem
        obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp mem
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,x.property⟩
      have size := Finset.card_le_card rem
      have total := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
      have bounded : Z.card+k≤Fintype.card α := by
        have countA : A.card=k := occupied_card u
        rw [countA,Finset.card_univ] at total
        omega
      have wide := expands Z nonempty.map bounded
      let Y := Finset.univ.filter fun y => ∃ x∈X,rel x y
      have eq : (neighbors R Z) \ B=Y.map right := by
        ext y
        simp only [Finset.mem_sdiff,mem_neighbors,Finset.mem_map]
        constructor
        · rintro ⟨⟨x,hx,edge⟩,hy⟩
          obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
          exact ⟨⟨y,hy⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,ha,edge⟩,rfl⟩
        · rintro ⟨b,hb,rfl⟩
          obtain ⟨a,ha,edge⟩ := (Finset.mem_filter.mp hb).2
          exact ⟨⟨a.val,Finset.mem_map.mpr ⟨a,ha,rfl⟩,edge⟩,b.property⟩
      have outside := Finset.card_le_card_sdiff_add_card (s := neighbors R Z) (t := B)
      rw [eq,Finset.card_map,occupied_card v] at outside
      change X.card≤Y.card
      have zcard : Z.card=X.card := Finset.card_map _
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]
  obtain ⟨f,inj,edges⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective rel).mp hall
  have same : Fintype.card {x : α // x∉A}=Fintype.card {x : α // x∉B} := by
    simp only [Fintype.card_subtype_compl,Fintype.card_coe,A,B,occupied_card]
  let g := Equiv.ofBijective f ⟨inj,inj.surjective_of_finite (Fintype.equivOfCardEq same)⟩
  exact ⟨g,edges⟩

theorem extends_of_expansion {R : α → α → Prop} {k : ℕ} (expands : Expands R k) : Extends R k := by
  classical
  intro u v edge
  obtain ⟨g,remaining⟩ := residual_hall expands u v
  let assigned := (indexEquiv u).symm.trans (indexEquiv v)
  let f := (Equiv.sumCompl (fun x : α => x∈occupied u)).symm.trans
    ((assigned.sumCongr g).trans (Equiv.sumCompl (fun x : α => x∈occupied v)))
  have fixed (i : Fin k) : f (u i)=v i := by
    have mem := mem_occupied u i
    have tagged : (⟨u i,mem⟩ : occupied u)=indexEquiv u i := rfl
    simp only [f,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_pos mem,Equiv.sumCongr_apply,Sum.map_inl,
      Equiv.sumCompl_apply_inl,tagged,assigned,Equiv.symm_apply_apply,indexEquiv_val]
  refine ⟨f,?_,fixed⟩
  intro x
  by_cases hx : x∈occupied u
  · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    rw [fixed]
    exact edge i
  · simpa only [f,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_neg hx,Equiv.sumCongr_apply,
      Sum.map_inr,Equiv.sumCompl_apply_inr] using remaining ⟨x,hx⟩

end MallikDegree
-- from Conjectures.MallikDegreeExtendable.lean

/-! Verify connectivity, an actual matching of size k and the extension of
every matching of that size. -/

namespace MallikDegree

variable {H L : Type*} [DecidableEq H]

omit [DecidableEq H] in
theorem family_connected (D : Finset H) (h : H) (l : L) : (graph (family (L := L) D)).Connected := by
  let G := graph (family (L := L) D)
  let home : (H ⊕ L) ⊕ (H ⊕ L) := .inl (.inl h)
  have rightLow (j : L) : G.Reachable home (.inr (.inr j)) :=
    (show G.Adj home (.inr (.inr j)) from trivial).reachable
  have leftLow (j : L) : G.Reachable home (.inl (.inr j)) :=
    (rightLow j).trans (show G.Adj (.inr (.inr j)) (.inl (.inr j)) from rfl).reachable
  apply (G.connected_iff_exists_forall_reachable).mpr
  refine ⟨home,?_⟩
  rintro ((i|j)|(i|j))
  · exact (rightLow l).trans (show G.Adj (.inr (.inr l)) (.inl (.inl i)) from trivial).reachable
  · exact leftLow j
  · exact (leftLow l).trans (show G.Adj (.inl (.inr l)) (.inr (.inl i)) from trivial).reachable
  · exact rightLow j

theorem family_extendable {k t : ℕ} (D : Finset (Fin k)) (hk : 0<k) (ht : k≤t)
    (balance : D.card+t=2*k) : Extendable (family (L := Fin t) D) k := by
  let e : Fin k ↪ Fin k ⊕ Fin t := (Fin.castLEEmb ht).trans Function.Embedding.inr
  have conn := family_connected D (⟨0,hk⟩ : Fin k) (⟨0,by omega⟩ : Fin t)
  refine ⟨conn,by simp; omega,⟨e,e,fun _ => rfl⟩,extends_of_expansion ?_⟩
  intro X nonempty size
  simpa only [Fintype.card_fin] using family_expands D (by simpa only [Fintype.card_fin] using balance)
    X nonempty (by simpa only [Fintype.card_fin] using size)

end MallikDegree
-- from Conjectures.MallikDegreeObstruction.lean

/-! A prescribed matching cannot be completed when some unused left
vertices have too few available right neighbors. -/

namespace MallikDegree

variable {α : Type*}

theorem obstruction {R : α → α → Prop} {k : ℕ} (u v : Fin k ↪ α) (edge : ∀ i,R (u i) (v i))
    (X Y : Finset α) (unused : ∀ x∈X,∀ i,x≠u i)
    (cover : ∀ x∈X,∀ y,R x y → (∀ i,y≠v i) → y∈Y) (small : Y.card<X.card) :
    ¬Extends R k := by
  classical
  intro canExtend
  obtain ⟨f,all,fixed⟩ := canExtend u v edge
  have sub : X.map f.toEmbedding⊆Y := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hb
    apply cover x hx (f x) (all x)
    intro i eq
    exact unused x hx i (f.injective (eq.trans (fixed i).symm))
  have size := Finset.card_le_card sub
  rw [Finset.card_map] at size
  omega

theorem isolated_after_matching {R : α → α → Prop} {k : ℕ} (u v : Fin k ↪ α) (edge : ∀ i,R (u i) (v i))
    (x : α) (unused : ∀ i,x≠u i) (saturated : ∀ y,R x y → ∃ i,y=v i) : ¬Extends R k := by
  apply obstruction u v edge {x} ∅
  · intro a ha
    simpa only [Finset.mem_singleton.mp ha] using unused
  · intro a ha y hy fresh
    rw [Finset.mem_singleton.mp ha] at hy
    obtain ⟨i,eq⟩ := saturated y hy
    exact (fresh i eq).elim
  · simp

theorem extends_transpose {R : α → α → Prop} {k : ℕ} (extend : Extends R k) :
    Extends (fun x y => R y x) k := by
  intro u v edge
  obtain ⟨f,all,fixed⟩ := extend v u edge
  refine ⟨f.symm,?_,?_⟩
  · intro x
    simpa only [Equiv.apply_symm_apply] using all (f.symm x)
  · intro i
    exact f.symm_apply_eq.mpr (fixed i).symm

end MallikDegree
-- from Conjectures.MallikDegreeHighDeletion.lean

/-! Deleting a high diagonal edge leaves too few neighbors for the k
high vertices after prescribing k low diagonal edges. -/

namespace MallikDegree

theorem delete_high_diagonal {k t : ℕ} (D : Finset (Fin k)) (h : Fin k) (hd : h∈D)
    (kt : k≤t) (balance : D.card+t=2*k) :
    ¬Extends (deleted (family (L := Fin t) D) (.inl h) (.inl h)) k := by
  let g := Fin.castLEEmb kt
  let u : Fin k ↪ Fin k ⊕ Fin t := g.trans Function.Embedding.inr
  let X : Finset (Fin k ⊕ Fin t) := Finset.univ.map Function.Embedding.inl
  let Y : Finset (Fin k ⊕ Fin t) := (D.erase h).disjSum (Finset.univ \ occupied g)
  apply obstruction u u (X := X) (Y := Y)
  · intro i
    exact ⟨rfl,Or.inl (by simp [u])⟩
  · intro x hx i
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hx
    simp [u]
  · intro x hx y edge fresh
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hx
    cases y with
    | inl z =>
      obtain ⟨pair,keep⟩ := edge
      obtain ⟨eq,mem⟩ := pair
      subst z
      have ne : j≠h := by
        intro bad
        subst j
        exact keep.elim (fun p => p rfl) (fun p => p rfl)
      exact Finset.inl_mem_disjSum.mpr (Finset.mem_erase.mpr ⟨ne,mem⟩)
    | inr z =>
      apply Finset.inr_mem_disjSum.mpr
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      intro used
      obtain ⟨i,_,eq⟩ := Finset.mem_map.mp used
      exact fresh i (congrArg Sum.inr eq.symm)
  · have whole := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (occupied g))
    rw [occupied_card,Finset.card_univ,Fintype.card_fin] at whole
    have pos := Finset.card_pos.mpr ⟨h,hd⟩
    change ((D.erase h).disjSum (Finset.univ \ occupied g)).card<(Finset.univ.map
      (Function.Embedding.inl : Fin k ↪ Fin k ⊕ Fin t)).card
    rw [Finset.card_disjSum,Finset.card_erase_of_mem hd,Finset.card_map,Finset.card_univ,Fintype.card_fin]
    omega

end MallikDegree
-- from Conjectures.MallikDegreeLowDeletion.lean

/-! After deleting a low--low or a low--high edge, a literal matching
saturates every remaining neighbor of an uncovered low vertex. -/

namespace MallikDegree

variable {k t : ℕ}

theorem avoid_low (l : Fin t) (h : k<t) : ∃ g : Fin k ↪ Fin t,∀ i,g i≠l := by
  let T := (Finset.univ : Finset (Fin t)).erase l
  have card : Fintype.card (Fin k)≤Fintype.card T := by simp [T]; omega
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le card
  exact ⟨u.trans (Function.Embedding.subtype _),fun i => (Finset.mem_erase.mp (u i).property).1⟩

theorem delete_low_diagonal (D : Finset (Fin k)) (l : Fin t) (gap : k<t) :
    ¬Extends (deleted (family D) (.inr l) (.inr l)) k := by
  obtain ⟨g,skip⟩ := avoid_low l gap
  let u : Fin k ↪ Fin k ⊕ Fin t := g.trans Function.Embedding.inr
  let v : Fin k ↪ Fin k ⊕ Fin t := Function.Embedding.inl
  apply isolated_after_matching u v (x := Sum.inr l)
  · intro i
    exact ⟨trivial,Or.inr (by simp [v])⟩
  · intro i eq
    exact skip i (Sum.inr.inj eq).symm
  · intro y hy
    cases y with
    | inl i => exact ⟨i,rfl⟩
    | inr b =>
      obtain ⟨pair,missing⟩ := hy
      change l=b at pair
      subst b
      exact (missing.elim (fun h => h rfl) (fun h => h rfl)).elim

def lowSwitch (g : Fin k ↪ Fin t) (h : Fin k) : Fin k ↪ Fin k ⊕ Fin t where
  toFun i := if i=h then .inl h else .inr (g i)
  inj' := by
    intro i j eq
    by_cases ih : i=h <;> by_cases jh : j=h <;> simp_all

def highSwitch (l : Fin t) (h : Fin k) : Fin k ↪ Fin k ⊕ Fin t where
  toFun i := if i=h then .inr l else .inl i
  inj' := by
    intro i j eq
    by_cases ih : i=h <;> by_cases jh : j=h <;> simp_all

@[simp] theorem lowSwitch_apply (g : Fin k ↪ Fin t) (h i : Fin k) :
    lowSwitch g h i=(if i=h then .inl h else .inr (g i)) := rfl

@[simp] theorem highSwitch_apply (l : Fin t) (h i : Fin k) :
    highSwitch l h i=(if i=h then .inr l else .inl i) := rfl

theorem delete_low_high (D : Finset (Fin k)) (l : Fin t) (h : Fin k) (gap : k<t) :
    ¬Extends (deleted (family D) (.inr l) (.inl h)) k := by
  obtain ⟨g,skip⟩ := avoid_low l gap
  apply isolated_after_matching (lowSwitch g h) (highSwitch l h) (x := Sum.inr l)
  · intro i
    by_cases eq : i=h
    · simp [deleted,family,eq]
    · simp [deleted,family,eq]
  · intro i
    by_cases eq : i=h <;> simp [eq,Ne.symm (skip i)]
  · intro y edge
    cases y with
    | inl j =>
      have ne : j≠h := by
        intro eq
        subst j
        exact edge.2.elim (fun h => h rfl) (fun h => h rfl)
      exact ⟨j,by simp [ne]⟩
    | inr b =>
      have eq : l=b := edge.1
      exact ⟨h,by simp [eq]⟩

theorem delete_high_low (D : Finset (Fin k)) (h : Fin k) (l : Fin t) (gap : k<t) :
    ¬Extends (deleted (family D) (.inl h) (.inr l)) k := by
  intro extend
  have mirror := extends_transpose extend
  have eq : (fun (x y : Fin k ⊕ Fin t) => deleted (family D) (.inl h) (.inr l) y x)=
      deleted (family D) (.inr l) (.inl h) := by
    funext x y
    exact propext (and_congr (family_symm D y x) or_comm)
  rw [eq] at mirror
  exact delete_low_high D l h gap mirror

end MallikDegree
-- from Conjectures.MallikDegreeCounts.lean

/-! Degrees, edge counts and the literal proposed inequality. -/

namespace MallikDegree

noncomputable def degree {α : Type*} [Fintype α] (R : α → α → Prop) (x : α) : ℕ :=
  (neighbors R {x}).card

noncomputable def edges {α : Type*} [Fintype α] (R : α → α → Prop) : ℕ := ∑ x,degree R x

noncomputable def degreeCount {α : Type*} [Fintype α] (R : α → α → Prop) (d : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun x => degree R x=d).card+
    (Finset.univ.filter fun y => degree (fun x z => R z x) y=d).card

variable {H L : Type*} [DecidableEq H] [Fintype H] [Fintype L]

theorem high_degree (D : Finset H) (h : H) :
    degree (family (L := L) D) (.inl h)=Fintype.card L+(if h∈D then 1 else 0) := by
  classical
  rw [degree,family_neighbors,Finset.card_disjSum]
  have sl : ({Sum.inl h} : Finset (H ⊕ L)).toLeft={h} := by ext; simp
  have sr : ({Sum.inl h} : Finset (H ⊕ L)).toRight=∅ := by ext; simp
  by_cases hd : h∈D <;> simp [sl,sr,hd,add_comm]

theorem low_degree (D : Finset H) (l : L) :
    degree (family D) (.inr l)=Fintype.card H+1 := by
  classical
  rw [degree,family_neighbors,Finset.card_disjSum]
  have sl : ({Sum.inr l} : Finset (H ⊕ L)).toLeft=∅ := by ext; simp
  have sr : ({Sum.inr l} : Finset (H ⊕ L)).toRight={l} := by ext; simp
  simp [sl,sr]

theorem family_edges (D : Finset H) :
    edges (family (L := L) D)=2*Fintype.card H*Fintype.card L+Fintype.card L+D.card := by
  classical
  rw [edges,Fintype.sum_sum_type]
  simp only [high_degree,low_degree,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Nat.cast_id,Finset.sum_boole]
  simp
  ring

theorem family_degree_count (D : Finset H) (gap : Fintype.card H+2≤Fintype.card L) :
    degreeCount (family (L := L) D) (Fintype.card H+1)=2*Fintype.card L := by
  classical
  have sym : (fun (x y : H ⊕ L) => family D y x)=family D := by
    funext x y
    exact propext (family_symm D y x)
  have eq : (Finset.univ.filter fun x : H ⊕ L => degree (family D) x=Fintype.card H+1)=
      (Finset.univ : Finset L).map Function.Embedding.inr := by
    ext x
    cases x with
    | inl h =>
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,high_degree,Finset.mem_map,
        Function.Embedding.inr_apply,reduceCtorEq,and_false,exists_false,iff_false]
      split <;> omega
    | inr l => simp [low_degree]
  rw [degreeCount,sym,eq,Finset.card_map,Finset.card_univ]
  omega

theorem strict_deficit {k t r : ℕ} (hk : 3≤k) (hu : t≤2*k-1) (hr : r=2*k-t) :
    (2*t : ℝ)<2*((2*(k : ℝ)*t+t+r)-2*((k : ℝ)+t)+2*k)/(2*k-1) := by
  have hk' : 3≤(k : ℝ) := by exact_mod_cast hk
  have hr' : 0<(r : ℝ) := by exact_mod_cast (by omega : 0<r)
  apply (lt_div_iff₀ (by linarith : 0<2*(k : ℝ)-1)).mpr
  nlinarith only [hr']

end MallikDegree
-- from Conjectures.MallikDegreeSimpleGraph.lean

/-! Identify the counted neighbors and edges with Mathlib's simple graph
and identify the removal of any bipartite edge with graph edge deletion. -/

namespace MallikDegree

variable {α : Type*}

theorem graph_bipartite (R : α → α → Prop) : (graph R).IsBipartite := by
  apply SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mpr
  refine ⟨Set.range (Sum.inl : α → α ⊕ α),Set.range Sum.inr,?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨a,rfl⟩ ⟨b,eq⟩
    cases eq
  · intro x y edge
    cases x with
    | inl a =>
      cases y with
      | inl b => exact False.elim edge
      | inr b => exact Or.inl ⟨⟨a,rfl⟩,b,rfl⟩
    | inr a =>
      cases y with
      | inl b => exact Or.inr ⟨⟨a,rfl⟩,b,rfl⟩
      | inr b => exact False.elim edge

theorem graph_deleted (R : α → α → Prop) (x y : α) :
    graph (deleted R x y)=(graph R).deleteEdges {s(Sum.inl x,Sum.inr y)} := by
  ext a b
  rw [SimpleGraph.deleteEdges_adj]
  cases a <;> cases b <;> simp [graph,across,deleted] <;> tauto

variable [Fintype α]

noncomputable local instance {R : α → α → Prop} : DecidableRel (graph R).Adj :=
  fun _ _ => Classical.propDecidable _

theorem graph_degree_left (R : α → α → Prop) (x : α) : (graph R).degree (.inl x)=degree R x := by
  classical
  have same : (graph R).neighborFinset (.inl x)=(neighbors R {x}).map Function.Embedding.inr := by
    ext y
    rw [SimpleGraph.mem_neighborFinset]
    cases y with
    | inl b => simp [graph,across]
    | inr b => simp [graph,across,mem_neighbors]
  rw [←SimpleGraph.card_neighborFinset_eq_degree,same,Finset.card_map]
  rfl

theorem graph_degree_right (R : α → α → Prop) (y : α) :
    (graph R).degree (.inr y)=degree (fun x z => R z x) y := by
  classical
  have same : (graph R).neighborFinset (.inr y)=(neighbors (fun x z => R z x) {y}).map Function.Embedding.inl := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    cases x with
    | inl b => simp [graph,across,mem_neighbors]
    | inr b => simp [graph,across]
  rw [←SimpleGraph.card_neighborFinset_eq_degree,same,Finset.card_map]
  rfl

theorem graph_degree_count (R : α → α → Prop) (d : ℕ) :
    (Finset.univ.filter fun x => (graph R).degree x=d).card=degreeCount R d := by
  classical
  simp only [degreeCount,Finset.card_eq_sum_ones,Finset.sum_filter,Fintype.sum_sum_type,
    graph_degree_left,graph_degree_right]

theorem graph_edges_symmetric (R : α → α → Prop) (sym : ∀ x y,R x y ↔ R y x) :
    (graph R).edgeFinset.card=edges R := by
  classical
  have same : (fun x y => R y x)=R := by funext x y; exact propext (sym y x)
  have count := (graph R).sum_degrees_eq_twice_card_edges
  simp only [Fintype.sum_sum_type,graph_degree_left,graph_degree_right,same] at count
  unfold edges
  omega

end MallikDegree
-- from Conjectures.MallikDegreeEdgeMatchings.lean

/-! The tuple formulation ranges over exactly all k-edge matchings.
A perfect matching is the graph of a permutation between the two sides. -/

namespace MallikDegree

variable {α : Type*}

def EdgeMatching (R : α → α → Prop) (E : Finset (α × α)) : Prop :=
  (∀ e∈E,R e.1 e.2) ∧ Set.InjOn Prod.fst (E : Set (α × α)) ∧ Set.InjOn Prod.snd (E : Set (α × α))

def tupleEdges {k : ℕ} (u v : Fin k ↪ α) : Finset (α × α) :=
  Finset.univ.map ⟨fun i => (u i,v i),fun _ _ eq => u.injective (congrArg Prod.fst eq)⟩

theorem mem_tupleEdges {k : ℕ} (u v : Fin k ↪ α) (e : α × α) :
    e∈tupleEdges u v ↔ ∃ i,(u i,v i)=e := by
  simp only [tupleEdges,Finset.mem_map,Finset.mem_univ,true_and]
  rfl

theorem tupleEdges_card {k : ℕ} (u v : Fin k ↪ α) : (tupleEdges u v).card=k := by simp [tupleEdges]

theorem tupleEdges_matching {R : α → α → Prop} {k : ℕ} (u v : Fin k ↪ α) (edge : ∀ i,R (u i) (v i)) :
    EdgeMatching R (tupleEdges u v) := by
  refine ⟨?_,?_,?_⟩
  · intro e he
    obtain ⟨i,rfl⟩ := (mem_tupleEdges u v e).mp he
    exact edge i
  · intro e he b hb eq
    obtain ⟨i,rfl⟩ := (mem_tupleEdges u v e).mp he
    obtain ⟨j,rfl⟩ := (mem_tupleEdges u v b).mp hb
    rw [u.injective eq]
  · intro e he b hb eq
    obtain ⟨i,rfl⟩ := (mem_tupleEdges u v e).mp he
    obtain ⟨j,rfl⟩ := (mem_tupleEdges u v b).mp hb
    rw [v.injective eq]

theorem tupleEdges_surjective {R : α → α → Prop} (E : Finset (α × α)) {k : ℕ}
    (size : E.card=k) (mat : EdgeMatching R E) :
    ∃ u v : Fin k ↪ α,tupleEdges u v=E ∧ ∀ i,R (u i) (v i) := by
  let e := (Finset.equivFinOfCardEq size).symm
  let u : Fin k ↪ α := ⟨fun i => (e i).val.1,fun i j h =>
    e.injective (Subtype.ext (mat.2.1 (e i).property (e j).property h))⟩
  let v : Fin k ↪ α := ⟨fun i => (e i).val.2,fun i j h =>
    e.injective (Subtype.ext (mat.2.2 (e i).property (e j).property h))⟩
  refine ⟨u,v,?_,fun i => mat.1 (e i).val (e i).property⟩
  ext x
  rw [mem_tupleEdges]
  constructor
  · rintro ⟨i,rfl⟩
    exact (e i).property
  · intro hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val hi⟩

theorem extends_iff_every_matching {R : α → α → Prop} {k : ℕ} : Extends R k ↔
    ∀ E : Finset (α × α),E.card=k → EdgeMatching R E →
      ∃ f : Equiv.Perm α,(∀ x,R x (f x)) ∧ ∀ e∈E,f e.1=e.2 := by
  constructor
  · intro extend E card mat
    obtain ⟨u,v,eq,edge⟩ := tupleEdges_surjective E card mat
    obtain ⟨f,perfect,cover⟩ := extend u v edge
    refine ⟨f,perfect,?_⟩
    intro e he
    rw [←eq] at he
    obtain ⟨i,rfl⟩ := (mem_tupleEdges u v e).mp he
    exact cover i
  · intro extend u v edge
    obtain ⟨f,perfect,cover⟩ := extend _ (tupleEdges_card u v) (tupleEdges_matching u v edge)
    exact ⟨f,perfect,fun i => cover (u i,v i) ((mem_tupleEdges ..).mpr ⟨i,rfl⟩)⟩

end MallikDegree
-- from Conjectures.MallikDegreeCounterfamily.lean

/-! The uniform minimal counterfamily, exact gap and interval of orders. -/

namespace MallikDegree

def marked (k t : ℕ) : Finset (Fin k) := Finset.univ.filter fun i => i.val<2*k-t

theorem marked_card {k t : ℕ} (kt : k≤t) : (marked k t).card=2*k-t := by
  have hr : 2*k-t≤k := by omega
  have eq : marked k t=occupied (Fin.castLEEmb hr) := by
    ext i
    simp only [marked,Finset.mem_filter,Finset.mem_univ,true_and,occupied,Finset.mem_map]
    constructor
    · intro hi
      exact ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
    · rintro ⟨j,rfl⟩
      exact j.isLt
  rw [eq,occupied_card]

def relation (k t : ℕ) := family (L := Fin t) (marked k t)

theorem family_minimal {k t : ℕ} (hk : 3≤k) (lo : k+2≤t) (hi : t≤2*k-1) :
    Minimal (relation k t) k := by
  let D := marked k t
  have card : D.card=2*k-t := marked_card (by omega)
  have balance : D.card+t=2*k := by omega
  refine ⟨family_extendable D (by omega) (by omega) balance,?_⟩
  intro x y adj extd
  have extendsAll := extd.2.2.2
  cases x with
  | inl h =>
    cases y with
    | inl j =>
      obtain ⟨eq,mem⟩ := adj
      subst j
      exact delete_high_diagonal D h mem (by omega) balance extendsAll
    | inr l => exact delete_high_low D h l (by omega) extendsAll
  | inr l =>
    cases y with
    | inl h => exact delete_low_high D l h (by omega) extendsAll
    | inr j =>
      change l=j at adj
      subst j
      exact delete_low_diagonal D l (by omega) extendsAll

theorem exact_counts {k t : ℕ} (lo : k+2≤t) :
    Fintype.card ((Fin k ⊕ Fin t) ⊕ (Fin k ⊕ Fin t))=2*(k+t) ∧
    edges (relation k t)=2*k*t+t+(2*k-t) ∧ degreeCount (relation k t) (k+1)=2*t := by
  refine ⟨by simp; omega,?_,?_⟩
  · simpa only [relation,Fintype.card_fin,marked_card (by omega : k≤t)] using family_edges (L := Fin t) (marked k t)
  · simpa only [relation,Fintype.card_fin] using family_degree_count (L := Fin t) (marked k t)
      (by simpa only [Fintype.card_fin] using lo)

theorem exact_gap {k t : ℕ} (hk : 3≤k) (lo : k+2≤t) :
    2*((edges (relation k t) : ℝ)-2*((k : ℝ)+t)+2*k)/(2*k-1)-(degreeCount (relation k t) (k+1) : ℝ)=
      2*((2*k-t : ℕ) : ℝ)/(2*k-1) := by
  obtain ⟨_,ed,deg⟩ := exact_counts lo
  rw [ed,deg]
  push_cast
  have pos : 0<2*(k : ℝ)-1 := by
    have bound : 3≤(k : ℝ) := by exact_mod_cast hk
    linarith
  field_simp [ne_of_gt pos]
  ring

theorem violates_degree_bound {k t : ℕ} (hk : 3≤k) (lo : k+2≤t) (hi : t≤2*k-1) :
    (degreeCount (relation k t) (k+1) : ℝ)<
      2*((edges (relation k t) : ℝ)-2*((k : ℝ)+t)+2*k)/(2*k-1) := by
  obtain ⟨_,ed,deg⟩ := exact_counts lo
  rw [ed,deg]
  push_cast
  exact strict_deficit hk hi rfl

theorem all_even_orders {k n : ℕ} (hk : 3≤k) (even : Even n) (lo : 4*k+4≤n) (hi : n≤6*k-2) :
    ∃ t : ℕ,n=2*(k+t) ∧ k+2≤t ∧ t≤2*k-1 ∧ Minimal (relation k t) k ∧
      (degreeCount (relation k t) (k+1) : ℝ)<2*((edges (relation k t) : ℝ)-(n : ℝ)+2*k)/(2*k-1) := by
  obtain ⟨j,hj⟩ := even
  have ord : n=2*(k+(j-k)) := by omega
  have low : k+2≤j-k := by omega
  have high : j-k≤2*k-1 := by omega
  refine ⟨j-k,ord,low,high,family_minimal hk low high,?_⟩
  have cast : (n : ℝ)=2*((k : ℝ)+((j-k : ℕ) : ℝ)) := by exact_mod_cast ord
  rw [cast]
  exact violates_degree_bound hk low high

theorem order_sixteen :
    Minimal (relation 3 5) 3 ∧ edges (relation 3 5)=36 ∧ degreeCount (relation 3 5) 4=10 ∧
      (degreeCount (relation 3 5) 4 : ℝ)<52/5 := by
  obtain ⟨_,ed,deg⟩ := exact_counts (k := 3) (t := 5) (by decide)
  exact ⟨family_minimal (by decide) (by decide) (by decide),ed,deg,by rw [deg]; norm_num⟩

end MallikDegree
-- from Conjectures.MallikDegreeSubgraphs.lean

/-! Translate finite sets of disjoint bipartite edges to and from actual
Mathlib matching subgraphs, preserving their unordered edge counts. -/

namespace MallikDegree

variable {α : Type*} {R : α → α → Prop}

def subOfEdges (E : Finset (α × α)) (allowed : ∀ e∈E,R e.1 e.2) : (graph R).Subgraph where
  verts := {v | match v with
    | .inl x => ∃ y,(x,y)∈E
    | .inr y => ∃ x,(x,y)∈E}
  Adj := across (fun x y => (x,y)∈E)
  adj_sub := by
    intro v w edge
    cases v with
    | inl x => cases w with
      | inl a => exact False.elim edge
      | inr b => exact allowed (x,b) edge
    | inr y => cases w with
      | inl a => exact allowed (a,y) edge
      | inr b => exact False.elim edge
  edge_vert := by
    intro v w edge
    cases v with
    | inl x => cases w with
      | inl a => exact False.elim edge
      | inr b => exact ⟨b,edge⟩
    | inr y => cases w with
      | inl a => exact ⟨a,edge⟩
      | inr b => exact False.elim edge
  symm := ⟨by intro a b h; cases a <;> cases b <;> exact h⟩

theorem subOfEdges_matching (E : Finset (α × α)) (m : EdgeMatching R E) : (subOfEdges E m.1).IsMatching := by
  intro v hv
  cases v with
  | inl x =>
    obtain ⟨y,hy⟩ := hv
    refine ⟨.inr y,hy,?_⟩
    rintro (b|b) hb
    · exact False.elim hb
    · exact congrArg Sum.inr (congrArg Prod.snd (m.2.1 hb hy rfl))
  | inr y =>
    obtain ⟨x,hx⟩ := hv
    refine ⟨.inl x,hx,?_⟩
    rintro (a|a) ha
    · exact congrArg Sum.inl (congrArg Prod.fst (m.2.2 ha hx rfl))
    · exact False.elim ha

variable [Fintype α]

noncomputable def edgePairs (M : (graph R).Subgraph) : Finset (α × α) := by
  classical exact Finset.univ.filter fun e => M.Adj (.inl e.1) (.inr e.2)

theorem mem_edgePairs (M : (graph R).Subgraph) (x y : α) :
    (x,y)∈edgePairs M ↔ M.Adj (.inl x) (.inr y) := by classical simp [edgePairs]

theorem pairs_of_edges (E : Finset (α × α)) (allowed : ∀ e∈E,R e.1 e.2) :
    edgePairs (subOfEdges E allowed)=E := by
  ext ⟨x,y⟩
  exact mem_edgePairs _ x y

theorem edgePairs_matching {M : (graph R).Subgraph} (m : M.IsMatching) : EdgeMatching R (edgePairs M) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨x,y⟩ e
    exact M.adj_sub ((mem_edgePairs ..).mp e)
  · rintro ⟨x,y⟩ e ⟨a,b⟩ h eq
    change x=a at eq
    subst a
    exact Prod.ext rfl (Sum.inr.inj (m.eq_of_adj_left ((mem_edgePairs ..).mp e) ((mem_edgePairs ..).mp h)))
  · rintro ⟨x,y⟩ e ⟨a,b⟩ h eq
    change y=b at eq
    subst b
    exact Prod.ext (Sum.inl.inj (m.eq_of_adj_right ((mem_edgePairs ..).mp e) ((mem_edgePairs ..).mp h))) rfl

omit [Fintype α] in
private theorem edgeName_injective : Function.Injective (fun e : α × α => s(Sum.inl e.1,Sum.inr e.2)) := by
  rintro ⟨x,y⟩ ⟨a,b⟩ eq
  rcases Sym2.eq_iff.mp eq with ⟨h,j⟩|⟨h,_⟩
  · exact Prod.ext (Sum.inl.inj h) (Sum.inr.inj j)
  · cases h

theorem edgePairs_card (M : (graph R).Subgraph) : (edgePairs M).card=M.edgeSet.ncard := by
  let name (e : α × α) := s(Sum.inl e.1,Sum.inr e.2)
  have eq : M.edgeSet=name '' (edgePairs M : Set (α × α)) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.Subgraph.mem_edgeSet]
      constructor
      · intro adj
        cases a with
        | inl x => cases b with
          | inl y => exact False.elim (M.adj_sub adj)
          | inr y => exact ⟨(x,y),(mem_edgePairs ..).mpr adj,rfl⟩
        | inr y => cases b with
          | inl x => exact ⟨(x,y),(mem_edgePairs ..).mpr adj.symm,Sym2.eq_swap⟩
          | inr x => exact False.elim (M.adj_sub adj)
      · rintro ⟨⟨x,y⟩,mem,eq⟩
        have edge := (mem_edgePairs M x y).mp mem
        rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact edge
        · exact edge.symm
  rw [eq,Set.ncard_image_of_injective _ edgeName_injective,Set.ncard_coe_finset]

end MallikDegree
-- from Conjectures.MallikDegreePerfect.lean

/-! A perfect matching in the Mathlib graph is exactly a permutation of
the two parts that uses allowed edges. -/

namespace MallikDegree

variable {α : Type*} {R : α → α → Prop}

def perfectSubgraph (f : Equiv.Perm α) (edge : ∀ x,R x (f x)) : (graph R).Subgraph where
  verts := Set.univ
  Adj := across fun x y => f x=y
  edge_vert := by simp
  symm := ⟨by intro a b h; cases a <;> cases b <;> exact h⟩
  adj_sub := by
    intro a b h
    cases a with
    | inl x => cases b with
      | inl y => exact False.elim h
      | inr y => exact (show f x=y from h) ▸ edge x
    | inr y => cases b with
      | inl x => exact (show f x=y from h) ▸ edge x
      | inr x => exact False.elim h

theorem perfectSubgraph_perfect (f : Equiv.Perm α) (edge : ∀ x,R x (f x)) :
    (perfectSubgraph f edge).IsPerfectMatching := by
  refine ⟨?_,fun _ => Set.mem_univ _⟩
  intro v _
  cases v with
  | inl x =>
    refine ⟨.inr (f x),rfl,?_⟩
    rintro (a|b) adj
    · exact False.elim adj
    · exact congrArg Sum.inr (Eq.symm (show f x=b from adj))
  | inr y =>
    refine ⟨.inl (f.symm y),f.apply_symm_apply y,?_⟩
    rintro (a|b) adj
    · exact congrArg Sum.inl (f.injective ((show f a=y from adj).trans (f.apply_symm_apply y).symm))
    · exact False.elim adj

theorem le_spanning_of_pairs {M P : (graph R).Subgraph} (span : P.IsSpanning)
    (sub : ∀ x y,M.Adj (.inl x) (.inr y) → P.Adj (.inl x) (.inr y)) : M≤P := by
  refine ⟨fun x _ => span x,?_⟩
  intro a b edge
  cases a with
  | inl x => cases b with
    | inl y => exact False.elim (M.adj_sub edge)
    | inr y => exact sub x y edge
  | inr y => cases b with
    | inl x => exact (sub x y edge.symm).symm
    | inr x => exact False.elim (M.adj_sub edge)

variable [Fintype α]

theorem permutation_of_perfect {P : (graph R).Subgraph} (perfect : P.IsPerfectMatching) :
    ∃ f : Equiv.Perm α,(∀ x,R x (f x)) ∧ ∀ x y,P.Adj (.inl x) (.inr y) ↔ f x=y := by
  classical
  have right (x : α) : ∃ y,P.Adj (.inl x) (.inr y) := by
    obtain ⟨a,adj,_⟩ := perfect.1 (perfect.2 (.inl x))
    cases a with
    | inl z => exact False.elim (P.adj_sub adj)
    | inr y => exact ⟨y,adj⟩
  choose f pair using right
  have inj : Function.Injective f := by
    intro x y eq
    have e := pair x
    rw [eq] at e
    exact Sum.inl.inj (perfect.1.eq_of_adj_right e (pair y))
  let perm := Equiv.ofBijective f ⟨inj,(Finite.injective_iff_surjective).mp inj⟩
  refine ⟨perm,fun x => P.adj_sub (pair x),?_⟩
  intro x y
  constructor
  · intro adj
    exact Sum.inr.inj (perfect.1.eq_of_adj_left (pair x) adj)
  · rintro rfl
    exact pair x

end MallikDegree
-- from Conjectures.MallikDegreeLiteral.lean

/-! The source definitions using unordered edges and Mathlib matching
subgraphs, including deletion of each individual edge. -/

namespace MallikDegree

def GraphExtendable {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.Connected ∧ 2*k+2≤Fintype.card V ∧
    (∃ M : G.Subgraph,M.IsMatching ∧ M.edgeSet.ncard=k) ∧
    ∀ M : G.Subgraph,M.IsMatching → M.edgeSet.ncard=k → ∃ P : G.Subgraph,P.IsPerfectMatching ∧ M≤P

def GraphMinimal {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  GraphExtendable G k ∧ ∀ e∈G.edgeSet,¬GraphExtendable (G.deleteEdges {e}) k

variable {α : Type*} [Fintype α] {R : α → α → Prop} {k : ℕ}

theorem graph_extendable_iff : GraphExtendable (graph R) k ↔ Extendable R k := by
  classical
  constructor
  · rintro ⟨connected,order,⟨M,mat,count⟩,extend⟩
    have card := (edgePairs_card M).trans count
    obtain ⟨u,v,_,edge⟩ := tupleEdges_surjective _ card (edgePairs_matching mat)
    refine ⟨connected,by simpa [two_mul] using order,⟨u,v,edge⟩,extends_iff_every_matching.mpr ?_⟩
    intro E size matching
    let B := subOfEdges E matching.1
    have bm : B.IsMatching := subOfEdges_matching E matching
    have countB : B.edgeSet.ncard=k := by rw [←edgePairs_card,pairs_of_edges,size]
    obtain ⟨P,perf,sub⟩ := extend B bm countB
    obtain ⟨f,edges,pairs⟩ := permutation_of_perfect perf
    exact ⟨f,edges,fun e he => (pairs _ _).mp (sub.2 (show B.Adj (.inl e.1) (.inr e.2) from he))⟩
  · rintro ⟨connected,order,⟨u,v,edges⟩,extend⟩
    let E := tupleEdges u v
    have em : EdgeMatching R E := tupleEdges_matching u v edges
    let B := subOfEdges E em.1
    have count : B.edgeSet.ncard=k := by rw [←edgePairs_card,pairs_of_edges,tupleEdges_card]
    refine ⟨connected,by simpa [two_mul] using order,⟨B,subOfEdges_matching E em,count⟩,?_⟩
    intro M mat size
    obtain ⟨f,edge,pairs⟩ := (extends_iff_every_matching.mp extend) _ ((edgePairs_card M).trans size) (edgePairs_matching mat)
    have perf := perfectSubgraph_perfect f edge
    exact ⟨perfectSubgraph f edge,perf,le_spanning_of_pairs perf.2 fun x y adj =>
      pairs (x,y) ((mem_edgePairs M x y).mpr adj)⟩

theorem graph_minimal_of_minimal (minimal : Minimal R k) : GraphMinimal (graph R) k := by
  refine ⟨graph_extendable_iff.mpr minimal.1,?_⟩
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    have edge := (graph R).mem_edgeSet.mp he
    cases a with
    | inl x => cases b with
      | inl z => exact False.elim edge
      | inr y =>
        rw [←graph_deleted,graph_extendable_iff]
        exact minimal.2 x y edge
    | inr y => cases b with
      | inr z => exact False.elim edge
      | inl x =>
        rw [Sym2.eq_swap (a := Sum.inr y) (b := Sum.inl x),←graph_deleted,graph_extendable_iff]
        exact minimal.2 x y edge

end MallikDegree
-- from Conjectures.MallikDegreeTheorems.lean

/-! The counterexample to Conjecture 8.9 for every k and every stated
even order, in terms of Mathlib's literal edges, degrees and matchings. -/

namespace MallikDegree

abbrev Side (k t : ℕ) := Fin k ⊕ Fin t
abbrev Vertex (k t : ℕ) := Side k t ⊕ Side k t
def counterGraph (k t : ℕ) : SimpleGraph (Vertex k t) := graph (relation k t)

noncomputable def verticesOfDegree {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) : Finset V := by
  classical exact Finset.univ.filter fun v => G.degree v=d

theorem literal_counts {k t : ℕ} (lo : k+2≤t) :
    Fintype.card (Vertex k t)=2*(k+t) ∧ (counterGraph k t).edgeSet.ncard=2*k*t+t+(2*k-t) ∧
      (verticesOfDegree (counterGraph k t) (k+1)).card=2*t := by
  classical
  obtain ⟨order,ec,dc⟩ := exact_counts lo
  have es := graph_edges_symmetric (relation k t) (family_symm (marked k t))
  have ds := graph_degree_count (relation k t) (k+1)
  refine ⟨order,?_,?_⟩
  · change (graph (relation k t)).edgeSet.ncard=_
    rw [Set.ncard_eq_toFinset_card']
    exact es.trans ec
  · exact ds.trans dc

theorem minimal_counterexample {k t : ℕ} (hk : 3≤k) (lo : k+2≤t) (hi : t≤2*k-1) :
    (counterGraph k t).IsBipartite ∧ GraphMinimal (counterGraph k t) k ∧
      ((verticesOfDegree (counterGraph k t) (k+1)).card : ℝ) <
      2*(((counterGraph k t).edgeSet.ncard : ℝ)-(Fintype.card (Vertex k t) : ℝ)+2*k)/(2*k-1) := by
  refine ⟨graph_bipartite _,graph_minimal_of_minimal (family_minimal hk lo hi),?_⟩
  obtain ⟨n,m,d⟩ := literal_counts lo
  obtain ⟨_,ed,deg⟩ := exact_counts lo
  have failed := violates_degree_bound hk lo hi
  rw [ed,deg] at failed
  rw [n,m,d]
  push_cast at failed ⊢
  exact failed

theorem every_even_order {k n : ℕ} (hk : 3≤k) (even : Even n) (lo : 4*k+4≤n) (hi : n≤6*k-2) :
    ∃ t : ℕ,Fintype.card (Vertex k t)=n ∧ (counterGraph k t).IsBipartite ∧
      GraphMinimal (counterGraph k t) k ∧ ((verticesOfDegree (counterGraph k t) (k+1)).card : ℝ)<
        2*(((counterGraph k t).edgeSet.ncard : ℝ)-(n : ℝ)+2*k)/(2*k-1) := by
  obtain ⟨t,order,low,high,_,_⟩ := all_even_orders hk even lo hi
  have count := (literal_counts low).1.trans order.symm
  obtain ⟨bip,minimal,fail⟩ := minimal_counterexample hk low high
  exact ⟨t,count,bip,minimal,count ▸ fail⟩

theorem smallest_member :
    Fintype.card (Vertex 3 5)=16 ∧ (counterGraph 3 5).IsBipartite ∧ GraphMinimal (counterGraph 3 5) 3 ∧
      (counterGraph 3 5).edgeSet.ncard=36 ∧ (verticesOfDegree (counterGraph 3 5) 4).card=10 ∧
      ((verticesOfDegree (counterGraph 3 5) 4).card : ℝ)<52/5 := by
  obtain ⟨n,m,d⟩ := literal_counts (k := 3) (t := 5) (by decide)
  obtain ⟨bip,minimal,_⟩ := minimal_counterexample (k := 3) (t := 5) (by decide) (by decide) (by decide)
  exact ⟨n,bip,minimal,m,d,by rw [d]; norm_num⟩

theorem gap_at_first_order {k : ℕ} (hk : 3≤k) :
    2*((edges (relation k (k+2)) : ℝ)-2*((k : ℝ)+(k+2))+2*k)/(2*k-1)-
      (degreeCount (relation k (k+2)) (k+1) : ℝ)=2*((k : ℝ)-2)/(2*k-1) := by
  have eq := exact_gap (t := k+2) hk (le_refl _)
  have delta : 2*k-(k+2)=k-2 := by omega
  rw [delta] at eq
  push_cast [Nat.cast_sub (by omega : 2≤k)] at eq
  exact eq

theorem comparison_range {k t : ℕ} (lo : k+2≤t) (hi : t≤2*k-1) :
    2*(k+t)<6*k ∧ k+t+2≤degreeCount (relation k t) (k+1) := by
  rw [(exact_counts lo).2.2]
  omega

end MallikDegree

/-! ## Bridge to the platform definitions (added for this submission) -/

namespace MallikBridge

open SimpleGraph

theorem ncard_map {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ≃g G')
    (N : G.Subgraph) : (N.map f.toHom).edgeSet.ncard = N.edgeSet.ncard := by
  rw [Subgraph.edgeSet_map]
  exact Set.ncard_image_of_injective _ (Sym2.map.injective f.injective)

theorem map_symm_map {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ≃g G')
    (N : G'.Subgraph) : (N.map f.symm.toHom).map f.toHom = N := by
  rw [← Subgraph.map_comp]
  have : f.toHom.comp f.symm.toHom = Hom.id := by
    ext x; simp
  rw [this, Subgraph.map_id]

theorem ext_of_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (f : G ≃g G') {k : ℕ}
    (h : MallikDegree.GraphExtendable G k) : MallikDegree.GraphExtendable G' k := by
  obtain ⟨hc, hcard, ⟨M, hM, hMk⟩, hext⟩ := h
  have hFin : Fintype.card V = Fintype.card W := Fintype.card_congr f.toEquiv
  refine ⟨f.connected_iff.mp hc, hFin ▸ hcard,
    ⟨M.map f.toHom, hM.map f.toHom f.injective, by rw [ncard_map, hMk]⟩, ?_⟩
  intro N hN hNk
  have hN0 : (N.map f.symm.toHom).IsMatching := hN.map f.symm.toHom f.symm.injective
  have hN0k : (N.map f.symm.toHom).edgeSet.ncard = k := by rw [ncard_map, hNk]
  obtain ⟨P, hP, hle⟩ := hext _ hN0 hN0k
  refine ⟨P.map f.toHom, ⟨hP.1.map f.toHom f.injective, ?_⟩, ?_⟩
  · intro v
    exact ⟨f.symm v, hP.2 _, by simp⟩
  · rw [← map_symm_map f N]
    exact Subgraph.map_mono hle

def delIso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ≃g G')
    (e : Sym2 V) : G.deleteEdges {e} ≃g G'.deleteEdges {Sym2.map f e} where
  toEquiv := f.toEquiv
  map_rel_iff' := by
    intro a b
    simp only [deleteEdges_adj, Set.mem_singleton_iff]
    have h1 : G'.Adj (f.toEquiv a) (f.toEquiv b) ↔ G.Adj a b := f.map_rel_iff
    have h2 : s(f.toEquiv a, f.toEquiv b) = Sym2.map f e ↔ s(a, b) = e := by
      rw [← (Sym2.map.injective f.injective).eq_iff, Sym2.map_mk]
      rfl
    rw [h1, h2]

theorem minimal_of_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (f : G ≃g G') {k : ℕ}
    (h : MallikDegree.GraphMinimal G k) : MallikDegree.GraphMinimal G' k := by
  refine ⟨ext_of_iso f h.1, ?_⟩
  intro e he hext
  have he' : e = Sym2.map f (Sym2.map f.symm e) := by
    rw [Sym2.map_map]
    have : (⇑f ∘ ⇑f.symm) = id := by funext x; simp
    rw [this, Sym2.map_id, id]
  have hmem : Sym2.map f.symm e ∈ G.edgeSet := by
    induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.map_mk, mem_edgeSet]
      exact f.symm.map_adj_iff.mpr he
  apply h.2 _ hmem
  rw [he'] at hext
  exact ext_of_iso (delIso f (Sym2.map f.symm e)).symm hext

end MallikBridge

open Prove2MeMinimalExtendableDegreeCount in
theorem solution (k n : ℕ) (hk : 3 ≤ k) (he : Even n) (hl : 4*k+4 ≤ n) (hu : n ≤ 6*k-2) :
    ∃ G : SimpleGraph (Fin n), Bipartite G ∧ MinimalExtendable G k ∧
      (2*(k : ℤ)-1) * (degreeCount G (k+1) : ℤ) <
        2*((G.edgeSet.ncard : ℤ) - n + 2*(k : ℤ)) := by
  classical
  obtain ⟨t, hcard, hbip, hmin, hfail⟩ := MallikDegree.every_even_order hk he hl hu
  let eqv : MallikDegree.Vertex k t ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let G := MallikDegree.counterGraph k t
  let f := SimpleGraph.Iso.map eqv G
  refine ⟨G.map eqv.toEmbedding, ?_, ?_, ?_⟩
  · obtain ⟨c⟩ := hbip
    refine ⟨fun x => decide (c (eqv.symm x) = 0), ?_⟩
    intro x y hxy
    have hv := c.valid (f.symm.map_adj_iff.mpr hxy)
    change c (eqv.symm x) ≠ c (eqv.symm y) at hv
    have key : ∀ a b : Fin 2, a ≠ b → decide (a = 0) ≠ decide (b = 0) := by decide
    exact key _ _ hv
  · obtain ⟨⟨c1, c2, c3, c4⟩, c5⟩ := MallikBridge.minimal_of_iso f hmin
    refine ⟨⟨c1, by simpa using c2, c3, c4⟩, fun e he h => c5 e he ⟨h.1, by simpa using h.2.1, h.2.2⟩⟩
  · have hE : (G.map eqv.toEmbedding).edgeSet.ncard = G.edgeSet.ncard := by
      rw [SimpleGraph.edgeSet_map]
      exact Set.ncard_image_of_injective _ (Sym2.map.injective eqv.injective)
    have hD : degreeCount (G.map eqv.toEmbedding) (k+1) =
        (MallikDegree.verticesOfDegree G (k+1)).card := by
      unfold degreeCount MallikDegree.verticesOfDegree
      symm
      apply Finset.card_bij (fun v _ => eqv v)
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rw [← hv]
        convert f.degree_eq v <;> first | rfl | exact Subsingleton.elim _ _ | simp [f, SimpleGraph.Iso.map_apply]
      · intro a _ b _ h; exact eqv.injective h
      · intro w hw
        refine ⟨eqv.symm w, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        rw [← hw]
        convert (f.degree_eq (eqv.symm w)).symm <;> first | rfl | exact Subsingleton.elim _ _ | simp [f, SimpleGraph.Iso.map_apply]
    rw [hE, hD]
    have hk1 : (0 : ℝ) < 2 * k - 1 := by
      have : (3 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    rw [lt_div_iff₀ hk1] at hfail
    have : ((2*(k : ℤ)-1) * ((MallikDegree.verticesOfDegree G (k+1)).card : ℤ) : ℝ) <
        ((2*((G.edgeSet.ncard : ℤ) - n + 2*(k : ℤ)) : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
