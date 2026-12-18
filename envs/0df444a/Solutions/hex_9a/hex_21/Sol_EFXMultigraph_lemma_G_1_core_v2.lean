-- Prove2me | solution 1 for EFXMultigraph.lemma_G_1_core_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:06:32.773132+00:00
-- url     : https://prove2.me/submissions/f19aac50-033b-4146-b417-dbb19007fea3

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib
import Theorems.hex_c4.hex_06.Thm_EFXMultigraph_observation_2_1
import Theorems.hex_3c.hex_b1.Thm_EFXMultigraph_observation_2_12
import Theorems.hex_c1.hex_7c.Thm_EFXMultigraph_lemma_5_4
import Theorems.hex_35.hex_81.Thm_EFXMultigraph_lemma_5_6
import Theorems.hex_b2.hex_72.Thm_EFXMultigraph_lemma_5_7
import Theorems.hex_06.hex_2f.Thm_EFXMultigraph_lemma_6_1

set_option autoImplicit false

open Classical

namespace EFXMultigraph.GC2

open EFXMultigraph

variable {n m : ℕ}

structure PA (n m : ℕ) where
  A : Finset (Fin m)
  B : Finset (Fin m)
  ra : Fin n
  rb : Fin n

def pieceR (P : PA n m) (l : Fin n) : Finset (Fin m) :=
  (if l = P.ra then P.A else ∅) ∪ (if l = P.rb then P.B else ∅)

noncomputable def prG (R : Fin n → Fin n → PA n m) (x y : Fin n) : PA n m :=
  if x < y then R x y else R y x

noncomputable def dumpG (R : Fin n → Fin n → PA n m) : Alloc n m := fun l =>
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun xy => xy.1 < xy.2)).biUnion
    (fun xy => pieceR (R xy.1 xy.2) l)

lemma pieceR_left {A B : Finset (Fin m)} {u w : Fin n} (h : u ≠ w) :
    pieceR ⟨A, B, u, w⟩ u = A := by simp [pieceR, h]

lemma pieceR_right {A B : Finset (Fin m)} {u w : Fin n} (h : u ≠ w) :
    pieceR ⟨A, B, u, w⟩ w = B := by simp [pieceR, h.symm]

lemma pieceR_other {A B : Finset (Fin m)} {u w l : Fin n} (hu : l ≠ u) (hw : l ≠ w) :
    pieceR ⟨A, B, u, w⟩ l = ∅ := by simp [pieceR, hu, hw]

lemma pieceR_ra {P : PA n m} (hne : P.ra ≠ P.rb) : pieceR P P.ra = P.A := by
  simp [pieceR, hne]

lemma pieceR_rb {P : PA n m} (hne : P.ra ≠ P.rb) : pieceR P P.rb = P.B := by
  simp [pieceR, hne.symm]

lemma pieceR_none {P : PA n m} {l : Fin n} (h1 : l ≠ P.ra) (h2 : l ≠ P.rb) : pieceR P l = ∅ := by
  simp [pieceR, h1, h2]

lemma pieceR_cases {P : PA n m} (hne : P.ra ≠ P.rb) (l : Fin n) :
    pieceR P l = ∅ ∨ pieceR P l = P.A ∨ pieceR P l = P.B := by
  by_cases h1 : l = P.ra
  · subst h1; exact Or.inr (Or.inl (pieceR_ra hne))
  · by_cases h2 : l = P.rb
    · subst h2; exact Or.inr (Or.inr (pieceR_rb hne))
    · exact Or.inl (pieceR_none h1 h2)

lemma pieceR_disj {P : PA n m} (hne : P.ra ≠ P.rb) (hAB : Disjoint P.A P.B) {l l' : Fin n}
    (h : l ≠ l') : Disjoint (pieceR P l) (pieceR P l') := by
  unfold pieceR
  by_cases h1 : l = P.ra
  · subst h1
    have h3 : l' ≠ P.ra := fun e => h e.symm
    by_cases h4 : l' = P.rb
    · subst h4; simp [hne, hne.symm, hAB]
    · simp [h3, h4]
  · by_cases h2 : l = P.rb
    · subst h2
      have h4 : l' ≠ P.rb := fun e => h e.symm
      by_cases h3 : l' = P.ra
      · subst h3; simp [hne, hne.symm, hAB.symm]
      · simp [h3, h4]
    · simp [h1, h2]

lemma mem_Eij (Γ : Multigraph n m) {g : Fin m} {x y : Fin n} :
    g ∈ Γ.Eij x y ↔ Γ.ends g = s(x, y) := by
  simp [Multigraph.Eij]

lemma mem_E (Γ : Multigraph n m) {g : Fin m} {x : Fin n} :
    g ∈ Γ.E x ↔ x ∈ Γ.ends g := by
  simp [Multigraph.E]

lemma Eij_comm (Γ : Multigraph n m) (x y : Fin n) : Γ.Eij x y = Γ.Eij y x := by
  ext g; simp [mem_Eij, Sym2.eq_swap]

lemma Eij_self (Γ : Multigraph n m) (x : Fin n) : Γ.Eij x x = ∅ := by
  ext g
  simp only [mem_Eij, Finset.notMem_empty, iff_false]
  intro h
  exact Γ.loopless g (h ▸ Sym2.mk_isDiag_iff.mpr rfl)

lemma Eij_sub_E (Γ : Multigraph n m) (x y : Fin n) : Γ.Eij x y ⊆ Γ.E x := by
  intro g hg; rw [mem_Eij] at hg; rw [mem_E, hg]; exact Sym2.mem_mk_left x y

lemma Eij_disj' (Γ : Multigraph n m) {x y x' y' : Fin n} (h : s(x, y) ≠ s(x', y')) :
    Disjoint (Γ.Eij x y) (Γ.Eij x' y') := by
  rw [Finset.disjoint_left]
  intro g h1 h2
  rw [mem_Eij] at h1 h2
  exact h (h1 ▸ h2)

lemma Eij_disj (Γ : Multigraph n m) {r i j : Fin n} (h : i ≠ j) :
    Disjoint (Γ.Eij r i) (Γ.Eij r j) :=
  Eij_disj' Γ (fun e => h (Sym2.congr_right.1 e))

lemma ends_rep (Γ : Multigraph n m) (g : Fin m) : ∃ x y, x ≠ y ∧ Γ.ends g = s(x, y) := by
  have : ∀ z : Sym2 (Fin n), ∃ x y, z = s(x, y) := by
    intro z
    induction z using Sym2.ind with
    | h x y => exact ⟨x, y, rfl⟩
  obtain ⟨x, y, h⟩ := this (Γ.ends g)
  refine ⟨x, y, ?_, h⟩
  intro e; subst e; exact Γ.loopless g (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)

lemma E_eq_biUnion (Γ : Multigraph n m) (i : Fin n) :
    Γ.E i = (Finset.univ : Finset (Fin n)).biUnion (fun j => Γ.Eij i j) := by
  ext g
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · intro hg; rw [mem_E] at hg
    obtain ⟨j, hj⟩ := Sym2.mem_iff_exists.1 hg
    exact ⟨j, (mem_Eij Γ).2 hj⟩
  · rintro ⟨j, hj⟩; exact Eij_sub_E Γ i j hj

lemma eq_of_mem_Eij_E (Γ : Multigraph n m) {i j l : Fin n} {g : Fin m} (hg : g ∈ Γ.Eij i j)
    (hl : g ∈ Γ.E l) : l = i ∨ l = j := by
  rw [mem_E, (mem_Eij Γ).mp hg] at hl
  simpa using hl

section Generic

variable (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
  (R : Fin n → Fin n → PA n m)

lemma prG_comm (x y : Fin n) (h : x ≠ y) : prG R x y = prG R y x := by
  unfold prG
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · simp [hxy, not_lt.2 hxy.le]
  · exact absurd hxy h
  · simp [hxy, not_lt.2 hxy.le]

lemma prG_eq_or (x y : Fin n) : prG R x y = R x y ∨ prG R x y = R y x := by
  unfold prG; split_ifs <;> simp

lemma prG_of_symm {x y : Fin n} (h : R x y = R y x) : prG R x y = R x y := by
  rcases prG_eq_or R x y with e | e <;> rw [e]; exact h.symm

variable (hAB : ∀ x y, ((R x y).A = a x y ∧ (R x y).B = b x y) ∨
  ((R x y).A = a y x ∧ (R x y).B = b y x))
  (hcov : ∀ i j, a i j ∪ b i j = Γ.Eij i j)

include hAB in
lemma prG_AB (x y : Fin n) :
    ((prG R x y).A = a x y ∧ (prG R x y).B = b x y) ∨
    ((prG R x y).A = a y x ∧ (prG R x y).B = b y x) := by
  rcases prG_eq_or R x y with h | h <;> rw [h]
  · exact hAB x y
  · exact (hAB y x).symm

include hAB hcov in
lemma prG_sub (x y : Fin n) :
    (prG R x y).A ⊆ Γ.Eij x y ∧ (prG R x y).B ⊆ Γ.Eij x y := by
  rcases prG_AB a b R hAB x y with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · rw [← hcov]; exact ⟨Finset.subset_union_left, Finset.subset_union_right⟩
  · rw [Eij_comm Γ x y, ← hcov]; exact ⟨Finset.subset_union_left, Finset.subset_union_right⟩

include hAB hcov in
lemma pc_sub (l x y : Fin n) : pieceR (prG R x y) l ⊆ Γ.Eij x y := by
  unfold pieceR
  obtain ⟨h1, h2⟩ := prG_sub Γ a b R hAB hcov x y
  apply Finset.union_subset
  · split_ifs
    · exact h1
    · exact Finset.empty_subset _
  · split_ifs
    · exact h2
    · exact Finset.empty_subset _

include hAB hcov in
lemma pc_self (l x : Fin n) : pieceR (prG R x x) l = ∅ := by
  have := pc_sub Γ a b R hAB hcov l x x
  rw [Eij_self] at this; exact Finset.subset_empty.1 this

include hAB hcov in
lemma pc_sub_dump (l x y : Fin n) : pieceR (prG R x y) l ⊆ dumpG R l := by
  intro g hg
  unfold dumpG
  rw [Finset.mem_biUnion]
  rcases lt_trichotomy x y with h | h | h
  · refine ⟨(x, y), by simp [h], ?_⟩
    have : prG R x y = R x y := by unfold prG; simp [h]
    rw [this] at hg; exact hg
  · subst h; rw [pc_self Γ a b R hAB hcov] at hg; simp at hg
  · refine ⟨(y, x), by simp [h], ?_⟩
    have : prG R x y = R y x := by unfold prG; simp [not_lt.2 h.le]
    rw [this] at hg; exact hg

include hAB hcov in
lemma dump_inter_Eij (l i j : Fin n) :
    dumpG R l ∩ Γ.Eij i j = pieceR (prG R i j) l := by
  apply Finset.Subset.antisymm
  · intro g hg
    rw [Finset.mem_inter] at hg
    obtain ⟨hd, he⟩ := hg
    unfold dumpG at hd
    rw [Finset.mem_biUnion] at hd
    obtain ⟨⟨x, y⟩, hxy, hp⟩ := hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    have hpr : prG R x y = R x y := by unfold prG; simp [hxy]
    rw [← hpr] at hp
    have hs := pc_sub Γ a b R hAB hcov l x y hp
    rw [mem_Eij] at hs he
    rw [hs] at he
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp
    · by_cases hxy' : x = y
      · subst hxy'; exact hp
      · rw [prG_comm R y x (fun e => hxy' e.symm)]; exact hp
  · exact Finset.subset_inter (pc_sub_dump Γ a b R hAB hcov l i j)
      (pc_sub Γ a b R hAB hcov l i j)

include hAB hcov in
lemma dump_inter_E (l i : Fin n) :
    dumpG R l ∩ Γ.E i = (Finset.univ : Finset (Fin n)).biUnion (fun j => pieceR (prG R i j) l) := by
  rw [E_eq_biUnion, Finset.inter_biUnion]
  congr 1; funext j
  exact dump_inter_Eij Γ a b R hAB hcov l i j

include hAB hcov in
lemma dump_alloc (hdab : ∀ i j, Disjoint (a i j) (b i j))
    (hne : ∀ x y, x ≠ y → (R x y).ra ≠ (R x y).rb) :
    IsAllocation (dumpG R) := by
  intro l l' hll
  rw [Finset.disjoint_left]
  intro g h1 h2
  obtain ⟨x, y, hxy, he⟩ := ends_rep Γ g
  have hg : g ∈ Γ.Eij x y := (mem_Eij Γ).2 he
  have k1 : g ∈ pieceR (prG R x y) l := by
    rw [← dump_inter_Eij Γ a b R hAB hcov]; exact Finset.mem_inter.2 ⟨h1, hg⟩
  have k2 : g ∈ pieceR (prG R x y) l' := by
    rw [← dump_inter_Eij Γ a b R hAB hcov]; exact Finset.mem_inter.2 ⟨h2, hg⟩
  have hAB' : Disjoint (prG R x y).A (prG R x y).B := by
    rcases prG_AB a b R hAB x y with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact hdab x y
    · exact hdab y x
  have hne' : (prG R x y).ra ≠ (prG R x y).rb := by
    rcases prG_eq_or R x y with e | e <;> rw [e]
    · exact hne x y hxy
    · exact hne y x (fun h => hxy h.symm)
  exact Finset.disjoint_left.1 (pieceR_disj hne' hAB' hll) k1 k2

include hAB hcov in
lemma dump_complete : IsComplete (dumpG R) := by
  unfold IsComplete allocated
  apply Finset.eq_univ_of_forall
  intro g
  obtain ⟨x, y, -, he⟩ := ends_rep Γ g
  have hg : g ∈ Γ.Eij x y := (mem_Eij Γ).2 he
  have hAB' : (prG R x y).A ∪ (prG R x y).B = Γ.Eij x y := by
    rcases prG_AB a b R hAB x y with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact hcov x y
    · rw [hcov, Eij_comm]
  rw [← hAB'] at hg
  rw [Finset.mem_biUnion]
  rcases Finset.mem_union.1 hg with h | h
  · refine ⟨(prG R x y).ra, Finset.mem_univ _, pc_sub_dump Γ a b R hAB hcov _ x y ?_⟩
    unfold pieceR; simp [h]
  · refine ⟨(prG R x y).rb, Finset.mem_univ _, pc_sub_dump Γ a b R hAB hcov _ x y ?_⟩
    unfold pieceR; simp [h]

end Generic

def isRes (res : Fin n → Fin n → Prop) (u : Fin n) : Prop := ∃ k, res k u

noncomputable def par (res : Fin n → Fin n → Prop) (u : Fin n) : Fin n :=
  if h : ∃ k, res k u then h.choose else u

lemma par_spec (res : Fin n → Fin n → Prop) {y : Fin n} (h : isRes res y) : res (par res y) y := by
  have h' : ∃ k, res k y := h
  unfold par; rw [dif_pos h']; exact h'.choose_spec

section Rules

variable (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
  (res Rc : Fin n → Fin n → Prop) (s t k : Fin n)

noncomputable def ruleRR (x y : Fin n) : PA n m :=
  if x = s then
    (if y = t then (if X s = a s t then ⟨a s t, b s t, s, t⟩ else ⟨a t s, b t s, t, s⟩)
     else ⟨a y s, b y s, y, s⟩)
  else if y = s then
    (if x = t then (if X s = a s t then ⟨a s t, b s t, s, t⟩ else ⟨a t s, b t s, t, s⟩)
     else ⟨a x s, b x s, x, s⟩)
  else if x = k then
    (if X k ∩ Γ.Eij k y = a k y then ⟨a k y, b k y, k, y⟩ else ⟨a y k, b y k, y, k⟩)
  else if y = k then
    (if X k ∩ Γ.Eij k x = a k x then ⟨a k x, b k x, k, x⟩ else ⟨a x k, b x k, x, k⟩)
  else
    if X x ∩ Γ.Eij x y = a x y then ⟨a x y, b x y, x, y⟩
    else if X x ∩ Γ.Eij x y = b y x then ⟨a y x, b y x, y, x⟩
    else if X y ∩ Γ.Eij x y = a y x then ⟨a y x, b y x, y, x⟩
    else ⟨a x y, b x y, x, y⟩

noncomputable def ruleRC (x y : Fin n) : PA n m :=
  if res x y then ⟨a y x, b y x, y, x⟩
  else if x = s ∨ x = t then ⟨a x y, b x y, x, k⟩
  else ⟨a x y, b x y, x, s⟩

noncomputable def ruleCC (x y : Fin n) : PA n m :=
  if par res x = par res y then ⟨a x y, b x y, par res x, s⟩
  else if Rc x y then ⟨a x y, b x y, s, par res x⟩
  else ⟨a x y, b x y, s, par res y⟩

noncomputable def rule (x y : Fin n) : PA n m :=
  if ¬ isRes res x ∧ ¬ isRes res y then ruleRR Γ a b X s t k x y
  else if ¬ isRes res x then ruleRC a b res s t k x y
  else if ¬ isRes res y then ruleRC a b res s t k y x
  else ruleCC a b res Rc s x y

noncomputable def dump : Alloc n m := dumpG (rule Γ a b X res Rc s t k)

noncomputable def pc (l x y : Fin n) : Finset (Fin m) :=
  pieceR (prG (rule Γ a b X res Rc s t k) x y) l

lemma rule_AB (x y : Fin n) :
    ((rule Γ a b X res Rc s t k x y).A = a x y ∧ (rule Γ a b X res Rc s t k x y).B = b x y) ∨
    ((rule Γ a b X res Rc s t k x y).A = a y x ∧ (rule Γ a b X res Rc s t k x y).B = b y x) := by
  unfold rule ruleRR ruleRC ruleCC; split_ifs <;> simp_all

end Rules

end EFXMultigraph.GC2

namespace EFXMultigraph.GC2

open EFXMultigraph

variable {n m : ℕ}

section Sit

variable (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
  (res Rc : Fin n → Fin n → Prop) (s t k : Fin n)

lemma pc_of {x y : Fin n} {Q : PA n m} (h1 : rule Γ a b X res Rc s t k x y = Q)
    (h2 : rule Γ a b X res Rc s t k y x = Q) (l : Fin n) :
    pc Γ a b X res Rc s t k l x y = pieceR Q l := by
  unfold pc
  rcases prG_eq_or (rule Γ a b X res Rc s t k) x y with e | e <;> rw [e]
  · rw [h1]
  · rw [h2]

lemma pc_comm (l x y : Fin n) (h : x ≠ y) :
    pc Γ a b X res Rc s t k l x y = pc Γ a b X res Rc s t k l y x := by
  unfold pc; rw [prG_comm _ x y h]

lemma rule_RR {x y : Fin n} (hx : ¬ isRes res x) (hy : ¬ isRes res y) :
    rule Γ a b X res Rc s t k x y = ruleRR Γ a b X s t k x y := by
  simp [rule, hx, hy]

lemma rule_RC {x y : Fin n} (hx : ¬ isRes res x) (hy : isRes res y) :
    rule Γ a b X res Rc s t k x y = ruleRC a b res s t k x y := by
  simp [rule, hx, hy]

lemma rule_CR {x y : Fin n} (hx : isRes res x) (hy : ¬ isRes res y) :
    rule Γ a b X res Rc s t k x y = ruleRC a b res s t k y x := by
  simp [rule, hx, hy]

lemma rule_CC {x y : Fin n} (hx : isRes res x) (hy : isRes res y) :
    rule Γ a b X res Rc s t k x y = ruleCC a b res Rc s x y := by
  simp [rule, hx, hy]

noncomputable def ST : PA n m :=
  if X s = a s t then ⟨a s t, b s t, s, t⟩ else ⟨a t s, b t s, t, s⟩

noncomputable def KD (y : Fin n) : PA n m :=
  if X k ∩ Γ.Eij k y = a k y then ⟨a k y, b k y, k, y⟩ else ⟨a y k, b y k, y, k⟩

variable {Γ a b X res Rc s t k}

structure Fa : Prop where
  st : s ≠ t
  sk : s ≠ k
  tk : t ≠ k
  sR : ¬ isRes res s
  tR : ¬ isRes res t
  kR : ¬ isRes res k
  sL : ∀ y, ¬ res s y
  tL : ∀ y, ¬ res t y
  root : ∀ p q, res p q → ¬ isRes res p
  irr : ∀ p q, res p q → p ≠ q

lemma ne_of_root {r q : Fin n} (hr : ¬ isRes res r) (hq : isRes res q) : q ≠ r :=
  fun e => hr (e ▸ hq)

lemma pc_st (F : Fa (res := res) (s := s) (t := t) (k := k)) (l : Fin n) :
    pc Γ a b X res Rc s t k l s t = pieceR (ST a b X s t) l := by
  apply pc_of
  · rw [rule_RR (hx := F.sR) (hy := F.tR)]; simp [ruleRR, ST]
  · rw [rule_RR (hx := F.tR) (hy := F.sR)]; simp [ruleRR, ST, F.st.symm]

lemma pc_sy (F : Fa (res := res) (s := s) (t := t) (k := k)) {y : Fin n} (hy : ¬ isRes res y)
    (hys : y ≠ s) (hyt : y ≠ t) (l : Fin n) :
    pc Γ a b X res Rc s t k l s y = pieceR ⟨a y s, b y s, y, s⟩ l := by
  apply pc_of
  · rw [rule_RR (hx := F.sR) (hy := hy)]; simp [ruleRR, hyt]
  · rw [rule_RR (hx := hy) (hy := F.sR)]; simp [ruleRR, hys, hyt]

lemma pc_ky (F : Fa (res := res) (s := s) (t := t) (k := k)) {y : Fin n} (hy : ¬ isRes res y)
    (hys : y ≠ s) (hyk : y ≠ k) (l : Fin n) :
    pc Γ a b X res Rc s t k l k y = pieceR (KD Γ a b X k y) l := by
  apply pc_of
  · rw [rule_RR (hx := F.kR) (hy := hy)]; simp [ruleRR, KD, F.sk.symm, hys]
  · rw [rule_RR (hx := hy) (hy := F.kR)]; simp [ruleRR, KD, F.sk.symm, hys, hyk]

lemma pc_kid {p q : Fin n} (hp : ¬ isRes res p) (hpq : res p q) (l : Fin n) :
    pc Γ a b X res Rc s t k l p q = pieceR ⟨a q p, b q p, q, p⟩ l := by
  have hq : isRes res q := ⟨p, hpq⟩
  apply pc_of
  · rw [rule_RC (hx := hp) (hy := hq)]; simp [ruleRC, hpq]
  · rw [rule_CR (hx := hq) (hy := hp)]; simp [ruleRC, hpq]

lemma pc_oth {p q : Fin n} (hp : ¬ isRes res p) (hq : isRes res q) (hpq : ¬ res p q)
    (l : Fin n) :
    pc Γ a b X res Rc s t k l p q = pieceR (ruleRC a b res s t k p q) l := by
  apply pc_of
  · rw [rule_RC (hx := hp) (hy := hq)]
  · rw [rule_CR (hx := hq) (hy := hp)]

lemma pc_CC {x y : Fin n} (hx : isRes res x) (hy : isRes res y) (l : Fin n) :
    pc Γ a b X res Rc s t k l x y = pieceR (ruleCC a b res Rc s x y) l ∨
    pc Γ a b X res Rc s t k l x y = pieceR (ruleCC a b res Rc s y x) l := by
  unfold pc
  rcases prG_eq_or (rule Γ a b X res Rc s t k) x y with e | e <;> rw [e]
  · left; rw [rule_CC (hx := hx) (hy := hy)]
  · right; rw [rule_CC (hx := hy) (hy := hx)]

lemma pc_rr {x y : Fin n} (hx : ¬ isRes res x) (hy : ¬ isRes res y) (hxs : x ≠ s) (hys : y ≠ s)
    (hxk : x ≠ k) (hyk : y ≠ k) (l : Fin n) :
    pc Γ a b X res Rc s t k l x y = pieceR (ruleRR Γ a b X s t k x y) l ∨
    pc Γ a b X res Rc s t k l x y = pieceR (ruleRR Γ a b X s t k y x) l := by
  unfold pc
  rcases prG_eq_or (rule Γ a b X res Rc s t k) x y with e | e <;> rw [e]
  · left; rw [rule_RR (hx := hx) (hy := hy)]
  · right; rw [rule_RR (hx := hy) (hy := hx)]

lemma ruleRR_gen {x y : Fin n} (hxs : x ≠ s) (hys : y ≠ s) (hxk : x ≠ k) (hyk : y ≠ k) :
    ruleRR Γ a b X s t k x y =
      if X x ∩ Γ.Eij x y = a x y then ⟨a x y, b x y, x, y⟩
      else if X x ∩ Γ.Eij x y = b y x then ⟨a y x, b y x, y, x⟩
      else if X y ∩ Γ.Eij x y = a y x then ⟨a y x, b y x, y, x⟩
      else ⟨a x y, b x y, x, y⟩ := by
  simp [ruleRR, hxs, hys, hxk, hyk]

lemma ruleRR_gen_recv {x y : Fin n} (hxs : x ≠ s) (hys : y ≠ s) (hxk : x ≠ k) (hyk : y ≠ k) :
    ((ruleRR Γ a b X s t k x y).ra = x ∧ (ruleRR Γ a b X s t k x y).rb = y) ∨
    ((ruleRR Γ a b X s t k x y).ra = y ∧ (ruleRR Γ a b X s t k x y).rb = x) := by
  rw [ruleRR_gen hxs hys hxk hyk]; split_ifs <;> simp

lemma ruleRR_keep {x y : Fin n} (hxs : x ≠ s) (hys : y ≠ s) (hxk : x ≠ k) (hyk : y ≠ k)
    (hxy : x ≠ y)
    (hunit : ∀ i j, i ≠ j → X i ∩ Γ.Eij i j = a i j ∨ X i ∩ Γ.Eij i j = b j i ∨
      X i ∩ Γ.Eij i j = ∅)
    (hdis : Disjoint (X x) (X y)) (hcov : ∀ i j, a i j ∪ b i j = Γ.Eij i j) :
    X x ∩ Γ.Eij x y ⊆ pieceR (ruleRR Γ a b X s t k x y) x ∧
    X y ∩ Γ.Eij x y ⊆ pieceR (ruleRR Γ a b X s t k x y) y := by
  have hyx : y ≠ x := fun e => hxy e.symm
  have hE : Γ.Eij y x = Γ.Eij x y := Eij_comm Γ y x
  have cx : ∀ g, g ∈ X x → g ∈ X y → False := fun g h1 h2 =>
    Finset.disjoint_left.1 hdis h1 h2
  rw [ruleRR_gen hxs hys hxk hyk]
  split_ifs with h1 h2 h3
  · rw [pieceR_left hxy, pieceR_right hxy]
    refine ⟨h1.le, ?_⟩
    intro g hg
    rw [Finset.mem_inter] at hg
    have : g ∈ a x y ∪ b x y := by rw [hcov]; exact hg.2
    rcases Finset.mem_union.1 this with h | h
    · rw [← h1] at h; exact (cx g (Finset.mem_inter.1 h).1 hg.1).elim
    · exact h
  · rw [pieceR_left hyx, pieceR_right hyx]
    refine ⟨h2.le, ?_⟩
    intro g hg
    rw [Finset.mem_inter] at hg
    have : g ∈ a y x ∪ b y x := by rw [hcov, hE]; exact hg.2
    rcases Finset.mem_union.1 this with h | h
    · exact h
    · rw [← h2] at h; exact (cx g (Finset.mem_inter.1 h).1 hg.1).elim
  · rw [pieceR_left hyx, pieceR_right hyx]
    refine ⟨?_, h3.le⟩
    intro g hg
    rw [Finset.mem_inter] at hg
    have : g ∈ a y x ∪ b y x := by rw [hcov, hE]; exact hg.2
    rcases Finset.mem_union.1 this with h | h
    · rw [← h3] at h; exact (cx g hg.1 (Finset.mem_inter.1 h).1).elim
    · exact h
  · rw [pieceR_left hxy, pieceR_right hxy]
    constructor
    · rcases hunit x y hxy with h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · rw [h]; exact Finset.empty_subset _
    · rcases hunit y x hyx with h | h | h
      · rw [hE] at h; exact absurd h h3
      · rw [hE] at h; rw [h]
      · rw [hE] at h; rw [h]; exact Finset.empty_subset _

lemma rule_ne (F : Fa (res := res) (s := s) (t := t) (k := k)) {x y : Fin n} (hxy : x ≠ y) :
    (rule Γ a b X res Rc s t k x y).ra ≠ (rule Γ a b X res Rc s t k x y).rb := by
  have hRC : ∀ p q, ¬ isRes res p → isRes res q →
      (ruleRC a b res s t k p q).ra ≠ (ruleRC a b res s t k p q).rb := by
    intro p q hp hq
    unfold ruleRC
    split_ifs with h1 h2
    · exact ne_of_root hp hq
    · rcases h2 with rfl | rfl
      · exact F.sk
      · exact F.tk
    · simp only; intro e; exact h2 (Or.inl e)
  by_cases hx : isRes res x
  · by_cases hy : isRes res y
    · rw [rule_CC (hx := hx) (hy := hy)]
      have hpx := F.root _ _ (par_spec res hx)
      have hpy := F.root _ _ (par_spec res hy)
      have hsx : s ≠ par res x := fun e => F.sL x (e ▸ par_spec res hx)
      have hsy : s ≠ par res y := fun e => F.sL y (e ▸ par_spec res hy)
      unfold ruleCC
      split_ifs
      · exact fun e => hsx e.symm
      · exact hsx
      · exact hsy
    · rw [rule_CR (hx := hx) (hy := hy)]; exact hRC y x hy hx
  · by_cases hy : isRes res y
    · rw [rule_RC (hx := hx) (hy := hy)]; exact hRC x y hx hy
    · rw [rule_RR (hx := hx) (hy := hy)]
      unfold ruleRR
      split_ifs <;> simp_all [eq_comm]

end Sit

end EFXMultigraph.GC2

namespace EFXMultigraph.GC2

open EFXMultigraph

variable {n m : ℕ}

section Far

variable {Γ : Multigraph n m} {a b : Fin n → Fin n → Finset (Fin m)} {X : Alloc n m}
  {res Rc : Fin n → Fin n → Prop} {s t k : Fin n}

lemma ruleRR_mem (x y : Fin n) :
    ((ruleRR Γ a b X s t k x y).ra = x ∨ (ruleRR Γ a b X s t k x y).ra = y) ∧
    ((ruleRR Γ a b X s t k x y).rb = x ∨ (ruleRR Γ a b X s t k x y).rb = y) := by
  unfold ruleRR; split_ifs <;> simp_all

lemma ruleRR_recv (x y : Fin n) (hxy : x ≠ y) :
    ((ruleRR Γ a b X s t k x y).ra = x ∧ (ruleRR Γ a b X s t k x y).rb = y) ∨
    ((ruleRR Γ a b X s t k x y).ra = y ∧ (ruleRR Γ a b X s t k x y).rb = x) := by
  unfold ruleRR; split_ifs <;> simp_all

lemma pieceR_ne_empty {P : PA n m} {l : Fin n} (h : pieceR P l ≠ ∅) : l = P.ra ∨ l = P.rb := by
  by_contra hc
  push Not at hc
  exact h (pieceR_none hc.1 hc.2)

lemma pc_roots_recv {x y : Fin n} (hx : ¬ isRes res x) (hy : ¬ isRes res y) (hxy : x ≠ y) :
    ((prG (rule Γ a b X res Rc s t k) x y).ra = x ∧ (prG (rule Γ a b X res Rc s t k) x y).rb = y) ∨
    ((prG (rule Γ a b X res Rc s t k) x y).ra = y ∧ (prG (rule Γ a b X res Rc s t k) x y).rb = x) := by
  rcases prG_eq_or (rule Γ a b X res Rc s t k) x y with e | e <;> rw [e]
  · rw [rule_RR (hx := hx) (hy := hy)]; exact ruleRR_recv x y hxy
  · rw [rule_RR (hx := hy) (hy := hx)]
    rcases ruleRR_recv (Γ := Γ) (a := a) (b := b) (X := X) (s := s) (t := t) (k := k) y x
      (fun h => hxy h.symm) with h | h
    · exact Or.inr h
    · exact Or.inl h

lemma pc_roots_none {x y l : Fin n} (hx : ¬ isRes res x) (hy : ¬ isRes res y)
    (hlx : l ≠ x) (hly : l ≠ y) : pc Γ a b X res Rc s t k l x y = ∅ := by
  unfold pc
  rcases prG_eq_or (rule Γ a b X res Rc s t k) x y with e | e <;> rw [e]
  · rw [rule_RR (hx := hx) (hy := hy)]
    obtain ⟨h1, h2⟩ := ruleRR_mem (Γ := Γ) (a := a) (b := b) (X := X) (s := s) (t := t) (k := k) x y
    apply pieceR_none
    · rcases h1 with h | h <;> rw [h] <;> assumption
    · rcases h2 with h | h <;> rw [h] <;> assumption
  · rw [rule_RR (hx := hy) (hy := hx)]
    obtain ⟨h1, h2⟩ := ruleRR_mem (Γ := Γ) (a := a) (b := b) (X := X) (s := s) (t := t) (k := k) y x
    apply pieceR_none
    · rcases h1 with h | h <;> rw [h] <;> assumption
    · rcases h2 with h | h <;> rw [h] <;> assumption

lemma pc_CC_recv (F : Fa (res := res) (s := s) (t := t) (k := k)) {x y l : Fin n}
    (hx : isRes res x) (hy : isRes res y) (h : pc Γ a b X res Rc s t k l x y ≠ ∅) :
    l = s ∨ l = par res x ∨ l = par res y := by
  rcases pc_CC (Γ := Γ) (X := X) (t := t) (k := k) (Rc := Rc) hx hy l with e | e <;>
    rw [e] at h <;> unfold ruleCC at h <;> split_ifs at h <;>
    rcases pieceR_ne_empty h with h' | h' <;> simp_all

lemma ruleRC_eq {x y : Fin n} (hxy : ¬ res x y) :
    ruleRC a b res s t k x y = if x = s ∨ x = t then ⟨a x y, b x y, x, k⟩ else ⟨a x y, b x y, x, s⟩ := by
  simp [ruleRC, hxy]

lemma pc_oth_self (F : Fa (res := res) (s := s) (t := t) (k := k)) {x y : Fin n}
    (hx : ¬ isRes res x) (hy : isRes res y) (hxy : ¬ res x y) :
    pc Γ a b X res Rc s t k x x y = a x y := by
  rw [pc_oth hx hy hxy, ruleRC_eq hxy]
  split_ifs with h
  · rcases h with rfl | rfl
    · exact pieceR_left F.sk
    · exact pieceR_left F.tk
  · push Not at h; exact pieceR_left h.1

lemma far (F : Fa (res := res) (s := s) (t := t) (k := k)) {l x y : Fin n} (hlx : l ≠ x)
    (hly : l ≠ y) (hls : l ≠ s) (h : pc Γ a b X res Rc s t k l x y ≠ ∅) :
    (¬ isRes res x ∧ isRes res y ∧ ¬ res x y ∧ (x = s ∨ x = t) ∧ l = k ∧
        pc Γ a b X res Rc s t k l x y = b x y) ∨
    (¬ isRes res y ∧ isRes res x ∧ ¬ res y x ∧ (y = s ∨ y = t) ∧ l = k ∧
        pc Γ a b X res Rc s t k l x y = b y x) ∨
    (isRes res x ∧ isRes res y ∧ par res x = par res y ∧ l = par res x) ∨
    (isRes res x ∧ isRes res y ∧ par res x ≠ par res y ∧ l = par res y ∧ (Rc y x ∨ ¬ Rc x y) ∧
        (pc Γ a b X res Rc s t k l x y = b x y ∨ pc Γ a b X res Rc s t k l x y = b y x)) ∨
    (isRes res x ∧ isRes res y ∧ par res x ≠ par res y ∧ l = par res x ∧ (Rc x y ∨ ¬ Rc y x) ∧
        (pc Γ a b X res Rc s t k l x y = b x y ∨ pc Γ a b X res Rc s t k l x y = b y x)) := by
  have hRC : ∀ p q, ¬ isRes res p → isRes res q → l ≠ p → l ≠ q →
      pc Γ a b X res Rc s t k l p q ≠ ∅ →
      ¬ res p q ∧ (p = s ∨ p = t) ∧ l = k ∧ pc Γ a b X res Rc s t k l p q = b p q := by
    intro p q hp hq hlp hlq hne
    by_cases hpq : res p q
    · exact absurd (by rw [pc_kid hp hpq]; exact pieceR_other hlq hlp) hne
    · rw [pc_oth hp hq hpq, ruleRC_eq hpq] at hne ⊢
      split_ifs at hne ⊢ with hst
      · have hl : l = k := by
          by_contra hlk; exact hne (pieceR_other hlp hlk)
        subst hl
        exact ⟨hpq, hst, rfl, pieceR_right (fun e => hlp e.symm)⟩
      · exact absurd (pieceR_other hlp hls) hne
  by_cases hx : isRes res x
  · by_cases hy : isRes res y
    · -- both resented
      rcases pc_CC (Γ := Γ) (X := X) (t := t) (k := k) (Rc := Rc) hx hy l with e | e <;>
        rw [e] at h ⊢ <;> unfold ruleCC at h ⊢
      · split_ifs at h ⊢ with h1 h2
        · right; right; left
          refine ⟨hx, hy, h1, ?_⟩
          by_contra hl; exact h (pieceR_other hl hls)
        · right; right; right; right
          have hl : l = par res x := by by_contra hl; exact h (pieceR_other hls hl)
          subst hl
          exact ⟨hx, hy, h1, rfl, Or.inl h2, Or.inl (pieceR_right (fun e => hls e.symm))⟩
        · right; right; right; left
          have hl : l = par res y := by by_contra hl; exact h (pieceR_other hls hl)
          subst hl
          exact ⟨hx, hy, h1, rfl, Or.inr h2, Or.inl (pieceR_right (fun e => hls e.symm))⟩
      · split_ifs at h ⊢ with h1 h2
        · right; right; left
          refine ⟨hx, hy, h1.symm, ?_⟩
          have : l = par res y := by by_contra hl; exact h (pieceR_other hl hls)
          rw [this, h1]
        · right; right; right; left
          have hl : l = par res y := by by_contra hl; exact h (pieceR_other hls hl)
          subst hl
          exact ⟨hx, hy, fun e => h1 e.symm, rfl, Or.inl h2,
            Or.inr (pieceR_right (fun e => hls e.symm))⟩
        · right; right; right; right
          have hl : l = par res x := by by_contra hl; exact h (pieceR_other hls hl)
          subst hl
          exact ⟨hx, hy, fun e => h1 e.symm, rfl, Or.inr h2,
            Or.inr (pieceR_right (fun e => hls e.symm))⟩
    · -- x resented, y root
      rw [pc_comm (l := l) (x := x) (y := y) (h := ne_of_root hy hx)] at h ⊢
      obtain ⟨h1, h2, h3, h4⟩ := hRC y x hy hx hly hlx h
      right; left
      exact ⟨hy, hx, h1, h2, h3, h4⟩
  · by_cases hy : isRes res y
    · obtain ⟨h1, h2, h3, h4⟩ := hRC x y hx hy hlx hly h
      left; exact ⟨hx, hy, h1, h2, h3, h4⟩
    · exact absurd (pc_roots_none hx hy hlx hly) h

lemma pc_res_sub (F : Fa (res := res) (s := s) (t := t) (k := k))
    (huniq : ∀ p p' q, res p q → res p' q → p = p') {q : Fin n} (hq : isRes res q)
    (x y : Fin n) : pc Γ a b X res Rc s t k q x y ⊆ a q (par res q) := by
  by_cases hne : pc Γ a b X res Rc s t k q x y = ∅
  · rw [hne]; exact Finset.empty_subset _
  have hqs : q ≠ s := ne_of_root F.sR hq
  have hqk : q ≠ k := ne_of_root F.kR hq
  have hpar : ∀ z, isRes res z → q ≠ par res z := fun z hz => ne_of_root (F.root _ _ (par_spec res hz)) hq
  have key : ∀ z, ¬ isRes res z → pc Γ a b X res Rc s t k q z q ≠ ∅ →
      pc Γ a b X res Rc s t k q z q ⊆ a q (par res q) := by
    intro z hz hne'
    have hzq : q ≠ z := ne_of_root hz hq
    by_cases hzr : res z q
    · rw [pc_kid hz hzr, pieceR_left hzq, huniq _ _ _ hzr (par_spec res hq)]
    · exfalso
      rw [pc_oth hz hq hzr, ruleRC_eq hzr] at hne'
      split_ifs at hne'
      · exact hne' (pieceR_other hzq hqk)
      · exact hne' (pieceR_other hzq hqs)
  by_cases hqx : q = x
  · subst hqx
    by_cases hy : isRes res y
    · exfalso
      rcases pc_CC_recv F hq hy hne with h | h | h
      · exact hqs h
      · exact hpar q hq h
      · exact hpar y hy h
    · rw [pc_comm (l := q) (x := q) (y := y) (h := fun e => hy (e ▸ hq))] at hne ⊢
      exact key y hy hne
  by_cases hqy : q = y
  · subst hqy
    by_cases hx : isRes res x
    · exfalso
      rcases pc_CC_recv F hx hq hne with h | h | h
      · exact hqs h
      · exact hpar x hx h
      · exact hpar q hq h
    · exact key x hx hne
  · exfalso
    rcases far F hqx hqy hqs hne with h | h | h | h | h
    · exact hqk h.2.2.2.2.1
    · exact hqk h.2.2.2.2.1
    · exact hpar x h.1 h.2.2.2
    · exact hpar y h.2.1 h.2.2.2.1
    · exact hpar x h.1 h.2.2.2.1

end Far

end EFXMultigraph.GC2

namespace EFXMultigraph.GC2

open EFXMultigraph

variable {n m : ℕ}

section Sem

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m)

noncomputable def RcR (x y : Fin n) : Prop :=
  I.v y (Dset U X y ∪ U.a y (par (Resents U X) x)) ≤ I.v y (X y)

structure G1H (s t k : Fin n) : Prop where
  hH : IsHeightOne U X
  st : s ≠ t
  sk : s ≠ k
  tk : t ≠ k
  sp : IsSupportPair U X s t
  sL : ∀ y, ¬ Resents U X s y
  tL : ∀ y, ¬ Resents U X t y
  kR : ¬ IsResented U X k
  kt : Possesses I.graph X k t (U.a k t) → U.a k t = U.b t k
  h5 : ∀ j, Possesses I.graph X k j (U.a k j) → U.a k j ≠ U.b j k →
    I.v j ((Aset U X j \ I.graph.Eij j k) ∪ U.a k j) ≤ I.v j (X j)
  nA : ¬ CondA U X
  dp : ∀ p q, Resents U X p q → I.v q (U.b q p ∪ Aset U X q) ≤ I.v q (X q)

noncomputable def Xd (s t k : Fin n) : Alloc n m :=
  dump I.graph U.a U.b X (Resents U X) (RcR U X) s t k

noncomputable def P (s t k l x y : Fin n) : Finset (Fin m) :=
  pc I.graph U.a U.b X (Resents U X) (RcR U X) s t k l x y

variable {U X} {s t k : Fin n}

lemma G1H.fa (H : G1H U X s t k) : Fa (res := Resents U X) (s := s) (t := t) (k := k) where
  st := H.st
  sk := H.sk
  tk := H.tk
  sR := H.sp.2.1
  tR := H.sp.2.2.1
  kR := H.kR
  sL := H.sL
  tL := H.tL
  root := by rintro p q hpq ⟨r, hr⟩; exact H.hH.2 r p q hr hpq
  irr := fun p q h => h.1

lemma G1H.basic (H : G1H U X s t k) : IsBasic U X := H.hH.1

lemma G1H.unit (H : G1H U X s t k) : ∀ i j, i ≠ j → X i ∩ I.graph.Eij i j = U.a i j ∨
    X i ∩ I.graph.Eij i j = U.b j i ∨ X i ∩ I.graph.Eij i j = ∅ := by
  intro i j hij
  exact (H.basic.2.1 i).1 j (fun e => hij e.symm)

lemma G1H.alloc (H : G1H U X s t k) : IsAllocation X := H.basic.1.1

lemma G1H.uniq (hI : I.Cancelable) (H : G1H U X s t k) :
    ∀ p p' q, Resents U X p q → Resents U X p' q → p = p' :=
  fun p p' q h1 h2 => observation_2_12 I hI U X H.basic q p p' h1 h2

lemma a_sub (i j : Fin n) : U.a i j ⊆ I.graph.Eij i j := by
  rw [← U.cover]; exact Finset.subset_union_left

lemma b_sub (i j : Fin n) : U.b i j ⊆ I.graph.Eij i j := by
  rw [← U.cover]; exact Finset.subset_union_right

lemma a_self (i : Fin n) : U.a i i = ∅ := by
  have := a_sub (U := U) i i; rw [Eij_self] at this; exact Finset.subset_empty.1 this

lemma b_self (i : Fin n) : U.b i i = ∅ := by
  have := b_sub (U := U) i i; rw [Eij_self] at this; exact Finset.subset_empty.1 this

lemma sdiff_eq_of_part {E A B Y : Finset (Fin m)} (hcov : A ∪ B = E) (hd : Disjoint A B)
    (hY : Y ∩ E = A) : E \ Y = B := by
  ext g
  constructor
  · rintro hg
    obtain ⟨hE, hnY⟩ := Finset.mem_sdiff.mp hg
    rw [← hcov] at hE
    rcases Finset.mem_union.mp hE with h | h
    · exfalso; rw [← hY] at h; exact hnY (Finset.mem_inter.mp h).1
    · exact h
  · intro hg
    have hE : g ∈ E := hcov ▸ Finset.mem_union_right _ hg
    refine Finset.mem_sdiff.mpr ⟨hE, fun hgY => ?_⟩
    have : g ∈ A := hY ▸ Finset.mem_inter.mpr ⟨hgY, hE⟩
    exact Finset.disjoint_left.mp hd this hg

lemma pieceR_of_ra {Q : PA n m} {l : Fin n} (h : Q.ra = l) (hne : Q.ra ≠ Q.rb) :
    pieceR Q l = Q.A := by subst h; exact pieceR_ra hne

lemma pieceR_of_rb {Q : PA n m} {l : Fin n} (h : Q.rb = l) (hne : Q.ra ≠ Q.rb) :
    pieceR Q l = Q.B := by subst h; exact pieceR_rb hne

lemma P_inter (l i j : Fin n) : Xd U X s t k l ∩ I.graph.Eij i j = P U X s t k l i j :=
  dump_inter_Eij I.graph U.a U.b _ (rule_AB I.graph U.a U.b X _ _ s t k) U.cover l i j

lemma P_sub (l i j : Fin n) : P U X s t k l i j ⊆ I.graph.Eij i j :=
  pc_sub I.graph U.a U.b _ (rule_AB I.graph U.a U.b X _ _ s t k) U.cover l i j

lemma P_sub_X (l i j : Fin n) : P U X s t k l i j ⊆ Xd U X s t k l :=
  pc_sub_dump I.graph U.a U.b _ (rule_AB I.graph U.a U.b X _ _ s t k) U.cover l i j

lemma P_self (l i : Fin n) : P U X s t k l i i = ∅ :=
  pc_self I.graph U.a U.b _ (rule_AB I.graph U.a U.b X _ _ s t k) U.cover l i

lemma P_comm (l x y : Fin n) (h : x ≠ y) : P U X s t k l x y = P U X s t k l y x :=
  pc_comm I.graph U.a U.b X _ _ s t k l x y h

lemma P_AB (x y : Fin n) :
    ((prG (rule I.graph U.a U.b X (Resents U X) (RcR U X) s t k) x y).A = U.a x y ∧
      (prG (rule I.graph U.a U.b X (Resents U X) (RcR U X) s t k) x y).B = U.b x y) ∨
    ((prG (rule I.graph U.a U.b X (Resents U X) (RcR U X) s t k) x y).A = U.a y x ∧
      (prG (rule I.graph U.a U.b X (Resents U X) (RcR U X) s t k) x y).B = U.b y x) :=
  prG_AB U.a U.b _ (rule_AB I.graph U.a U.b X _ _ s t k) x y

lemma P_ne (H : G1H U X s t k) {x y : Fin n} (hxy : x ≠ y) :
    (prG (rule I.graph U.a U.b X (Resents U X) (RcR U X) s t k) x y).ra ≠
      (prG (rule I.graph U.a U.b X (Resents U X) (RcR U X) s t k) x y).rb := by
  rcases prG_eq_or (rule I.graph U.a U.b X (Resents U X) (RcR U X) s t k) x y with e | e <;> rw [e]
  · exact rule_ne H.fa hxy
  · exact rule_ne H.fa (fun h => hxy h.symm)

lemma P_cases (H : G1H U X s t k) (l i j : Fin n) (hij : i ≠ j) :
    P U X s t k l i j = ∅ ∨ P U X s t k l i j = U.a i j ∨ P U X s t k l i j = U.b i j ∨
      P U X s t k l i j = U.a j i ∨ P U X s t k l i j = U.b j i := by
  unfold P pc
  rcases pieceR_cases (P_ne H hij) l with h | h | h <;> rw [h]
  · exact Or.inl rfl
  · rcases P_AB (U := U) (X := X) (s := s) (t := t) (k := k) i j with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · rcases P_AB (U := U) (X := X) (s := s) (t := t) (k := k) i j with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1]
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

lemma Xs_eq (H : G1H U X s t k) : X s = U.a s t ∨ X s = U.b t s := H.sp.2.2.2

lemma P_s_st (H : G1H U X s t k) : P U X s t k s s t = X s := by
  unfold P
  rw [pc_st H.fa]
  unfold ST
  split_ifs with h
  · rw [pieceR_left H.st, h]
  · rw [pieceR_right (fun e => H.st e.symm)]
    rcases Xs_eq H with h' | h'
    · exact absurd h' h
    · exact h'.symm

lemma P_t_st (H : G1H U X s t k) : P U X s t k t s t = I.graph.Eij s t \ X s := by
  unfold P
  rw [pc_st H.fa]
  unfold ST
  split_ifs with h
  · rw [pieceR_right H.st]
    symm
    exact sdiff_eq_of_part (U.cover s t) (U.disjoint s t)
      (by rw [h]; exact Finset.inter_eq_left.2 (a_sub s t))
  · rw [pieceR_left (fun e => H.st e.symm)]
    have hb : X s = U.b t s := (Xs_eq H).resolve_left h
    symm
    rw [Eij_comm]
    exact sdiff_eq_of_part (by rw [Finset.union_comm]; exact U.cover t s) (U.disjoint t s).symm
      (by rw [hb]; exact Finset.inter_eq_left.2 (b_sub t s))

lemma Xs_sub (H : G1H U X s t k) : X s ⊆ I.graph.Eij s t := by
  rcases Xs_eq H with h | h <;> rw [h]
  · exact a_sub s t
  · rw [Eij_comm]; exact b_sub t s

lemma P_sy (H : G1H U X s t k) {y : Fin n} (hy : ¬ IsResented U X y) (hys : y ≠ s) (hyt : y ≠ t)
    (l : Fin n) : P U X s t k l s y = pieceR ⟨U.a y s, U.b y s, y, s⟩ l :=
  pc_sy H.fa hy hys hyt l

lemma P_ky (H : G1H U X s t k) {y : Fin n} (hy : ¬ IsResented U X y) (hys : y ≠ s) (hyk : y ≠ k)
    (l : Fin n) : P U X s t k l k y = pieceR (KD I.graph U.a U.b X k y) l :=
  pc_ky H.fa hy hys hyk l

lemma keep3 (H : G1H U X s t k) {p q : Fin n} (hp : ¬ IsResented U X p) (hqp : q ≠ p)
    (hnr : ¬ Resents U X p q) :
    X p ∩ I.graph.Eij p q ⊆ P U X s t k p p q ∨ P U X s t k p p q = U.a p q := by
  have F := H.fa
  by_cases hq : IsResented U X q
  · right; exact pc_oth_self F hp hq hnr
  have hpq : p ≠ q := fun e => hqp e.symm
  by_cases hps : p = s
  · subst hps
    left
    by_cases hqt : q = t
    · subst hqt; rw [P_s_st H]; exact Finset.inter_subset_left
    · have : X p ∩ I.graph.Eij p q = ∅ := by
        apply Finset.disjoint_iff_inter_eq_empty.1
        exact (Eij_disj I.graph (fun e => hqt e.symm)).mono_left (Xs_sub H)
      rw [this]; exact Finset.empty_subset _
  by_cases hqs : q = s
  · subst hqs
    by_cases hpt : p = t
    · subst hpt
      left
      rw [P_comm _ _ _ hpq, P_t_st H]
      intro g hg
      rw [Finset.mem_inter] at hg
      refine Finset.mem_sdiff.2 ⟨by rw [Eij_comm]; exact hg.2, fun hgs => ?_⟩
      exact Finset.disjoint_left.1 (H.alloc hps) hg.1 hgs
    · right
      rw [P_comm _ _ _ hpq, P_sy H hp hps hpt, pieceR_left hps]
  by_cases hpk : p = k
  · subst hpk
    rw [P_ky H hq hqs hqp]
    unfold KD
    split_ifs with h
    · right; exact pieceR_left hpq
    · left
      rw [pieceR_right hqp]
      rcases H.unit p q hpq with h' | h' | h'
      · exact absurd h' h
      · rw [h']
      · rw [h']; exact Finset.empty_subset _
  by_cases hqk : q = k
  · subst hqk
    rw [P_comm _ _ _ hpq, P_ky H hp hps hpk]
    unfold KD
    split_ifs with h
    · left
      rw [pieceR_right hqp]
      intro g hg
      rw [Finset.mem_inter] at hg
      have hgE : g ∈ U.a q p ∪ U.b q p := by rw [U.cover, Eij_comm]; exact hg.2
      rcases Finset.mem_union.1 hgE with h1 | h1
      · exfalso
        rw [← h] at h1
        exact Finset.disjoint_left.1 (H.alloc hqp) (Finset.mem_inter.1 h1).1 hg.1
      · exact h1
    · right; exact pieceR_left hpq
  left
  have hp' : ¬ isRes (Resents U X) p := hp
  have hq' : ¬ isRes (Resents U X) q := hq
  unfold P
  rcases pc_rr (Γ := I.graph) (a := U.a) (b := U.b) (X := X) (Rc := RcR U X) (t := t) hp' hq' hps hqs
    hpk hqk p with e | e <;> rw [e]
  · exact (ruleRR_keep hps hqs hpk hqk hpq H.unit (H.alloc hpq) U.cover).1
  · rw [Eij_comm]
    exact (ruleRR_keep hqs hps hqk hpk hqp H.unit (H.alloc hqp) U.cover).2

lemma Xd_res (hI : I.Cancelable) (H : G1H U X s t k) {q : Fin n} (hq : IsResented U X q) :
    Xd U X s t k q = X q := by
  have hq' : isRes (Resents U X) q := hq
  rw [H.basic.2.2.2 _ _ (par_spec _ hq')]
  apply Finset.Subset.antisymm
  · intro g hg
    unfold Xd dump dumpG at hg
    rw [Finset.mem_biUnion] at hg
    obtain ⟨⟨x, y⟩, hxy, h⟩ := hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    have hpr : prG (rule I.graph U.a U.b X (Resents U X) (RcR U X) s t k) x y =
        rule I.graph U.a U.b X (Resents U X) (RcR U X) s t k x y := by unfold prG; simp [hxy]
    rw [← hpr] at h
    exact pc_res_sub H.fa (H.uniq hI) hq' x y h
  · have hroot := H.fa.root _ _ (par_spec _ hq')
    have h : P U X s t k q (par (Resents U X) q) q = U.a q (par (Resents U X) q) := by
      unfold P
      rw [pc_kid hroot (par_spec _ hq'), pieceR_left (ne_of_root hroot hq')]
    rw [← h]; exact P_sub_X _ _ _

theorem dumpStructure (hI : I.Cancelable) (H : G1H U X s t k) :
    DumpingStructure U X (Xd U X s t k) {(s, t)} := by
  have F := H.fa
  refine ⟨dump_alloc I.graph U.a U.b _ (rule_AB I.graph U.a U.b X _ _ s t k) U.cover U.disjoint
      (fun x y h => rule_ne F h),
    dump_complete I.graph U.a U.b _ (rule_AB I.graph U.a U.b X _ _ s t k) U.cover, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro st hst; simp only [Finset.mem_singleton] at hst; subst hst; exact H.sp
  · -- clause 1
    intro p r hpr hp hr
    refine ⟨_, _, P_AB (U := U) (X := X) (s := s) (t := t) (k := k) p r, ?_⟩
    unfold Holds
    rw [P_inter, P_inter, P_comm r r p (fun e => hpr e.symm)]
    unfold P pc
    have hne := P_ne H hpr
    rcases pc_roots_recv (Γ := I.graph) (a := U.a) (b := U.b) (X := X) (Rc := RcR U X) (s := s)
      (t := t) (k := k) hp hr hpr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨pieceR_of_ra h1 hne, pieceR_of_rb h2 hne⟩
    · right; exact ⟨pieceR_of_rb h2 hne, pieceR_of_ra h1 hne⟩
  · -- clause 2
    intro st hst; simp only [Finset.mem_singleton] at hst; subst hst
    refine ⟨?_, ?_, ?_⟩
    · unfold Holds; rw [P_inter, P_comm t t s (fun e => H.st e.symm), P_t_st H]
    · have hXs : X s ∩ I.graph.E t = X s := by
        apply Finset.inter_eq_left.2
        exact (Xs_sub H).trans (by rw [Eij_comm]; exact Eij_sub_E _ t s)
      show dumpG (rule I.graph U.a U.b X (Resents U X) (RcR U X) s t k) s ∩ I.graph.E t =
        X s ∩ I.graph.E t
      rw [hXs, dump_inter_E I.graph U.a U.b _ (rule_AB I.graph U.a U.b X _ _ s t k) U.cover]
      apply Finset.Subset.antisymm
      · intro g hg
        rw [Finset.mem_biUnion] at hg
        obtain ⟨w, -, hw⟩ := hg
        by_cases hws : w = s
        · rw [hws] at hw
          have e : P U X s t k s t s = X s := by
            rw [P_comm _ _ _ (fun e => H.st e.symm), P_s_st H]
          unfold P pc at e; rw [e] at hw; exact hw
        · exfalso
          have hne : pc I.graph U.a U.b X (Resents U X) (RcR U X) s t k s t w ≠ ∅ :=
            Finset.ne_empty_of_mem hw
          by_cases hwr : IsResented U X w
          · rw [pc_oth F.tR hwr (H.tL w), ruleRC_eq (H.tL w), if_pos (Or.inr rfl)] at hne
            exact hne (pieceR_other H.st H.sk)
          · exact hne (pc_roots_none F.tR hwr H.st (fun e => hws e.symm))
      · intro g hg
        rw [Finset.mem_biUnion]
        refine ⟨s, Finset.mem_univ _, ?_⟩
        have e : P U X s t k s t s = X s := by
          rw [P_comm _ _ _ (fun e => H.st e.symm), P_s_st H]
        unfold P pc at e; rw [e]; exact hg
    · intro p hp hps hpt
      unfold Holds
      rw [P_inter, P_inter, P_comm p p s hps, P_sy H hp hps hpt, P_sy H hp hps hpt,
        pieceR_left hps, pieceR_right hps]
      exact ⟨rfl, rfl⟩
  · -- clause 3
    intro p hp
    refine ⟨?_, ?_, ?_⟩
    · intro q hsub
      by_cases hqp : q = p
      · subst hqp; rw [a_self]; exact Finset.empty_subset _
      by_cases hr : Resents U X p q
      · exfalso; exact absurd hr.2 (not_lt.2 (I.mono p _ _ hsub))
      rcases keep3 H hp hqp hr with h | h
      · exact (Finset.subset_inter hsub (a_sub p q)).trans (h.trans (P_sub_X _ _ _))
      · rw [← h]; exact P_sub_X _ _ _
    · intro q hsub
      by_cases hqp : q = p
      · subst hqp; left; rw [a_self]; exact Finset.empty_subset _
      by_cases hr : Resents U X p q
      · right
        have : P U X s t k p p q = U.b q p := by
          unfold P; rw [pc_kid hp hr, pieceR_right hqp]
        rw [← this]; exact P_sub_X _ _ _
      rcases keep3 H hp hqp hr with h | h
      · right
        have hb : U.b q p ⊆ I.graph.Eij p q := by rw [Eij_comm]; exact b_sub q p
        exact (Finset.subset_inter hsub hb).trans (h.trans (P_sub_X _ _ _))
      · left; rw [← h]; exact P_sub_X _ _ _
    · intro q hq
      refine ⟨fun hr => ?_, fun r hr hrp => ?_⟩
      · unfold Holds
        rw [P_inter]; unfold P
        rw [pc_kid hp hr, pieceR_right (ne_of_root hp hq)]
      · have hpq : ¬ Resents U X p q := fun h => hrp (H.uniq hI _ _ _ hr h)
        unfold Holds
        rw [P_inter]; unfold P
        exact pc_oth_self F hp hq hpq
  · -- clause 4
    intro i j hij
    refine ⟨_, _, P_AB (U := U) (X := X) (s := s) (t := t) (k := k) i j, fun l => ?_⟩
    rw [P_inter]; unfold P pc
    exact pieceR_cases (P_ne H hij) l
  · intro g hg l hl hres
    rw [Xd_res hI H hres] at hl
    exact hg (by unfold allocated; exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, hl⟩)
  · intro q hq; exact Xd_res hI H hq

theorem dumpProps (H : G1H U X s t k) : DumpingProperties U X :=
  ⟨H.hH, fun p q h => ⟨H.basic.2.2.2 p q h, H.dp p q h⟩⟩

end Sem

end EFXMultigraph.GC2

namespace EFXMultigraph.GC2

open EFXMultigraph

variable {n m : ℕ}

section V

variable {I : MultigraphInstance n m} {U : UnitBundles I} {X : Alloc n m} {s t k : Fin n}

lemma vle_a (i j : Fin n) (B : Finset (Fin m))
    (hB : B = U.a i j ∨ B = U.b i j ∨ B = U.a j i ∨ B = U.b j i ∨ B = ∅) :
    I.v i B ≤ I.v i (U.a i j) := by
  rcases hB with rfl | rfl | rfl | rfl | rfl
  · exact le_refl _
  · exact U.a_ge_b i j
  · exact (le_max_left _ _).trans (U.balanced i j).1
  · exact (le_max_right _ _).trans (U.balanced i j).1
  · exact I.mono i _ _ (Finset.empty_subset _)

lemma vle_b (i j : Fin n) (B : Finset (Fin m)) (hB : B = U.b i j ∨ B = U.b j i ∨ B = ∅) :
    I.v i B ≤ I.v i (U.b j i) := by
  rcases hB with rfl | rfl | rfl
  · exact (U.balanced i j).2.trans (min_le_right _ _)
  · exact le_refl _
  · exact I.mono i _ _ (Finset.empty_subset _)

lemma v_empty_le (i : Fin n) (S : Finset (Fin m)) : I.v i ∅ ≤ I.v i S :=
  I.mono i _ _ (Finset.empty_subset _)

lemma block (hI : I.Cancelable) (i : Fin n) (J : Finset (Fin n)) (E S T : Fin n → Finset (Fin m))
    (hS : ∀ j ∈ J, S j ⊆ E j) (hT : ∀ j ∈ J, T j ⊆ E j)
    (hE : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → Disjoint (E j) (E j'))
    (hle : ∀ j ∈ J, I.v i (S j) ≤ I.v i (T j)) :
    I.v i (J.biUnion S) ≤ I.v i (J.biUnion T) := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert j J hj ih =>
    rw [Finset.biUnion_insert, Finset.biUnion_insert]
    have ih' := ih (fun x hx => hS x (Finset.mem_insert_of_mem hx))
      (fun x hx => hT x (Finset.mem_insert_of_mem hx))
      (fun x hx y hy h => hE x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) h)
      (fun x hx => hle x (Finset.mem_insert_of_mem hx))
    apply observation_2_1 I.toFairDivisionInstance i (hI i) _ _ _ _
      (hle j (Finset.mem_insert_self _ _)) ih'
    have h1 : S j ∪ T j ⊆ E j :=
      Finset.union_subset (hS j (Finset.mem_insert_self _ _)) (hT j (Finset.mem_insert_self _ _))
    have h2 : J.biUnion S ∪ J.biUnion T ⊆ J.biUnion E := by
      apply Finset.union_subset
      · intro g hg; rw [Finset.mem_biUnion] at hg ⊢; obtain ⟨x, hx, hg⟩ := hg
        exact ⟨x, hx, (hS x (Finset.mem_insert_of_mem hx)) hg⟩
      · intro g hg; rw [Finset.mem_biUnion] at hg ⊢; obtain ⟨x, hx, hg⟩ := hg
        exact ⟨x, hx, (hT x (Finset.mem_insert_of_mem hx)) hg⟩
    have h3 : Disjoint (E j) (J.biUnion E) := by
      rw [Finset.disjoint_biUnion_right]
      intro x hx
      exact hE j (Finset.mem_insert_self _ _) x (Finset.mem_insert_of_mem hx)
        (fun e => hj (e ▸ hx))
    exact (h3.mono h1 h2)

lemma envy_bound (hI : I.Cancelable) {i p : Fin n} (T : Fin n → Finset (Fin m))
    (Z : Finset (Fin m)) (hT : ∀ j, T j ⊆ I.graph.Eij i j) (hTZ : ∀ j, T j ⊆ Z)
    (hle : ∀ j, I.v i (P U X s t k p i j) ≤ I.v i (T j)) :
    I.v i (Xd U X s t k p) ≤ I.v i Z := by
  rw [I.supported i]
  have hE : Xd U X s t k p ∩ I.graph.E i =
      (Finset.univ : Finset (Fin n)).biUnion (fun j => P U X s t k p i j) :=
    dump_inter_E I.graph U.a U.b _ (rule_AB I.graph U.a U.b X _ _ s t k) U.cover p i
  rw [hE]
  refine le_trans (block hI i Finset.univ (fun j => I.graph.Eij i j) _ T
    (fun j _ => P_sub _ _ _) (fun j _ => hT j) ?_ (fun j _ => hle j)) ?_
  · intro j _ j' _ h; exact Eij_disj I.graph h
  · apply I.mono; intro g hg; rw [Finset.mem_biUnion] at hg
    obtain ⟨j, -, hj⟩ := hg; exact hTZ j hj

lemma P_le_a (H : G1H U X s t k) (l i j : Fin n) :
    I.v i (P U X s t k l i j) ≤ I.v i (U.a i j) := by
  by_cases hij : i = j
  · subst hij; rw [P_self]; exact v_empty_le _ _
  exact vle_a i j _ (by rcases P_cases H l i j hij with h | h | h | h | h <;> simp [h])

lemma Aset_inter (X : Alloc n m) (r j : Fin n) (hj : j ≠ r) :
    Aset U X r ∩ I.graph.Eij r j =
      if X r ∩ I.graph.Eij r j = ∅ then
        (if X j ∩ I.graph.Eij r j = ∅ then U.a r j else I.graph.Eij r j \ X j) else ∅ := by
  ext g
  constructor
  · intro hg
    obtain ⟨hA, hE⟩ := Finset.mem_inter.mp hg
    simp only [Aset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and] at hA
    rcases hA with ⟨j', ⟨-, h1, h2⟩, hga⟩ | ⟨j', ⟨-, h1, h2⟩, hga⟩
    · have hgE' : g ∈ I.graph.Eij r j' := a_sub r j' hga
      have : j' = j := by
        by_contra hne; exact Finset.disjoint_left.mp (Eij_disj I.graph hne) hgE' hE
      subst this
      simp [h1, h2, hga]
    · have hgE' : g ∈ I.graph.Eij r j' := (Finset.mem_sdiff.mp hga).1
      have : j' = j := by
        by_contra hne; exact Finset.disjoint_left.mp (Eij_disj I.graph hne) hgE' hE
      subst this
      rw [if_pos h1, if_neg (Finset.nonempty_iff_ne_empty.mp h2)]
      exact hga
  · intro hg
    split_ifs at hg with h1 h2
    · refine Finset.mem_inter.mpr ⟨?_, a_sub r j hg⟩
      simp only [Aset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact Or.inl ⟨j, ⟨hj, h1, h2⟩, hg⟩
    · refine Finset.mem_inter.mpr ⟨?_, (Finset.mem_sdiff.mp hg).1⟩
      simp only [Aset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact Or.inr ⟨j, ⟨hj, h1, Finset.nonempty_iff_ne_empty.mpr h2⟩, hg⟩
    · simp at hg

lemma Aset_sub_E (X : Alloc n m) (r : Fin n) : Aset U X r ⊆ I.graph.E r := by
  intro g hg
  simp only [Aset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and] at hg
  rcases hg with ⟨j, -, hga⟩ | ⟨j, -, hga⟩
  · exact Eij_sub_E _ r j (a_sub r j hga)
  · exact Eij_sub_E _ r j (Finset.mem_sdiff.mp hga).1

lemma Xres (H : G1H U X s t k) {q : Fin n} (hq : IsResented U X q) :
    X q = U.a q (par (Resents U X) q) :=
  H.basic.2.2.2 _ _ (par_spec _ hq)

lemma par_root (H : G1H U X s t k) {q : Fin n} (hq : IsResented U X q) :
    ¬ IsResented U X (par (Resents U X) q) :=
  H.fa.root _ _ (par_spec _ hq)

lemma Xres_inter (H : G1H U X s t k) {q w : Fin n} (hq : IsResented U X q)
    (hw : w ≠ par (Resents U X) q) : X q ∩ I.graph.Eij q w = ∅ := by
  rw [Xres H hq]
  apply Finset.disjoint_iff_inter_eq_empty.1
  exact (Eij_disj I.graph (fun e => hw e.symm)).mono_left (a_sub _ _)

lemma far_P (H : G1H U X s t k) {l x y : Fin n} (hlx : l ≠ x) (hly : l ≠ y) (hls : l ≠ s)
    (h : P U X s t k l x y ≠ ∅) :
    (¬ IsResented U X x ∧ IsResented U X y ∧ ¬ Resents U X x y ∧ (x = s ∨ x = t) ∧ l = k ∧
        P U X s t k l x y = U.b x y) ∨
    (¬ IsResented U X y ∧ IsResented U X x ∧ ¬ Resents U X y x ∧ (y = s ∨ y = t) ∧ l = k ∧
        P U X s t k l x y = U.b y x) ∨
    (IsResented U X x ∧ IsResented U X y ∧ par (Resents U X) x = par (Resents U X) y ∧
        l = par (Resents U X) x) ∨
    (IsResented U X x ∧ IsResented U X y ∧ par (Resents U X) x ≠ par (Resents U X) y ∧
        l = par (Resents U X) y ∧ (RcR U X y x ∨ ¬ RcR U X x y) ∧
        (P U X s t k l x y = U.b x y ∨ P U X s t k l x y = U.b y x)) ∨
    (IsResented U X x ∧ IsResented U X y ∧ par (Resents U X) x ≠ par (Resents U X) y ∧
        l = par (Resents U X) x ∧ (RcR U X x y ∨ ¬ RcR U X y x) ∧
        (P U X s t k l x y = U.b x y ∨ P U X s t k l x y = U.b y x)) :=
  far H.fa hlx hly hls h

lemma far_t (H : G1H U X s t k) {x y : Fin n} (htx : t ≠ x) (hty : t ≠ y) :
    P U X s t k t x y = ∅ := by
  by_contra h
  rcases far_P H htx hty (fun e => H.st e.symm) h with h | h | h | h | h
  · exact H.tk h.2.2.2.2.1
  · exact H.tk h.2.2.2.2.1
  · exact H.tL x (h.2.2.2 ▸ par_spec _ h.1)
  · exact H.tL y (h.2.2.2.1 ▸ par_spec _ h.2.1)
  · exact H.tL x (h.2.2.2.1 ▸ par_spec _ h.1)

lemma far_root (H : G1H U X s t k) {l x y : Fin n} (hls : l ≠ s) (hlk : l ≠ k) (hlx : l ≠ x)
    (hly : l ≠ y) (hx : ¬ IsResented U X x) : P U X s t k l x y = ∅ := by
  by_contra h
  rcases far_P H hlx hly hls h with h | h | h | h | h
  · exact hlk h.2.2.2.2.1
  · exact hlk h.2.2.2.2.1
  · exact hx h.1
  · exact hx h.1
  · exact hx h.1

lemma far_k_root (H : G1H U X s t k) {i w : Fin n} (hi : ¬ IsResented U X i) (his : i ≠ s)
    (hit : i ≠ t) (hki : k ≠ i) (hkw : k ≠ w) : P U X s t k k i w = ∅ := by
  by_contra h
  rcases far_P H hki hkw (fun e => H.sk e.symm) h with h | h | h | h | h
  · rcases h.2.2.2.1 with e | e
    · exact his e
    · exact hit e
  · exact hi h.2.1
  · exact hi h.1
  · exact hi h.1
  · exact hi h.1

lemma Xd_ge (hI : I.Cancelable) (H : G1H U X s t k) (p : Fin n) :
    I.v p (X p) ≤ I.v p (Xd U X s t k p) :=
  (lemma_5_4 I hI U X _ _ (dumpProps H) (dumpStructure hI H)).1 p

lemma noEnvy_simple (hI : I.Cancelable) (H : G1H U X s t k) {i j : Fin n}
    (hj : ¬ IsResented U X j) (hij : i ≠ j) (hfar : ∀ w, w ≠ j → P U X s t k j i w = ∅) :
    I.v i (Xd U X s t k j) ≤ I.v i (Xd U X s t k i) := by
  have hb : I.v i (U.a i j) ≤ I.v i (X i) := by
    by_contra hc; exact hj ⟨i, hij, lt_of_not_ge hc⟩
  refine le_trans ?_ (hb.trans (Xd_ge hI H i))
  refine envy_bound hI (fun w => if w = j then U.a i j else ∅) (U.a i j) ?_ ?_ ?_
  · intro w; split_ifs with h
    · subst h; exact a_sub _ _
    · exact Finset.empty_subset _
  · intro w; split_ifs
    · exact le_refl _
    · exact Finset.empty_subset _
  · intro w
    split_ifs with h
    · subst h; exact P_le_a H _ _ _
    · rw [hfar w h]

end V

end EFXMultigraph.GC2

namespace EFXMultigraph.GC2

open EFXMultigraph

variable {n m : ℕ}

section E

variable {I : MultigraphInstance n m} {U : UnitBundles I} {X : Alloc n m} {s t k : Fin n}

lemma mem_Dset {j i : Fin n} (hj : IsResented U X j) : U.b j i ⊆ Dset U X i := by
  intro g hg; unfold Dset; rw [Finset.mem_biUnion]
  exact ⟨j, by simp [resentedSet, hj], hg⟩

lemma rc_good (H : G1H U X s t k) {x y : Fin n} (hx : IsResented U X x) (hy : IsResented U X y)
    (hxy : x ≠ y) (hp : par (Resents U X) x ≠ par (Resents U X) y)
    (h : RcR U X y x ∨ ¬ RcR U X x y) :
    I.v x (Dset U X x ∪ U.a x (par (Resents U X) y)) ≤ I.v x (X x) := by
  rcases h with h | h
  · exact h
  · by_contra hc
    apply H.nA
    have h1 := par_root H hx
    have h2 := par_root H hy
    refine ⟨x, y, par (Resents U X) x, par (Resents U X) y, ?_, par_spec _ hx, par_spec _ hy,
      lt_of_not_ge h, lt_of_not_ge hc⟩
    have a1 : x ≠ par (Resents U X) x := ne_of_root h1 hx
    have a2 : x ≠ par (Resents U X) y := ne_of_root h2 hx
    have a3 : y ≠ par (Resents U X) x := ne_of_root h1 hy
    have a4 : y ≠ par (Resents U X) y := ne_of_root h2 hy
    simp [List.nodup_cons, hxy, a1, a2, a3, a4, hp]

lemma noEnvy_res_root (hI : I.Cancelable) (H : G1H U X s t k) {i p : Fin n}
    (hp : ¬ IsResented U X p) (hps : p ≠ s) (hpk : p ≠ k) (hi : IsResented U X i)
    (hpar : par (Resents U X) i ≠ p) :
    I.v i (Xd U X s t k p) ≤ I.v i (Xd U X s t k i) := by
  rw [Xd_res hI H hi]
  have hpi : p ≠ i := (ne_of_root hp hi).symm
  have hnr : ¬ Resents U X p i := fun h => hpar (H.uniq hI _ _ _ (par_spec _ hi) h)
  have hPpp : P U X s t k p i p = U.a p i := by
    rw [P_comm _ _ _ (fun e => hpi e.symm)]; unfold P; exact pc_oth_self H.fa hp hi hnr
  have hleaf : ∀ y, ¬ Resents U X i y := fun y h => H.hH.2 _ i y (par_spec _ hi) h
  have hb : I.v i (U.a i p) ≤ I.v i (X i) := by
    by_contra hc; exact hleaf p ⟨hpi.symm, lt_of_not_ge hc⟩
  have hpp : I.v i (U.a p i) ≤ I.v i (U.a i p) := vle_a i p _ (by simp)
  have key : ∀ w, w ≠ p → P U X s t k p i w ≠ ∅ →
      IsResented U X w ∧ (P U X s t k p i w = U.b i w ∨ P U X s t k p i w = U.b w i) ∧
        I.v i (Dset U X i ∪ U.a i p) ≤ I.v i (X i) := by
    intro w hwp hne
    have hwi : w ≠ i := by rintro rfl; exact hne (P_self _ _)
    rcases far_P H hpi (fun e => hwp e.symm) hps hne with h | h | h | h | h
    · exact absurd hi h.1
    · exact absurd h.2.2.2.2.1 hpk
    · exact absurd h.2.2.2.symm hpar
    · obtain ⟨-, hw, hpw, hl, hrc, hP⟩ := h
      refine ⟨hw, hP, ?_⟩
      have := rc_good H hi hw (fun e => hwi e.symm) hpw hrc
      rw [← hl] at this; exact this
    · exact absurd h.2.2.2.1.symm hpar
  by_cases hall : ∀ w, w ≠ p → P U X s t k p i w = ∅
  · refine le_trans ?_ hb
    refine envy_bound hI (fun w => if w = p then U.a i p else ∅) (U.a i p) ?_ ?_ ?_
    · intro w; split_ifs with h
      · subst h; exact a_sub _ _
      · exact Finset.empty_subset _
    · intro w; split_ifs
      · exact le_refl _
      · exact Finset.empty_subset _
    · intro w
      split_ifs with h
      · subst h; rw [hPpp]; exact hpp
      · rw [hall w h]
  · push Not at hall
    obtain ⟨w0, hw0, hne0⟩ := hall
    have hR := (key w0 hw0 (Finset.nonempty_iff_ne_empty.1 hne0)).2.2
    refine le_trans ?_ hR
    refine envy_bound hI (fun w => if w = p then U.a i p else Dset U X i ∩ I.graph.Eij i w)
      (Dset U X i ∪ U.a i p) ?_ ?_ ?_
    · intro w; split_ifs with h
      · subst h; exact a_sub _ _
      · exact Finset.inter_subset_right
    · intro w; split_ifs
      · exact Finset.subset_union_right
      · exact Finset.inter_subset_left.trans Finset.subset_union_left
    · intro w
      split_ifs with h
      · subst h; rw [hPpp]; exact hpp
      · by_cases hz : P U X s t k p i w = ∅
        · rw [hz]; exact v_empty_le _ _
        obtain ⟨hw, hP, -⟩ := key w h hz
        have hsub : U.b w i ⊆ Dset U X i ∩ I.graph.Eij i w :=
          Finset.subset_inter (mem_Dset hw) (by rw [Eij_comm]; exact b_sub w i)
        refine le_trans (vle_b i w _ ?_) (I.mono i _ _ hsub)
        rcases hP with e | e <;> rw [e] <;> simp

lemma bound_res_w (H : G1H U X s t k) {i w : Fin n} (hi : IsResented U X i)
    (hpar : par (Resents U X) i ≠ k) (hwk : w ≠ k) :
    I.v i (P U X s t k k i w) ≤ I.v i (Aset U X i ∩ I.graph.Eij i w) := by
  by_cases hwi : w = i
  · subst hwi; rw [P_self]; exact v_empty_le _ _
  by_cases hz : P U X s t k k i w = ∅
  · rw [hz]; exact v_empty_le _ _
  have hki : k ≠ i := (ne_of_root H.kR hi).symm
  have hroot := par_root H hi
  rcases far_P H hki (fun e => hwk e.symm) (fun e => H.sk e.symm) hz with h | h | h | h | h
  · exact absurd hi h.1
  · obtain ⟨hw, -, hwi', hst, -, hP⟩ := h
    rw [hP]
    have hwp : w ≠ par (Resents U X) i := fun e => hwi' (e ▸ par_spec _ hi)
    rw [Aset_inter X i w hwi, if_pos (Xres_inter H hi hwp)]
    split_ifs with h0
    · exact vle_a i w _ (by simp)
    · rcases hst with hs | ht
      · exfalso; apply h0
        rw [hs]
        apply Finset.disjoint_iff_inter_eq_empty.1
        refine (Eij_disj' I.graph ?_).mono_left (Xs_sub H)
        intro e
        rcases Sym2.eq_iff.1 e with ⟨e1, -⟩ | ⟨-, e2⟩
        · exact (ne_of_root H.sp.2.1 hi) e1.symm
        · exact (ne_of_root H.sp.2.2.1 hi) e2.symm
      · subst ht
        rcases H.unit w i (fun e => hwi e) with h1 | h1 | h1
        · have : I.graph.Eij i w \ X w = U.b w i := by
            rw [Eij_comm]; exact sdiff_eq_of_part (U.cover w i) (U.disjoint w i) h1
          rw [this]
        · have : I.graph.Eij i w \ X w = U.a i w := by
            rw [Eij_comm] at h1
            exact sdiff_eq_of_part (by rw [Finset.union_comm]; exact U.cover i w)
              (U.disjoint i w).symm h1
          rw [this]; exact vle_a i w _ (by simp)
        · rw [Eij_comm] at h0; exact absurd h1 h0
  · exact absurd h.2.2.2.symm hpar
  · obtain ⟨-, hw, -, -, -, hP⟩ := h
    have hwp : w ≠ par (Resents U X) i := ne_of_root hroot hw
    have hip : i ≠ par (Resents U X) w := ne_of_root (par_root H hw) hi
    have hXw : X w ∩ I.graph.Eij i w = ∅ := by
      rw [Eij_comm]; exact Xres_inter H hw hip
    rw [Aset_inter X i w hwi, if_pos (Xres_inter H hi hwp), if_pos hXw]
    exact vle_a i w _ (by rcases hP with e | e <;> rw [e] <;> simp)
  · exact absurd h.2.2.2.1.symm hpar

lemma coinc {k i : Fin n} (h : U.a k i = U.b i k) : U.b k i = U.a i k := by
  have h1 : I.graph.Eij k i \ U.a k i = U.b k i :=
    sdiff_eq_of_part (U.cover k i) (U.disjoint k i) (Finset.inter_eq_left.2 (a_sub k i))
  have h2 : I.graph.Eij i k \ U.b i k = U.a i k :=
    sdiff_eq_of_part (by rw [Finset.union_comm]; exact U.cover i k) (U.disjoint i k).symm
      (Finset.inter_eq_left.2 (b_sub i k))
  rw [← h1, h, Eij_comm, h2]

lemma noEnvy_k (hI : I.Cancelable) (H : G1H U X s t k) {i : Fin n} (his : i ≠ s) (hik : i ≠ k)
    (hnot : ¬ (IsResented U X i ∧ par (Resents U X) i = k)) :
    I.v i (Xd U X s t k k) ≤ I.v i (Xd U X s t k i) := by
  have F := H.fa
  by_cases hgood : Possesses I.graph X k i (U.a k i) ∧ U.a k i ≠ U.b i k
  · obtain ⟨hpos, hco⟩ := hgood
    have hit : i ≠ t := by
      intro e; subst e; exact hco (H.kt hpos)
    refine le_trans ?_ ((H.h5 i hpos hco).trans (Xd_ge hI H i))
    refine envy_bound hI (fun w => if w = k then U.a k i else Aset U X i ∩ I.graph.Eij i w)
      ((Aset U X i \ I.graph.Eij i k) ∪ U.a k i) ?_ ?_ ?_
    · intro w; split_ifs with h
      · subst h; rw [Eij_comm]; exact a_sub _ _
      · exact Finset.inter_subset_right
    · intro w; split_ifs with h
      · exact Finset.subset_union_right
      · intro g hg
        rw [Finset.mem_inter] at hg
        refine Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hg.1, fun hk => ?_⟩)
        exact Finset.disjoint_left.1 (Eij_disj I.graph h) hg.2 hk
    · intro w
      split_ifs with h
      · rw [h]
        have hPk : P U X s t k k i k = U.a k i := by
          by_cases hi : IsResented U X i
          · have hnr : ¬ Resents U X k i := by
              intro hr
              exact absurd hr.2 (not_lt.2 (I.mono k _ _ (by
                rw [← hpos.2]; exact Finset.inter_subset_left)))
            rw [P_comm _ _ _ hik]; unfold P; exact pc_oth_self F F.kR hi hnr
          · rw [P_comm _ _ _ hik, P_ky H hi his hik]
            unfold KD; rw [if_pos (show X k ∩ I.graph.Eij k i = U.a k i from hpos.2)]
            exact pieceR_left (fun e => hik e.symm)
        rw [hPk]
      · by_cases hi : IsResented U X i
        · have hpar : par (Resents U X) i ≠ k := fun e => hnot ⟨hi, e⟩
          exact bound_res_w H hi hpar h
        · rw [far_k_root H hi his hit (fun e => hik e.symm) (fun e => h e.symm)]
          exact v_empty_le _ _
  · have hnp : Possesses I.graph X k i (U.a k i) → U.a k i = U.b i k := fun hp => by
      by_contra hc; exact hgood ⟨hp, hc⟩
    by_cases hi : IsResented U X i
    · have hpar : par (Resents U X) i ≠ k := fun e => hnot ⟨hi, e⟩
      have hb : I.v i (Aset U X i) ≤ I.v i (X i) :=
        le_trans (I.mono i _ _ Finset.subset_union_right)
          (H.dp _ _ (par_spec _ hi))
      refine le_trans ?_ (hb.trans (Xd_ge hI H i))
      refine envy_bound hI (fun w => Aset U X i ∩ I.graph.Eij i w) (Aset U X i)
        (fun w => Finset.inter_subset_right) (fun w => Finset.inter_subset_left) ?_
      intro w
      by_cases hwk : w = k
      · subst hwk
        have hnr : ¬ Resents U X w i := fun h => hpar (H.uniq hI _ _ _ (par_spec _ hi) h)
        have hPk : P U X s t w w i w = U.a w i := by
          rw [P_comm _ _ _ hik]; unfold P; exact pc_oth_self F F.kR hi hnr
        rw [hPk]
        have hwp : w ≠ par (Resents U X) i := fun e => hpar e.symm
        have hA : Aset U X i ∩ I.graph.Eij i w = U.a i w := by
          rw [Aset_inter X i w (fun e => hik e.symm), if_pos (Xres_inter H hi hwp)]
          split_ifs with h0
          · rfl
          · rcases H.unit w i (fun e => hik e.symm) with h1 | h1 | h1
            · by_cases hne : (U.a w i).Nonempty
              · have hc := hnp ⟨hne, h1⟩
                rw [hc, Eij_comm] at h1
                exact sdiff_eq_of_part (by rw [Finset.union_comm]; exact U.cover i w)
                  (U.disjoint i w).symm h1
              · exfalso
                rw [Finset.not_nonempty_iff_eq_empty] at hne
                rw [hne] at h1; rw [Eij_comm] at h0; exact h0 h1
            · rw [Eij_comm] at h1
              exact sdiff_eq_of_part (by rw [Finset.union_comm]; exact U.cover i w)
                (U.disjoint i w).symm h1
            · rw [Eij_comm] at h0; exact absurd h1 h0
        rw [hA]; exact vle_a i w _ (by simp)
      · exact bound_res_w H hi hpar hwk
    · refine envy_bound hI (fun w => P U X s t k i i w) (Xd U X s t k i)
        (fun w => P_sub _ _ _) (fun w => P_sub_X _ _ _) ?_
      intro w
      by_cases hwk : w = k
      · subst hwk
        rw [P_comm w i w hik, P_comm i i w hik, P_ky H hi his hik, P_ky H hi his hik]
        unfold KD
        split_ifs with h0
        · rw [pieceR_left (fun e => hik e.symm), pieceR_right (fun e => hik e.symm)]
          by_cases hne : (U.a w i).Nonempty
          · have hc := hnp ⟨hne, h0⟩
            rw [coinc hc, hc]; exact U.a_ge_b i w
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            rw [hne]; exact v_empty_le _ _
        · rw [pieceR_right hik, pieceR_left hik]; exact U.a_ge_b i w
      · by_cases hit : i = t
        · subst hit
          by_cases hz : P U X s i k k i w = ∅
          · rw [hz]; exact v_empty_le _ _
          rcases far_P H (fun e => hik e.symm) (fun e => hwk e.symm) (fun e => H.sk e.symm) hz
            with h | h | h | h | h
          · obtain ⟨-, hw, hnr, -, -, hP⟩ := h
            rw [hP]
            have : P U X s i k i i w = U.a i w := by unfold P; exact pc_oth_self F hi hw hnr
            rw [this]; exact U.a_ge_b i w
          · exact absurd h.2.1 hi
          · exact absurd h.1 hi
          · exact absurd h.1 hi
          · exact absurd h.1 hi
        · rw [far_k_root H hi his hit (fun e => hik e.symm) (fun e => hwk e.symm)]
          exact v_empty_le _ _

theorem dump_efx (hI : I.Cancelable) (H : G1H U X s t k) :
    IsCompleteEFX I.v (Xd U X s t k) := by
  have DS := dumpStructure hI H
  have L := lemma_5_4 I hI U X _ _ (dumpProps H) DS
  have hst : (s, t) ∈ ({(s, t)} : Finset (Fin n × Fin n)) := Finset.mem_singleton_self _
  refine ⟨DS.1, DS.2.1, fun i j hij => ?_⟩
  by_cases hj : IsResented U X j
  · exact L.2.1 j hj i hij
  by_cases his : i = s
  · subst his; exact (L.2.2.2 _ hst).2 j (fun e => hij e.symm)
  have nostrong : I.v i (Xd U X s t k j) ≤ I.v i (Xd U X s t k i) →
      ¬ StronglyEnvies I.v (Xd U X s t k) i j := by
    rintro hle ⟨g, -, hlt⟩
    exact absurd hlt (not_lt.2 ((I.mono i _ _ (Finset.erase_subset g _)).trans hle))
  by_cases hjs : j = s
  · subst hjs
    have := (L.2.2.2 _ hst).1 i his
    rintro ⟨g, -, hlt⟩
    exact this (lt_of_lt_of_le hlt (I.mono i _ _ (Finset.erase_subset g _)))
  by_cases hjk : j = k
  · subst hjk
    by_cases hc : IsResented U X i ∧ par (Resents U X) i = j
    · have := L.2.2.1 j i (hc.2 ▸ par_spec _ hc.1)
      rintro ⟨g, -, hlt⟩
      exact this (lt_of_lt_of_le hlt (I.mono i _ _ (Finset.erase_subset g _)))
    · exact nostrong (noEnvy_k hI H his hij hc)
  by_cases hjt : j = t
  · subst hjt
    exact nostrong (noEnvy_simple hI H hj hij (fun w hw => far_t H hij.symm (fun e => hw e.symm)))
  by_cases hi : IsResented U X i
  · by_cases hc : par (Resents U X) i = j
    · have := L.2.2.1 j i (hc ▸ par_spec _ hi)
      rintro ⟨g, -, hlt⟩
      exact this (lt_of_lt_of_le hlt (I.mono i _ _ (Finset.erase_subset g _)))
    · exact nostrong (noEnvy_res_root hI H hj hjs hjk hi hc)
  · exact nostrong (noEnvy_simple hI H hj hij
      (fun w hw => far_root H hjs hjk (fun e => hij e.symm) (fun e => hw e.symm) hi))

end E

end EFXMultigraph.GC2

namespace EFXMultigraph.GC2

open EFXMultigraph

section Prog

variable {n m : ℕ}

def L1 (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) : List (Fin n × Finset (Fin m)) :=
  (List.finRange n).map (fun k => (k, X k)) ++
    (List.finRange n).flatMap (fun k => (List.finRange n).map (fun i => (k, a k i)))

def resW (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) (w : Fin n → Finset (Fin m) → ℝ)
    (k i : Fin n) : Prop :=
  k ≠ i ∧ w k (X k) < w k (a k i)

noncomputable def DW (b : Fin n → Fin n → Finset (Fin m)) (res : Fin n → Fin n → Prop)
    (j : Fin n) : Finset (Fin m) :=
  (Finset.univ.filter (fun w => isRes res w)).biUnion (fun i => b i j)

noncomputable def L2 (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (res : Fin n → Fin n → Prop) : List (Fin n × Finset (Fin m)) :=
  (List.finRange n).map (fun j => (j, X j)) ++
    (List.finRange n).flatMap (fun j => (List.finRange n).map
      (fun x => (j, DW b res j ∪ a j (par res x))))

def RcW (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) (res : Fin n → Fin n → Prop)
    (w : Fin n → Finset (Fin m) → ℝ) (x y : Fin n) : Prop :=
  w y (DW b res y ∪ a y (par res x)) ≤ w y (X y)

noncomputable def prog (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (X : Alloc n m) (s t k : Fin n) : OracleProg n m (Alloc n m) :=
  OracleProg.bind (OracleProg.ask (L1 a X)) (fun w1 =>
    OracleProg.bind (OracleProg.ask (L2 a b X (resW a X w1))) (fun w2 =>
      OracleProg.ret (dump Γ a b X (resW a X w1) (RcW a b X (resW a X w1) w2) s t k)))

lemma L1_length (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) :
    (L1 a X).length = n + n * n := by
  simp [L1, List.length_flatMap, List.sum_replicate]

lemma L2_length (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (res : Fin n → Fin n → Prop) : (L2 a b X res).length = n + n * n := by
  simp [L2, List.length_flatMap, List.sum_replicate]

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m)

lemma resW_eq : resW U.a X (OracleProg.restrictTo (L1 U.a X) I.v) = Resents U X := by
  funext k i
  have h1 : OracleProg.restrictTo (L1 U.a X) I.v k (X k) = I.v k (X k) :=
    OracleProg.restrictTo_of_mem (by simp [L1])
  have h2 : OracleProg.restrictTo (L1 U.a X) I.v k (U.a k i) = I.v k (U.a k i) :=
    OracleProg.restrictTo_of_mem (by simp [L1])
  unfold resW Resents
  rw [h1, h2]

lemma DW_eq (j : Fin n) : DW U.b (Resents U X) j = Dset U X j := by
  unfold DW Dset resentedSet
  congr 1

lemma RcW_eq : RcW U.a U.b X (Resents U X)
    (OracleProg.restrictTo (L2 U.a U.b X (Resents U X)) I.v) = RcR U X := by
  funext x y
  have h1 : OracleProg.restrictTo (L2 U.a U.b X (Resents U X)) I.v y (X y) = I.v y (X y) :=
    OracleProg.restrictTo_of_mem (by simp [L2])
  have h2 : OracleProg.restrictTo (L2 U.a U.b X (Resents U X)) I.v y
      (DW U.b (Resents U X) y ∪ U.a y (par (Resents U X) x)) =
        I.v y (DW U.b (Resents U X) y ∪ U.a y (par (Resents U X) x)) :=
    OracleProg.restrictTo_of_mem (by simp [L2])
  unfold RcW RcR
  rw [h1, h2, DW_eq]

lemma prog_eval (s t k : Fin n) : (prog I.graph U.a U.b X s t k).eval I.v = Xd U X s t k := by
  simp only [prog, OracleProg.eval_bind, OracleProg.eval_ask, OracleProg.eval_ret]
  rw [resW_eq, RcW_eq]
  rfl

lemma prog_queries (s t k : Fin n) :
    (prog I.graph U.a U.b X s t k).queries I.v = 2 * (n + n * n) := by
  simp only [prog, OracleProg.queries_bind, OracleProg.queries_ask, OracleProg.queries_ret,
    OracleProg.eval_ask, L1_length, L2_length]
  ring

end Prog

theorem dumpBranch : PolyTimeEFXFrom4 (fun _ _ _ U X s t k _ => G1H U X s t k) := by
  refine ⟨fun n m Γ a b X s t k _ => prog Γ a b X s t k, 2 * (Polynomial.X + Polynomial.X ^ 2),
    fun n m I U X s t k _ hI H => ⟨?_, ?_⟩⟩
  · rw [prog_eval]; exact dump_efx hI H
  · rw [prog_queries]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_pow,
      Polynomial.eval_ofNat]
    have h1 : n ≤ n + m := Nat.le_add_right n m
    have h2 : n * n ≤ (n + m) ^ 2 := by rw [sq]; exact Nat.mul_le_mul h1 h1
    omega

section U1

variable {n m : ℕ}

noncomputable def AsetW (Γ : Multigraph n m) (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (i : Fin n) : Finset (Fin m) :=
  (Finset.univ.filter fun j => j ≠ i ∧ X i ∩ Γ.Eij i j = ∅ ∧ X j ∩ Γ.Eij i j = ∅).biUnion
      (fun j => a i j) ∪
    (Finset.univ.filter fun j =>
        j ≠ i ∧ X i ∩ Γ.Eij i j = ∅ ∧ (X j ∩ Γ.Eij i j).Nonempty).biUnion
      (fun j => Γ.Eij i j \ X j)

noncomputable def updW (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (i j : Fin n) : Alloc n m :=
  Function.update (Function.update X j (b i j ∪ AsetW Γ a X j)) i (a i j)

lemma updW_eq {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) (i j : Fin n) :
    updW I.graph U.a U.b X i j = updateU1 U X i j := rfl

end U1

theorem u1Branch : PolyTimeEFXFrom4 (fun n _ _ U X p q _ _ =>
    IsHeightOne U (updateU1 U X p q) ∧ ∃ s₁ t₁ s₂ t₂ : Fin n,
      IsSupportPair U (updateU1 U X p q) s₁ t₁ ∧ IsSupportPair U (updateU1 U X p q) s₂ t₂ ∧
        s₁ ≠ s₂ ∧ s₁ ≠ t₂ ∧ t₁ ≠ s₂ ∧ t₁ ≠ t₂) := by
  obtain ⟨A, pp, hA⟩ := lemma_5_7
  refine ⟨fun n m Γ a b X p q _ _ => A n m Γ a b (updW Γ a b X p q), pp,
    fun n m I U X p q _ _ hI h => ?_⟩
  exact hA n m I U (updateU1 U X p q) hI h

lemma perm4 {n : ℕ} {a b c d : Fin n} (h : [a, b, c, d].Nodup) : [c, a, d, b].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    List.nodup_nil] at h ⊢
  grind

lemma nodup3 {n : ℕ} {a b c : Fin n} (h : [a, b, c].Nodup) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    List.nodup_nil] at h
  grind

theorem main :
    PolyTimeEFXFrom fun n m I U X =>
      IsHeightOne U X ∧ ∃ s t k : Fin n, [s, t, k].Nodup ∧ IsSupportPair U X s t ∧
        (∀ y, ¬ Resents U X s y) ∧ (∀ y, ¬ Resents U X t y) ∧ ¬ IsResented U X k ∧
        (Possesses I.graph X k t (U.a k t) → U.a k t = U.b t k) ∧
        ∀ j, Possesses I.graph X k j (U.a k j) → U.a k j ≠ U.b j k →
          I.v j ((Aset U X j \ I.graph.Eij j k) ∪ U.a k j) ≤ I.v j (X j) := by
  have h := ((u1Branch.exists).or lemma_6_1).or dumpBranch.exists
  refine h.mono (fun n m I U X hI hP => ?_)
  obtain ⟨hH, s, t, k, hnd, hsp, hsL, htL, hkR, hkt, h5⟩ := hP
  obtain ⟨hst, hsk, htk⟩ := nodup3 hnd
  by_cases hU : ∃ p q, U1Applicable U X p q
  · obtain ⟨p, q, hpq⟩ := hU
    left; left
    obtain ⟨h1, -, h3, h4, -⟩ := lemma_5_6 I hI U X p q hpq
    have hps : p ≠ s := fun e => hsL q (e ▸ hpq.2.1)
    have hpt : p ≠ t := fun e => htL q (e ▸ hpq.2.1)
    have hqs : q ≠ s := fun e => hsp.2.1 ⟨p, e ▸ hpq.2.1⟩
    have hqt : q ≠ t := fun e => hsp.2.2.1 ⟨p, e ▸ hpq.2.1⟩
    have hXs : updateU1 U X p q s = X s := by
      unfold updateU1
      rw [Function.update_of_ne (Ne.symm hps), Function.update_of_ne (Ne.symm hqs)]
    refine ⟨p, q, p, p, h4, p, q, s, t, h1, ⟨hst, fun ⟨u, hu⟩ => hsp.2.1 ⟨u, h3 _ _ hu⟩,
      fun ⟨u, hu⟩ => hsp.2.2.1 ⟨u, h3 _ _ hu⟩, by rw [hXs]; exact hsp.2.2.2⟩,
      hps, hpt, hqs, hqt⟩
  by_cases hA : CondA U X
  · left; right
    obtain ⟨i, j, k', l, hn, h1, h2, h3, h4⟩ := hA
    refine ⟨hH, k', i, l, j, ?_, h1, h2, h3, h4⟩
    exact perm4 hn
  · right
    refine ⟨s, t, k, s, ⟨hH, hst, hsk, htk, hsp, hsL, htL, hkR, hkt, h5, hA, ?_⟩⟩
    intro p q hpq
    by_contra hc
    exact hU ⟨p, q, hH, hpq, hH.1.2.2.2 p q hpq, lt_of_not_ge hc⟩

end EFXMultigraph.GC2


open EFXMultigraph in
theorem solution :
    PolyTimeEFXFrom fun n m I U X =>
      IsHeightOne U X ∧ ∃ s t k : Fin n, [s, t, k].Nodup ∧ IsSupportPair U X s t ∧
        (∀ y, ¬ Resents U X s y) ∧ (∀ y, ¬ Resents U X t y) ∧ ¬ IsResented U X k ∧
        (Possesses I.graph X k t (U.a k t) → U.a k t = U.b t k) ∧
        ∀ j, Possesses I.graph X k j (U.a k j) → U.a k j ≠ U.b j k →
          I.v j ((Aset U X j \ I.graph.Eij j k) ∪ U.a k j) ≤ I.v j (X j) :=
  EFXMultigraph.GC2.main
