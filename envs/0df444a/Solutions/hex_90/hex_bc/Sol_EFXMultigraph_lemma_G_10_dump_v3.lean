-- Prove2me | solution 1 for EFXMultigraph.lemma_G_10_dump_v3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:34:25.785463+00:00
-- url     : https://prove2.me/submissions/75261811-848e-4031-aedd-d4d03c4f6b6f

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

set_option autoImplicit false
set_option linter.unusedVariables false

open Classical

namespace EFXMultigraph.GA3

open EFXMultigraph

variable {n m : ℕ}

/-- The decision for one pair of agents: bundle `A` goes to `ra`, bundle `B` to `rb`. -/
structure PA (n m : ℕ) where
  A : Finset (Fin m)
  B : Finset (Fin m)
  ra : Fin n
  rb : Fin n

/-- The data the dumping phase of Lemma G.10 depends on. -/
structure Ctx (n m : ℕ) where
  Γ : Multigraph n m
  a : Fin n → Fin n → Finset (Fin m)
  b : Fin n → Fin n → Finset (Fin m)
  X : Alloc n m
  res : Fin n → Fin n → Prop
  uc : Fin n → Fin n → Prop
  k : Fin n
  v : Fin n

def isRes (res : Fin n → Fin n → Prop) (u : Fin n) : Prop := ∃ k, res k u

noncomputable def par (res : Fin n → Fin n → Prop) (u : Fin n) : Fin n :=
  if h : ∃ k, res k u then h.choose else u

/-- `k` possesses `a_{k,y}`. -/
def poss (C : Ctx n m) (y : Fin n) : Prop :=
  (C.a C.k y).Nonempty ∧ C.X C.k ∩ C.Γ.Eij C.k y = C.a C.k y

/-- receiver of the `b` bundle between children of two different trees (rule (v)). -/
noncomputable def wB (C : Ctx n m) (x y : Fin n) : Fin n :=
  if par C.res x = C.k then par C.res y
  else if par C.res y = C.k then par C.res x
  else if C.uc y (par C.res x) then par C.res x else par C.res y

/-- receiver of the `b` bundle between two children of the tree of `p` (rule (iv)). -/
noncomputable def wS (C : Ctx n m) (p : Fin n) : Fin n := if p = C.k then C.v else C.k

/-- The dumping rules of Lemma G.10 for the ordered pair `(x, y)`. -/
noncomputable def rule (C : Ctx n m) (x y : Fin n) : PA n m :=
  if ¬ isRes C.res x ∧ ¬ isRes C.res y then
    if x = C.k then
      (if poss C y then ⟨C.a x y, C.b x y, x, y⟩ else ⟨C.a y x, C.b y x, y, x⟩)
    else if y = C.k then
      (if poss C x then ⟨C.a y x, C.b y x, y, x⟩ else ⟨C.a x y, C.b x y, x, y⟩)
    else
      if C.X x ∩ C.Γ.Eij x y = C.a x y then ⟨C.a x y, C.b x y, x, y⟩
      else if C.X x ∩ C.Γ.Eij x y = C.b y x then ⟨C.a y x, C.b y x, y, x⟩
      else if C.X y ∩ C.Γ.Eij x y = C.a y x then ⟨C.a y x, C.b y x, y, x⟩
      else ⟨C.a x y, C.b x y, x, y⟩
  else if ¬ isRes C.res x then
    if C.res x y then ⟨C.a y x, C.b y x, y, x⟩
    else if x = C.k then ⟨C.a x y, C.b x y, x, par C.res y⟩
    else ⟨C.a x y, C.b x y, x, C.k⟩
  else if ¬ isRes C.res y then
    if C.res y x then ⟨C.a x y, C.b x y, x, y⟩
    else if y = C.k then ⟨C.a y x, C.b y x, y, par C.res x⟩
    else ⟨C.a y x, C.b y x, y, C.k⟩
  else if par C.res x = par C.res y then ⟨C.a x y, C.b x y, par C.res x, wS C (par C.res x)⟩
  else ⟨C.a x y, C.b x y, C.k, wB C x y⟩

noncomputable def pr (C : Ctx n m) (x y : Fin n) : PA n m :=
  if x < y then rule C x y else rule C y x

def pieceR (r : PA n m) (l : Fin n) : Finset (Fin m) :=
  (if l = r.ra then r.A else ∅) ∪ (if l = r.rb then r.B else ∅)

noncomputable def piece (C : Ctx n m) (l x y : Fin n) : Finset (Fin m) := pieceR (pr C x y) l

/-- The allocation after the dumping phase. -/
noncomputable def dump (C : Ctx n m) : Alloc n m := fun l =>
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun xy => xy.1 < xy.2)).biUnion
    (fun xy => piece C l xy.1 xy.2)

section Generic

variable (C : Ctx n m)

lemma pr_comm (x y : Fin n) (h : x ≠ y) : pr C x y = pr C y x := by
  unfold pr
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · simp [hxy, not_lt.2 hxy.le]
  · exact absurd hxy h
  · simp [hxy, not_lt.2 hxy.le]

lemma piece_comm (l x y : Fin n) (h : x ≠ y) : piece C l x y = piece C l y x := by
  unfold piece; rw [pr_comm C x y h]

lemma Eij_comm (Γ : Multigraph n m) (x y : Fin n) : Γ.Eij x y = Γ.Eij y x := by
  unfold Multigraph.Eij; congr 1; ext g; rw [Sym2.eq_swap]

lemma Eij_self (Γ : Multigraph n m) (x : Fin n) : Γ.Eij x x = ∅ := by
  unfold Multigraph.Eij
  ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  intro h; exact Γ.loopless g (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)

lemma Eij_disj (Γ : Multigraph n m) (x y x' y' : Fin n) (h : s(x, y) ≠ s(x', y')) :
    Disjoint (Γ.Eij x y) (Γ.Eij x' y') := by
  rw [Finset.disjoint_left]
  intro g h1 h2
  simp only [Multigraph.Eij, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact h (h1 ▸ h2)

lemma pr_eq_or (x y : Fin n) : pr C x y = rule C x y ∨ pr C x y = rule C y x := by
  unfold pr; split_ifs <;> simp

lemma rule_AB (x y : Fin n) :
    ((rule C x y).A = C.a x y ∧ (rule C x y).B = C.b x y) ∨
    ((rule C x y).A = C.a y x ∧ (rule C x y).B = C.b y x) := by
  unfold rule; split_ifs <;> simp

lemma pr_AB (x y : Fin n) :
    ((pr C x y).A = C.a x y ∧ (pr C x y).B = C.b x y) ∨
    ((pr C x y).A = C.a y x ∧ (pr C x y).B = C.b y x) := by
  rcases pr_eq_or C x y with h | h <;> rw [h]
  · exact rule_AB C x y
  · exact (rule_AB C y x).symm

end Generic

section Shapes

variable (C : Ctx n m)

lemma rule_roots_k {y : Fin n} (hx : ¬ isRes C.res C.k) (hy : ¬ isRes C.res y) :
    rule C C.k y = if poss C y then ⟨C.a C.k y, C.b C.k y, C.k, y⟩
      else ⟨C.a y C.k, C.b y C.k, y, C.k⟩ := by
  unfold rule; simp [hx, hy]

lemma rule_roots_k' {x : Fin n} (hx : ¬ isRes C.res x) (hy : ¬ isRes C.res C.k) (hxk : x ≠ C.k) :
    rule C x C.k = if poss C x then ⟨C.a C.k x, C.b C.k x, C.k, x⟩
      else ⟨C.a x C.k, C.b x C.k, x, C.k⟩ := by
  unfold rule; simp [hx, hy, hxk]

lemma rule_roots_nk {x y : Fin n} (hx : ¬ isRes C.res x) (hy : ¬ isRes C.res y) (hxk : x ≠ C.k)
    (hyk : y ≠ C.k) :
    rule C x y =
      if C.X x ∩ C.Γ.Eij x y = C.a x y then ⟨C.a x y, C.b x y, x, y⟩
      else if C.X x ∩ C.Γ.Eij x y = C.b y x then ⟨C.a y x, C.b y x, y, x⟩
      else if C.X y ∩ C.Γ.Eij x y = C.a y x then ⟨C.a y x, C.b y x, y, x⟩
      else ⟨C.a x y, C.b x y, x, y⟩ := by
  unfold rule; simp [hx, hy, hxk, hyk]

/-- the pair of roots `k`, `p`. -/
lemma pr_roots_k {p : Fin n} (hk : ¬ isRes C.res C.k) (hp : ¬ isRes C.res p) (hpk : p ≠ C.k) :
    pr C C.k p = if poss C p then ⟨C.a C.k p, C.b C.k p, C.k, p⟩
      else ⟨C.a p C.k, C.b p C.k, p, C.k⟩ := by
  rcases pr_eq_or C C.k p with h | h <;> rw [h]
  · exact rule_roots_k C hk hp
  · exact rule_roots_k' C hp hk hpk

lemma pr_roots_nk {x y : Fin n} (hx : ¬ isRes C.res x) (hy : ¬ isRes C.res y) (hxk : x ≠ C.k)
    (hyk : y ≠ C.k) : pr C x y = rule C x y ∨ pr C x y = rule C y x := pr_eq_or C x y

/-- rule (ii): root `x` resents `y`. -/
lemma pr_root_kid {x y : Fin n} (hx : ¬ isRes C.res x) (hy : isRes C.res y) (hxy : C.res x y) :
    pr C x y = ⟨C.a y x, C.b y x, y, x⟩ := by
  rcases pr_eq_or C x y with h | h <;> rw [h] <;> unfold rule
  · simp [hx, hy, hxy]
  · simp [hx, hy, hxy]

/-- rule (iii): root `x ≠ k`, resented `y` not resented by `x`. -/
lemma pr_root_other {x y : Fin n} (hx : ¬ isRes C.res x) (hy : isRes C.res y) (hxy : ¬ C.res x y)
    (hxk : x ≠ C.k) : pr C x y = ⟨C.a x y, C.b x y, x, C.k⟩ := by
  rcases pr_eq_or C x y with h | h <;> rw [h] <;> unfold rule
  · simp [hx, hy, hxy, hxk]
  · simp [hx, hy, hxy, hxk]

/-- rule (iii) for `x = k`. -/
lemma pr_root_other_k {y : Fin n} (hx : ¬ isRes C.res C.k) (hy : isRes C.res y)
    (hxy : ¬ C.res C.k y) : pr C C.k y = ⟨C.a C.k y, C.b C.k y, C.k, par C.res y⟩ := by
  rcases pr_eq_or C C.k y with h | h <;> rw [h] <;> unfold rule
  · simp [hx, hy, hxy]
  · simp [hx, hy, hxy]

/-- rule (iv): two children of one tree. -/
lemma pr_same_tree {x y : Fin n} (hx : isRes C.res x) (hy : isRes C.res y)
    (hp : par C.res x = par C.res y) :
    pr C x y = ⟨C.a x y, C.b x y, par C.res x, wS C (par C.res x)⟩ ∨
    pr C x y = ⟨C.a y x, C.b y x, par C.res x, wS C (par C.res x)⟩ := by
  rcases pr_eq_or C x y with h | h <;> rw [h] <;> unfold rule
  · left; simp [hx, hy, hp]
  · right; simp [hx, hy, hp]

/-- rule (v): children of two trees. -/
lemma pr_two_trees {x y : Fin n} (hx : isRes C.res x) (hy : isRes C.res y)
    (hp : par C.res x ≠ par C.res y) :
    pr C x y = ⟨C.a x y, C.b x y, C.k, wB C x y⟩ ∨
    pr C x y = ⟨C.a y x, C.b y x, C.k, wB C y x⟩ := by
  have hp' : par C.res y ≠ par C.res x := fun e => hp e.symm
  rcases pr_eq_or C x y with h | h <;> rw [h] <;> unfold rule
  · left; simp [hx, hy, hp]
  · right; simp [hx, hy, hp']

end Shapes

end EFXMultigraph.GA3

set_option autoImplicit false
set_option linter.unusedVariables false

open Classical

namespace EFXMultigraph.GA3

open EFXMultigraph

variable {n m : ℕ}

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
  · subst h1; right; left; exact pieceR_ra hne
  · by_cases h2 : l = P.rb
    · subst h2; right; right; exact pieceR_rb hne
    · left; exact pieceR_none h1 h2

lemma pieceR_of_ra {P : PA n m} {l : Fin n} (h : P.ra = l) (hne : P.ra ≠ P.rb) :
    pieceR P l = P.A := by rw [← h]; exact pieceR_ra hne

lemma pieceR_of_rb {P : PA n m} {l : Fin n} (h : P.rb = l) (hne : P.ra ≠ P.rb) :
    pieceR P l = P.B := by rw [← h]; exact pieceR_rb hne

lemma pieceR_none' {P : PA n m} {l x y : Fin n} (h1 : P.ra = x) (h2 : P.rb = y) (hx : l ≠ x)
    (hy : l ≠ y) : pieceR P l = ∅ :=
  pieceR_none (by rw [h1]; exact hx) (by rw [h2]; exact hy)

lemma par_spec (res : Fin n → Fin n → Prop) {y : Fin n} (h : isRes res y) : res (par res y) y := by
  have h' : ∃ k, res k y := h
  unfold par; rw [dif_pos h']; exact h'.choose_spec

lemma ne_of_root {res : Fin n → Fin n → Prop} {r q : Fin n} (hr : ¬ isRes res r)
    (hq : isRes res q) : q ≠ r := fun e => hr (e ▸ hq)

section S

variable (C : Ctx n m)

lemma piece_eq (l x y : Fin n) : piece C l x y = pieceR (pr C x y) l := rfl

lemma wS_ne (hvk : C.v ≠ C.k) (p : Fin n) : p ≠ wS C p := by
  unfold wS; split_ifs with h
  · rw [h]; exact hvk.symm
  · exact h

lemma wB_ne {x y : Fin n} (hp : par C.res x ≠ par C.res y) : C.k ≠ wB C x y := by
  unfold wB; split_ifs with h1 h2
  · intro e; exact hp (h1.trans e)
  · intro e; exact h1 e.symm
  · intro e; exact h1 e.symm
  · intro e; exact h2 e.symm

lemma wB_cases (x y : Fin n) :
    (par C.res x = C.k ∧ wB C x y = par C.res y) ∨
    (par C.res x ≠ C.k ∧ par C.res y = C.k ∧ wB C x y = par C.res x) ∨
    (par C.res x ≠ C.k ∧ par C.res y ≠ C.k ∧ C.uc y (par C.res x) ∧ wB C x y = par C.res x) ∨
    (par C.res x ≠ C.k ∧ par C.res y ≠ C.k ∧ ¬ C.uc y (par C.res x) ∧ wB C x y = par C.res y) := by
  unfold wB
  by_cases h1 : par C.res x = C.k
  · left; simp [h1]
  · by_cases h2 : par C.res y = C.k
    · right; left; simp [h1, h2]
    · by_cases h3 : C.uc y (par C.res x)
      · right; right; left; simp [h1, h2, h3]
      · right; right; right; simp [h1, h2, h3]

lemma rule_roots_recv {x y : Fin n} (hx : ¬ isRes C.res x) (hy : ¬ isRes C.res y) :
    ((rule C x y).ra = x ∧ (rule C x y).rb = y) ∨ ((rule C x y).ra = y ∧ (rule C x y).rb = x) := by
  unfold rule; simp only [hx, hy, not_false_eq_true, and_self, if_true]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> simp_all

/-- roots: the pair goes to `x` and `y`. -/
lemma S1_recv {x y : Fin n} (hx : ¬ isRes C.res x) (hy : ¬ isRes C.res y) :
    ((pr C x y).ra = x ∧ (pr C x y).rb = y) ∨ ((pr C x y).ra = y ∧ (pr C x y).rb = x) := by
  rcases pr_eq_or C x y with h | h <;> rw [h]
  · exact rule_roots_recv C hx hy
  · rcases rule_roots_recv C hy hx with h' | h'
    · right; exact h'
    · left; exact h'

/-- root `x` resents `y`. -/
lemma S2 {x y : Fin n} (hx : ¬ isRes C.res x) (hxy : C.res x y) :
    piece C y x y = C.a y x ∧ piece C x x y = C.b y x ∧
      ∀ l, l ≠ x → l ≠ y → piece C l x y = ∅ := by
  have hy : isRes C.res y := ⟨x, hxy⟩
  have hne : y ≠ x := fun e => hx (e ▸ hy)
  simp only [piece_eq, pr_root_kid C hx hy hxy]
  exact ⟨pieceR_left hne, pieceR_right hne, fun l h1 h2 => pieceR_other h2 h1⟩

/-- root `x ≠ k`, `y` resented by another agent. -/
lemma S3 {x y : Fin n} (hx : ¬ isRes C.res x) (hy : isRes C.res y) (hxy : ¬ C.res x y)
    (hxk : x ≠ C.k) :
    piece C x x y = C.a x y ∧ piece C C.k x y = C.b x y ∧
      ∀ l, l ≠ x → l ≠ C.k → piece C l x y = ∅ := by
  simp only [piece_eq, pr_root_other C hx hy hxy hxk]
  exact ⟨pieceR_left hxk, pieceR_right hxk, fun l h1 h2 => pieceR_other h1 h2⟩

/-- root `k`, `y` resented by another agent. -/
lemma S3k {y : Fin n} (hx : ¬ isRes C.res C.k) (hy : isRes C.res y) (hxy : ¬ C.res C.k y) :
    piece C C.k C.k y = C.a C.k y ∧ piece C (par C.res y) C.k y = C.b C.k y ∧
      ∀ l, l ≠ C.k → l ≠ par C.res y → piece C l C.k y = ∅ := by
  have hne : C.k ≠ par C.res y := fun e => hxy (e ▸ par_spec C.res hy)
  simp only [piece_eq, pr_root_other_k C hx hy hxy]
  exact ⟨pieceR_left hne, pieceR_right hne, fun l h1 h2 => pieceR_other h1 h2⟩

/-- the roots `k` and `p`. -/
lemma Sk {p : Fin n} (hk : ¬ isRes C.res C.k) (hp : ¬ isRes C.res p) (hpk : p ≠ C.k) :
    (poss C p → piece C C.k C.k p = C.a C.k p ∧ piece C p C.k p = C.b C.k p) ∧
    (¬ poss C p → piece C p C.k p = C.a p C.k ∧ piece C C.k C.k p = C.b p C.k) ∧
    ∀ l, l ≠ C.k → l ≠ p → piece C l C.k p = ∅ := by
  simp only [piece_eq, pr_roots_k C hk hp hpk]
  refine ⟨fun h => ?_, fun h => ?_, fun l h1 h2 => ?_⟩
  · rw [if_pos h]; exact ⟨pieceR_left hpk.symm, pieceR_right hpk.symm⟩
  · rw [if_neg h]; exact ⟨pieceR_left hpk, pieceR_right hpk⟩
  · split_ifs
    · exact pieceR_other h1 h2
    · exact pieceR_other h2 h1

/-- two children of one tree. -/
lemma S4 {x y : Fin n} (hx : isRes C.res x) (hy : isRes C.res y) (hp : par C.res x = par C.res y)
    (hvk : C.v ≠ C.k) :
    ((piece C (par C.res x) x y = C.a x y ∧ piece C (wS C (par C.res x)) x y = C.b x y) ∨
      (piece C (par C.res x) x y = C.a y x ∧ piece C (wS C (par C.res x)) x y = C.b y x)) ∧
      ∀ l, l ≠ par C.res x → l ≠ wS C (par C.res x) → piece C l x y = ∅ := by
  have hne := wS_ne C hvk (par C.res x)
  rcases pr_same_tree C hx hy hp with h | h <;> simp only [piece_eq, h]
  · exact ⟨Or.inl ⟨pieceR_left hne, pieceR_right hne⟩, fun l h1 h2 => pieceR_other h1 h2⟩
  · exact ⟨Or.inr ⟨pieceR_left hne, pieceR_right hne⟩, fun l h1 h2 => pieceR_other h1 h2⟩

/-- children of two trees. -/
lemma S5 {x y : Fin n} (hx : isRes C.res x) (hy : isRes C.res y) (hp : par C.res x ≠ par C.res y) :
    ((piece C C.k x y = C.a x y ∧ piece C (wB C x y) x y = C.b x y ∧
        ∀ l, l ≠ C.k → l ≠ wB C x y → piece C l x y = ∅) ∨
      (piece C C.k x y = C.a y x ∧ piece C (wB C y x) x y = C.b y x ∧
        ∀ l, l ≠ C.k → l ≠ wB C y x → piece C l x y = ∅)) := by
  have hne := wB_ne C hp
  have hne' := wB_ne C (fun e => hp e.symm)
  rcases pr_two_trees C hx hy hp with h | h <;> simp only [piece_eq, h]
  · exact Or.inl ⟨pieceR_left hne, pieceR_right hne, fun l h1 h2 => pieceR_other h1 h2⟩
  · exact Or.inr ⟨pieceR_left hne', pieceR_right hne', fun l h1 h2 => pieceR_other h1 h2⟩

lemma rule_keep {x y : Fin n} (hx : ¬ isRes C.res x) (hy : ¬ isRes C.res y) (hxy : x ≠ y)
    (hxk : x ≠ C.k) (hyk : y ≠ C.k)
    (hunit : ∀ i j, i ≠ j → C.X i ∩ C.Γ.Eij i j = C.a i j ∨ C.X i ∩ C.Γ.Eij i j = C.b j i ∨
      C.X i ∩ C.Γ.Eij i j = ∅)
    (hdis : Disjoint (C.X x) (C.X y)) (hcov : ∀ i j, C.a i j ∪ C.b i j = C.Γ.Eij i j) :
    C.X x ∩ C.Γ.Eij x y ⊆ pieceR (rule C x y) x ∧
    C.X y ∩ C.Γ.Eij x y ⊆ pieceR (rule C x y) y := by
  have hyx : y ≠ x := fun e => hxy e.symm
  have hE : C.Γ.Eij y x = C.Γ.Eij x y := Eij_comm C.Γ y x
  have cx : ∀ g, g ∈ C.X x → g ∈ C.X y → False := fun g h1 h2 =>
    Finset.disjoint_left.1 hdis h1 h2
  rw [rule_roots_nk C hx hy hxk hyk]
  split_ifs with h1 h2 h3
  · rw [pieceR_left hxy, pieceR_right hxy]
    refine ⟨h1.le, ?_⟩
    intro g hg
    rw [Finset.mem_inter] at hg
    have : g ∈ C.a x y ∪ C.b x y := by rw [hcov]; exact hg.2
    rcases Finset.mem_union.1 this with h | h
    · rw [← h1] at h; exact (cx g (Finset.mem_inter.1 h).1 hg.1).elim
    · exact h
  · rw [pieceR_left hyx, pieceR_right hyx]
    refine ⟨h2.le, ?_⟩
    intro g hg
    rw [Finset.mem_inter] at hg
    have : g ∈ C.a y x ∪ C.b y x := by rw [hcov, hE]; exact hg.2
    rcases Finset.mem_union.1 this with h | h
    · exact h
    · rw [← h2] at h; exact (cx g (Finset.mem_inter.1 h).1 hg.1).elim
  · rw [pieceR_left hyx, pieceR_right hyx]
    refine ⟨?_, h3.le⟩
    intro g hg
    rw [Finset.mem_inter] at hg
    have : g ∈ C.a y x ∪ C.b y x := by rw [hcov, hE]; exact hg.2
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

lemma S1_keep {x y : Fin n} (hx : ¬ isRes C.res x) (hy : ¬ isRes C.res y) (hxy : x ≠ y)
    (hxk : x ≠ C.k) (hyk : y ≠ C.k)
    (hunit : ∀ i j, i ≠ j → C.X i ∩ C.Γ.Eij i j = C.a i j ∨ C.X i ∩ C.Γ.Eij i j = C.b j i ∨
      C.X i ∩ C.Γ.Eij i j = ∅)
    (hdis : Disjoint (C.X x) (C.X y)) (hcov : ∀ i j, C.a i j ∪ C.b i j = C.Γ.Eij i j) :
    C.X x ∩ C.Γ.Eij x y ⊆ piece C x x y := by
  rw [piece_eq]
  rcases pr_eq_or C x y with h | h <;> rw [h]
  · exact (rule_keep C hx hy hxy hxk hyk hunit hdis hcov).1
  · rw [Eij_comm C.Γ x y]
    exact (rule_keep C hy hx (fun e => hxy e.symm) hyk hxk hunit hdis.symm hcov).2

/-- the two receivers of a pair are distinct. -/
lemma pr_ne (hroot : ∀ p q, C.res p q → ¬ isRes C.res p) (hk : ¬ isRes C.res C.k)
    (hvk : C.v ≠ C.k) {x y : Fin n} (hxy : x ≠ y) : (pr C x y).ra ≠ (pr C x y).rb := by
  have key : ∀ x y : Fin n, x ≠ y → ¬ isRes C.res x → (pr C x y).ra ≠ (pr C x y).rb := by
    intro x y hxy hx
    by_cases hy : isRes C.res y
    · by_cases hr : C.res x y
      · rw [pr_root_kid C hx hy hr]; exact fun e => hxy e.symm
      · by_cases hxk : x = C.k
        · have e1 : pr C x y = pr C C.k y := by rw [hxk]
          rw [hxk] at hr
          rw [e1, pr_root_other_k C hk hy hr]
          intro e; exact hr (by simp only at e; rw [e]; exact par_spec C.res hy)
        · rw [pr_root_other C hx hy hr hxk]; exact hxk
    · rcases S1_recv C hx hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact hxy
      · exact fun e => hxy e.symm
  by_cases hx : isRes C.res x
  · by_cases hy : isRes C.res y
    · by_cases hp : par C.res x = par C.res y
      · rcases pr_same_tree C hx hy hp with h | h <;> rw [h] <;> exact wS_ne C hvk _
      · rcases pr_two_trees C hx hy hp with h | h <;> rw [h]
        · exact wB_ne C hp
        · exact wB_ne C (fun e => hp e.symm)
    · rw [pr_comm C x y hxy]; exact key y x (fun e => hxy e.symm) hy
  · exact key x y hxy hx

end S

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

lemma ends_rep (Γ : Multigraph n m) (g : Fin m) : ∃ x y, x ≠ y ∧ Γ.ends g = s(x, y) := by
  have : ∀ z : Sym2 (Fin n), ∃ x y, z = s(x, y) := by
    intro z
    induction z using Sym2.ind with
    | h x y => exact ⟨x, y, rfl⟩
  obtain ⟨x, y, h⟩ := this (Γ.ends g)
  refine ⟨x, y, ?_, h⟩
  intro e; subst e; exact Γ.loopless g (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)

lemma mem_Eij (Γ : Multigraph n m) {g : Fin m} {x y : Fin n} :
    g ∈ Γ.Eij x y ↔ Γ.ends g = s(x, y) := by
  simp [Multigraph.Eij]

lemma mem_E (Γ : Multigraph n m) {g : Fin m} {x : Fin n} :
    g ∈ Γ.E x ↔ x ∈ Γ.ends g := by
  simp [Multigraph.E]

lemma Eij_sub_E (Γ : Multigraph n m) (x y : Fin n) : Γ.Eij x y ⊆ Γ.E x := by
  intro g hg; rw [mem_Eij] at hg; rw [mem_E, hg]; exact Sym2.mem_mk_left x y

lemma E_eq_biUnion (Γ : Multigraph n m) (i : Fin n) :
    Γ.E i = (Finset.univ : Finset (Fin n)).biUnion (fun j => Γ.Eij i j) := by
  ext g
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · intro hg; rw [mem_E] at hg
    obtain ⟨j, hj⟩ := Sym2.mem_iff_exists.1 hg
    exact ⟨j, (mem_Eij Γ).2 hj⟩
  · rintro ⟨j, hj⟩; exact Eij_sub_E Γ i j hj

lemma Eij_disj' (Γ : Multigraph n m) {r i j : Fin n} (h : i ≠ j) :
    Disjoint (Γ.Eij r i) (Γ.Eij r j) :=
  Eij_disj Γ _ _ _ _ (fun e => h (Sym2.congr_right.1 e))

section D

variable (C : Ctx n m) (hcov : ∀ i j, C.a i j ∪ C.b i j = C.Γ.Eij i j)
include hcov

lemma pr_sub (x y : Fin n) : (pr C x y).A ⊆ C.Γ.Eij x y ∧ (pr C x y).B ⊆ C.Γ.Eij x y := by
  rcases pr_AB C x y with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · rw [← hcov]; exact ⟨Finset.subset_union_left, Finset.subset_union_right⟩
  · rw [Eij_comm C.Γ x y, ← hcov]; exact ⟨Finset.subset_union_left, Finset.subset_union_right⟩

lemma piece_sub (l x y : Fin n) : piece C l x y ⊆ C.Γ.Eij x y := by
  rw [piece_eq]; unfold pieceR
  obtain ⟨h1, h2⟩ := pr_sub C hcov x y
  apply Finset.union_subset
  · split_ifs
    · exact h1
    · exact Finset.empty_subset _
  · split_ifs
    · exact h2
    · exact Finset.empty_subset _

lemma piece_self (l x : Fin n) : piece C l x x = ∅ := by
  have := piece_sub C hcov l x x
  rw [Eij_self] at this; exact Finset.subset_empty.1 this

lemma piece_sub_dump (l x y : Fin n) : piece C l x y ⊆ dump C l := by
  intro g hg
  unfold dump
  rw [Finset.mem_biUnion]
  rcases lt_trichotomy x y with h | h | h
  · exact ⟨(x, y), by simp [h], hg⟩
  · subst h; rw [piece_self C hcov] at hg; simp at hg
  · refine ⟨(y, x), by simp [h], ?_⟩
    rw [piece_comm C l y x (ne_of_lt h)]; exact hg

lemma dump_inter_Eij (l i j : Fin n) : dump C l ∩ C.Γ.Eij i j = piece C l i j := by
  apply Finset.Subset.antisymm
  · intro g hg
    rw [Finset.mem_inter] at hg
    obtain ⟨hd, he⟩ := hg
    unfold dump at hd
    rw [Finset.mem_biUnion] at hd
    obtain ⟨⟨x, y⟩, -, hp⟩ := hd
    have hs := piece_sub C hcov l x y hp
    rw [mem_Eij] at hs he
    rw [hs] at he
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp
    · by_cases hxy : x = y
      · subst hxy; exact hp
      · rw [piece_comm C l y x (fun e => hxy e.symm)]; exact hp
  · exact Finset.subset_inter (piece_sub_dump C hcov l i j) (piece_sub C hcov l i j)

lemma dump_inter_E (l i : Fin n) :
    dump C l ∩ C.Γ.E i = (Finset.univ : Finset (Fin n)).biUnion (fun j => piece C l i j) := by
  rw [E_eq_biUnion, Finset.inter_biUnion]
  congr 1; funext j
  exact dump_inter_Eij C hcov l i j

lemma dump_alloc (hroot : ∀ p q, C.res p q → ¬ isRes C.res p) (hk : ¬ isRes C.res C.k)
    (hvk : C.v ≠ C.k) (hdab : ∀ i j, Disjoint (C.a i j) (C.b i j)) :
    IsAllocation (dump C) := by
  intro l l' hll
  rw [Finset.disjoint_left]
  intro g h1 h2
  obtain ⟨x, y, hxy, he⟩ := ends_rep C.Γ g
  have hg : g ∈ C.Γ.Eij x y := (mem_Eij C.Γ).2 he
  have k1 : g ∈ piece C l x y := by
    rw [← dump_inter_Eij C hcov]; exact Finset.mem_inter.2 ⟨h1, hg⟩
  have k2 : g ∈ piece C l' x y := by
    rw [← dump_inter_Eij C hcov]; exact Finset.mem_inter.2 ⟨h2, hg⟩
  rw [piece_eq] at k1 k2
  have hAB : Disjoint (pr C x y).A (pr C x y).B := by
    rcases pr_AB C x y with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact hdab x y
    · exact hdab y x
  exact Finset.disjoint_left.1 (pieceR_disj (pr_ne C hroot hk hvk hxy) hAB hll) k1 k2

lemma dump_complete : IsComplete (dump C) := by
  unfold IsComplete allocated
  apply Finset.eq_univ_of_forall
  intro g
  obtain ⟨x, y, -, he⟩ := ends_rep C.Γ g
  have hg : g ∈ C.Γ.Eij x y := (mem_Eij C.Γ).2 he
  have hAB : (pr C x y).A ∪ (pr C x y).B = C.Γ.Eij x y := by
    rcases pr_AB C x y with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact hcov x y
    · rw [hcov, Eij_comm]
  rw [← hAB] at hg
  rw [Finset.mem_biUnion]
  rcases Finset.mem_union.1 hg with h | h
  · refine ⟨(pr C x y).ra, Finset.mem_univ _, piece_sub_dump C hcov _ x y ?_⟩
    rw [piece_eq]; unfold pieceR; simp [h]
  · refine ⟨(pr C x y).rb, Finset.mem_univ _, piece_sub_dump C hcov _ x y ?_⟩
    rw [piece_eq]; unfold pieceR; simp [h]

end D

end EFXMultigraph.GA3

set_option autoImplicit false
set_option linter.unusedVariables false

open Classical

namespace EFXMultigraph.GA3

open EFXMultigraph

variable {n m : ℕ}

lemma wB_mem (C : Ctx n m) (x y : Fin n) : wB C x y = par C.res x ∨ wB C x y = par C.res y := by
  rcases wB_cases C x y with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ <;> simp [h]

lemma wS_mem (C : Ctx n m) (p : Fin n) : wS C p = C.v ∨ wS C p = C.k := by
  unfold wS; split_ifs <;> simp

section R

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) (k v : Fin n)

/-- `R(x, y) = par x` in Definition 6.3: `D_y(X) ∪ a_{y, par x} ⪯_y X_y`. -/
def ucR (y px : Fin n) : Prop := I.v y (Dset U X y ∪ U.a y px) ≤ I.v y (X y)

noncomputable def C0 : Ctx n m := ⟨I.graph, U.a, U.b, X, Resents U X, ucR U X, k, v⟩

@[simp] lemma C0_Γ : (C0 U X k v).Γ = I.graph := rfl
@[simp] lemma C0_a : (C0 U X k v).a = U.a := rfl
@[simp] lemma C0_b : (C0 U X k v).b = U.b := rfl
@[simp] lemma C0_X : (C0 U X k v).X = X := rfl
@[simp] lemma C0_res : (C0 U X k v).res = Resents U X := rfl
@[simp] lemma C0_uc : (C0 U X k v).uc = ucR U X := rfl
@[simp] lemma C0_k : (C0 U X k v).k = k := rfl
@[simp] lemma C0_v : (C0 U X k v).v = v := rfl

/-- The structural facts used by the dumping phase. -/
structure GFacts : Prop where
  basic : IsBasic U X
  root : ∀ p q, Resents U X p q → ¬ isRes (Resents U X) p
  uniq : ∀ k k' q, Resents U X k q → Resents U X k' q → k = k'
  hk : ¬ isRes (Resents U X) k
  hv : ¬ isRes (Resents U X) v
  hvk : v ≠ k

variable {U X k v}

lemma GFacts.unit (F : GFacts U X k v) : ∀ i j, i ≠ j → X i ∩ I.graph.Eij i j = U.a i j ∨
    X i ∩ I.graph.Eij i j = U.b j i ∨ X i ∩ I.graph.Eij i j = ∅ := by
  intro i j hij
  exact (F.basic.2.1 i).1 j (fun e => hij e.symm)

lemma GFacts.alloc (F : GFacts U X k v) : IsAllocation X := F.basic.1.1

lemma GFacts.par_root (F : GFacts U X k v) {q : Fin n} (hq : isRes (Resents U X) q) :
    ¬ isRes (Resents U X) (par (Resents U X) q) :=
  F.root _ _ (par_spec _ hq)

lemma a_sub (i j : Fin n) : U.a i j ⊆ I.graph.Eij i j := by
  rw [← U.cover]; exact Finset.subset_union_left

lemma b_sub (i j : Fin n) : U.b i j ⊆ I.graph.Eij i j := by
  rw [← U.cover]; exact Finset.subset_union_right

lemma a_self (i : Fin n) : U.a i i = ∅ := by
  have := a_sub (U := U) i i; rw [Eij_self] at this; exact Finset.subset_empty.1 this

lemma b_self (i : Fin n) : U.b i i = ∅ := by
  have := b_sub (U := U) i i; rw [Eij_self] at this; exact Finset.subset_empty.1 this

lemma hcov0 : ∀ i j, (C0 U X k v).a i j ∪ (C0 U X k v).b i j = (C0 U X k v).Γ.Eij i j :=
  fun i j => U.cover i j

variable (U X k v) in
/-- `k` possesses `a_{k,p}`. -/
def possG (p : Fin n) : Prop := (U.a k p).Nonempty ∧ X k ∩ I.graph.Eij k p = U.a k p

lemma possG_iff (p : Fin n) : poss (C0 U X k v) p ↔ possG U X k p := Iff.rfl

lemma dump_inter_Eij0 (l i j : Fin n) :
    dump (C0 U X k v) l ∩ I.graph.Eij i j = piece (C0 U X k v) l i j :=
  dump_inter_Eij (C0 U X k v) hcov0 l i j

lemma piece_sub0 (l i j : Fin n) : piece (C0 U X k v) l i j ⊆ I.graph.Eij i j :=
  piece_sub (C0 U X k v) hcov0 l i j

lemma piece_self0 (l i : Fin n) : piece (C0 U X k v) l i i = ∅ :=
  piece_self (C0 U X k v) hcov0 l i

lemma piece_sub_dump0 (l i j : Fin n) : piece (C0 U X k v) l i j ⊆ dump (C0 U X k v) l :=
  piece_sub_dump (C0 U X k v) hcov0 l i j

lemma S1_recv0 {x y : Fin n} (hx : ¬ isRes (Resents U X) x) (hy : ¬ isRes (Resents U X) y) :
    ((pr (C0 U X k v) x y).ra = x ∧ (pr (C0 U X k v) x y).rb = y) ∨
    ((pr (C0 U X k v) x y).ra = y ∧ (pr (C0 U X k v) x y).rb = x) :=
  S1_recv (C0 U X k v) hx hy

lemma pr_AB0 (x y : Fin n) :
    ((pr (C0 U X k v) x y).A = U.a x y ∧ (pr (C0 U X k v) x y).B = U.b x y) ∨
    ((pr (C0 U X k v) x y).A = U.a y x ∧ (pr (C0 U X k v) x y).B = U.b y x) :=
  pr_AB (C0 U X k v) x y

lemma S20 {x y : Fin n} (hx : ¬ isRes (Resents U X) x) (hxy : Resents U X x y) :
    piece (C0 U X k v) y x y = U.a y x ∧ piece (C0 U X k v) x x y = U.b y x ∧
      ∀ l, l ≠ x → l ≠ y → piece (C0 U X k v) l x y = ∅ :=
  S2 (C0 U X k v) hx hxy

lemma S30 {x y : Fin n} (hx : ¬ isRes (Resents U X) x) (hy : isRes (Resents U X) y)
    (hxy : ¬ Resents U X x y) (hxk : x ≠ k) :
    piece (C0 U X k v) x x y = U.a x y ∧ piece (C0 U X k v) k x y = U.b x y ∧
      ∀ l, l ≠ x → l ≠ k → piece (C0 U X k v) l x y = ∅ :=
  S3 (C0 U X k v) hx hy hxy hxk

lemma S3k0 {y : Fin n} (hx : ¬ isRes (Resents U X) k) (hy : isRes (Resents U X) y)
    (hxy : ¬ Resents U X k y) :
    piece (C0 U X k v) k k y = U.a k y ∧ piece (C0 U X k v) (par (Resents U X) y) k y = U.b k y ∧
      ∀ l, l ≠ k → l ≠ par (Resents U X) y → piece (C0 U X k v) l k y = ∅ :=
  S3k (C0 U X k v) hx hy hxy

/-- rule (iii) for any root `x` (either `k` or not). -/
lemma S3any {x y : Fin n} (hx : ¬ isRes (Resents U X) x) (hy : isRes (Resents U X) y)
    (hxy : ¬ Resents U X x y) : piece (C0 U X k v) x x y = U.a x y := by
  by_cases hxk : x = k
  · subst hxk; exact (S3k0 hx hy hxy).1
  · exact (S30 hx hy hxy hxk).1

lemma Sk0 {p : Fin n} (hk : ¬ isRes (Resents U X) k) (hp : ¬ isRes (Resents U X) p) (hpk : p ≠ k) :
    (possG U X k p → piece (C0 U X k v) k k p = U.a k p ∧ piece (C0 U X k v) p k p = U.b k p) ∧
    (¬ possG U X k p → piece (C0 U X k v) p k p = U.a p k ∧ piece (C0 U X k v) k k p = U.b p k) ∧
    ∀ l, l ≠ k → l ≠ p → piece (C0 U X k v) l k p = ∅ :=
  Sk (C0 U X k v) hk hp hpk

lemma S40 {x y : Fin n} (hx : isRes (Resents U X) x) (hy : isRes (Resents U X) y)
    (hp : par (Resents U X) x = par (Resents U X) y) (hvk : v ≠ k) :
    ((piece (C0 U X k v) (par (Resents U X) x) x y = U.a x y ∧
        piece (C0 U X k v) (wS (C0 U X k v) (par (Resents U X) x)) x y = U.b x y) ∨
      (piece (C0 U X k v) (par (Resents U X) x) x y = U.a y x ∧
        piece (C0 U X k v) (wS (C0 U X k v) (par (Resents U X) x)) x y = U.b y x)) ∧
      ∀ l, l ≠ par (Resents U X) x → l ≠ wS (C0 U X k v) (par (Resents U X) x) →
        piece (C0 U X k v) l x y = ∅ :=
  S4 (C0 U X k v) hx hy hp hvk

lemma S50 {x y : Fin n} (hx : isRes (Resents U X) x) (hy : isRes (Resents U X) y)
    (hp : par (Resents U X) x ≠ par (Resents U X) y) :
    ((piece (C0 U X k v) k x y = U.a x y ∧
        piece (C0 U X k v) (wB (C0 U X k v) x y) x y = U.b x y ∧
        ∀ l, l ≠ k → l ≠ wB (C0 U X k v) x y → piece (C0 U X k v) l x y = ∅) ∨
      (piece (C0 U X k v) k x y = U.a y x ∧
        piece (C0 U X k v) (wB (C0 U X k v) y x) x y = U.b y x ∧
        ∀ l, l ≠ k → l ≠ wB (C0 U X k v) y x → piece (C0 U X k v) l x y = ∅)) :=
  S5 (C0 U X k v) hx hy hp

lemma wS_eq (p : Fin n) : wS (C0 U X k v) p = if p = k then v else k := rfl

lemma wB_cases0 (x y : Fin n) :
    (par (Resents U X) x = k ∧ wB (C0 U X k v) x y = par (Resents U X) y) ∨
    (par (Resents U X) x ≠ k ∧ par (Resents U X) y = k ∧
      wB (C0 U X k v) x y = par (Resents U X) x) ∨
    (par (Resents U X) x ≠ k ∧ par (Resents U X) y ≠ k ∧ ucR U X y (par (Resents U X) x) ∧
      wB (C0 U X k v) x y = par (Resents U X) x) ∨
    (par (Resents U X) x ≠ k ∧ par (Resents U X) y ≠ k ∧ ¬ ucR U X y (par (Resents U X) x) ∧
      wB (C0 U X k v) x y = par (Resents U X) y) :=
  wB_cases (C0 U X k v) x y

lemma wS_root (F : GFacts U X k v) (p : Fin n) :
    ¬ isRes (Resents U X) (wS (C0 U X k v) p) := by
  rcases wS_mem (C0 U X k v) p with h | h <;> rw [h]
  · exact F.hv
  · exact F.hk

lemma wB_root (F : GFacts U X k v) {x y : Fin n} (hx : isRes (Resents U X) x)
    (hy : isRes (Resents U X) y) : ¬ isRes (Resents U X) (wB (C0 U X k v) x y) := by
  rcases wB_mem (C0 U X k v) x y with h | h <;> rw [h]
  · exact F.par_root hx
  · exact F.par_root hy

/-- What a resented agent receives, root-side case. -/
lemma piece_res_aux (F : GFacts U X k v) {q x y : Fin n} (hq : isRes (Resents U X) q)
    (hx : ¬ isRes (Resents U X) x) (hxy : x ≠ y) :
    piece (C0 U X k v) q x y ⊆ U.a q (par (Resents U X) q) := by
  have hqx : q ≠ x := ne_of_root hx hq
  by_cases hy : isRes (Resents U X) y
  · by_cases hr : Resents U X x y
    · obtain ⟨h1, -, h3⟩ := S20 (k := k) (v := v) hx hr
      by_cases hqy : q = y
      · subst hqy
        have : x = par (Resents U X) q := F.uniq _ _ _ hr (par_spec _ hq)
        rw [h1, this]
      · rw [h3 q hqx hqy]; exact Finset.empty_subset _
    · by_cases hxk : x = k
      · subst hxk
        obtain ⟨-, -, h3⟩ := S3k0 (v := v) hx hy hr
        rw [h3 q hqx (ne_of_root (F.par_root hy) hq)]
        exact Finset.empty_subset _
      · obtain ⟨-, -, h3⟩ := S30 (v := v) hx hy hr hxk
        rw [h3 q hqx (ne_of_root F.hk hq)]; exact Finset.empty_subset _
  · rw [piece_eq]
    rcases S1_recv0 (k := k) (v := v) hx hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [pieceR_none' h1 h2 hqx (ne_of_root hy hq)]; exact Finset.empty_subset _
    · rw [pieceR_none' h1 h2 (ne_of_root hy hq) hqx]; exact Finset.empty_subset _

lemma piece_res_sub (F : GFacts U X k v) {q : Fin n} (hq : isRes (Resents U X) q) (x y : Fin n) :
    piece (C0 U X k v) q x y ⊆ U.a q (par (Resents U X) q) := by
  by_cases hxy : x = y
  · subst hxy; rw [piece_self0]; exact Finset.empty_subset _
  by_cases hx : isRes (Resents U X) x
  · by_cases hy : isRes (Resents U X) y
    · by_cases hp : par (Resents U X) x = par (Resents U X) y
      · obtain ⟨-, h⟩ := S40 hx hy hp F.hvk
        rw [h q (ne_of_root (F.par_root hx) hq) (ne_of_root (wS_root F _) hq)]
        exact Finset.empty_subset _
      · rcases S50 (v := v) hx hy hp with ⟨-, -, h⟩ | ⟨-, -, h⟩
        · rw [h q (ne_of_root F.hk hq) (ne_of_root (wB_root F hx hy) hq)]
          exact Finset.empty_subset _
        · rw [h q (ne_of_root F.hk hq) (ne_of_root (wB_root F hy hx) hq)]
          exact Finset.empty_subset _
    · rw [piece_comm _ q x y hxy]
      exact piece_res_aux F hq hy (fun e => hxy e.symm)
  · exact piece_res_aux F hq hx hxy

lemma dump_res (F : GFacts U X k v) {q : Fin n} (hq : IsResented U X q) :
    dump (C0 U X k v) q = X q := by
  have hq' : isRes (Resents U X) q := hq
  rw [F.basic.2.2.2 _ _ (par_spec _ hq')]
  apply Finset.Subset.antisymm
  · intro g hg
    unfold dump at hg
    rw [Finset.mem_biUnion] at hg
    obtain ⟨⟨x, y⟩, -, h⟩ := hg
    exact piece_res_sub F hq' x y h
  · have h := (S20 (k := k) (v := v) (x := par (Resents U X) q) (y := q) (F.par_root hq')
      (par_spec _ hq')).1
    rw [← h]; exact piece_sub_dump0 _ _ _

/-- the keep property for two roots, none of them `k` (as in the general case). -/
lemma keep_nk (F : GFacts U X k v) {x y : Fin n} (hx : ¬ isRes (Resents U X) x)
    (hy : ¬ isRes (Resents U X) y) (hxy : x ≠ y) (hxk : x ≠ k) (hyk : y ≠ k) :
    X x ∩ I.graph.Eij x y ⊆ piece (C0 U X k v) x x y :=
  S1_keep (C0 U X k v) hx hy hxy hxk hyk F.unit (F.alloc hxy) hcov0

/-- clause 3(a),(b) of the dumping structure for two roots. -/
lemma root_keep (F : GFacts U X k v) {p q : Fin n} (hp : ¬ isRes (Resents U X) p)
    (hq : ¬ isRes (Resents U X) q) (hpq : p ≠ q) :
    (U.a p q ⊆ X p → U.a p q ⊆ piece (C0 U X k v) p p q) ∧
    (U.b q p ⊆ X p → U.a p q ⊆ piece (C0 U X k v) p p q ∨
      U.b q p ⊆ piece (C0 U X k v) p p q) := by
  have hqp : q ≠ p := fun e => hpq e.symm
  by_cases hpk : p = k
  · -- p = k
    subst hpk
    obtain ⟨S1, S2', -⟩ := Sk0 (v := v) hp hq hqp
    by_cases hposs : possG U X p q
    · obtain ⟨h1, -⟩ := S1 hposs
      rw [h1]
      exact ⟨fun _ => le_refl _, fun _ => Or.inl (le_refl _)⟩
    · obtain ⟨-, h2⟩ := S2' hposs
      rw [h2]
      refine ⟨fun hsub => ?_, fun _ => Or.inr (le_refl _)⟩
      have hsub' : U.a p q ⊆ X p ∩ I.graph.Eij p q := Finset.subset_inter hsub (a_sub p q)
      rcases F.unit p q hpq with h | h | h
      · by_cases hne : (U.a p q).Nonempty
        · exact absurd ⟨hne, h⟩ hposs
        · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; exact Finset.empty_subset _
      · rw [h] at hsub'; exact hsub'
      · rw [h] at hsub'; rw [Finset.subset_empty.1 hsub']; exact Finset.empty_subset _
  by_cases hqk : q = k
  · -- q = k
    subst hqk
    obtain ⟨S1, S2', -⟩ := Sk0 (v := v) hq hp hpk
    rw [piece_comm _ p p q hpq]
    by_cases hposs : possG U X q p
    · obtain ⟨-, h1⟩ := S1 hposs
      rw [h1]
      refine ⟨fun hsub => ?_, fun _ => Or.inr (le_refl _)⟩
      -- `q = k` holds `a_{k,p}`, so `a_{p,k} ⊆ X_p` lies in `b_{k,p}`
      have hposs' := hposs.2
      intro g hg
      have hgE : g ∈ I.graph.Eij q p := by rw [Eij_comm]; exact a_sub p q hg
      have : g ∈ U.a q p ∪ U.b q p := by rw [U.cover]; exact hgE
      rcases Finset.mem_union.1 this with h | h
      · exfalso
        rw [← hposs'] at h
        have hgp : g ∈ X p := hsub hg
        have hdis : Disjoint (X p) (X q) := F.alloc hpq
        exact Finset.disjoint_left.1 hdis hgp (Finset.mem_inter.1 h).1
      · exact h
    · obtain ⟨h2, -⟩ := S2' hposs
      rw [h2]
      exact ⟨fun _ => le_refl _, fun _ => Or.inl (le_refl _)⟩
  · -- neither is `k`
    have hk := keep_nk F hp hq hpq hpk hqk
    refine ⟨fun hsub => (Finset.subset_inter hsub (a_sub p q)).trans hk, fun hsub => Or.inr ?_⟩
    have hb : U.b q p ⊆ I.graph.Eij p q := by rw [Eij_comm]; exact b_sub q p
    exact (Finset.subset_inter hsub hb).trans hk

theorem dumpStructure (F : GFacts U X k v) :
    DumpingStructure U X (dump (C0 U X k v)) ∅ := by
  have hroot : ∀ p q, (C0 U X k v).res p q → ¬ isRes (C0 U X k v).res p := F.root
  have hk' : ¬ isRes (C0 U X k v).res (C0 U X k v).k := F.hk
  have hvk' : (C0 U X k v).v ≠ (C0 U X k v).k := F.hvk
  have hne : ∀ x y, x ≠ y → (pr (C0 U X k v) x y).ra ≠ (pr (C0 U X k v) x y).rb :=
    fun x y h => pr_ne (C0 U X k v) hroot hk' hvk' h
  refine ⟨dump_alloc (C0 U X k v) hcov0 hroot hk' hvk' U.disjoint, dump_complete (C0 U X k v) hcov0,
    by simp, ?_, by simp, ?_, ?_, ?_, ?_⟩
  · -- clause 1
    intro p r hpr hp hr
    refine ⟨_, _, pr_AB0 (X := X) (k := k) (v := v) p r, ?_⟩
    unfold Holds
    rw [dump_inter_Eij0, dump_inter_Eij0, piece_comm _ r r p (fun e => hpr e.symm), piece_eq,
      piece_eq]
    rcases S1_recv0 (k := k) (v := v) (x := p) (y := r) hp hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨pieceR_of_ra h1 (hne p r hpr), pieceR_of_rb h2 (hne p r hpr)⟩
    · right; exact ⟨pieceR_of_rb h2 (hne p r hpr), pieceR_of_ra h1 (hne p r hpr)⟩
  · -- clause 3
    intro p hp
    have hp' : ¬ isRes (Resents U X) p := hp
    refine ⟨?_, ?_, ?_⟩
    · intro q hsub
      by_cases hqp : q = p
      · subst hqp; rw [a_self]; exact Finset.empty_subset _
      by_cases hq : isRes (Resents U X) q
      · by_cases hr : Resents U X p q
        · exfalso
          have := I.mono p _ _ hsub
          exact absurd hr.2 (not_lt.2 this)
        · rw [← S3any hp' hq hr]; exact piece_sub_dump0 _ _ _
      · exact ((root_keep F hp' hq (fun e => hqp e.symm)).1 hsub).trans (piece_sub_dump0 _ _ _)
    · intro q hsub
      by_cases hqp : q = p
      · subst hqp; left; rw [a_self]; exact Finset.empty_subset _
      by_cases hq : isRes (Resents U X) q
      · by_cases hr : Resents U X p q
        · right
          rw [← (S20 (k := k) (v := v) (x := p) (y := q) hp' hr).2.1]
          exact piece_sub_dump0 _ _ _
        · left; rw [← S3any hp' hq hr]; exact piece_sub_dump0 _ _ _
      · rcases (root_keep F hp' hq (fun e => hqp e.symm)).2 hsub with h | h
        · left; exact h.trans (piece_sub_dump0 _ _ _)
        · right; exact h.trans (piece_sub_dump0 _ _ _)
    · intro q hq
      have hq' : isRes (Resents U X) q := hq
      refine ⟨fun hr => ?_, fun r hr hrp => ?_⟩
      · unfold Holds
        rw [dump_inter_Eij0]
        exact (S20 (k := k) (v := v) (x := p) (y := q) hp' hr).2.1
      · have hpq : ¬ Resents U X p q := fun h => hrp (F.uniq _ _ _ hr h)
        unfold Holds
        rw [dump_inter_Eij0]
        exact S3any hp' hq' hpq
  · -- clause 4
    intro i j hij
    refine ⟨_, _, pr_AB0 (X := X) (k := k) (v := v) i j, fun l => ?_⟩
    rw [dump_inter_Eij0, piece_eq]
    exact pieceR_cases (hne i j hij) l
  · -- unallocated goods go to roots
    intro g hg l hl hres
    rw [dump_res F hres] at hl
    exact hg (by unfold allocated; exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, hl⟩)
  · -- clause 5
    intro q hq; exact dump_res F hq

end R

end EFXMultigraph.GA3

set_option autoImplicit false
set_option linter.unusedVariables false

open Classical

namespace EFXMultigraph.GA3

open EFXMultigraph

variable {n m : ℕ}

section V

variable {I : MultigraphInstance n m} {U : UnitBundles I} {X : Alloc n m} {k v : Fin n}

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

lemma vle_empty (i : Fin n) (B : Finset (Fin m)) : I.v i ∅ ≤ I.v i B :=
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

/-- Piecewise comparison of two bundles of goods incident to `i`. -/
lemma pw_le (hI : I.Cancelable) (i : Fin n) (S T : Fin n → Finset (Fin m))
    (hS : ∀ j, S j ⊆ I.graph.Eij i j) (hT : ∀ j, T j ⊆ I.graph.Eij i j)
    (hle : ∀ j, I.v i (S j) ≤ I.v i (T j)) :
    I.v i (Finset.univ.biUnion S) ≤ I.v i (Finset.univ.biUnion T) :=
  block hI i Finset.univ (fun j => I.graph.Eij i j) S T (fun j _ => hS j) (fun j _ => hT j)
    (fun j _ j' _ h => Eij_disj' I.graph h) (fun j _ => hle j)

lemma dump_inter_E0 (l i : Fin n) :
    dump (C0 U X k v) l ∩ I.graph.E i =
      (Finset.univ : Finset (Fin n)).biUnion (fun j => piece (C0 U X k v) l i j) :=
  dump_inter_E (C0 U X k v) hcov0 l i

lemma envy_bound (hI : I.Cancelable) {i p : Fin n} (T : Fin n → Finset (Fin m))
    (Z : Finset (Fin m)) (hT : ∀ j, T j ⊆ I.graph.Eij i j) (hTZ : ∀ j, T j ⊆ Z)
    (hle : ∀ j, I.v i (piece (C0 U X k v) p i j) ≤ I.v i (T j)) :
    I.v i (dump (C0 U X k v) p) ≤ I.v i Z := by
  rw [I.supported i, dump_inter_E0]
  refine le_trans (pw_le hI i _ T (fun j => piece_sub0 _ _ _) hT hle) ?_
  apply I.mono; intro g hg; rw [Finset.mem_biUnion] at hg
  obtain ⟨j, -, hj⟩ := hg; exact hTZ j hj

lemma piece_le_a (F : GFacts U X k v) (l i j : Fin n) :
    I.v i (piece (C0 U X k v) l i j) ≤ I.v i (U.a i j) := by
  by_cases hij : i = j
  · subst hij; rw [piece_self0]
    exact vle_a i i ∅ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  rw [piece_eq]
  have hne := pr_ne (C0 U X k v) F.root F.hk F.hvk hij
  rcases pieceR_cases hne l with h | h | h <;> rw [h]
  · exact vle_a i j ∅ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · rcases pr_AB0 (X := X) (k := k) (v := v) i j with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;>
      exact vle_a i j _ (by simp)
  · rcases pr_AB0 (X := X) (k := k) (v := v) i j with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;>
      exact vle_a i j _ (by simp)

lemma a_nonempty_b (hb : IsBasic U X) {p q : Fin n} (h : Resents U X p q) :
    (U.a q p).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hXq : X q = ∅ := by rw [hb.2.2.2 p q h, hne]
  have hpq : p ≠ q := h.1
  have hE : I.graph.Eij p q = U.b q p := by rw [Eij_comm, ← U.cover, hne, Finset.empty_union]
  have hlt := h.2
  have hsub : U.a p q ⊆ I.graph.Eij p q := a_sub p q
  rcases (hb.2.1 p).1 q (fun e => hpq e.symm) with h1 | h1 | h1
  · have : U.a p q ⊆ X p := by rw [← h1]; exact Finset.inter_subset_left
    exact absurd hlt (not_lt.2 (I.mono p _ _ this))
  · have : U.a p q ⊆ X p := by
      intro g hg
      have := hsub hg
      rw [hE, ← h1] at this
      exact (Finset.mem_inter.1 this).1
    exact absurd hlt (not_lt.2 (I.mono p _ _ this))
  · have hdis : Disjoint (U.a p q) (allocated X) := by
      rw [Finset.disjoint_left]
      intro g hg hal
      unfold allocated at hal
      rw [Finset.mem_biUnion] at hal
      obtain ⟨l, -, hl⟩ := hal
      have hgE : g ∈ I.graph.Eij p q := hsub hg
      have hlE : g ∈ I.graph.E l := hb.1.2 l hl
      rw [mem_E] at hlE
      rw [mem_Eij] at hgE
      rw [hgE] at hlE
      rcases Sym2.mem_iff.1 hlE with hl' | hl'
      · rw [hl'] at hl
        have : g ∈ X p ∩ I.graph.Eij p q := Finset.mem_inter.2 ⟨hl, (mem_Eij _).2 hgE⟩
        rw [h1] at this; simp at this
      · rw [hl', hXq] at hl; simp at hl
    have := (hb.2.1 p).2 (U.a p q) ⟨p, q, hpq, Or.inl rfl⟩ hdis
    exact absurd hlt (not_lt.2 this)

lemma a_nonempty (F : GFacts U X k v) {p q : Fin n} (h : Resents U X p q) : (U.a q p).Nonempty :=
  a_nonempty_b F.basic h

lemma Aset_disj (F : GFacts U X k v) {p q : Fin n} (h : Resents U X p q) :
    Disjoint (I.graph.Eij q p) (Aset U X q) := by
  have hXq : X q ∩ I.graph.Eij q p = U.a q p := by
    rw [F.basic.2.2.2 p q h]; exact Finset.inter_eq_left.2 (a_sub q p)
  have hjp : ∀ j, X q ∩ I.graph.Eij q j = ∅ → j ≠ p := by
    intro j hj e; subst e; rw [hXq] at hj
    exact (a_nonempty F h).ne_empty hj
  have hd : ∀ j, j ≠ p → Disjoint (I.graph.Eij q p) (I.graph.Eij q j) := fun j hj =>
    Eij_disj' I.graph (fun e => hj e.symm)
  unfold Aset
  rw [Finset.disjoint_union_right]
  constructor
  · rw [Finset.disjoint_biUnion_right]
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact (hd j (hjp j hj.2.1)).mono_right (a_sub q j)
  · rw [Finset.disjoint_biUnion_right]
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact (hd j (hjp j hj.2.1)).mono_right Finset.sdiff_subset

theorem dumpProps (hI : I.Cancelable) (F : GFacts U X k v) (h1 : IsHeightOne U X)
    (h9 : FP9 U X) : DumpingProperties U X := by
  refine ⟨h1, fun p q h => ⟨F.basic.2.2.2 p q h, ?_⟩⟩
  have h1 : I.v q (Aset U X q ∪ U.b p q) ≤ I.v q (X q) := h9 p q h
  have hdis : Disjoint (U.b q p ∪ U.b p q) (Aset U X q ∪ Aset U X q) := by
    rw [Finset.union_self]
    apply (Aset_disj F h).mono_left
    apply Finset.union_subset (b_sub q p)
    rw [Eij_comm]; exact b_sub p q
  have h2 := observation_2_1 I.toFairDivisionInstance q (hI q) (U.b q p) (U.b p q)
    (Aset U X q) (Aset U X q) ((U.balanced q p).2.trans (min_le_right _ _)) (le_refl _) hdis
  rw [Finset.union_comm (Aset U X q)] at h1
  exact h2.trans h1

lemma Aset_inter (r j : Fin n) (hj : j ≠ r) :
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
        by_contra hne; exact Finset.disjoint_left.mp (Eij_disj' I.graph hne) hgE' hE
      subst this
      simp [h1, h2, hga]
    · have hgE' : g ∈ I.graph.Eij r j' := (Finset.mem_sdiff.mp hga).1
      have : j' = j := by
        by_contra hne; exact Finset.disjoint_left.mp (Eij_disj' I.graph hne) hgE' hE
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

lemma Aset_inter_a {i j : Fin n} (hij : i ≠ j) (h1 : X i ∩ I.graph.Eij i j = ∅)
    (h2 : X j ∩ I.graph.Eij i j = ∅) : Aset U X i ∩ I.graph.Eij i j = U.a i j := by
  rw [Aset_inter i j (fun e => hij e.symm), if_pos h1, if_pos h2]

/-- `b_{j,i} ⪯_i A_i(X) ∩ E_{i,j}` when `i` holds nothing of `E_{i,j}`. -/
lemma Aset_inter_ge_b (F : GFacts U X k v) {i j : Fin n} (hij : i ≠ j)
    (h1 : X i ∩ I.graph.Eij i j = ∅) :
    I.v i (U.b j i) ≤ I.v i (Aset U X i ∩ I.graph.Eij i j) := by
  rw [Aset_inter i j (fun e => hij e.symm), if_pos h1]
  have hE : I.graph.Eij j i = I.graph.Eij i j := Eij_comm _ _ _
  split_ifs with h2
  · exact vle_a i j _ (by simp)
  · rcases F.unit j i (fun e => hij e.symm) with h | h | h
    · -- `X_j ∩ E = a_{j,i}`, so `E \ X_j = b_{j,i}`
      have : I.graph.Eij i j \ X j = U.b j i := by
        ext g; constructor
        · intro hg
          obtain ⟨hgE, hgX⟩ := Finset.mem_sdiff.mp hg
          have : g ∈ U.a j i ∪ U.b j i := by rw [U.cover, hE]; exact hgE
          rcases Finset.mem_union.mp this with h' | h'
          · exfalso; rw [← h] at h'; exact hgX (Finset.mem_inter.mp h').1
          · exact h'
        · intro hg
          have hgE : g ∈ I.graph.Eij i j := by rw [← hE]; exact b_sub j i hg
          refine Finset.mem_sdiff.mpr ⟨hgE, fun hgX => ?_⟩
          have : g ∈ X j ∩ I.graph.Eij j i := Finset.mem_inter.mpr ⟨hgX, by rw [hE]; exact hgE⟩
          rw [h] at this
          exact Finset.disjoint_left.mp (U.disjoint j i) this hg
      rw [this]
    · -- `X_j ∩ E = b_{i,j}`, so `E \ X_j = a_{i,j}`
      have : I.graph.Eij i j \ X j = U.a i j := by
        ext g; constructor
        · intro hg
          obtain ⟨hgE, hgX⟩ := Finset.mem_sdiff.mp hg
          have : g ∈ U.a i j ∪ U.b i j := by rw [U.cover]; exact hgE
          rcases Finset.mem_union.mp this with h' | h'
          · exact h'
          · exfalso; rw [← h] at h'; exact hgX (Finset.mem_inter.mp h').1
        · intro hg
          have hgE : g ∈ I.graph.Eij i j := a_sub i j hg
          refine Finset.mem_sdiff.mpr ⟨hgE, fun hgX => ?_⟩
          have : g ∈ X j ∩ I.graph.Eij j i := Finset.mem_inter.mpr ⟨hgX, by rw [hE]; exact hgE⟩
          rw [h] at this
          exact Finset.disjoint_left.mp (U.disjoint i j) hg this
      rw [this]; exact vle_a i j _ (by simp)
    · rw [hE] at h; exact absurd h h2

lemma mem_Dset {j i : Fin n} (hj : IsResented U X j) : U.b j i ⊆ Dset U X i := by
  intro g hg; unfold Dset; rw [Finset.mem_biUnion]
  exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, hg⟩

/-- A resented agent `q` holds nothing from `E_{q,j}` for `j ≠ par q`. -/
lemma res_inter_empty (F : GFacts U X k v) {q j : Fin n} (hq : isRes (Resents U X) q)
    (hj : j ≠ par (Resents U X) q) : X q ∩ I.graph.Eij q j = ∅ := by
  rw [F.basic.2.2.2 _ _ (par_spec _ hq)]
  exact Finset.disjoint_iff_inter_eq_empty.mp
    ((Eij_disj' I.graph (fun e => hj e.symm)).mono_left (a_sub _ _))

/-- A root which resents somebody weak most-resents some agent. -/
lemma exists_wmr (F : GFacts U X k v) (h1 : IsHeightOne U X) {p j : Fin n}
    (hpj : Resents U X p j) : ∃ w, WeakMostResents U X p w := by
  obtain ⟨w, -, hw⟩ := Finset.exists_max_image Finset.univ (fun w => I.v p (U.a p w))
    ⟨j, Finset.mem_univ _⟩
  have hlt : I.v p (X p) < I.v p (U.a p w) := lt_of_lt_of_le hpj.2 (hw j (Finset.mem_univ _))
  have hpw : p ≠ w := by
    intro e; subst e; rw [a_self] at hlt
    exact absurd hlt (not_lt.2 (I.mono p _ _ (Finset.empty_subset _)))
  have hr : Resents U X p w := ⟨hpw, hlt⟩
  exact ⟨w, F.root _ _ hpj, fun z hz => h1.2 p w z hr hz, F.basic.2.2.2 p w hr,
    fun j => hw j (Finset.mem_univ _)⟩

end V

end EFXMultigraph.GA3

set_option autoImplicit false
set_option linter.unusedVariables false

open Classical

namespace EFXMultigraph.GA3

open EFXMultigraph

variable {n m : ℕ}

section C

variable {I : MultigraphInstance n m} {U : UnitBundles I}

lemma memb_iff (i j : Fin n) (g : Fin m) :
    g ∈ U.b i j ↔ g ∈ I.graph.Eij i j ∧ g ∉ U.a i j := by
  constructor
  · intro hg; exact ⟨b_sub i j hg, fun ha => Finset.disjoint_left.1 (U.disjoint i j) ha hg⟩
  · rintro ⟨hE, ha⟩
    rw [← U.cover] at hE
    rcases Finset.mem_union.1 hE with h | h
    · exact absurd h ha
    · exact h

lemma mema_iff (i j : Fin n) (g : Fin m) :
    g ∈ U.a i j ↔ g ∈ I.graph.Eij i j ∧ g ∉ U.b i j := by
  constructor
  · intro hg; exact ⟨a_sub i j hg, fun hb => Finset.disjoint_left.1 (U.disjoint i j) hg hb⟩
  · rintro ⟨hE, hb⟩
    rw [← U.cover] at hE
    rcases Finset.mem_union.1 hE with h | h
    · exact h
    · exact absurd h hb

/-- If `a_{i,j} = b_{j,i}` then `b_{i,j} = a_{j,i}`. -/
lemma coinc {i j : Fin n} (h : U.a i j = U.b j i) : U.b i j = U.a j i := by
  ext g
  rw [memb_iff, h, mema_iff j i, Eij_comm _ i j]

end C

section H

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) (k u v : Fin n)

/-- The hypotheses of the dumping phase of Lemma G.10. -/
structure Hyp : Prop where
  nd : [k, u, v].Nodup
  h9 : FP9 U X
  hA : ¬ CondA U X
  h1 : FP1 U X
  h3 : ∀ p, p ≠ u → Possesses I.graph X k p (U.a k p) → U.a k p = U.b p k
  h4 : FP4 U X u v
  h5 : FP5 U X k u v
  h7 : FP7 U X k
  h8 : ∀ r j i : Fin n, Resents U X k r → WeakMostResents U X j i → j ≠ k →
    (j = v ∨ ∃ w, Resents U X j w) → I.v r (U.a j r ∪ Dset U X r) ≤ I.v r (X r)

variable {U X k u v}

lemma Hyp.ku (H : Hyp U X k u v) : k ≠ u := by
  have := H.nd; simp at this; exact this.1.1

lemma Hyp.kv (H : Hyp U X k u v) : k ≠ v := by
  have := H.nd; simp at this; exact this.1.2

lemma Hyp.uv (H : Hyp U X k u v) : u ≠ v := by
  have := H.nd; simp at this; exact this.2

lemma Hyp.root (H : Hyp U X k u v) : ∀ p q, Resents U X p q → ¬ isRes (Resents U X) p := by
  rintro p q hpq ⟨w, hw⟩; exact H.h1.2 w p q hw hpq

lemma Hyp.u_nores (H : Hyp U X k u v) : ∀ w, ¬ Resents U X u w := H.h4.1.2.1

lemma Hyp.Xu (H : Hyp U X k u v) : X u = U.a u v := H.h4.1.2.2.1

lemma Hyp.v_root (H : Hyp U X k u v) : ¬ isRes (Resents U X) v := H.h4.1.1

/-- Unique parents (Observation 2.12) and the basic facts. -/
lemma Hyp.facts0 (hI : I.Cancelable) (H : Hyp U X k u v) :
    ∀ k k' q, Resents U X k q → Resents U X k' q → k = k' := by
  intro a b q h1 h2; exact observation_2_12 I hI U X H.h1.1 q a b h1 h2

/-- `k` is not resented. -/
lemma Hyp.k_root (H : Hyp U X k u v) : ¬ isRes (Resents U X) k := by
  rintro ⟨r, hr⟩
  have hb := H.h1.1
  have hne := a_nonempty_b hb hr
  have hXk : X k = U.a k r := hb.2.2.2 r k hr
  have hrk : r ≠ k := hr.1
  by_cases hru : r = u
  · subst hru; exact H.u_nores k hr
  have hc : U.a k r = U.b r k := H.h3 r hru ⟨hne, by
    unfold Holds; rw [hXk]; exact Finset.inter_eq_left.2 (a_sub k r)⟩
  have hc' : U.b k r = U.a r k := coinc hc
  have hlt := hr.2
  rcases (hb.2.1 r).1 k (fun e => hrk e.symm) with h1 | h1 | h1
  · have : U.a r k ⊆ X r := by rw [← h1]; exact Finset.inter_subset_left
    exact absurd hlt (not_lt.2 (I.mono r _ _ this))
  · have : U.a r k ⊆ X r := by rw [← hc', ← h1]; exact Finset.inter_subset_left
    exact absurd hlt (not_lt.2 (I.mono r _ _ this))
  · have hdis : Disjoint (U.a r k) (allocated X) := by
      rw [Finset.disjoint_left]
      intro g hg hal
      unfold allocated at hal
      rw [Finset.mem_biUnion] at hal
      obtain ⟨l, -, hl⟩ := hal
      have hgE : g ∈ I.graph.Eij r k := a_sub r k hg
      have hlE : g ∈ I.graph.E l := hb.1.2 l hl
      rw [mem_E] at hlE
      rw [mem_Eij] at hgE
      rw [hgE] at hlE
      rcases Sym2.mem_iff.1 hlE with hl' | hl'
      · rw [hl'] at hl
        have : g ∈ X r ∩ I.graph.Eij r k := Finset.mem_inter.2 ⟨hl, (mem_Eij _).2 hgE⟩
        rw [h1] at this; simp at this
      · rw [hl', hXk, hc] at hl
        exact Finset.disjoint_left.1 (U.disjoint r k) hg hl
    have := (hb.2.1 r).2 (U.a r k) ⟨r, k, hrk, Or.inl rfl⟩ hdis
    exact absurd hlt (not_lt.2 this)

lemma Hyp.facts (hI : I.Cancelable) (H : Hyp U X k u v) : GFacts U X k v :=
  ⟨H.h1.1, H.root, H.facts0 hI, H.k_root, H.v_root, H.kv.symm⟩

/-- What `k` and a root `i ≠ k, u` receive from `E_{k,i}` (in the coincidence case
`a_{k,i} = b_{i,k}` the two branches of the dumping rule give the same pieces). -/
lemma Hyp.kpieces (hI : I.Cancelable) (H : Hyp U X k u v) {i : Fin n}
    (hi : ¬ isRes (Resents U X) i) (hik : i ≠ k) (hiu : i ≠ u) :
    piece (C0 U X k v) i k i = U.a i k ∧ piece (C0 U X k v) k k i = U.b i k := by
  have F := H.facts hI
  obtain ⟨h1, h2, -⟩ := Sk0 (v := v) F.hk hi hik
  by_cases hp : possG U X k i
  · obtain ⟨e1, e2⟩ := h1 hp
    have hc : U.a k i = U.b i k := H.h3 i hiu hp
    exact ⟨e2.trans (coinc hc), e1.trans hc⟩
  · exact h2 hp

/-- If `u` is resented then `v → u`. -/
lemma Hyp.u_par (H : Hyp U X k u v) (hu : isRes (Resents U X) u) : Resents U X v u := by
  have hp := par_spec _ hu
  by_cases hpv : par (Resents U X) u = v
  · rw [← hpv]; exact hp
  exfalso
  have hne := a_nonempty_b H.h1.1 hp
  have e : U.a u (par (Resents U X) u) = U.a u v := by
    rw [← H.h1.1.2.2.2 _ _ hp, H.Xu]
  have hd : Disjoint (U.a u (par (Resents U X) u)) (U.a u v) :=
    ((Eij_disj' I.graph hpv).mono_left (a_sub _ _)).mono_right (a_sub _ _)
  rw [e] at hd hne
  exact (Finset.disjoint_self_iff_empty _).1 hd ▸ hne |>.ne_empty rfl

end H

section P

variable {I : MultigraphInstance n m} {U : UnitBundles I} {X : Alloc n m} {k v : Fin n}

lemma piece_rr_none {x y l : Fin n} (hx : ¬ isRes (Resents U X) x) (hy : ¬ isRes (Resents U X) y)
    (h1 : l ≠ x) (h2 : l ≠ y) : piece (C0 U X k v) l x y = ∅ := by
  rw [piece_eq]
  rcases S1_recv0 (k := k) (v := v) hx hy with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact pieceR_none' e1 e2 h1 h2
  · exact pieceR_none' e1 e2 h2 h1

/-- What a root `p ≠ k` receives from `E_{k,j}`. -/
lemma piece_p_k (F : GFacts U X k v) {p j : Fin n} (hp : ¬ isRes (Resents U X) p) (hpk : p ≠ k)
    (hjp : j ≠ p) :
    piece (C0 U X k v) p k j = if Resents U X p j then U.b k j else ∅ := by
  by_cases hjk : j = k
  · subst hjk; rw [piece_self0, if_neg (fun h => F.hk ⟨p, h⟩)]
  by_cases hj : isRes (Resents U X) j
  · by_cases hkj : Resents U X k j
    · rw [(S20 (k := k) (v := v) F.hk hkj).2.2 p hpk (fun e => hjp e.symm),
        if_neg (fun h => hpk (F.uniq _ _ _ h hkj))]
    · obtain ⟨-, h2, h3⟩ := S3k0 (v := v) F.hk hj hkj
      by_cases hpj : Resents U X p j
      · have : par (Resents U X) j = p := F.uniq _ _ _ (par_spec _ hj) hpj
        rw [if_pos hpj, ← this, h2]
      · rw [if_neg hpj]
        exact h3 p hpk (fun e => hpj (e ▸ par_spec _ hj))
  · rw [if_neg (fun h => hj ⟨p, h⟩)]
    exact piece_rr_none F.hk hj hpk (fun e => hjp e.symm)

/-- What a root `p ≠ k`, `p ≠ par q`, receives from `E_{q,j}` for a root `j ≠ p`. -/
lemma piece_q_root (F : GFacts U X k v) {q p j : Fin n} (hq : isRes (Resents U X) q)
    (hp : ¬ isRes (Resents U X) p) (hpk : p ≠ k) (hpq : ¬ Resents U X p q)
    (hj : ¬ isRes (Resents U X) j) (hjp : j ≠ p) : piece (C0 U X k v) p q j = ∅ := by
  have hpq' : p ≠ q := fun e => hp (e ▸ hq)
  rw [piece_comm _ p q j (ne_of_root hj hq)]
  by_cases hjq : Resents U X j q
  · exact (S20 (k := k) (v := v) hj hjq).2.2 p (fun e => hjp e.symm) hpq'
  · by_cases hjk : j = k
    · subst hjk
      exact (S3k0 (v := v) hj hq hjq).2.2 p (fun e => hjp e.symm)
        (fun e => hpq (e ▸ par_spec _ hq))
    · exact (S30 (v := v) hj hq hjq hjk).2.2 p (fun e => hjp e.symm) hpk

/-- A root `p ≠ k` never receives an `a`-bundle between two resented agents `q, j` unless it is
the parent of both. -/
lemma piece_qj_b (F : GFacts U X k v) {q p j : Fin n} (hq : isRes (Resents U X) q)
    (hj : isRes (Resents U X) j) (hpk : p ≠ k) (hpq : p ≠ par (Resents U X) q) (hqj : q ≠ j) :
    piece (C0 U X k v) p q j = ∅ ∨ piece (C0 U X k v) p q j = U.b q j ∨
      piece (C0 U X k v) p q j = U.b j q := by
  by_cases hpar : par (Resents U X) q = par (Resents U X) j
  · obtain ⟨h1, h2⟩ := S40 hq hj hpar F.hvk
    by_cases hw : p = wS (C0 U X k v) (par (Resents U X) q)
    · rw [hw]; rcases h1 with ⟨-, h⟩ | ⟨-, h⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · exact Or.inl (h2 p hpq hw)
  · rcases S50 (v := v) hq hj hpar with ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩
    · by_cases hw : p = wB (C0 U X k v) q j
      · rw [hw]; exact Or.inr (Or.inl h2)
      · exact Or.inl (h3 p hpk hw)
    · by_cases hw : p = wB (C0 U X k v) j q
      · rw [hw]; exact Or.inr (Or.inr h2)
      · exact Or.inl (h3 p hpk hw)

end P

end EFXMultigraph.GA3

set_option autoImplicit false
set_option linter.unusedVariables false

open Classical

namespace EFXMultigraph.GA3

open EFXMultigraph

variable {n m : ℕ}

section E

variable {I : MultigraphInstance n m} {U : UnitBundles I} {X : Alloc n m} {k u v : Fin n}

lemma L54 (hI : I.Cancelable) (H : Hyp U X k u v) :
    (∀ p, I.v p (X p) ≤ I.v p (dump (C0 U X k v) p)) ∧
    (∀ q, IsResented U X q → ∀ i, i ≠ q → ¬ StronglyEnvies I.v (dump (C0 U X k v)) i q) ∧
    (∀ p q, Resents U X p q → ¬ Envies I.v (dump (C0 U X k v)) q p) := by
  have h := lemma_5_4 I hI U X (dump (C0 U X k v)) ∅ (dumpProps hI (H.facts hI) H.h1 H.h9)
    (dumpStructure (H.facts hI))
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- `D_i(X)` contains nothing incident to a root `p`. -/
lemma Dset_disj {i p : Fin n} (hp : ¬ isRes (Resents U X) p) :
    Disjoint (I.graph.Eij i p) (Dset U X i) := by
  unfold Dset
  rw [Finset.disjoint_biUnion_right]
  intro j hj
  have hj' : isRes (Resents U X) j := (Finset.mem_filter.1 hj).2
  have hjp : j ≠ p := ne_of_root hp hj'
  refine (Eij_disj' I.graph (fun e => hjp e.symm)).mono_right ?_
  rw [Eij_comm]; exact b_sub j i

/-- From `D_i ∪ a_{i,p} ⪯_i X_i` to `a_{p,i} ∪ D_i ⪯_i X_i`. -/
lemma Q_of_uc (hI : I.Cancelable) {i p : Fin n} (hp : ¬ isRes (Resents U X) p)
    (h : I.v i (Dset U X i ∪ U.a i p) ≤ I.v i (X i)) :
    I.v i (U.a p i ∪ Dset U X i) ≤ I.v i (X i) := by
  have hdis : Disjoint (U.a p i ∪ U.a i p) (Dset U X i ∪ Dset U X i) := by
    rw [Finset.union_self]
    apply (Dset_disj (i := i) hp).mono_left
    apply Finset.union_subset
    · rw [Eij_comm]; exact a_sub p i
    · exact a_sub i p
  have h2 := observation_2_1 I.toFairDivisionInstance i (hI i) (U.a p i) (U.a i p)
    (Dset U X i) (Dset U X i) (vle_a i p _ (by simp)) (le_refl _) hdis
  rw [Finset.union_comm (U.a i p)] at h2
  exact h2.trans h

lemma noEnvy_k_root (hI : I.Cancelable) (H : Hyp U X k u v) {i : Fin n}
    (hi : ¬ isRes (Resents U X) i) (hik : i ≠ k) (hiu : i ≠ u) :
    I.v i (dump (C0 U X k v) k) ≤ I.v i (dump (C0 U X k v) i) := by
  have F := H.facts hI
  apply envy_bound hI (fun j => piece (C0 U X k v) i i j) (dump (C0 U X k v) i)
    (fun j => piece_sub0 _ _ _) (fun j => piece_sub_dump0 _ _ _)
  intro j
  by_cases hji : j = i
  · rw [hji, piece_self0, piece_self0]
  by_cases hjk : j = k
  · rw [hjk]
    obtain ⟨e1, e2⟩ := H.kpieces hI hi hik hiu
    rw [piece_comm _ k i k hik, piece_comm _ i i k hik, e1, e2]
    exact U.a_ge_b i k
  by_cases hj : isRes (Resents U X) j
  · by_cases hr : Resents U X i j
    · rw [(S20 (k := k) (v := v) hi hr).2.2 k (Ne.symm hik) (fun e => hjk e.symm)]
      exact vle_empty _ _
    · obtain ⟨e1, e2, -⟩ := S30 (v := v) hi hj hr hik
      rw [e1, e2]; exact U.a_ge_b i j
  · rw [piece_rr_none hi hj (Ne.symm hik) (fun e => hjk e.symm)]; exact vle_empty _ _

lemma noEnvy_k_u (hI : I.Cancelable) (H : Hyp U X k u v) :
    I.v u (dump (C0 U X k v) k) ≤ I.v u (dump (C0 U X k v) u) := by
  have F := H.facts hI
  have L := L54 hI H
  have hW : I.v u ((Aset U X u \ (I.graph.Eij u v ∪ I.graph.Eij u k)) ∪ U.b v u ∪ U.a u k) ≤
      I.v u (X u) := H.h5
  refine le_trans (envy_bound hI (fun j => if j = k then U.a u k else if j = v then U.b v u
      else Aset U X u ∩ I.graph.Eij u j)
    ((Aset U X u \ (I.graph.Eij u v ∪ I.graph.Eij u k)) ∪ U.b v u ∪ U.a u k) ?_ ?_ ?_)
    (hW.trans (L.1 u))
  · intro j
    split_ifs with h1 h2
    · rw [h1]; exact a_sub u k
    · rw [h2, Eij_comm]; exact b_sub v u
    · exact Finset.inter_subset_right
  · intro j
    split_ifs with h1 h2
    · exact Finset.subset_union_right
    · exact Finset.subset_union_right.trans Finset.subset_union_left
    · intro g hg
      obtain ⟨hgA, hgE⟩ := Finset.mem_inter.1 hg
      apply Finset.mem_union_left; apply Finset.mem_union_left
      refine Finset.mem_sdiff.2 ⟨hgA, fun hg' => ?_⟩
      rcases Finset.mem_union.1 hg' with h | h
      · exact Finset.disjoint_left.1 (Eij_disj' I.graph (fun e => h2 e.symm)) h hgE
      · exact Finset.disjoint_left.1 (Eij_disj' I.graph (fun e => h1 e.symm)) h hgE
  · intro j
    by_cases h1 : j = k
    · rw [if_pos h1, h1]; exact piece_le_a F k u k
    rw [if_neg h1]
    by_cases h2 : j = v
    · rw [if_pos h2, h2]
      have : piece (C0 U X k v) k u v = ∅ := by
        by_cases hu : isRes (Resents U X) u
        · have hvu := H.u_par hu
          rw [piece_comm _ k u v H.uv]
          exact (S20 (k := k) (v := v) F.hv hvu).2.2 k H.kv H.ku
        · exact piece_rr_none hu F.hv H.ku H.kv
      rw [this]; exact vle_empty _ _
    rw [if_neg h2]
    by_cases h3 : j = u
    · rw [h3, piece_self0]; exact vle_empty _ _
    have hXu : X u ∩ I.graph.Eij u j = ∅ := by
      rw [H.Xu]
      exact Finset.disjoint_iff_inter_eq_empty.mp
        ((Eij_disj' I.graph (fun e => h2 e.symm)).mono_left (a_sub u v))
    by_cases hj : isRes (Resents U X) j
    · have hXj : X j ∩ I.graph.Eij u j = ∅ := by
        rw [Eij_comm]
        exact res_inter_empty F hj (fun e => H.u_nores j (e ▸ par_spec _ hj))
      rw [Aset_inter_a (fun e => h3 e.symm) hXu hXj]; exact piece_le_a F k u j
    · by_cases hu : isRes (Resents U X) u
      · have hvu := H.u_par hu
        have hju : ¬ Resents U X j u := fun h => h2 (F.uniq _ _ _ h hvu)
        rw [piece_comm _ k u j (fun e => h3 e.symm), (S30 (v := v) hj hu hju h1).2.1]
        exact Aset_inter_ge_b F (fun e => h3 e.symm) hXu
      · rw [piece_rr_none hu hj H.ku (fun e => h1 e.symm)]; exact vle_empty _ _

/-- `a_{i,k} ⊆ A_i(X)` for a resented `i ≠ u`. -/
lemma a_sub_Aset_k (hI : I.Cancelable) (H : Hyp U X k u v) {i : Fin n}
    (hi : isRes (Resents U X) i) (hiu : i ≠ u) (hXi : X i ∩ I.graph.Eij i k = ∅) :
    U.a i k ⊆ Aset U X i ∩ I.graph.Eij i k := by
  have F := H.facts hI
  have hik : i ≠ k := ne_of_root F.hk hi
  rw [Aset_inter i k (fun e => hik e.symm), if_pos hXi]
  split_ifs with h2
  · exact le_refl _
  · intro g hg
    refine Finset.mem_sdiff.2 ⟨a_sub i k hg, fun hgX => ?_⟩
    have hE : I.graph.Eij k i = I.graph.Eij i k := Eij_comm _ _ _
    rcases F.unit k i (fun e => hik e.symm) with h | h | h
    · by_cases hne : (U.a k i).Nonempty
      · have hc : U.a k i = U.b i k := H.h3 i hiu ⟨hne, h⟩
        have : g ∈ X k ∩ I.graph.Eij k i :=
          Finset.mem_inter.2 ⟨hgX, by rw [hE]; exact a_sub i k hg⟩
        rw [h, hc] at this
        exact Finset.disjoint_left.1 (U.disjoint i k) hg this
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne, hE] at h; exact h2 h
    · have : g ∈ X k ∩ I.graph.Eij k i := Finset.mem_inter.2 ⟨hgX, by rw [hE]; exact a_sub i k hg⟩
      rw [h] at this
      exact Finset.disjoint_left.1 (U.disjoint i k) hg this
    · rw [hE] at h; exact h2 h

lemma noEnvy_k_res (hI : I.Cancelable) (H : Hyp U X k u v) {i : Fin n}
    (hi : isRes (Resents U X) i) (hiu : i ≠ u) (hki : ¬ Resents U X k i) :
    I.v i (dump (C0 U X k v) k) ≤ I.v i (dump (C0 U X k v) i) := by
  have F := H.facts hI
  have hr := par_spec _ hi
  have hrk : par (Resents U X) i ≠ k := fun e => hki (e ▸ hr)
  have hik : i ≠ k := ne_of_root F.hk hi
  rw [dump_res F hi]
  have h9 := H.h9 _ i hr
  refine le_trans (envy_bound hI (fun j => Aset U X i ∩ I.graph.Eij i j)
    (Aset U X i ∪ U.b (par (Resents U X) i) i) (fun j => Finset.inter_subset_right)
    (fun j => Finset.inter_subset_left.trans Finset.subset_union_left) ?_) h9
  intro j
  by_cases hji : j = i
  · rw [hji, piece_self0]; exact vle_empty _ _
  by_cases hjr : j = par (Resents U X) i
  · rw [hjr, piece_comm _ k i _ (ne_of_root (F.par_root hi) hi),
      (S20 (k := k) (v := v) (F.par_root hi) hr).2.2 k (Ne.symm hrk) (Ne.symm hik)]
    exact vle_empty _ _
  have hXi : X i ∩ I.graph.Eij i j = ∅ := res_inter_empty F hi hjr
  by_cases hjk : j = k
  · rw [hjk, piece_comm _ k i k hik, (S3k0 (v := v) F.hk hi hki).1]
    rw [hjk] at hXi
    exact (vle_a i k _ (by simp)).trans (I.mono i _ _ (a_sub_Aset_k hI H hi hiu hXi))
  by_cases hj : isRes (Resents U X) j
  · have hXj : X j ∩ I.graph.Eij i j = ∅ := by
      rw [Eij_comm]; exact res_inter_empty F hj (ne_of_root (F.par_root hj) hi)
    rw [Aset_inter_a (fun e => hji e.symm) hXi hXj]; exact piece_le_a F k i j
  · have hji' : ¬ Resents U X j i := fun h => hjr (F.uniq _ _ _ h hr)
    rw [piece_comm _ k i j (fun e => hji e.symm), (S30 (v := v) hj hi hji' hjk).2.1]
    exact Aset_inter_ge_b F (fun e => hji e.symm) hXi

lemma noEnvy_root_root (hI : I.Cancelable) (H : Hyp U X k u v) {i p : Fin n}
    (hi : ¬ isRes (Resents U X) i) (hp : ¬ isRes (Resents U X) p) (hik : i ≠ k) (hpk : p ≠ k)
    (hip : i ≠ p) : I.v i (dump (C0 U X k v) p) ≤ I.v i (dump (C0 U X k v) i) := by
  have F := H.facts hI
  have L := L54 hI H
  have hb : I.v i (U.a i p) ≤ I.v i (X i) := by
    by_contra hc; exact hp ⟨i, hip, lt_of_not_ge hc⟩
  refine le_trans (envy_bound hI (fun j => if j = p then U.a i p else ∅) (U.a i p) ?_ ?_ ?_)
    (hb.trans (L.1 i))
  · intro j; split_ifs with h
    · rw [h]; exact a_sub i p
    · exact Finset.empty_subset _
  · intro j; split_ifs
    · exact le_refl _
    · exact Finset.empty_subset _
  · intro j
    by_cases hjp : j = p
    · rw [if_pos hjp, hjp]; exact piece_le_a F p i p
    rw [if_neg hjp]
    have : piece (C0 U X k v) p i j = ∅ := by
      by_cases hji : j = i
      · rw [hji, piece_self0]
      by_cases hj : isRes (Resents U X) j
      · by_cases hr : Resents U X i j
        · exact (S20 (k := k) (v := v) hi hr).2.2 p (Ne.symm hip) (Ne.symm hjp)
        · exact (S30 (v := v) hi hj hr hik).2.2 p (Ne.symm hip) hpk
      · exact piece_rr_none hi hj (Ne.symm hip) (Ne.symm hjp)
    rw [this]

lemma noEnvy_root_k (hI : I.Cancelable) (H : Hyp U X k u v) {p : Fin n}
    (hp : ¬ isRes (Resents U X) p) (hpk : p ≠ k) :
    I.v k (dump (C0 U X k v) p) ≤ I.v k (dump (C0 U X k v) k) := by
  have F := H.facts hI
  have L := L54 hI H
  obtain ⟨S1, S2', -⟩ := Sk0 (v := v) F.hk hp hpk
  by_cases hposs : possG U X k p
  · obtain ⟨e1, e2⟩ := S1 hposs
    refine envy_bound hI (fun j => if j = p then U.a k p else if Resents U X p j then U.a k j else ∅)
      (dump (C0 U X k v) k) ?_ ?_ ?_
    · intro j; split_ifs with h1 h2
      · rw [h1]; exact a_sub k p
      · exact a_sub k j
      · exact Finset.empty_subset _
    · intro j; split_ifs with h1 h2
      · rw [← e1]; exact piece_sub_dump0 _ _ _
      · have hkj : ¬ Resents U X k j := fun h => hpk (F.uniq _ _ _ h2 h)
        rw [← (S3k0 (v := v) F.hk ⟨p, h2⟩ hkj).1]; exact piece_sub_dump0 _ _ _
      · exact Finset.empty_subset _
    · intro j
      by_cases hjp : j = p
      · rw [if_pos hjp, hjp, e2]; exact U.a_ge_b k p
      rw [if_neg hjp, piece_p_k F hp hpk hjp]
      split_ifs
      · exact U.a_ge_b k j
      · exact le_refl _
  · obtain ⟨e1, -⟩ := S2' hposs
    by_cases hR : ∃ j0, Resents U X p j0
    · obtain ⟨j0, hj0⟩ := hR
      have h7 : I.v k (U.a p k ∪ Dset U X k) ≤ I.v k (X k) := by
        rcases H.h7 p j0 hj0 hpk with h | h
        · exact h
        · exact absurd h hposs
      refine le_trans (envy_bound hI (fun j => if j = p then U.a p k else
          if Resents U X p j then U.b j k else ∅) (U.a p k ∪ Dset U X k) ?_ ?_ ?_) (h7.trans (L.1 k))
      · intro j; split_ifs with h1 h2
        · rw [h1, Eij_comm]; exact a_sub p k
        · rw [Eij_comm]; exact b_sub j k
        · exact Finset.empty_subset _
      · intro j; split_ifs with h1 h2
        · exact Finset.subset_union_left
        · exact (mem_Dset ⟨p, h2⟩).trans Finset.subset_union_right
        · exact Finset.empty_subset _
      · intro j
        by_cases hjp : j = p
        · rw [if_pos hjp, hjp, e1]
        rw [if_neg hjp, piece_p_k F hp hpk hjp]
        split_ifs
        · exact vle_b k j _ (Or.inl rfl)
        · exact le_refl _
    · have hb : I.v k (U.a k p) ≤ I.v k (X k) := by
        by_contra hc; exact hp ⟨k, Ne.symm hpk, lt_of_not_ge hc⟩
      refine le_trans (envy_bound hI (fun j => if j = p then U.a k p else ∅) (U.a k p) ?_ ?_ ?_)
        (hb.trans (L.1 k))
      · intro j; split_ifs with h
        · rw [h]; exact a_sub k p
        · exact Finset.empty_subset _
      · intro j; split_ifs
        · exact le_refl _
        · exact Finset.empty_subset _
      · intro j
        by_cases hjp : j = p
        · rw [if_pos hjp, hjp, e1]; exact vle_a k p _ (by simp)
        rw [if_neg hjp, piece_p_k F hp hpk hjp, if_neg (fun h => hR ⟨j, h⟩)]

/-- If a root `p ≠ k, par i` receives something between two resented agents `i, j`, then
`a_{p,i} ∪ D_i(X) ⪯_i X_i`. -/
lemma pieceQ (hI : I.Cancelable) (H : Hyp U X k u v) {i p j : Fin n}
    (hi : isRes (Resents U X) i) (hj : isRes (Resents U X) j) (hp : ¬ isRes (Resents U X) p)
    (hpk : p ≠ k) (hpi : p ≠ par (Resents U X) i) (hij : i ≠ j) :
    piece (C0 U X k v) p i j = ∅ ∨ I.v i (U.a p i ∪ Dset U X i) ≤ I.v i (X i) := by
  have F := H.facts hI
  have hri := par_spec _ hi
  have hrj := par_spec _ hj
  -- FP8 route: `par i = k` and `p` weak most-resents somebody (or `p = v`)
  have viaFP8 : par (Resents U X) i = k → (p = v ∨ ∃ w, Resents U X p w) →
      I.v i (U.a p i ∪ Dset U X i) ≤ I.v i (X i) := by
    intro hk hpw
    have hki : Resents U X k i := hk ▸ hri
    rcases hpw with hpv | ⟨w, hw⟩
    · rw [hpv]; exact H.h8 i v u hki H.h4.1 H.kv.symm (Or.inl rfl)
    · obtain ⟨w', hw'⟩ := exists_wmr F H.h1 hw
      exact H.h8 i p w' hki hw' hpk (Or.inr ⟨w, hw⟩)
  by_cases hpar : par (Resents U X) i = par (Resents U X) j
  · obtain ⟨-, h2⟩ := S40 hi hj hpar F.hvk
    by_cases hw : p = wS (C0 U X k v) (par (Resents U X) i)
    · right
      rw [wS_eq] at hw
      split_ifs at hw with hk
      · exact viaFP8 hk (Or.inl hw)
      · exact absurd hw hpk
    · exact Or.inl (h2 p hpi hw)
  · rcases S50 (v := v) hi hj hpar with ⟨-, -, h3⟩ | ⟨-, -, h3⟩
    · by_cases hw : p = wB (C0 U X k v) i j
      · right
        rcases wB_cases0 (v := v) i j with ⟨hk, e⟩ | ⟨-, -, e⟩ | ⟨-, -, -, e⟩ | ⟨hk1, hk2, huc, e⟩
        · rw [e] at hw; exact viaFP8 hk (Or.inr ⟨j, hw ▸ hrj⟩)
        · rw [e] at hw; exact absurd hw hpi
        · rw [e] at hw; exact absurd hw hpi
        · rw [e] at hw
          apply Q_of_uc hI hp
          by_contra hc
          apply H.hA
          refine ⟨i, j, par (Resents U X) i, p, ?_, hri, hw ▸ hrj, lt_of_not_ge huc, lt_of_not_ge hc⟩
          have h1 : i ≠ par (Resents U X) i := ne_of_root (F.par_root hi) hi
          have h2 : i ≠ p := ne_of_root hp hi
          have h3 : j ≠ par (Resents U X) i := ne_of_root (F.par_root hi) hj
          have h4 : j ≠ p := ne_of_root hp hj
          simp [hij, h1, h2, h3, h4, Ne.symm hpi]
      · exact Or.inl (h3 p hpk hw)
    · by_cases hw : p = wB (C0 U X k v) j i
      · right
        rcases wB_cases0 (v := v) j i with ⟨-, e⟩ | ⟨-, hk, e⟩ | ⟨-, -, huc, e⟩ | ⟨-, -, -, e⟩
        · rw [e] at hw; exact absurd hw hpi
        · rw [e] at hw; exact viaFP8 hk (Or.inr ⟨j, hw ▸ hrj⟩)
        · rw [e] at hw; rw [← hw] at huc; exact Q_of_uc hI hp huc
        · rw [e] at hw; exact absurd hw hpi
      · exact Or.inl (h3 p hpk hw)

lemma noEnvy_res_root (hI : I.Cancelable) (H : Hyp U X k u v) {i p : Fin n}
    (hi : isRes (Resents U X) i) (hp : ¬ isRes (Resents U X) p) (hpk : p ≠ k)
    (hpr : ¬ Resents U X p i) :
    I.v i (dump (C0 U X k v) p) ≤ I.v i (dump (C0 U X k v) i) := by
  have F := H.facts hI
  have hpi : p ≠ par (Resents U X) i := fun e => hpr (e ▸ par_spec _ hi)
  have hip : i ≠ p := ne_of_root hp hi
  rw [dump_res F hi]
  have hpa : piece (C0 U X k v) p i p = U.a p i := by
    rw [piece_comm _ p i p hip]; exact (S30 (v := v) hp hi hpr hpk).1
  have hroot : ∀ j, ¬ isRes (Resents U X) j → j ≠ p → piece (C0 U X k v) p i j = ∅ :=
    fun j hj hjp => piece_q_root F hi hp hpk hpr hj hjp
  by_cases hQ : I.v i (U.a p i ∪ Dset U X i) ≤ I.v i (X i)
  · refine le_trans (envy_bound hI (fun j => if j = p then U.a p i else
        if isRes (Resents U X) j then U.b j i else ∅) (U.a p i ∪ Dset U X i) ?_ ?_ ?_) hQ
    · intro j; split_ifs with h1 h2
      · rw [h1, Eij_comm]; exact a_sub p i
      · rw [Eij_comm]; exact b_sub j i
      · exact Finset.empty_subset _
    · intro j; split_ifs with h1 h2
      · exact Finset.subset_union_left
      · exact (mem_Dset h2).trans Finset.subset_union_right
      · exact Finset.empty_subset _
    · intro j
      by_cases hjp : j = p
      · rw [if_pos hjp, hjp, hpa]
      rw [if_neg hjp]
      by_cases hj : isRes (Resents U X) j
      · rw [if_pos hj]
        by_cases hji : j = i
        · rw [hji, piece_self0]; exact vle_empty _ _
        rcases piece_qj_b F hi hj hpk hpi (fun e => hji e.symm) with h | h | h <;> rw [h]
        · exact vle_empty _ _
        · exact vle_b i j _ (Or.inl rfl)
      · rw [if_neg hj, hroot j hj hjp]
  · have hb : I.v i (U.a i p) ≤ I.v i (X i) := by
      by_contra hc
      exact H.h1.2 _ i p (par_spec _ hi) ⟨hip, lt_of_not_ge hc⟩
    refine le_trans (envy_bound hI (fun j => if j = p then U.a i p else ∅) (U.a i p) ?_ ?_ ?_) hb
    · intro j; split_ifs with h
      · rw [h]; exact a_sub i p
      · exact Finset.empty_subset _
    · intro j; split_ifs
      · exact le_refl _
      · exact Finset.empty_subset _
    · intro j
      by_cases hjp : j = p
      · rw [if_pos hjp, hjp]; exact piece_le_a F p i p
      rw [if_neg hjp]
      by_cases hj : isRes (Resents U X) j
      · by_cases hji : j = i
        · rw [hji, piece_self0]
        rcases pieceQ hI H hi hj hp hpk hpi (fun e => hji e.symm) with h | h
        · rw [h]
        · exact absurd h hQ
      · rw [hroot j hj hjp]

theorem dump_efx (hI : I.Cancelable) (H : Hyp U X k u v) :
    IsCompleteEFX I.v (dump (C0 U X k v)) := by
  have F := H.facts hI
  have DS := dumpStructure F
  have L := L54 hI H
  refine ⟨DS.1, DS.2.1, fun i j hij => ?_⟩
  by_cases hj : IsResented U X j
  · exact L.2.1 j hj i hij
  have hj' : ¬ isRes (Resents U X) j := hj
  have hle : I.v i (dump (C0 U X k v) j) ≤ I.v i (dump (C0 U X k v) i) := by
    by_cases hjk : j = k
    · rw [hjk]
      by_cases hiu : i = u
      · rw [hiu]; exact noEnvy_k_u hI H
      by_cases hi : isRes (Resents U X) i
      · by_cases hki : Resents U X k i
        · have := L.2.2 k i hki; unfold Envies at this; exact le_of_not_gt this
        · exact noEnvy_k_res hI H hi hiu hki
      · exact noEnvy_k_root hI H hi (hjk ▸ hij) hiu
    · by_cases hik : i = k
      · rw [hik]; exact noEnvy_root_k hI H hj' hjk
      by_cases hi : isRes (Resents U X) i
      · by_cases hji : Resents U X j i
        · have := L.2.2 j i hji; unfold Envies at this; exact le_of_not_gt this
        · exact noEnvy_res_root hI H hi hj' hjk hji
      · exact noEnvy_root_root hI H hi hj' hik hjk hij
  rintro ⟨g, -, hlt⟩
  exact absurd hlt (not_lt.2 ((I.mono i _ _ (Finset.erase_subset g _)).trans hle))

end E

end EFXMultigraph.GA3

set_option autoImplicit false
set_option linter.unusedVariables false

open Classical

namespace EFXMultigraph.GA3

open EFXMultigraph

section Prog

variable {n m : ℕ}

/-- Round 1: `v_k(X_k)` and `v_k(a_{k,i})` for all agents. -/
def L1 (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) : List (Fin n × Finset (Fin m)) :=
  (List.finRange n).map (fun k => (k, X k)) ++
    (List.finRange n).flatMap (fun k => (List.finRange n).map (fun i => (k, a k i)))

/-- The resent relation read off the answers of round 1. -/
def resW (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) (w : Fin n → Finset (Fin m) → ℝ)
    (k i : Fin n) : Prop :=
  k ≠ i ∧ w k (X k) < w k (a k i)

/-- `D_y(X)` computed from the discrete data and a resent relation. -/
noncomputable def DW (b : Fin n → Fin n → Finset (Fin m)) (res : Fin n → Fin n → Prop) (y : Fin n) :
    Finset (Fin m) :=
  (Finset.univ.filter (fun w => isRes res w)).biUnion (fun j => b j y)

/-- Round 2: `v_y(X_y)` and `v_y(D_y ∪ a_{y,x})`. -/
noncomputable def L2 (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (res : Fin n → Fin n → Prop) : List (Fin n × Finset (Fin m)) :=
  (List.finRange n).map (fun y => (y, X y)) ++
    (List.finRange n).flatMap (fun y => (List.finRange n).map (fun x => (y, DW b res y ∪ a y x)))

def ucW (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (res : Fin n → Fin n → Prop) (w : Fin n → Finset (Fin m) → ℝ) (y x : Fin n) : Prop :=
  w y (DW b res y ∪ a y x) ≤ w y (X y)

/-- The algorithm of the dumping phase of Lemma G.10 for given agents `k`, `v`. -/
noncomputable def prog (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (X : Alloc n m) (k v : Fin n) : OracleProg n m (Alloc n m) :=
  OracleProg.bind (OracleProg.ask (L1 a X)) (fun w1 =>
    OracleProg.bind (OracleProg.ask (L2 a b X (resW a X w1))) (fun w2 =>
      OracleProg.ret (dump ⟨Γ, a, b, X, resW a X w1, ucW a b X (resW a X w1) w2, k, v⟩)))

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

lemma DW_eq (y : Fin n) : DW U.b (Resents U X) y = Dset U X y := rfl

lemma ucW_eq : ucW U.a U.b X (Resents U X)
    (OracleProg.restrictTo (L2 U.a U.b X (Resents U X)) I.v) = ucR U X := by
  funext y x
  have h1 : OracleProg.restrictTo (L2 U.a U.b X (Resents U X)) I.v y (X y) = I.v y (X y) :=
    OracleProg.restrictTo_of_mem (by simp [L2])
  have h2 : OracleProg.restrictTo (L2 U.a U.b X (Resents U X)) I.v y
      (DW U.b (Resents U X) y ∪ U.a y x) = I.v y (DW U.b (Resents U X) y ∪ U.a y x) :=
    OracleProg.restrictTo_of_mem (by simp [L2])
  unfold ucW
  rw [h1, h2, DW_eq]
  rfl

lemma prog_eval (k v : Fin n) : (prog I.graph U.a U.b X k v).eval I.v = dump (C0 U X k v) := by
  simp only [prog, OracleProg.eval_bind, OracleProg.eval_ask, OracleProg.eval_ret]
  rw [resW_eq, ucW_eq]
  rfl

lemma prog_queries (k v : Fin n) :
    (prog I.graph U.a U.b X k v).queries I.v = 2 * (n + n * n) := by
  simp only [prog, OracleProg.queries_bind, OracleProg.queries_ask, OracleProg.queries_ret,
    OracleProg.eval_ask, L1_length, L2_length]
  ring

end Prog

theorem main :
    PolyTimeEFXFrom fun n m I U X => ∃ k u v : Fin n, [k, u, v].Nodup ∧ FP9 U X ∧ ¬ CondA U X ∧
        FP1 U X ∧ (∀ p, p ≠ u → Possesses I.graph X k p (U.a k p) → U.a k p = U.b p k) ∧
        FP4 U X u v ∧ FP5 U X k u v ∧ FP6 U X k ∧ FP7 U X k ∧
        (∀ r j i : Fin n, Resents U X k r → WeakMostResents U X j i → j ≠ k →
          (j = v ∨ ∃ w, Resents U X j w) → I.v r (U.a j r ∪ Dset U X r) ≤ I.v r (X r)) := by
  have h4 : PolyTimeEFXFrom4 (fun n m I U X k u v _ => Hyp U X k u v) := by
    refine ⟨fun n m Γ a b X k u v _ => prog Γ a b X k v, 2 * (Polynomial.X + Polynomial.X ^ 2),
      fun n m I U X k u v l hI H => ⟨?_, ?_⟩⟩
    · rw [prog_eval]; exact dump_efx hI H
    · rw [prog_queries]
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_pow,
        Polynomial.eval_ofNat]
      have h1 : n ≤ n + m := Nat.le_add_right n m
      have h2 : n * n ≤ (n + m) ^ 2 := by rw [sq]; exact Nat.mul_le_mul h1 h1
      omega
  refine (PolyTimeEFXFrom4.exists h4).mono ?_
  rintro n m I U X hI ⟨k, u, v, hnd, h9, hA, h1, h3, h4, h5, -, h7, h8⟩
  exact ⟨k, u, v, k, ⟨hnd, h9, hA, h1, h3, h4, h5, h7, h8⟩⟩

end EFXMultigraph.GA3

open EFXMultigraph in
theorem solution :
    PolyTimeEFXFrom fun n m I U X => ∃ k u v : Fin n, [k, u, v].Nodup ∧ FP9 U X ∧ ¬ CondA U X ∧
        FP1 U X ∧ (∀ p, p ≠ u → Possesses I.graph X k p (U.a k p) → U.a k p = U.b p k) ∧
        FP4 U X u v ∧ FP5 U X k u v ∧ FP6 U X k ∧ FP7 U X k ∧
        (∀ r j i : Fin n, Resents U X k r → WeakMostResents U X j i → j ≠ k →
          (j = v ∨ ∃ w, Resents U X j w) → I.v r (U.a j r ∪ Dset U X r) ≤ I.v r (X r)) :=
  EFXMultigraph.GA3.main
