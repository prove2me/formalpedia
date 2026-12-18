-- Prove2me | solution 1 for EFXMultigraph.lemma_8_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:05:39.416349+00:00
-- url     : https://prove2.me/submissions/f2a9549d-5973-420c-bd9e-2e855df4ec88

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

open Classical




namespace EFXMultigraph.P8

open EFXMultigraph

variable {n m : ℕ}

/-- The decision for one pair of agents: bundle `A` goes to `ra`, bundle `B` to `rb`. -/
structure PA (n m : ℕ) where
  A : Finset (Fin m)
  B : Finset (Fin m)
  ra : Fin n
  rb : Fin n

def isRes (res : Fin n → Fin n → Prop) (u : Fin n) : Prop := ∃ k, res k u

noncomputable def par (res : Fin n → Fin n → Prop) (u : Fin n) : Fin n :=
  if h : ∃ k, res k u then h.choose else u

noncomputable def other (res : Fin n → Fin n → Prop) (p : Fin n) : Fin n :=
  if h : ∃ r, r ≠ p ∧ ∃ u, res r u then h.choose else p

/-- The dumping rules of Lemma 8.2 for the ordered pair `(x, y)`. -/
noncomputable def rule (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (res uc : Fin n → Fin n → Prop) (x y : Fin n) : PA n m :=
  if ¬ isRes res x ∧ ¬ isRes res y then
    if X x ∩ Γ.Eij x y = a x y then ⟨a x y, b x y, x, y⟩
    else if X x ∩ Γ.Eij x y = b y x then ⟨a y x, b y x, y, x⟩
    else if X y ∩ Γ.Eij x y = a y x then ⟨a y x, b y x, y, x⟩
    else ⟨a x y, b x y, x, y⟩
  else if ¬ isRes res x then
    if res x y then ⟨a y x, b y x, y, x⟩ else ⟨a x y, b x y, x, par res y⟩
  else if ¬ isRes res y then
    if res y x then ⟨a x y, b x y, x, y⟩ else ⟨a y x, b y x, y, par res x⟩
  else if par res x = par res y then ⟨a x y, b x y, par res x, other res (par res x)⟩
  else if uc y (par res x) then ⟨a x y, b x y, par res x, par res y⟩
  else ⟨a x y, b x y, par res y, par res x⟩

noncomputable def pr (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (res uc : Fin n → Fin n → Prop) (x y : Fin n) : PA n m :=
  if x < y then rule Γ a b X res uc x y else rule Γ a b X res uc y x

noncomputable def piece (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (res uc : Fin n → Fin n → Prop) (l x y : Fin n) : Finset (Fin m) :=
  (if l = (pr Γ a b X res uc x y).ra then (pr Γ a b X res uc x y).A else ∅) ∪
    (if l = (pr Γ a b X res uc x y).rb then (pr Γ a b X res uc x y).B else ∅)

/-- The allocation after the dumping phase. -/
noncomputable def dump (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (res uc : Fin n → Fin n → Prop) : Alloc n m := fun l =>
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun xy => xy.1 < xy.2)).biUnion
    (fun xy => piece Γ a b X res uc l xy.1 xy.2)

section Generic

variable (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
  (res uc : Fin n → Fin n → Prop)

lemma pr_comm (x y : Fin n) (h : x ≠ y) : pr Γ a b X res uc x y = pr Γ a b X res uc y x := by
  unfold pr
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · simp [hxy, not_lt.2 hxy.le]
  · exact absurd hxy h
  · simp [hxy, not_lt.2 hxy.le]

lemma piece_comm (l x y : Fin n) (h : x ≠ y) :
    piece Γ a b X res uc l x y = piece Γ a b X res uc l y x := by
  unfold piece; rw [pr_comm Γ a b X res uc x y h]

lemma Eij_comm (x y : Fin n) : Γ.Eij x y = Γ.Eij y x := by
  unfold Multigraph.Eij; congr 1; ext g; rw [Sym2.eq_swap]

lemma Eij_self (x : Fin n) : Γ.Eij x x = ∅ := by
  unfold Multigraph.Eij
  ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  intro h; exact Γ.loopless g (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)

lemma Eij_disj (x y x' y' : Fin n) (h : s(x, y) ≠ s(x', y')) :
    Disjoint (Γ.Eij x y) (Γ.Eij x' y') := by
  rw [Finset.disjoint_left]
  intro g h1 h2
  simp only [Multigraph.Eij, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact h (h1 ▸ h2)

end Generic


section Shapes

variable (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
  (res uc : Fin n → Fin n → Prop)

lemma pr_eq_or (x y : Fin n) :
    pr Γ a b X res uc x y = rule Γ a b X res uc x y ∨ pr Γ a b X res uc x y = rule Γ a b X res uc y x := by
  unfold pr; split_ifs <;> simp

lemma piece_of {x y : Fin n} {r : PA n m} (h : pr Γ a b X res uc x y = r) (l : Fin n) :
    piece Γ a b X res uc l x y = (if l = r.ra then r.A else ∅) ∪ (if l = r.rb then r.B else ∅) := by
  unfold piece; rw [h]

/-- rule (i): root `x` resents `y`. -/
lemma pr_root_kid {x y : Fin n} (hx : ¬ isRes res x) (hy : isRes res y) (hxy : res x y) :
    pr Γ a b X res uc x y = ⟨a y x, b y x, y, x⟩ := by
  rcases pr_eq_or Γ a b X res uc x y with h | h <;> rw [h] <;> unfold rule
  · simp [hx, hy, hxy]
  · simp [hx, hy, hxy]

/-- rule (iv): root `x`, resented `y` not resented by `x`. -/
lemma pr_root_other {x y : Fin n} (hx : ¬ isRes res x) (hy : isRes res y) (hxy : ¬ res x y) :
    pr Γ a b X res uc x y = ⟨a x y, b x y, x, par res y⟩ := by
  rcases pr_eq_or Γ a b X res uc x y with h | h <;> rw [h] <;> unfold rule
  · simp [hx, hy, hxy]
  · simp [hx, hy, hxy]

/-- rule (ii): two children of one tree. -/
lemma pr_same_tree {x y : Fin n} (hx : isRes res x) (hy : isRes res y) (hp : par res x = par res y) :
    pr Γ a b X res uc x y = ⟨a x y, b x y, par res x, other res (par res x)⟩ ∨
    pr Γ a b X res uc x y = ⟨a y x, b y x, par res x, other res (par res x)⟩ := by
  rcases pr_eq_or Γ a b X res uc x y with h | h <;> rw [h] <;> unfold rule
  · left; simp [hx, hy, hp]
  · right; simp [hx, hy, hp]

/-- rule (iii): children of two trees. -/
lemma pr_two_trees {x y : Fin n} (hx : isRes res x) (hy : isRes res y) (hp : par res x ≠ par res y) :
    (uc y (par res x) ∧ pr Γ a b X res uc x y = ⟨a x y, b x y, par res x, par res y⟩) ∨
    (¬ uc y (par res x) ∧ pr Γ a b X res uc x y = ⟨a x y, b x y, par res y, par res x⟩) ∨
    (uc x (par res y) ∧ pr Γ a b X res uc x y = ⟨a y x, b y x, par res y, par res x⟩) ∨
    (¬ uc x (par res y) ∧ pr Γ a b X res uc x y = ⟨a y x, b y x, par res x, par res y⟩) := by
  rcases pr_eq_or Γ a b X res uc x y with h | h <;> rw [h] <;> unfold rule
  · by_cases hu : uc y (par res x)
    · left; simp [hx, hy, hp, hu]
    · right; left; simp [hx, hy, hp, hu]
  · have hp' : par res y ≠ par res x := fun e => hp e.symm
    by_cases hu : uc x (par res y)
    · right; right; left; simp [hx, hy, hp', hu]
    · right; right; right; simp [hx, hy, hp', hu]

/-- rule (v): two roots. -/
lemma pr_roots {x y : Fin n} (hx : ¬ isRes res x) (hy : ¬ isRes res y) :
    pr Γ a b X res uc x y = rule Γ a b X res uc x y ∨ pr Γ a b X res uc x y = rule Γ a b X res uc y x :=
  pr_eq_or Γ a b X res uc x y

lemma rule_roots {x y : Fin n} (hx : ¬ isRes res x) (hy : ¬ isRes res y) :
    rule Γ a b X res uc x y =
      if X x ∩ Γ.Eij x y = a x y then ⟨a x y, b x y, x, y⟩
      else if X x ∩ Γ.Eij x y = b y x then ⟨a y x, b y x, y, x⟩
      else if X y ∩ Γ.Eij x y = a y x then ⟨a y x, b y x, y, x⟩
      else ⟨a x y, b x y, x, y⟩ := by
  unfold rule; simp [hx, hy]

end Shapes

end EFXMultigraph.P8




namespace EFXMultigraph.P8

open EFXMultigraph

variable {n m : ℕ}

def pieceR (r : PA n m) (l : Fin n) : Finset (Fin m) :=
  (if l = r.ra then r.A else ∅) ∪ (if l = r.rb then r.B else ∅)

lemma pieceR_left {A B : Finset (Fin m)} {u w : Fin n} (h : u ≠ w) :
    pieceR ⟨A, B, u, w⟩ u = A := by simp [pieceR, h]

lemma pieceR_right {A B : Finset (Fin m)} {u w : Fin n} (h : u ≠ w) :
    pieceR ⟨A, B, u, w⟩ w = B := by simp [pieceR, h.symm]

lemma pieceR_other {A B : Finset (Fin m)} {u w l : Fin n} (hu : l ≠ u) (hw : l ≠ w) :
    pieceR ⟨A, B, u, w⟩ l = ∅ := by simp [pieceR, hu, hw]

lemma par_spec (res : Fin n → Fin n → Prop) {y : Fin n} (h : isRes res y) : res (par res y) y := by
  have h' : ∃ k, res k y := h
  unfold par; rw [dif_pos h']; exact h'.choose_spec

lemma other_spec (res : Fin n → Fin n → Prop) {p : Fin n} (h : ∃ r, r ≠ p ∧ ∃ u, res r u) :
    other res p ≠ p ∧ ∃ u, res (other res p) u := by
  unfold other; rw [dif_pos h]; exact h.choose_spec

section S

variable (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
  (res uc : Fin n → Fin n → Prop)

lemma piece_eq (l x y : Fin n) : piece Γ a b X res uc l x y = pieceR (pr Γ a b X res uc x y) l := rfl

lemma rule_AB (x y : Fin n) :
    ((rule Γ a b X res uc x y).A = a x y ∧ (rule Γ a b X res uc x y).B = b x y) ∨
    ((rule Γ a b X res uc x y).A = a y x ∧ (rule Γ a b X res uc x y).B = b y x) := by
  unfold rule; split_ifs <;> simp

lemma pr_AB (x y : Fin n) :
    ((pr Γ a b X res uc x y).A = a x y ∧ (pr Γ a b X res uc x y).B = b x y) ∨
    ((pr Γ a b X res uc x y).A = a y x ∧ (pr Γ a b X res uc x y).B = b y x) := by
  rcases pr_eq_or Γ a b X res uc x y with h | h <;> rw [h]
  · exact rule_AB Γ a b X res uc x y
  · exact (rule_AB Γ a b X res uc y x).symm

/-- roots: the pair goes to `x` and `y`. -/
lemma S1_recv {x y : Fin n} (hx : ¬ isRes res x) (hy : ¬ isRes res y) (hxy : x ≠ y) :
    ((pr Γ a b X res uc x y).ra = x ∧ (pr Γ a b X res uc x y).rb = y) ∨
    ((pr Γ a b X res uc x y).ra = y ∧ (pr Γ a b X res uc x y).rb = x) := by
  rcases pr_roots Γ a b X res uc hx hy with h | h <;> rw [h]
  · rw [rule_roots Γ a b X res uc hx hy]; split_ifs <;> simp
  · rw [rule_roots Γ a b X res uc hy hx]; split_ifs <;> simp

lemma rule_keep {x y : Fin n} (hx : ¬ isRes res x) (hy : ¬ isRes res y) (hxy : x ≠ y)
    (hunit : ∀ i j, i ≠ j → X i ∩ Γ.Eij i j = a i j ∨ X i ∩ Γ.Eij i j = b j i ∨
      X i ∩ Γ.Eij i j = ∅)
    (hdis : Disjoint (X x) (X y)) (hcov : ∀ i j, a i j ∪ b i j = Γ.Eij i j) :
    X x ∩ Γ.Eij x y ⊆ pieceR (rule Γ a b X res uc x y) x ∧
    X y ∩ Γ.Eij x y ⊆ pieceR (rule Γ a b X res uc x y) y := by
  have hyx : y ≠ x := fun e => hxy e.symm
  have hE : Γ.Eij y x = Γ.Eij x y := Eij_comm Γ y x
  have cx : ∀ g, g ∈ X x → g ∈ X y → False := fun g h1 h2 =>
    Finset.disjoint_left.1 hdis h1 h2
  rw [rule_roots Γ a b X res uc hx hy]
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

lemma S1_keep {x y : Fin n} (hx : ¬ isRes res x) (hy : ¬ isRes res y) (hxy : x ≠ y)
    (hunit : ∀ i j, i ≠ j → X i ∩ Γ.Eij i j = a i j ∨ X i ∩ Γ.Eij i j = b j i ∨
      X i ∩ Γ.Eij i j = ∅)
    (hdis : Disjoint (X x) (X y)) (hcov : ∀ i j, a i j ∪ b i j = Γ.Eij i j) :
    X x ∩ Γ.Eij x y ⊆ piece Γ a b X res uc x x y := by
  rw [piece_eq]
  rcases pr_eq_or Γ a b X res uc x y with h | h <;> rw [h]
  · exact (rule_keep Γ a b X res uc hx hy hxy hunit hdis hcov).1
  · rw [Eij_comm Γ x y]
    exact (rule_keep Γ a b X res uc hy hx (fun e => hxy e.symm) hunit hdis.symm hcov).2

/-- root `x` resents `y`. -/
lemma S2 {x y : Fin n} (hx : ¬ isRes res x) (hxy : res x y) :
    piece Γ a b X res uc y x y = a y x ∧ piece Γ a b X res uc x x y = b y x ∧
      ∀ l, l ≠ x → l ≠ y → piece Γ a b X res uc l x y = ∅ := by
  have hy : isRes res y := ⟨x, hxy⟩
  have hne : y ≠ x := fun e => hx (e ▸ hy)
  simp only [piece_eq, pr_root_kid Γ a b X res uc hx hy hxy]
  exact ⟨pieceR_left hne, pieceR_right hne, fun l h1 h2 => pieceR_other h2 h1⟩

/-- root `x`, `y` resented by another agent. -/
lemma S3 {x y : Fin n} (hx : ¬ isRes res x) (hy : isRes res y) (hxy : ¬ res x y) :
    piece Γ a b X res uc x x y = a x y ∧ piece Γ a b X res uc (par res y) x y = b x y ∧
      ∀ l, l ≠ x → l ≠ par res y → piece Γ a b X res uc l x y = ∅ := by
  have hne : x ≠ par res y := fun e => hxy (e ▸ par_spec res hy)
  simp only [piece_eq, pr_root_other Γ a b X res uc hx hy hxy]
  exact ⟨pieceR_left hne, pieceR_right hne, fun l h1 h2 => pieceR_other h1 h2⟩

/-- two children of one tree. -/
lemma S4 {x y : Fin n} (hx : isRes res x) (hy : isRes res y) (hp : par res x = par res y)
    (hoth : other res (par res x) ≠ par res x) :
    ((piece Γ a b X res uc (par res x) x y = a x y ∧
        piece Γ a b X res uc (other res (par res x)) x y = b x y) ∨
      (piece Γ a b X res uc (par res x) x y = a y x ∧
        piece Γ a b X res uc (other res (par res x)) x y = b y x)) ∧
      ∀ l, l ≠ par res x → l ≠ other res (par res x) → piece Γ a b X res uc l x y = ∅ := by
  have hne : par res x ≠ other res (par res x) := fun e => hoth e.symm
  rcases pr_same_tree Γ a b X res uc hx hy hp with h | h <;> simp only [piece_eq, h]
  · exact ⟨Or.inl ⟨pieceR_left hne, pieceR_right hne⟩, fun l h1 h2 => pieceR_other h1 h2⟩
  · exact ⟨Or.inr ⟨pieceR_left hne, pieceR_right hne⟩, fun l h1 h2 => pieceR_other h1 h2⟩

/-- children of two trees. -/
lemma S5 {x y : Fin n} (hx : isRes res x) (hy : isRes res y) (hp : par res x ≠ par res y) :
    ((uc y (par res x) ∧ piece Γ a b X res uc (par res x) x y = a x y ∧
        piece Γ a b X res uc (par res y) x y = b x y) ∨
      (¬ uc y (par res x) ∧ piece Γ a b X res uc (par res y) x y = a x y ∧
        piece Γ a b X res uc (par res x) x y = b x y) ∨
      (uc x (par res y) ∧ piece Γ a b X res uc (par res y) x y = a y x ∧
        piece Γ a b X res uc (par res x) x y = b y x) ∨
      (¬ uc x (par res y) ∧ piece Γ a b X res uc (par res x) x y = a y x ∧
        piece Γ a b X res uc (par res y) x y = b y x)) ∧
      ∀ l, l ≠ par res x → l ≠ par res y → piece Γ a b X res uc l x y = ∅ := by
  have hp' : par res y ≠ par res x := fun e => hp e.symm
  rcases pr_two_trees Γ a b X res uc hx hy hp with ⟨hu, h⟩ | ⟨hu, h⟩ | ⟨hu, h⟩ | ⟨hu, h⟩ <;>
    simp only [piece_eq, h]
  · exact ⟨Or.inl ⟨hu, pieceR_left hp, pieceR_right hp⟩, fun l h1 h2 => pieceR_other h1 h2⟩
  · exact ⟨Or.inr (Or.inl ⟨hu, pieceR_left hp', pieceR_right hp'⟩),
      fun l h1 h2 => pieceR_other h2 h1⟩
  · exact ⟨Or.inr (Or.inr (Or.inl ⟨hu, pieceR_left hp', pieceR_right hp'⟩)),
      fun l h1 h2 => pieceR_other h2 h1⟩
  · exact ⟨Or.inr (Or.inr (Or.inr ⟨hu, pieceR_left hp, pieceR_right hp⟩)),
      fun l h1 h2 => pieceR_other h1 h2⟩

/-- the two receivers of a pair are distinct. -/
lemma pr_ne (hroot : ∀ p q, res p q → ¬ isRes res p)
    (hoth : ∀ p, other res p ≠ p) {x y : Fin n} (hxy : x ≠ y) :
    (pr Γ a b X res uc x y).ra ≠ (pr Γ a b X res uc x y).rb := by
  have key : ∀ x y : Fin n, x ≠ y → ¬ isRes res x →
      (pr Γ a b X res uc x y).ra ≠ (pr Γ a b X res uc x y).rb := by
    intro x y hxy hx
    by_cases hy : isRes res y
    · by_cases hr : res x y
      · rw [pr_root_kid Γ a b X res uc hx hy hr]; exact fun e => hxy e.symm
      · rw [pr_root_other Γ a b X res uc hx hy hr]
        intro e; exact hr (by simp only at e; rw [e]; exact par_spec res hy)
    · rcases S1_recv Γ a b X res uc hx hy hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact hxy
      · exact fun e => hxy e.symm
  by_cases hx : isRes res x
  · by_cases hy : isRes res y
    · by_cases hp : par res x = par res y
      · rcases pr_same_tree Γ a b X res uc hx hy hp with h | h <;> rw [h] <;>
          exact fun e => hoth _ e.symm
      · rcases pr_two_trees Γ a b X res uc hx hy hp with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;>
          rw [h]
        · exact hp
        · exact fun e => hp e.symm
        · exact fun e => hp e.symm
        · exact hp
    · rw [pr_comm Γ a b X res uc x y hxy]; exact key y x (fun e => hxy e.symm) hy
  · exact key x y hxy hx

end S

end EFXMultigraph.P8




namespace EFXMultigraph.P8

open EFXMultigraph

variable {n m : ℕ}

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

section D

variable (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
  (res uc : Fin n → Fin n → Prop)

lemma pr_sub (hcov : ∀ i j, a i j ∪ b i j = Γ.Eij i j) (x y : Fin n) :
    (pr Γ a b X res uc x y).A ⊆ Γ.Eij x y ∧ (pr Γ a b X res uc x y).B ⊆ Γ.Eij x y := by
  rcases pr_AB Γ a b X res uc x y with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · rw [← hcov]; exact ⟨Finset.subset_union_left, Finset.subset_union_right⟩
  · rw [Eij_comm Γ x y, ← hcov]; exact ⟨Finset.subset_union_left, Finset.subset_union_right⟩

lemma piece_sub (hcov : ∀ i j, a i j ∪ b i j = Γ.Eij i j) (l x y : Fin n) :
    piece Γ a b X res uc l x y ⊆ Γ.Eij x y := by
  rw [piece_eq]; unfold pieceR
  obtain ⟨h1, h2⟩ := pr_sub Γ a b X res uc hcov x y
  apply Finset.union_subset
  · split_ifs
    · exact h1
    · exact Finset.empty_subset _
  · split_ifs
    · exact h2
    · exact Finset.empty_subset _

lemma piece_self (hcov : ∀ i j, a i j ∪ b i j = Γ.Eij i j) (l x : Fin n) :
    piece Γ a b X res uc l x x = ∅ := by
  have := piece_sub Γ a b X res uc hcov l x x
  rw [Eij_self] at this; exact Finset.subset_empty.1 this

lemma piece_sub_dump (hcov : ∀ i j, a i j ∪ b i j = Γ.Eij i j) (l x y : Fin n) :
    piece Γ a b X res uc l x y ⊆ dump Γ a b X res uc l := by
  intro g hg
  unfold dump
  rw [Finset.mem_biUnion]
  rcases lt_trichotomy x y with h | h | h
  · exact ⟨(x, y), by simp [h], hg⟩
  · subst h; rw [piece_self Γ a b X res uc hcov] at hg; simp at hg
  · refine ⟨(y, x), by simp [h], ?_⟩
    rw [piece_comm Γ a b X res uc l y x (ne_of_lt h)]; exact hg

lemma dump_inter_Eij (hcov : ∀ i j, a i j ∪ b i j = Γ.Eij i j) (l i j : Fin n) :
    dump Γ a b X res uc l ∩ Γ.Eij i j = piece Γ a b X res uc l i j := by
  apply Finset.Subset.antisymm
  · intro g hg
    rw [Finset.mem_inter] at hg
    obtain ⟨hd, he⟩ := hg
    unfold dump at hd
    rw [Finset.mem_biUnion] at hd
    obtain ⟨⟨x, y⟩, -, hp⟩ := hd
    have hs := piece_sub Γ a b X res uc hcov l x y hp
    rw [mem_Eij] at hs he
    rw [hs] at he
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp
    · by_cases hxy : x = y
      · subst hxy; exact hp
      · rw [piece_comm Γ a b X res uc l y x (fun e => hxy e.symm)]; exact hp
  · exact Finset.subset_inter (piece_sub_dump Γ a b X res uc hcov l i j)
      (piece_sub Γ a b X res uc hcov l i j)

lemma dump_inter_E (hcov : ∀ i j, a i j ∪ b i j = Γ.Eij i j) (l i : Fin n) :
    dump Γ a b X res uc l ∩ Γ.E i =
      (Finset.univ : Finset (Fin n)).biUnion (fun j => piece Γ a b X res uc l i j) := by
  rw [E_eq_biUnion, Finset.inter_biUnion]
  congr 1; funext j
  exact dump_inter_Eij Γ a b X res uc hcov l i j

lemma dump_alloc (hroot : ∀ p q, res p q → ¬ isRes res p) (hoth : ∀ p, other res p ≠ p)
    (hcov : ∀ i j, a i j ∪ b i j = Γ.Eij i j) (hdab : ∀ i j, Disjoint (a i j) (b i j)) :
    IsAllocation (dump Γ a b X res uc) := by
  intro l l' hll
  rw [Finset.disjoint_left]
  intro g h1 h2
  obtain ⟨x, y, hxy, he⟩ := ends_rep Γ g
  have hg : g ∈ Γ.Eij x y := (mem_Eij Γ).2 he
  have k1 : g ∈ piece Γ a b X res uc l x y := by
    rw [← dump_inter_Eij Γ a b X res uc hcov]; exact Finset.mem_inter.2 ⟨h1, hg⟩
  have k2 : g ∈ piece Γ a b X res uc l' x y := by
    rw [← dump_inter_Eij Γ a b X res uc hcov]; exact Finset.mem_inter.2 ⟨h2, hg⟩
  rw [piece_eq] at k1 k2
  have hAB : Disjoint (pr Γ a b X res uc x y).A (pr Γ a b X res uc x y).B := by
    rcases pr_AB Γ a b X res uc x y with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact hdab x y
    · exact hdab y x
  exact Finset.disjoint_left.1
    (pieceR_disj (pr_ne Γ a b X res uc hroot hoth hxy) hAB hll) k1 k2

lemma dump_complete (hcov : ∀ i j, a i j ∪ b i j = Γ.Eij i j) :
    IsComplete (dump Γ a b X res uc) := by
  unfold IsComplete allocated
  apply Finset.eq_univ_of_forall
  intro g
  obtain ⟨x, y, -, he⟩ := ends_rep Γ g
  have hg : g ∈ Γ.Eij x y := (mem_Eij Γ).2 he
  have hAB : (pr Γ a b X res uc x y).A ∪ (pr Γ a b X res uc x y).B = Γ.Eij x y := by
    rcases pr_AB Γ a b X res uc x y with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact hcov x y
    · rw [hcov, Eij_comm]
  rw [← hAB] at hg
  rw [Finset.mem_biUnion]
  rcases Finset.mem_union.1 hg with h | h
  · refine ⟨(pr Γ a b X res uc x y).ra, Finset.mem_univ _, piece_sub_dump Γ a b X res uc hcov _ x y ?_⟩
    rw [piece_eq]; unfold pieceR; simp [h]
  · refine ⟨(pr Γ a b X res uc x y).rb, Finset.mem_univ _, piece_sub_dump Γ a b X res uc hcov _ x y ?_⟩
    rw [piece_eq]; unfold pieceR; simp [h]

end D

end EFXMultigraph.P8




namespace EFXMultigraph.P8

open EFXMultigraph

variable {n m : ℕ}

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

lemma pieceR_of_ra {P : PA n m} {l : Fin n} (h : P.ra = l) (hne : P.ra ≠ P.rb) :
    pieceR P l = P.A := by rw [← h]; exact pieceR_ra hne

lemma pieceR_of_rb {P : PA n m} {l : Fin n} (h : P.rb = l) (hne : P.ra ≠ P.rb) :
    pieceR P l = P.B := by rw [← h]; exact pieceR_rb hne

lemma pieceR_none' {P : PA n m} {l x y : Fin n} (h1 : P.ra = x) (h2 : P.rb = y) (hx : l ≠ x)
    (hy : l ≠ y) : pieceR P l = ∅ :=
  pieceR_none (by rw [h1]; exact hx) (by rw [h2]; exact hy)

section R

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m)

/-- The structural facts about a main-case-H allocation used by the dumping phase. -/
structure HFacts : Prop where
  basic : IsBasic U X
  root : ∀ p q, Resents U X p q → ¬ isRes (Resents U X) p
  uniq : ∀ k k' q, Resents U X k q → Resents U X k' q → k = k'
  oth : ∀ p, other (Resents U X) p ≠ p ∧ ∃ u, Resents U X (other (Resents U X) p) u

lemma HFacts.of (hI : I.Cancelable) (hH : InMainCaseH U X) : HFacts U X := by
  have hb : IsBasic U X := hH.1.1.1
  have hh : IsHeightOne U X := hH.1.2
  refine ⟨hb, ?_, ?_, ?_⟩
  · rintro p q hpq ⟨k, hk⟩; exact hh.2 k p q hk hpq
  · intro k k' q h1 h2; exact observation_2_12 I hI U X hb q k k' h1 h2
  · intro p
    have hD : ¬ CondD U X := hH.2.2.2.2.1
    simp only [CondD, not_forall] at hD
    obtain ⟨p1, p2, ⟨x, hx⟩, ⟨y, hy⟩, h12⟩ := hD
    apply other_spec
    by_cases h : p1 = p
    · subst h; exact ⟨p2, fun e => h12 e.symm, y, hy⟩
    · exact ⟨p1, h, x, hx⟩

variable {U X}

lemma HFacts.unit (F : HFacts U X) : ∀ i j, i ≠ j → X i ∩ I.graph.Eij i j = U.a i j ∨
    X i ∩ I.graph.Eij i j = U.b j i ∨ X i ∩ I.graph.Eij i j = ∅ := by
  intro i j hij
  exact (F.basic.2.1 i).1 j (fun e => hij e.symm)

lemma HFacts.alloc (F : HFacts U X) : IsAllocation X := F.basic.1.1

lemma HFacts.par_root (F : HFacts U X) {q : Fin n} (hq : isRes (Resents U X) q) :
    ¬ isRes (Resents U X) (par (Resents U X) q) :=
  F.root _ _ (par_spec _ hq)

lemma HFacts.oth_root (F : HFacts U X) (p : Fin n) :
    ¬ isRes (Resents U X) (other (Resents U X) p) := by
  obtain ⟨-, u, hu⟩ := F.oth p; exact F.root _ _ hu

lemma ne_of_root {res : Fin n → Fin n → Prop} {r q : Fin n} (hr : ¬ isRes res r)
    (hq : isRes res q) : q ≠ r := fun e => hr (e ▸ hq)

variable (uc : Fin n → Fin n → Prop)

/-- What a resented agent receives, root-side case. -/
lemma piece_res_aux (F : HFacts U X) {q x y : Fin n} (hq : isRes (Resents U X) q)
    (hx : ¬ isRes (Resents U X) x) (hxy : x ≠ y) :
    piece I.graph U.a U.b X (Resents U X) uc q x y ⊆ U.a q (par (Resents U X) q) := by
  have hqx : q ≠ x := ne_of_root hx hq
  by_cases hy : isRes (Resents U X) y
  · by_cases hr : Resents U X x y
    · obtain ⟨h1, -, h3⟩ := S2 I.graph U.a U.b X (Resents U X) uc hx hr
      by_cases hqy : q = y
      · subst hqy
        have : x = par (Resents U X) q := F.uniq _ _ _ hr (par_spec _ hq)
        rw [h1, this]
      · rw [h3 q hqx hqy]; exact Finset.empty_subset _
    · obtain ⟨-, -, h3⟩ := S3 I.graph U.a U.b X (Resents U X) uc hx hy hr
      rw [h3 q hqx (ne_of_root (F.par_root hy) hq)]; exact Finset.empty_subset _
  · rw [piece_eq]
    rcases S1_recv I.graph U.a U.b X (Resents U X) uc hx hy hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [pieceR_none' h1 h2 hqx (ne_of_root hy hq)]; exact Finset.empty_subset _
    · rw [pieceR_none' h1 h2 (ne_of_root hy hq) hqx]; exact Finset.empty_subset _

lemma piece_res_sub (F : HFacts U X) {q : Fin n} (hq : isRes (Resents U X) q) (x y : Fin n) :
    piece I.graph U.a U.b X (Resents U X) uc q x y ⊆ U.a q (par (Resents U X) q) := by
  by_cases hxy : x = y
  · subst hxy; rw [piece_self _ _ _ _ _ _ U.cover]; exact Finset.empty_subset _
  by_cases hx : isRes (Resents U X) x
  · by_cases hy : isRes (Resents U X) y
    · by_cases hp : par (Resents U X) x = par (Resents U X) y
      · obtain ⟨-, h⟩ := S4 I.graph U.a U.b X (Resents U X) uc hx hy hp (F.oth _).1
        rw [h q (ne_of_root (F.par_root hx) hq) (ne_of_root (F.oth_root _) hq)]
        exact Finset.empty_subset _
      · obtain ⟨-, h⟩ := S5 I.graph U.a U.b X (Resents U X) uc hx hy hp
        rw [h q (ne_of_root (F.par_root hx) hq) (ne_of_root (F.par_root hy) hq)]
        exact Finset.empty_subset _
    · rw [piece_comm _ _ _ _ _ _ q x y hxy]
      exact piece_res_aux uc F hq hy (fun e => hxy e.symm)
  · exact piece_res_aux uc F hq hx hxy

lemma dump_res (F : HFacts U X) {q : Fin n} (hq : IsResented U X q) :
    dump I.graph U.a U.b X (Resents U X) uc q = X q := by
  have hq' : isRes (Resents U X) q := hq
  rw [F.basic.2.2.2 _ _ (par_spec _ hq')]
  apply Finset.Subset.antisymm
  · intro g hg
    unfold dump at hg
    rw [Finset.mem_biUnion] at hg
    obtain ⟨⟨x, y⟩, -, h⟩ := hg
    exact piece_res_sub uc F hq' x y h
  · have h := (S2 I.graph U.a U.b X (Resents U X) uc (F.par_root hq') (par_spec _ hq')).1
    rw [← h]; exact piece_sub_dump _ _ _ _ _ _ U.cover _ _ _

/-- Keep property for roots. -/
lemma keep (F : HFacts U X) {p q : Fin n} (hp : ¬ isRes (Resents U X) p)
    (hq : ¬ isRes (Resents U X) q) (hpq : p ≠ q) :
    X p ∩ I.graph.Eij p q ⊆ dump I.graph U.a U.b X (Resents U X) uc p :=
  (S1_keep I.graph U.a U.b X (Resents U X) uc hp hq hpq F.unit (F.alloc hpq) U.cover).trans
    (piece_sub_dump _ _ _ _ _ _ U.cover _ _ _)

lemma a_sub (i j : Fin n) : U.a i j ⊆ I.graph.Eij i j := by
  rw [← U.cover]; exact Finset.subset_union_left

lemma b_sub (i j : Fin n) : U.b i j ⊆ I.graph.Eij i j := by
  rw [← U.cover]; exact Finset.subset_union_right

lemma a_self (i : Fin n) : U.a i i = ∅ := by
  have := a_sub (U := U) i i; rw [Eij_self] at this; exact Finset.subset_empty.1 this

lemma b_self (i : Fin n) : U.b i i = ∅ := by
  have := b_sub (U := U) i i; rw [Eij_self] at this; exact Finset.subset_empty.1 this

theorem dumpStructure (F : HFacts U X) :
    DumpingStructure U X (dump I.graph U.a U.b X (Resents U X) uc) ∅ := by
  set X' := dump I.graph U.a U.b X (Resents U X) uc with hX'
  have hne : ∀ x y, x ≠ y → (pr I.graph U.a U.b X (Resents U X) uc x y).ra ≠
      (pr I.graph U.a U.b X (Resents U X) uc x y).rb := fun x y h =>
    pr_ne _ _ _ _ _ _ F.root (fun p => (F.oth p).1) h
  refine ⟨dump_alloc _ _ _ _ _ _ F.root (fun p => (F.oth p).1) U.cover U.disjoint,
    dump_complete _ _ _ _ _ _ U.cover, by simp, ?_, by simp, ?_, ?_, ?_, ?_⟩
  · -- clause 1
    intro p r hpr hp hr
    refine ⟨_, _, pr_AB I.graph U.a U.b X (Resents U X) uc p r, ?_⟩
    unfold Holds
    rw [hX', dump_inter_Eij _ _ _ _ _ _ U.cover, dump_inter_Eij _ _ _ _ _ _ U.cover,
      piece_comm _ _ _ _ _ _ r r p (fun e => hpr e.symm), piece_eq, piece_eq]
    rcases S1_recv I.graph U.a U.b X (Resents U X) uc hp hr hpr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨pieceR_of_ra h1 (hne p r hpr), pieceR_of_rb h2 (hne p r hpr)⟩
    · right; exact ⟨pieceR_of_rb h2 (hne p r hpr), pieceR_of_ra h1 (hne p r hpr)⟩
  · -- clause 3
    intro p hp
    have hp' : ¬ isRes (Resents U X) p := hp
    have hmain : ∀ q, q ≠ p → ¬ isRes (Resents U X) q →
        X p ∩ I.graph.Eij p q ⊆ X' p := fun q hqp hq => keep uc F hp' hq (fun e => hqp e.symm)
    refine ⟨?_, ?_, ?_⟩
    · intro q hsub
      by_cases hqp : q = p
      · subst hqp; rw [a_self]; exact Finset.empty_subset _
      by_cases hq : isRes (Resents U X) q
      · by_cases hr : Resents U X p q
        · exfalso
          have := I.mono p _ _ hsub
          exact absurd hr.2 (not_lt.2 this)
        · have := (S3 I.graph U.a U.b X (Resents U X) uc hp' hq hr).1
          rw [hX', ← this]; exact piece_sub_dump _ _ _ _ _ _ U.cover _ _ _
      · exact (Finset.subset_inter hsub (a_sub p q)).trans (hmain q hqp hq)
    · intro q hsub
      by_cases hqp : q = p
      · subst hqp; left; rw [a_self]; exact Finset.empty_subset _
      by_cases hq : isRes (Resents U X) q
      · by_cases hr : Resents U X p q
        · right
          have := (S2 I.graph U.a U.b X (Resents U X) uc hp' hr).2.1
          rw [hX', ← this]; exact piece_sub_dump _ _ _ _ _ _ U.cover _ _ _
        · left
          have := (S3 I.graph U.a U.b X (Resents U X) uc hp' hq hr).1
          rw [hX', ← this]; exact piece_sub_dump _ _ _ _ _ _ U.cover _ _ _
      · right
        have hb : U.b q p ⊆ I.graph.Eij p q := by rw [Eij_comm]; exact b_sub q p
        exact (Finset.subset_inter hsub hb).trans (hmain q hqp hq)
    · intro q hq
      have hq' : isRes (Resents U X) q := hq
      refine ⟨fun hr => ?_, fun r hr hrp => ?_⟩
      · unfold Holds
        rw [hX', dump_inter_Eij _ _ _ _ _ _ U.cover]
        exact (S2 I.graph U.a U.b X (Resents U X) uc hp' hr).2.1
      · have hpq : ¬ Resents U X p q := fun h => hrp (F.uniq _ _ _ hr h)
        unfold Holds
        rw [hX', dump_inter_Eij _ _ _ _ _ _ U.cover]
        exact (S3 I.graph U.a U.b X (Resents U X) uc hp' hq' hpq).1
  · -- clause 4
    intro i j hij
    refine ⟨_, _, pr_AB I.graph U.a U.b X (Resents U X) uc i j, fun l => ?_⟩
    rw [hX', dump_inter_Eij _ _ _ _ _ _ U.cover, piece_eq]
    exact pieceR_cases (hne i j hij) l
  · -- unallocated goods go to roots
    intro g hg l hl hres
    rw [hX', dump_res uc F hres] at hl
    exact hg (by unfold allocated; exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, hl⟩)
  · -- clause 5
    intro q hq; exact dump_res uc F hq

end R

end EFXMultigraph.P8




namespace EFXMultigraph.P8

open EFXMultigraph

variable {n m : ℕ}

section V

variable {I : MultigraphInstance n m} {U : UnitBundles I} {X : Alloc n m}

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

end V

section W

variable {I : MultigraphInstance n m} {U : UnitBundles I} {X : Alloc n m}
  (uc : Fin n → Fin n → Prop)

lemma envy_bound (hI : I.Cancelable) {i p : Fin n} (T : Fin n → Finset (Fin m))
    (Z : Finset (Fin m)) (hT : ∀ j, T j ⊆ I.graph.Eij i j) (hTZ : ∀ j, T j ⊆ Z)
    (hle : ∀ j, I.v i (piece I.graph U.a U.b X (Resents U X) uc p i j) ≤ I.v i (T j)) :
    I.v i (dump I.graph U.a U.b X (Resents U X) uc p) ≤ I.v i Z := by
  rw [I.supported i, dump_inter_E _ _ _ _ _ _ U.cover]
  refine le_trans (block hI i Finset.univ (fun j => I.graph.Eij i j) _ T
    (fun j _ => piece_sub _ _ _ _ _ _ U.cover _ _ _) (fun j _ => hT j) ?_ (fun j _ => hle j)) ?_
  · intro j _ j' _ h; apply Eij_disj; intro e; exact h (Sym2.congr_right.1 e)
  · apply I.mono; intro g hg; rw [Finset.mem_biUnion] at hg
    obtain ⟨j, -, hj⟩ := hg; exact hTZ j hj

lemma piece_le_a (F : HFacts U X) (l i j : Fin n) :
    I.v i (piece I.graph U.a U.b X (Resents U X) uc l i j) ≤ I.v i (U.a i j) := by
  by_cases hij : i = j
  · subst hij; rw [piece_self _ _ _ _ _ _ U.cover]
    exact vle_a i i ∅ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  rw [piece_eq]
  have hne := pr_ne I.graph U.a U.b X (Resents U X) uc F.root (fun p => (F.oth p).1) hij
  rcases pieceR_cases hne l with h | h | h <;> rw [h]
  · exact vle_a i j ∅ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · rcases pr_AB I.graph U.a U.b X (Resents U X) uc i j with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;>
      exact vle_a i j _ (by simp)
  · rcases pr_AB I.graph U.a U.b X (Resents U X) uc i j with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;>
      exact vle_a i j _ (by simp)

lemma a_nonempty (F : HFacts U X) {p q : Fin n} (h : Resents U X p q) : (U.a q p).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hXq : X q = ∅ := by rw [F.basic.2.2.2 p q h, hne]
  have hpq : p ≠ q := h.1
  have hE : I.graph.Eij p q = U.b q p := by rw [Eij_comm, ← U.cover, hne, Finset.empty_union]
  have hlt := h.2
  have hsub : U.a p q ⊆ I.graph.Eij p q := a_sub p q
  rcases F.unit p q hpq with h1 | h1 | h1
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
      have hlE : g ∈ I.graph.E l := F.basic.1.2 l hl
      rw [mem_E] at hlE
      rw [mem_Eij] at hgE
      rw [hgE] at hlE
      rcases Sym2.mem_iff.1 hlE with hl' | hl'
      · rw [hl'] at hl
        have : g ∈ X p ∩ I.graph.Eij p q := Finset.mem_inter.2 ⟨hl, (mem_Eij _).2 hgE⟩
        rw [h1] at this; simp at this
      · rw [hl', hXq] at hl; simp at hl
    have := (F.basic.2.1 p).2 (U.a p q) ⟨p, q, hpq, Or.inl rfl⟩ hdis
    exact absurd hlt (not_lt.2 this)

lemma Aset_disj (F : HFacts U X) {p q : Fin n} (h : Resents U X p q) :
    Disjoint (I.graph.Eij q p) (Aset U X q) := by
  have hXq : X q ∩ I.graph.Eij q p = U.a q p := by
    rw [F.basic.2.2.2 p q h]; exact Finset.inter_eq_left.2 (a_sub q p)
  have hjp : ∀ j, X q ∩ I.graph.Eij q j = ∅ → j ≠ p := by
    intro j hj e; subst e; rw [hXq] at hj
    exact (a_nonempty F h).ne_empty hj
  have hd : ∀ j, j ≠ p → Disjoint (I.graph.Eij q p) (I.graph.Eij q j) := fun j hj =>
    Eij_disj _ _ _ _ _ (fun e => hj (Sym2.congr_right.1 e).symm)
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

theorem dumpProps (hI : I.Cancelable) (hH : InMainCaseH U X) : DumpingProperties U X := by
  have F := HFacts.of U X hI hH
  refine ⟨hH.1.2, fun p q h => ⟨F.basic.2.2.2 p q h, ?_⟩⟩
  have hE : ¬ CondE U X := hH.2.2.2.2.2.1
  have h1 : I.v q (Aset U X q ∪ U.b p q) ≤ I.v q (X q) := by
    by_contra hc; exact hE ⟨q, p, h, lt_of_not_ge hc⟩
  have hdis : Disjoint (U.b q p ∪ U.b p q) (Aset U X q ∪ Aset U X q) := by
    rw [Finset.union_self]
    apply (Aset_disj F h).mono_left
    apply Finset.union_subset (b_sub q p)
    rw [Eij_comm]; exact b_sub p q
  have h2 := observation_2_1 I.toFairDivisionInstance q (hI q) (U.b q p) (U.b p q)
    (Aset U X q) (Aset U X q) ((U.balanced q p).2.trans (min_le_right _ _)) (le_refl _) hdis
  rw [Finset.union_comm (Aset U X q)] at h1
  exact h2.trans h1

/-- What the root `p` receives from `E_r` for another root `r`. -/
lemma piece_rr (F : HFacts U X) {r p j : Fin n} (hr : ¬ isRes (Resents U X) r)
    (hp : ¬ isRes (Resents U X) p) (hrp : r ≠ p) (hjp : j ≠ p) :
    piece I.graph U.a U.b X (Resents U X) uc p r j =
      if Resents U X p j then U.b r j else ∅ := by
  by_cases hjr : j = r
  · subst hjr
    rw [piece_self _ _ _ _ _ _ U.cover, if_neg (fun h => hr ⟨p, h⟩)]
  by_cases hj : isRes (Resents U X) j
  · by_cases hrj : Resents U X r j
    · rw [(S2 I.graph U.a U.b X (Resents U X) uc hr hrj).2.2 p (fun e => hrp e.symm) hjp.symm,
        if_neg (fun h => hrp (F.uniq _ _ _ hrj h))]
    · obtain ⟨-, h2, h3⟩ := S3 I.graph U.a U.b X (Resents U X) uc hr hj hrj
      by_cases hpj : Resents U X p j
      · have : par (Resents U X) j = p := F.uniq _ _ _ (par_spec _ hj) hpj
        rw [if_pos hpj, ← this, h2]
      · rw [if_neg hpj]
        exact h3 p (fun e => hrp e.symm) (fun e => hpj (e ▸ par_spec _ hj))
  · rw [if_neg (fun h => hj ⟨p, h⟩), piece_eq]
    rcases S1_recv I.graph U.a U.b X (Resents U X) uc hr hj (Ne.symm hjr) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact pieceR_none' h1 h2 (fun e => hrp e.symm) (fun e => hjp e.symm)
    · exact pieceR_none' h1 h2 (fun e => hjp e.symm) (fun e => hrp e.symm)

lemma piece_qp (F : HFacts U X) {q p : Fin n} (hq : isRes (Resents U X) q)
    (hp : ¬ isRes (Resents U X) p) (hpq : ¬ Resents U X p q) :
    piece I.graph U.a U.b X (Resents U X) uc p q p = U.a p q := by
  rw [piece_comm _ _ _ _ _ _ p q p (ne_of_root hp hq)]
  exact (S3 I.graph U.a U.b X (Resents U X) uc hp hq hpq).1

lemma piece_q_root (F : HFacts U X) {q p j : Fin n} (hq : isRes (Resents U X) q)
    (hp : ¬ isRes (Resents U X) p) (hpq : ¬ Resents U X p q) (hj : ¬ isRes (Resents U X) j)
    (hjp : j ≠ p) : piece I.graph U.a U.b X (Resents U X) uc p q j = ∅ := by
  have hpq' : p ≠ q := fun e => hp (e ▸ hq)
  rw [piece_comm _ _ _ _ _ _ p q j (ne_of_root hj hq)]
  by_cases hjq : Resents U X j q
  · exact (S2 I.graph U.a U.b X (Resents U X) uc hj hjq).2.2 p (fun e => hjp e.symm) hpq'
  · exact (S3 I.graph U.a U.b X (Resents U X) uc hj hq hjq).2.2 p (fun e => hjp e.symm)
      (fun e => hpq (e ▸ par_spec _ hq))

lemma piece_q_other (F : HFacts U X) {q p j : Fin n} (hq : isRes (Resents U X) q)
    (hp : ¬ isRes (Resents U X) p) (hpq : ¬ Resents U X p q) (hj : isRes (Resents U X) j)
    (hpj : ¬ Resents U X p j) :
    piece I.graph U.a U.b X (Resents U X) uc p q j = ∅ ∨
      (other (Resents U X) (par (Resents U X) q) = p ∧
        (piece I.graph U.a U.b X (Resents U X) uc p q j = U.b q j ∨
          piece I.graph U.a U.b X (Resents U X) uc p q j = U.b j q)) := by
  have hpq' : p ≠ par (Resents U X) q := fun e => hpq (e ▸ par_spec _ hq)
  by_cases hpar : par (Resents U X) q = par (Resents U X) j
  · obtain ⟨h1, h2⟩ := S4 I.graph U.a U.b X (Resents U X) uc hq hj hpar (F.oth _).1
    by_cases ho : other (Resents U X) (par (Resents U X) q) = p
    · right; refine ⟨ho, ?_⟩
      rw [← ho]
      rcases h1 with ⟨-, h⟩ | ⟨-, h⟩
      · exact Or.inl h
      · exact Or.inr h
    · left; exact h2 p hpq' (fun e => ho e.symm)
  · left
    exact (S5 I.graph U.a U.b X (Resents U X) uc hq hj hpar).2 p hpq'
      (fun e => hpj (e ▸ par_spec _ hj))

end W

end EFXMultigraph.P8




namespace EFXMultigraph.P8

open EFXMultigraph

variable {n m : ℕ}

section E

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m)

/-- The bundle of Definition 8.1 / main case G. -/
noncomputable def Yreal (j k : Fin n) : Finset (Fin m) :=
  (Cset U X j ∩ I.graph.EiA j (resentedBy U X k)) ∪
    (Dset U X j \ I.graph.EiA j (resentedBy U X k)) ∪ U.a j k

/-- `ucR j k` : the first alternative of Definition 8.1 (`U(i, j) = k`). -/
def ucR (j k : Fin n) : Prop := I.v j (Yreal U X j k) ≤ I.v j (X j)

variable {U X}

lemma nodup3 {a b c : Fin n} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : [a, b, c].Nodup := by
  simp [h1, h2, h3]

lemma nodup4 {a b c d : Fin n} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d)
    (h6 : c ≠ d) : [a, b, c, d].Nodup := by
  simp [h1, h2, h3, h4, h5, h6]

lemma mem_Dset {j i : Fin n} (hj : IsResented U X j) : U.b j i ⊆ Dset U X i := by
  intro g hg; unfold Dset; rw [Finset.mem_biUnion]
  exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, hg⟩

lemma noEnvy_rr (hI : I.Cancelable) (hH : InMainCaseH U X) {r p : Fin n}
    (hr : ¬ IsResented U X r) (hp : ¬ IsResented U X p) (hrp : r ≠ p) :
    I.v r (dump I.graph U.a U.b X (Resents U X) (ucR U X) p) ≤
      I.v r (dump I.graph U.a U.b X (Resents U X) (ucR U X) r) := by
  have F := HFacts.of U X hI hH
  have hr' : ¬ isRes (Resents U X) r := hr
  have hp' : ¬ isRes (Resents U X) p := hp
  have L := lemma_5_4 I hI U X _ ∅ (dumpProps hI hH) (dumpStructure (ucR U X) F)
  have hle0 : ∀ j, j = p → I.v r (piece I.graph U.a U.b X (Resents U X) (ucR U X) p r j) ≤
      I.v r (U.a r p) := by
    intro j h1; rw [h1]; exact piece_le_a (ucR U X) F p r p
  by_cases hPos : Possesses I.graph X r p (U.a r p)
  · apply envy_bound (ucR U X) hI
      (fun j => if j = p then U.a r p else if Resents U X p j then U.a r j else ∅)
    · intro j; split_ifs with h1 h2
      · rw [h1]; exact a_sub r p
      · exact a_sub r j
      · exact Finset.empty_subset _
    · intro j; split_ifs with h1 h2
      · have := keep (ucR U X) F hr' hp' hrp
        unfold Possesses Holds at hPos; rw [hPos.2] at this; exact this
      · have hrj : ¬ Resents U X r j := fun h => hrp (F.uniq _ _ _ h h2)
        have := (S3 I.graph U.a U.b X (Resents U X) (ucR U X) hr' ⟨p, h2⟩ hrj).1
        rw [← this]; exact piece_sub_dump _ _ _ _ _ _ U.cover _ _ _
      · exact Finset.empty_subset _
    · intro j
      by_cases h1 : j = p
      · rw [if_pos h1]; exact hle0 j h1
      · rw [if_neg h1, piece_rr (ucR U X) F hr' hp' hrp h1]
        split_ifs with h2
        · exact U.a_ge_b r j
        · exact le_refl _
  · have hT : ∀ j, (if j = p then U.a r p else if Resents U X p j then U.b j r else ∅) ⊆
        I.graph.Eij r j := by
      intro j; split_ifs with h1 h2
      · rw [h1]; exact a_sub r p
      · rw [Eij_comm]; exact b_sub j r
      · exact Finset.empty_subset _
    have hle : ∀ j, I.v r (piece I.graph U.a U.b X (Resents U X) (ucR U X) p r j) ≤
        I.v r (if j = p then U.a r p else if Resents U X p j then U.b j r else ∅) := by
      intro j
      by_cases h1 : j = p
      · rw [if_pos h1]; exact hle0 j h1
      · rw [if_neg h1, piece_rr (ucR U X) F hr' hp' hrp h1]
        split_ifs with h2
        · exact vle_b r j _ (Or.inl rfl)
        · exact le_refl _
    by_cases hR : ∃ u, Resents U X p u
    · obtain ⟨u, hu⟩ := hR
      have hF : ¬ CondF U X := hH.2.2.2.2.2.2.1
      have hb : I.v r (U.a r p ∪ Dset U X r) ≤ I.v r (X r) := by
        by_contra hc
        exact hF ⟨u, p, r, nodup3 (fun e => hu.1 e.symm) (ne_of_root hr' ⟨p, hu⟩) (Ne.symm hrp),
          hu, hr, hPos, lt_of_not_ge hc⟩
      refine le_trans (envy_bound (ucR U X) hI _ (U.a r p ∪ Dset U X r) hT ?_ hle)
        (hb.trans (L.1 r))
      intro j; split_ifs with h1 h2
      · exact Finset.subset_union_left
      · exact (mem_Dset ⟨p, h2⟩).trans Finset.subset_union_right
      · exact Finset.empty_subset _
    · have hb : I.v r (U.a r p) ≤ I.v r (X r) := by
        by_contra hc; exact hp ⟨r, hrp, lt_of_not_ge hc⟩
      refine le_trans (envy_bound (ucR U X) hI _ (U.a r p) hT ?_ hle) (hb.trans (L.1 r))
      intro j; split_ifs with h1 h2
      · exact le_refl _
      · exact absurd ⟨j, h2⟩ hR
      · exact Finset.empty_subset _

lemma noEnvy_qr (hI : I.Cancelable) (hH : InMainCaseH U X) {q p : Fin n}
    (hq : IsResented U X q) (hp : ¬ IsResented U X p) :
    I.v q (dump I.graph U.a U.b X (Resents U X) (ucR U X) p) ≤
      I.v q (dump I.graph U.a U.b X (Resents U X) (ucR U X) q) := by
  have F := HFacts.of U X hI hH
  have hq' : isRes (Resents U X) q := hq
  have hp' : ¬ isRes (Resents U X) p := hp
  have L := lemma_5_4 I hI U X _ ∅ (dumpProps hI hH) (dumpStructure (ucR U X) F)
  have hrq : Resents U X (par (Resents U X) q) q := par_spec _ hq'
  by_cases hrp : par (Resents U X) q = p
  · have := L.2.2.1 p q (hrp ▸ hrq)
    unfold Envies at this; exact le_of_not_gt this
  have hpq : ¬ Resents U X p q := fun h => hrp (F.uniq _ _ _ hrq h)
  rw [dump_res (ucR U X) F hq]
  have hr' : ¬ isRes (Resents U X) (par (Resents U X) q) := F.par_root hq'
  have hqp : q ≠ p := ne_of_root hp' hq'
  have hmono : ∀ B, I.v q ∅ ≤ I.v q B := fun B => I.mono q _ _ (Finset.empty_subset _)
  have hT : ∀ j, (if j = p then U.a q p else if Resents U X p j then
      (if ucR U X q p then U.a q j else U.b j q) else
      if IsResented U X j ∧ other (Resents U X) (par (Resents U X) q) = p then U.b j q else ∅) ⊆
        I.graph.Eij q j := by
    intro j; split_ifs with h1 h2 h3 h4
    · rw [h1]; exact a_sub q p
    · exact a_sub q j
    · rw [Eij_comm]; exact b_sub j q
    · rw [Eij_comm]; exact b_sub j q
    · exact Finset.empty_subset _
  have hle : ∀ j, I.v q (piece I.graph U.a U.b X (Resents U X) (ucR U X) p q j) ≤
      I.v q (if j = p then U.a q p else if Resents U X p j then
        (if ucR U X q p then U.a q j else U.b j q) else
        if IsResented U X j ∧ other (Resents U X) (par (Resents U X) q) = p then U.b j q else ∅) := by
    intro j
    by_cases h1 : j = p
    · rw [if_pos h1, h1, piece_qp (ucR U X) F hq' hp' hpq]
      exact vle_a q p _ (by simp)
    rw [if_neg h1]
    by_cases h2 : Resents U X p j
    · rw [if_pos h2]
      have hj : isRes (Resents U X) j := ⟨p, h2⟩
      have hpar : par (Resents U X) j = p := F.uniq _ _ _ (par_spec _ hj) h2
      have hjq : par (Resents U X) q ≠ par (Resents U X) j := by rw [hpar]; exact hrp
      obtain ⟨hd, -⟩ := S5 I.graph U.a U.b X (Resents U X) (ucR U X) hq' hj hjq
      rw [hpar] at hd
      split_ifs with hu
      · exact piece_le_a (ucR U X) F p q j
      · rcases hd with ⟨-, -, h⟩ | ⟨hu2, h, -⟩ | ⟨hu3, -, -⟩ | ⟨-, -, h⟩
        · rw [h]; exact vle_b q j _ (Or.inl rfl)
        · exfalso
          have hG : ¬ CondG U X := hH.2.2.2.2.2.2.2
          have hjq' : j ≠ q := fun e => hpq (e ▸ h2)
          exact hG ⟨j, q, p, par (Resents U X) q,
            nodup4 hjq' (ne_of_root hp' hj) (ne_of_root hr' hj) hqp (ne_of_root hr' hq')
              (Ne.symm hrp), h2, hrq, lt_of_not_ge hu, lt_of_not_ge hu2⟩
        · exact absurd hu3 hu
        · rw [h] <;> exact vle_b q j _ (Or.inr (Or.inl rfl))
    · rw [if_neg h2]
      by_cases hjq : j = q
      · rw [hjq, piece_self _ _ _ _ _ _ U.cover]; exact hmono _
      by_cases hj : isRes (Resents U X) j
      · rcases piece_q_other (ucR U X) F hq' hp' hpq hj h2 with h | ⟨ho, h | h⟩
        · rw [h]; exact hmono _
        · rw [if_pos ⟨hj, ho⟩, h] <;> exact vle_b q j _ (Or.inl rfl)
        · rw [if_pos ⟨hj, ho⟩, h] <;> exact vle_b q j _ (Or.inr (Or.inl rfl))
      · rw [piece_q_root (ucR U X) F hq' hp' hpq hj h1]; exact hmono _
  by_cases hR : ∃ u, Resents U X p u
  · obtain ⟨u, hu⟩ := hR
    by_cases huc : ucR U X q p
    · refine le_trans (envy_bound (ucR U X) hI _ (Yreal U X q p) hT ?_ hle) huc
      intro j
      unfold Yreal
      by_cases h1 : j = p
      · rw [if_pos h1]; exact Finset.subset_union_right
      rw [if_neg h1]
      by_cases h2 : Resents U X p j
      · rw [if_pos h2, if_pos huc]
        refine Finset.Subset.trans ?_ (Finset.subset_union_left.trans Finset.subset_union_left)
        apply Finset.subset_inter
        · intro g hg; unfold Cset; rw [Finset.mem_biUnion]
          exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨p, h2⟩⟩, hg⟩
        · intro g hg; unfold Multigraph.EiA; rw [Finset.mem_biUnion]
          exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩, a_sub q j hg⟩
      rw [if_neg h2]
      by_cases h4 : IsResented U X j ∧ other (Resents U X) (par (Resents U X) q) = p
      · rw [if_pos h4]
        refine Finset.Subset.trans ?_ (Finset.subset_union_right.trans Finset.subset_union_left)
        intro g hg
        rw [Finset.mem_sdiff]
        refine ⟨mem_Dset h4.1 hg, ?_⟩
        intro hE
        unfold Multigraph.EiA at hE
        rw [Finset.mem_biUnion] at hE
        obtain ⟨w, hw, hgw⟩ := hE
        unfold resentedBy at hw; rw [Finset.mem_filter] at hw
        have e1 := (mem_Eij I.graph).1 (b_sub j q hg)
        have e2 := (mem_Eij I.graph).1 hgw
        rw [e1] at e2
        rcases Sym2.eq_iff.1 e2 with ⟨-, h5⟩ | ⟨h5, -⟩
        · exact hpq (h5 ▸ hw.2)
        · exact h2 (h5 ▸ hw.2)
      · rw [if_neg h4]; exact Finset.empty_subset _
    · have hC : ¬ CondC U X := hH.2.2.2.1
      have huq : u ≠ q := fun e => hpq (e ▸ hu)
      have hb : I.v q (Dset U X q ∪ U.a q p) ≤ I.v q (X q) := by
        by_contra hc
        exact hC ⟨u, q, p, par (Resents U X) q,
          nodup4 huq (fun e => hu.1 e.symm) (ne_of_root hr' ⟨p, hu⟩) hqp (ne_of_root hr' hq')
            (Ne.symm hrp), hu, hrq, lt_of_not_ge hc⟩
      rw [Finset.union_comm] at hb
      refine le_trans (envy_bound (ucR U X) hI _ (U.a q p ∪ Dset U X q) hT ?_ hle) hb
      intro j
      by_cases h1 : j = p
      · rw [if_pos h1]; exact Finset.subset_union_left
      rw [if_neg h1]
      by_cases h2 : Resents U X p j
      · rw [if_pos h2, if_neg huc]; exact (mem_Dset ⟨p, h2⟩).trans Finset.subset_union_right
      rw [if_neg h2]
      by_cases h4 : IsResented U X j ∧ other (Resents U X) (par (Resents U X) q) = p
      · rw [if_pos h4]; exact (mem_Dset h4.1).trans Finset.subset_union_right
      · rw [if_neg h4]; exact Finset.empty_subset _
  · have hb : I.v q (U.a q p) ≤ I.v q (X q) := by
      by_contra hc; exact F.root q p ⟨hqp, lt_of_not_ge hc⟩ hq'
    refine le_trans (envy_bound (ucR U X) hI _ (U.a q p) hT ?_ hle) hb
    intro j
    by_cases h1 : j = p
    · rw [if_pos h1]
    rw [if_neg h1]
    by_cases h2 : Resents U X p j
    · exact absurd ⟨j, h2⟩ hR
    rw [if_neg h2]
    by_cases h4 : IsResented U X j ∧ other (Resents U X) (par (Resents U X) q) = p
    · obtain ⟨-, u, hu⟩ := F.oth (par (Resents U X) q)
      rw [h4.2] at hu; exact absurd ⟨u, hu⟩ hR
    · rw [if_neg h4]; exact Finset.empty_subset _

theorem dump_efx (hI : I.Cancelable) (hH : InMainCaseH U X) :
    IsCompleteEFX I.v (dump I.graph U.a U.b X (Resents U X) (ucR U X)) := by
  have F := HFacts.of U X hI hH
  have DS := dumpStructure (ucR U X) F
  have L := lemma_5_4 I hI U X _ ∅ (dumpProps hI hH) DS
  refine ⟨DS.1, DS.2.1, fun i j hij => ?_⟩
  by_cases hj : IsResented U X j
  · exact L.2.1 j hj i hij
  have hle : I.v i (dump I.graph U.a U.b X (Resents U X) (ucR U X) j) ≤
      I.v i (dump I.graph U.a U.b X (Resents U X) (ucR U X) i) := by
    by_cases hi : IsResented U X i
    · exact noEnvy_qr hI hH hi hj
    · exact noEnvy_rr hI hH hi hj hij
  rintro ⟨g, -, hlt⟩
  exact absurd hlt (not_lt.2 ((I.mono i _ _ (Finset.erase_subset g _)).trans hle))

end E

end EFXMultigraph.P8




namespace EFXMultigraph.P8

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

/-- The bundle of Definition 8.1 computed from the discrete data and a resent relation. -/
noncomputable def YW (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (res : Fin n → Fin n → Prop) (j k : Fin n) : Finset (Fin m) :=
  (((Finset.univ.filter (fun w => isRes res w)).biUnion (fun i => a j i)) ∩
      Γ.EiA j (Finset.univ.filter (fun w => res k w))) ∪
    (((Finset.univ.filter (fun w => isRes res w)).biUnion (fun i => b i j)) \
      Γ.EiA j (Finset.univ.filter (fun w => res k w))) ∪ a j k

/-- Round 2: `v_j(X_j)` and `v_j(Y_{j,k})`. -/
noncomputable def L2 (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (res : Fin n → Fin n → Prop) : List (Fin n × Finset (Fin m)) :=
  (List.finRange n).map (fun j => (j, X j)) ++
    (List.finRange n).flatMap (fun j => (List.finRange n).map (fun k => (j, YW Γ a b res j k)))

def ucW (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (res : Fin n → Fin n → Prop) (w : Fin n → Finset (Fin m) → ℝ) (j k : Fin n) : Prop :=
  w j (YW Γ a b res j k) ≤ w j (X j)

/-- The algorithm of Lemma 8.2: two rounds of value queries, then the dumping phase. -/
noncomputable def prog (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (X : Alloc n m) : OracleProg n m (Alloc n m) :=
  OracleProg.bind (OracleProg.ask (L1 a X)) (fun w1 =>
    OracleProg.bind (OracleProg.ask (L2 Γ a b X (resW a X w1))) (fun w2 =>
      OracleProg.ret (dump Γ a b X (resW a X w1) (ucW Γ a b X (resW a X w1) w2))))

lemma L1_length (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) :
    (L1 a X).length = n + n * n := by
  simp [L1, List.length_flatMap, List.sum_replicate]

lemma L2_length (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (res : Fin n → Fin n → Prop) : (L2 Γ a b X res).length = n + n * n := by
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

lemma YW_eq (j k : Fin n) : YW I.graph U.a U.b (Resents U X) j k = Yreal U X j k := rfl

lemma ucW_eq : ucW I.graph U.a U.b X (Resents U X)
    (OracleProg.restrictTo (L2 I.graph U.a U.b X (Resents U X)) I.v) = ucR U X := by
  funext j k
  have h1 : OracleProg.restrictTo (L2 I.graph U.a U.b X (Resents U X)) I.v j (X j) = I.v j (X j) :=
    OracleProg.restrictTo_of_mem (by simp [L2])
  have h2 : OracleProg.restrictTo (L2 I.graph U.a U.b X (Resents U X)) I.v j
      (YW I.graph U.a U.b (Resents U X) j k) = I.v j (YW I.graph U.a U.b (Resents U X) j k) :=
    OracleProg.restrictTo_of_mem (by simp [L2])
  unfold ucW
  rw [h1, h2, YW_eq]
  rfl

lemma prog_eval : (prog I.graph U.a U.b X).eval I.v =
    dump I.graph U.a U.b X (Resents U X) (ucR U X) := by
  simp only [prog, OracleProg.eval_bind, OracleProg.eval_ask, OracleProg.eval_ret]
  rw [resW_eq, ucW_eq]

lemma prog_queries : (prog I.graph U.a U.b X).queries I.v = 2 * (n + n * n) := by
  simp only [prog, OracleProg.queries_bind, OracleProg.queries_ask, OracleProg.queries_ret,
    OracleProg.eval_ask, L1_length, L2_length]
  ring

end Prog

theorem main : PolyTimeEFXFrom fun n m I U X => InMainCaseH U X := by
  refine ⟨fun n m Γ a b X => prog Γ a b X, 2 * (Polynomial.X + Polynomial.X ^ 2),
    fun n m I U X hI hH => ⟨?_, ?_⟩⟩
  · simp only [prog_eval]; exact dump_efx hI hH
  · rw [prog_queries]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_pow,
      Polynomial.eval_ofNat]
    have h1 : n ≤ n + m := Nat.le_add_right n m
    have h2 : n * n ≤ (n + m) ^ 2 := by rw [sq]; exact Nat.mul_le_mul h1 h1
    omega

end EFXMultigraph.P8

open EFXMultigraph in
theorem solution : PolyTimeEFXFrom fun n m I U X => InMainCaseH U X := EFXMultigraph.P8.main
