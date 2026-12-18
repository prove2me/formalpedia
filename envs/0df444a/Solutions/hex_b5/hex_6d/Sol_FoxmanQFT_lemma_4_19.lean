-- Prove2me | solution 1 for FoxmanQFT.lemma_4_19
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:01:39.452233+00:00
-- url     : https://prove2.me/submissions/43557c2b-88d8-4e58-a61f-13918d082b4c

import Definitions.hex_2d.hex_e7.Def_FoxmanQFT_Diagrams
import Theorems.hex_4b.hex_63.Thm_SemisimpleQFT_lemma_2_13

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open scoped BigOperators ComplexConjugate Matrix

open SemisimpleQFT

namespace L419

variable {n : ℕ}

/-- Collapse the three rows of the stack of `D` over `one`: rows 1 and 2 are identified. -/
def φ (a : Fin 3 × Fin n) : Vertex n := (decide (a.1 ≠ 0), a.2)

lemma φ_upper (u : Vertex n) : φ (upper u) = u := by
  rcases u with ⟨b, j⟩
  cases b <;> simp [φ, upper]

lemma φ_outer (u : Vertex n) : φ (outer u) = u := by
  rcases u with ⟨b, j⟩
  cases b <;> simp [φ, outer]

lemma φ_lower (u : Vertex n) : φ (lower u) = (true, u.2) := by
  rcases u with ⟨b, j⟩
  cases b <;> simp [φ, lower]

lemma stackRel_one_imp (D : Diagram n) (a b : Fin 3 × Fin n) (h : stackRel D (one n) a b) :
    D (φ a) (φ b) := by
  rcases h with ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩
  · rw [φ_upper, φ_upper]; exact huv
  · rw [φ_lower, φ_lower]
    have : u.2 = v.2 := huv
    rw [this]

lemma eqv_one_imp (D : Diagram n) (a b : Fin 3 × Fin n) (h : Relation.EqvGen (stackRel D (one n)) a b) :
    D (φ a) (φ b) := by
  induction h with
  | rel x y hxy => exact stackRel_one_imp D x y hxy
  | refl x => exact D.refl' _
  | symm x y _ ih => exact D.symm' ih
  | trans x y z _ _ ih1 ih2 => exact D.trans' ih1 ih2

lemma outer_upper_eqv (D : Diagram n) (u : Vertex n) :
    Relation.EqvGen (stackRel D (one n)) (outer u) (upper u) := by
  rcases u with ⟨b, j⟩
  cases b
  · have : outer ((false, j) : Vertex n) = upper (false, j) := by simp [outer, upper]
    rw [this]; exact Relation.EqvGen.refl _
  · apply Relation.EqvGen.rel
    right
    refine ⟨(true, j), (false, j), ?_, ?_, ?_⟩
    · simp [lower, outer]
    · simp [lower, upper]
    · show (true, j).2 = (false, j).2
      rfl

lemma comp_one (D : Diagram n) : comp D (one n) = D := by
  apply Setoid.ext
  intro u v
  show Relation.EqvGen (stackRel D (one n)) (outer u) (outer v) ↔ D u v
  constructor
  · intro h
    have := eqv_one_imp D _ _ h
    rwa [φ_outer, φ_outer] at this
  · intro h
    refine Relation.EqvGen.trans _ _ _ (outer_upper_eqv D u) ?_
    refine Relation.EqvGen.trans _ _ _ ?_ (Relation.EqvGen.symm _ _ (outer_upper_eqv D v))
    apply Relation.EqvGen.rel
    left
    exact ⟨u, v, rfl, rfl, h⟩

lemma loops_one (D : Diagram n) : loops D (one n) = 0 := by
  unfold loops
  rw [Nat.card_eq_zero]
  left
  constructor
  rintro ⟨c, hc⟩
  induction c using Quotient.inductionOn with
  | h a =>
    rcases a with ⟨r, j⟩
    by_cases hr : r = 1
    · subst hr
      have h2 : Quotient.mk (stack D (one n)) ((2 : Fin 3), j) =
          Quotient.mk (stack D (one n)) ((1 : Fin 3), j) := by
        apply Quotient.sound
        show Relation.EqvGen (stackRel D (one n)) ((2 : Fin 3), j) ((1 : Fin 3), j)
        have e1 := outer_upper_eqv D ((true, j) : Vertex n)
        simpa [outer, upper] using e1
      have := hc _ h2
      simp at this
    · exact hr (hc (r, j) rfl)

section SW

open Classical

variable {d : ℕ}

/-- The labeling of the three rows of the stack by `x` (row 0), `z` (row 1), `y` (row 2). -/
def L3 (x z y : Fin n → Fin d) (a : Fin 3 × Fin n) : Fin d :=
  if a.1 = 0 then x a.2 else if a.1 = 1 then z a.2 else y a.2

def lab (x y : Fin n → Fin d) (u : Vertex n) : Fin d := if u.1 then y u.2 else x u.2

lemma lab_upper (x z y : Fin n → Fin d) (u : Vertex n) : lab x z u = L3 x z y (upper u) := by
  rcases u with ⟨b, j⟩; cases b <;> simp [lab, L3, upper]

lemma lab_lower (x z y : Fin n → Fin d) (u : Vertex n) : lab z y u = L3 x z y (lower u) := by
  rcases u with ⟨b, j⟩; cases b <;> simp [lab, L3, lower]

lemma lab_outer (x z y : Fin n → Fin d) (u : Vertex n) : lab x y u = L3 x z y (outer u) := by
  rcases u with ⟨b, j⟩; cases b <;> simp [lab, L3, outer]

lemma schur_entry (D : Diagram n) (x y : Fin n → Fin d) :
    schurDiagram d D x y = if (∀ u v : Vertex n, D u v → lab x y u = lab x y v) then 1 else 0 := by
  unfold schurDiagram
  simp only [Matrix.of_apply, lab]
  congr

/-- Respecting the generating relation is respecting the stack. -/
lemma resp_iff (D E : Diagram n) (f : Fin 3 × Fin n → Fin d) :
    ((∀ u v : Vertex n, D u v → f (upper u) = f (upper v)) ∧
      (∀ u v : Vertex n, E u v → f (lower u) = f (lower v))) ↔
    ∀ a b, (stack D E) a b → f a = f b := by
  constructor
  · rintro ⟨h1, h2⟩ a b hab
    have key : ∀ a b, Relation.EqvGen (stackRel D E) a b → f a = f b := by
      intro a b h
      induction h with
      | rel x y hxy =>
        rcases hxy with ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩
        · exact h1 u v huv
        · exact h2 u v huv
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
    exact key a b hab
  · intro h
    refine ⟨fun u v huv => h _ _ ?_, fun u v huv => h _ _ ?_⟩
    · exact Relation.EqvGen.rel _ _ (Or.inl ⟨u, v, rfl, rfl, huv⟩)
    · exact Relation.EqvGen.rel _ _ (Or.inr ⟨u, v, rfl, rfl, huv⟩)

def IsLoop (D E : Diagram n) (c : Quotient (stack D E)) : Prop :=
  ∀ a : Fin 3 × Fin n, Quotient.mk (stack D E) a = c → a.1 = 1

lemma exists_nonmid (D E : Diagram n) (c : Quotient (stack D E)) (h : ¬ IsLoop D E c) :
    ∃ a : Fin 3 × Fin n, Quotient.mk (stack D E) a = c ∧ a.1 ≠ 1 := by
  by_contra hne
  apply h
  intro a ha
  by_contra h1
  exact hne ⟨a, ha, h1⟩

/-- The value on rows 0 and 2. -/
def Lxy (x y : Fin n → Fin d) (a : Fin 3 × Fin n) : Fin d := if a.1 = 0 then x a.2 else y a.2

lemma L3_nonmid (x z y : Fin n → Fin d) (a : Fin 3 × Fin n) (h : a.1 ≠ 1) : L3 x z y a = Lxy x y a := by
  unfold L3 Lxy
  by_cases h0 : a.1 = 0
  · simp [h0]
  · simp [h0, h]

lemma nonmid_outer (a : Fin 3 × Fin n) (h : a.1 ≠ 1) : ∃ u : Vertex n, outer u = a := by
  rcases a with ⟨r, j⟩
  fin_cases r
  · exact ⟨(false, j), by simp [outer]⟩
  · exact absurd rfl h
  · exact ⟨(true, j), by simp [outer]⟩

/-- The consistency of the outer labels. -/
def Pc (D E : Diagram n) (x y : Fin n → Fin d) : Prop :=
  ∀ u v : Vertex n, (stack D E) (outer u) (outer v) → lab x y u = lab x y v

noncomputable def Vf (D E : Diagram n) (x y : Fin n → Fin d)
    (g : {c : Quotient (stack D E) // IsLoop D E c} → Fin d) (c : Quotient (stack D E)) : Fin d :=
  if h : IsLoop D E c then g ⟨c, h⟩ else Lxy x y (Classical.choose (exists_nonmid D E c h))

noncomputable def zOf (D E : Diagram n) (x y : Fin n → Fin d)
    (g : {c : Quotient (stack D E) // IsLoop D E c} → Fin d) : Fin n → Fin d :=
  fun j => Vf D E x y g (Quotient.mk (stack D E) ((1 : Fin 3), j))

lemma L3_zOf (D E : Diagram n) (x y : Fin n → Fin d) (hP : Pc D E x y)
    (g : {c : Quotient (stack D E) // IsLoop D E c} → Fin d) (a : Fin 3 × Fin n) :
    L3 x (zOf D E x y g) y a = Vf D E x y g (Quotient.mk (stack D E) a) := by
  by_cases ha : a.1 = 1
  · rcases a with ⟨r, j⟩
    simp only at ha
    subst ha
    simp [L3, zOf]
  · rw [L3_nonmid _ _ _ _ ha]
    have hnl : ¬ IsLoop D E (Quotient.mk (stack D E) a) := fun hl => ha (hl a rfl)
    unfold Vf
    rw [dif_neg hnl]
    have hspec := Classical.choose_spec (exists_nonmid D E _ hnl)
    set a0 := Classical.choose (exists_nonmid D E _ hnl)
    obtain ⟨u, hu⟩ := nonmid_outer a ha
    obtain ⟨v, hv⟩ := nonmid_outer a0 hspec.2
    have hst : (stack D E) (outer u) (outer v) := by
      rw [hu, hv]
      exact Quotient.exact hspec.1.symm
    have := hP u v hst
    rw [lab_outer x x y u, lab_outer x x y v, hu, hv, L3_nonmid _ _ _ _ ha,
      L3_nonmid _ _ _ _ hspec.2] at this
    exact this

lemma zOf_valid (D E : Diagram n) (x y : Fin n → Fin d) (hP : Pc D E x y)
    (g : {c : Quotient (stack D E) // IsLoop D E c} → Fin d) :
    ∀ a b, (stack D E) a b → L3 x (zOf D E x y g) y a = L3 x (zOf D E x y g) y b := by
  intro a b hab
  rw [L3_zOf D E x y hP, L3_zOf D E x y hP]
  congr 1
  exact Quotient.sound hab

lemma out_row (D E : Diagram n) (c : {c : Quotient (stack D E) // IsLoop D E c}) :
    (Quotient.out c.1).1 = 1 := c.2 _ (Quotient.out_eq _)

noncomputable def countEquiv (D E : Diagram n) (x y : Fin n → Fin d) (hP : Pc D E x y) :
    {z : Fin n → Fin d // ∀ a b, (stack D E) a b → L3 x z y a = L3 x z y b} ≃
      ({c : Quotient (stack D E) // IsLoop D E c} → Fin d) where
  toFun z := fun c => z.1 (Quotient.out c.1).2
  invFun g := ⟨zOf D E x y g, zOf_valid D E x y hP g⟩
  left_inv z := by
    obtain ⟨z, hz⟩ := z
    apply Subtype.ext
    funext j
    show Vf D E x y (fun c => z (Quotient.out c.1).2) (Quotient.mk (stack D E) ((1 : Fin 3), j)) = z j
    unfold Vf
    split_ifs with hl
    · -- loop class: the representative is a middle vertex in the same class
      set c : {c : Quotient (stack D E) // IsLoop D E c} := ⟨_, hl⟩
      have hrow := out_row D E c
      have hcls : (stack D E) (Quotient.out c.1) ((1 : Fin 3), j) := Quotient.exact (Quotient.out_eq _)
      have := hz _ _ hcls
      have e : Quotient.out c.1 = ((1 : Fin 3), (Quotient.out c.1).2) := Prod.ext hrow rfl
      rw [e] at this
      simpa [L3] using this
    · have hspec := Classical.choose_spec (exists_nonmid D E _ hl)
      set a0 := Classical.choose (exists_nonmid D E _ hl)
      have hcls : (stack D E) a0 ((1 : Fin 3), j) := Quotient.exact hspec.1
      have := hz _ _ hcls
      rw [L3_nonmid _ _ _ _ hspec.2] at this
      simpa [L3] using this
  right_inv g := by
    funext c
    show Vf D E x y g (Quotient.mk (stack D E) ((1 : Fin 3), (Quotient.out c.1).2)) = g c
    have hrow := out_row D E c
    have e : ((1 : Fin 3), (Quotient.out c.1).2) = Quotient.out c.1 := Prod.ext hrow.symm rfl
    rw [e, Quotient.out_eq]
    unfold Vf
    rw [dif_pos c.2]

lemma term_eq (D E : Diagram n) (x y z : Fin n → Fin d) :
    schurDiagram d D x z * schurDiagram d E z y =
      if (∀ a b, (stack D E) a b → L3 x z y a = L3 x z y b) then 1 else 0 := by
  rw [schur_entry, schur_entry]
  have h1 : (∀ u v : Vertex n, D u v → lab x z u = lab x z v) ↔
      (∀ u v : Vertex n, D u v → L3 x z y (upper u) = L3 x z y (upper v)) := by
    simp only [lab_upper x z y]
  have h2 : (∀ u v : Vertex n, E u v → lab z y u = lab z y v) ↔
      (∀ u v : Vertex n, E u v → L3 x z y (lower u) = L3 x z y (lower v)) := by
    simp only [lab_lower x z y]
  by_cases hA : ∀ u v : Vertex n, D u v → lab x z u = lab x z v
  · by_cases hB : ∀ u v : Vertex n, E u v → lab z y u = lab z y v
    · rw [if_pos hA, if_pos hB, if_pos ((resp_iff D E _).mp ⟨h1.mp hA, h2.mp hB⟩), one_mul]
    · rw [if_pos hA, if_neg hB, if_neg (fun h => hB (h2.mpr ((resp_iff D E _).mpr h).2)), mul_zero]
  · rw [if_neg hA, if_neg (fun h => hA (h1.mpr ((resp_iff D E _).mpr h).1)), zero_mul]

lemma valid_imp_Pc (D E : Diagram n) (x y z : Fin n → Fin d)
    (hz : ∀ a b, (stack D E) a b → L3 x z y a = L3 x z y b) : Pc D E x y := by
  intro u v huv
  rw [lab_outer x z y u, lab_outer x z y v]
  exact hz _ _ huv

theorem schur_mul (D E : Diagram n) :
    schurDiagram d D * schurDiagram d E = ((d : ℂ) ^ loops D E) • schurDiagram d (comp D E) := by
  ext x y
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [term_eq]
  rw [Finset.sum_boole]
  have hcomp : schurDiagram d (comp D E) x y = if Pc D E x y then 1 else 0 := by
    rw [schur_entry]
    exact if_congr Iff.rfl rfl rfl
  rw [hcomp]
  have hcard : (Finset.univ.filter (fun z : Fin n → Fin d =>
      ∀ a b, (stack D E) a b → L3 x z y a = L3 x z y b)).card =
      Fintype.card {z : Fin n → Fin d // ∀ a b, (stack D E) a b → L3 x z y a = L3 x z y b} :=
    (Fintype.card_subtype _).symm
  rw [hcard]
  by_cases hP : Pc D E x y
  · rw [if_pos hP, mul_one, Fintype.card_congr (countEquiv D E x y hP), Fintype.card_fun,
      Fintype.card_fin]
    have : loops D E = Fintype.card {c : Quotient (stack D E) // IsLoop D E c} := by
      rw [Fintype.card_eq_nat_card]
      rfl
    rw [this]
    push_cast
    ring
  · rw [if_neg hP, mul_zero]
    have : IsEmpty {z : Fin n → Fin d // ∀ a b, (stack D E) a b → L3 x z y a = L3 x z y b} :=
      ⟨fun z => hP (valid_imp_Pc D E x y z.1 z.2)⟩
    rw [Fintype.card_eq_zero]
    simp

end SW

section Hom

variable {d : ℕ}

lemma schur_add (x y : Matrix (Diagram n) (Diagram n) ℂ) :
    schur d (x + y) = schur d x + schur d y := by
  unfold schur
  simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]

lemma schur_smul (c : ℂ) (x : Matrix (Diagram n) (Diagram n) ℂ) :
    schur d (c • x) = c • schur d x := by
  unfold schur
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

lemma schur_zero : schur d (0 : Matrix (Diagram n) (Diagram n) ℂ) = 0 := by
  unfold schur
  simp

lemma schurDiagram_one : schurDiagram d (one n) = 1 := by
  ext x y
  rw [schur_entry]
  by_cases h : x = y
  · subst h
    rw [if_pos, Matrix.one_apply_eq]
    intro u v huv
    have : u.2 = v.2 := huv
    simp [lab, this]
  · rw [if_neg, Matrix.one_apply_ne h]
    intro hc
    apply h
    funext j
    have := hc (false, j) (true, j) rfl
    simpa [lab] using this

lemma schur_one : schur d (1 : Matrix (Diagram n) (Diagram n) ℂ) = 1 := by
  unfold schur
  rw [Finset.sum_eq_single (one n)]
  · simp [schurDiagram_one]
  · intro D _ hD
    rw [Matrix.one_apply_ne hD, zero_smul]
  · simp

lemma schur_leftMul (D : Diagram n) : schur d (leftMul d D) = schurDiagram d D := by
  unfold schur
  rw [Finset.sum_eq_single D]
  · simp [leftMul, comp_one, loops_one]
  · intro D' _ hD'
    simp only [leftMul, Matrix.of_apply, comp_one]
    rw [if_neg (Ne.symm hD'), zero_smul]
  · simp

lemma schur_mul_left (D : Diagram n) (y : Matrix (Diagram n) (Diagram n) ℂ) :
    schur d (leftMul d D * y) = schurDiagram d D * schur d y := by
  unfold schur
  simp only [Matrix.mul_apply, leftMul, Matrix.of_apply]
  rw [Finset.mul_sum]
  simp only [Matrix.mul_smul, schur_mul]
  -- LHS: Σ_C (Σ_E [comp D E = C] d^loops * y E one) • S C
  simp only [ite_mul, zero_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun E _ => ?_)
  rw [Finset.sum_eq_single (comp D E)]
  · rw [if_pos rfl, smul_smul, mul_comm]
  · intro C _ hC
    rw [if_neg (Ne.symm hC), zero_smul]
  · simp

lemma schur_mul_adjoin (S : Set (Diagram n)) (x : Matrix (Diagram n) (Diagram n) ℂ)
    (hx : x ∈ diagramAlgebra S d) :
    ∀ y : Matrix (Diagram n) (Diagram n) ℂ, schur d (x * y) = schur d x * schur d y := by
  unfold diagramAlgebra at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨D, _, rfl⟩ := hx
    intro y
    rw [schur_mul_left, schur_leftMul]
  | algebraMap r =>
    intro y
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, schur_smul, schur_smul, schur_one,
      smul_mul_assoc, one_mul]
  | add x1 x2 _ _ ih1 ih2 =>
    intro y
    rw [add_mul, schur_add, schur_add, ih1, ih2, add_mul]
  | mul x1 x2 _ _ ih1 ih2 =>
    intro y
    rw [mul_assoc, ih1, ih2, ih1 x2, mul_assoc]

end Hom

section Op

variable {d : ℕ}

def flip (u : Vertex n) : Vertex n := (!u.1, u.2)

lemma flip_flip (u : Vertex n) : flip (flip u) = u := by
  rcases u with ⟨b, j⟩; simp [flip]

lemma op_rel (D : Diagram n) (u v : Vertex n) : (op D) u v ↔ D (flip u) (flip v) := Iff.rfl

lemma lab_flip (x y : Fin n → Fin d) (u : Vertex n) : lab x y (flip u) = lab y x u := by
  rcases u with ⟨b, j⟩; cases b <;> simp [lab, flip]

lemma schurDiagram_op (D : Diagram n) : schurDiagram d (op D) = (schurDiagram d D)ᴴ := by
  ext x y
  rw [Matrix.conjTranspose_apply, schur_entry, schur_entry]
  have hiff : (∀ u v : Vertex n, (op D) u v → lab x y u = lab x y v) ↔
      (∀ u v : Vertex n, D u v → lab y x u = lab y x v) := by
    constructor
    · intro h u v huv
      have := h (flip u) (flip v) (by rw [op_rel, flip_flip, flip_flip]; exact huv)
      rwa [lab_flip, lab_flip] at this
    · intro h u v huv
      rw [op_rel] at huv
      have := h _ _ huv
      rwa [lab_flip, lab_flip] at this
  by_cases h : ∀ u v : Vertex n, D u v → lab y x u = lab y x v
  · rw [if_pos (hiff.mpr h), if_pos h, star_one]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, star_zero]

lemma brauer_op (D : Diagram n) (hD : IsBrauer D) : IsBrauer (op D) := by
  intro v
  obtain ⟨w, hw, hiff⟩ := hD (flip v)
  refine ⟨flip w, ?_, ?_⟩
  · intro h
    apply hw
    rw [← h, flip_flip]
  · intro u
    rw [op_rel, hiff (flip u)]
    constructor
    · rintro (h | h)
      · left; rw [← flip_flip u, h, flip_flip]
      · right; rw [← flip_flip u, h]
    · rintro (h | h)
      · left; rw [h]
      · right; rw [h, flip_flip]

lemma op_mem {S : Set (Diagram n)} (hS : IsStdFamily n d S) (D : Diagram n) (hD : D ∈ S) :
    op D ∈ S := by
  rcases hS with ⟨rfl, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _⟩ | ⟨r, _, rfl, _⟩
  · trivial
  · intro i hi
    show D (flip (false, i)) (flip (true, i))
    exact D.symm' (hD i hi)
  · exact brauer_op D hD
  · refine ⟨brauer_op D hD.1, ?_⟩
    intro u v huv hne
    have hne' : flip u ≠ flip v := by
      intro h; apply hne; rw [← flip_flip u, h, flip_flip]
    have := hD.2 (flip u) (flip v) huv hne'
    simp only [flip] at this
    rw [this]
    cases u.1 <;> cases v.1 <;> simp

end Op

section Final

variable {d : ℕ}

lemma star_exists {S : Set (Diagram n)} (hS : IsStdFamily n d S) {Λ J : Type*} [Fintype J]
    [DecidableEq J] (F : FourierData (diagramAlgebra S d) Λ J) (hF : IsOrthogonalForm F)
    (x : Matrix (Diagram n) (Diagram n) ℂ) (hx : x ∈ diagramAlgebra S d) :
    ∃ (y : Matrix (Diagram n) (Diagram n) ℂ) (hy : y ∈ diagramAlgebra S d),
      F.rep ⟨y, hy⟩ = (F.rep ⟨x, hx⟩)ᴴ ∧ schur d y = (schur d x)ᴴ := by
  have hx' := hx
  unfold diagramAlgebra at hx'
  induction hx' using Algebra.adjoin_induction with
  | mem x hmem =>
    obtain ⟨D, hD, rfl⟩ := hmem
    have hop := op_mem hS D hD
    refine ⟨leftMul d (op D), Algebra.subset_adjoin ⟨op D, hop, rfl⟩, ?_, ?_⟩
    · exact hF ⟨D, hD⟩ hop
    · rw [schur_leftMul, schur_leftMul, schurDiagram_op]
  | algebraMap r =>
    refine ⟨algebraMap ℂ _ (star r), Subalgebra.algebraMap_mem _ _, ?_, ?_⟩
    · have e1 : (⟨algebraMap ℂ (Matrix (Diagram n) (Diagram n) ℂ) (star r),
          Subalgebra.algebraMap_mem _ _⟩ : diagramAlgebra S d) = algebraMap ℂ _ (star r) := rfl
      have e2 : (⟨algebraMap ℂ (Matrix (Diagram n) (Diagram n) ℂ) r, hx⟩ : diagramAlgebra S d) =
          algebraMap ℂ _ r := rfl
      rw [e1, e2, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    · rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, schur_smul, schur_smul,
        schur_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  | add x1 x2 h1 h2 ih1 ih2 =>
    obtain ⟨y1, hy1, hr1, hs1⟩ := ih1 h1
    obtain ⟨y2, hy2, hr2, hs2⟩ := ih2 h2
    refine ⟨y1 + y2, add_mem hy1 hy2, ?_, ?_⟩
    · have e1 : (⟨y1 + y2, add_mem hy1 hy2⟩ : diagramAlgebra S d) = ⟨y1, hy1⟩ + ⟨y2, hy2⟩ := rfl
      have e2 : (⟨x1 + x2, hx⟩ : diagramAlgebra S d) = ⟨x1, h1⟩ + ⟨x2, h2⟩ := rfl
      rw [e1, e2, map_add, map_add, hr1, hr2, Matrix.conjTranspose_add]
    · rw [schur_add, schur_add, hs1, hs2, Matrix.conjTranspose_add]
  | mul x1 x2 h1 h2 ih1 ih2 =>
    obtain ⟨y1, hy1, hr1, hs1⟩ := ih1 h1
    obtain ⟨y2, hy2, hr2, hs2⟩ := ih2 h2
    refine ⟨y2 * y1, mul_mem hy2 hy1, ?_, ?_⟩
    · have e1 : (⟨y2 * y1, mul_mem hy2 hy1⟩ : diagramAlgebra S d) = ⟨y2, hy2⟩ * ⟨y1, hy1⟩ := rfl
      have e2 : (⟨x1 * x2, hx⟩ : diagramAlgebra S d) = ⟨x1, h1⟩ * ⟨x2, h2⟩ := rfl
      rw [e1, e2, map_mul, map_mul, hr1, hr2, Matrix.conjTranspose_mul]
    · rw [schur_mul_adjoin S y2 hy2, schur_mul_adjoin S x1 h1, hs1, hs2, Matrix.conjTranspose_mul]

lemma schur_E_star {S : Set (Diagram n)} (hS : IsStdFamily n d S) {Λ J : Type*} [Fintype J]
    [DecidableEq J] (F : FourierData (diagramAlgebra S d) Λ J) (hF : IsOrthogonalForm F)
    (i j : J) (hij : F.lab i = F.lab j) :
    schur d (F.E j i).1 = (schur d (F.E i j).1)ᴴ := by
  obtain ⟨y, hy, hrep, hsch⟩ := star_exists hS F hF (F.E i j).1 (F.E i j).2
  have : (⟨y, hy⟩ : diagramAlgebra S d) = F.E j i := by
    apply F.rep_injective
    rw [hrep, F.rep_E hij.symm]
    have e : (⟨(F.E i j).1, (F.E i j).2⟩ : diagramAlgebra S d) = F.E i j := rfl
    rw [e, F.rep_E hij]
    ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
    by_cases h1 : i = b <;> by_cases h2 : j = a <;> simp [h1, h2, eq_comm]
  rw [← this]
  exact hsch

lemma trace_idem {m : Type} [Fintype m] [DecidableEq m] (P : Matrix m m ℂ) (hP : P * P = P) :
    P.trace = (P.rank : ℂ) := by
  have h1 : IsIdempotentElem (Matrix.toLin' P) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hP]
  have h2 := (LinearMap.IsIdempotentElem.isProj_range _ h1).trace
  have h3 : LinearMap.trace ℂ (m → ℂ) (Matrix.toLin' P) = P.trace := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ m), LinearMap.toMatrix_eq_toMatrix',
      LinearMap.toMatrix'_toLin']
  rw [← h3, h2]
  rfl

theorem lem419 {S : Set (Diagram n)} {Λ J : Type*} [Fintype J] [DecidableEq J]
    (F : FourierData (diagramAlgebra S d) Λ J) (hS : IsStdFamily n d S) (hF : IsOrthogonalForm F)
    (i j k l : J) (hij : F.lab i = F.lab j) (hkl : F.lab k = F.lab l) :
    schurInner d (F.E i j).1 (F.E k l).1 = if i = k ∧ j = l then (schurMult F i : ℂ) else 0 := by
  have hmul := (SemisimpleQFT.lemma_2_13 F).1
  -- schur of a product of subalgebra elements
  have sm : ∀ a b : diagramAlgebra S d, schur d (a * b).1 = schur d a.1 * schur d b.1 := by
    intro a b
    exact schur_mul_adjoin S a.1 a.2 b.1
  unfold schurInner
  rw [← schur_E_star hS F hF i j hij, ← sm]
  rw [hmul j i k l hij.symm hkl]
  by_cases hik : i = k
  · subst hik
    rw [if_pos rfl]
    by_cases hjl : j = l
    · subst hjl
      rw [if_pos ⟨rfl, rfl⟩]
      -- trace S(E_jj) = trace S(E_ii) = rank S(E_ii)
      have e1 : F.E j j = F.E j i * F.E i j := by rw [hmul j i i j hij.symm hij, if_pos rfl]
      have e2 : F.E i i = F.E i j * F.E j i := by rw [hmul i j j i hij hij.symm, if_pos rfl]
      rw [e1, sm, Matrix.trace_mul_comm, ← sm, ← e2]
      apply trace_idem
      rw [← sm, hmul i i i i rfl rfl, if_pos rfl]
    · rw [if_neg (fun h => hjl h.2)]
      have e1 : F.E j l = F.E j j * F.E j l := by
        rw [hmul j j j l rfl (hij.symm.trans hkl), if_pos rfl]
      rw [e1, sm, Matrix.trace_mul_comm, ← sm, hmul j l j j (hij.symm.trans hkl) rfl,
        if_neg (Ne.symm hjl)]
      show Matrix.trace (schur d (0 : Matrix (Diagram n) (Diagram n) ℂ)) = 0
      rw [schur_zero, Matrix.trace_zero]
  · rw [if_neg hik, if_neg (fun h => hik h.1)]
    show Matrix.trace (schur d (0 : Matrix (Diagram n) (Diagram n) ℂ)) = 0
    rw [schur_zero, Matrix.trace_zero]

end Final

end L419

open FoxmanQFT
open SemisimpleQFT

theorem solution {n d : ℕ} {S : Set (Diagram n)} {Λ J : Type*} [Fintype J] [DecidableEq J]
    (F : FourierData (diagramAlgebra S d) Λ J) (hS : IsStdFamily n d S) (hF : IsOrthogonalForm F)
    (i j k l : J) (hij : F.lab i = F.lab j) (hkl : F.lab k = F.lab l) :
    schurInner d (F.E i j).1 (F.E k l).1 = if i = k ∧ j = l then (schurMult F i : ℂ) else 0 :=
  L419.lem419 F hS hF i j k l hij hkl
