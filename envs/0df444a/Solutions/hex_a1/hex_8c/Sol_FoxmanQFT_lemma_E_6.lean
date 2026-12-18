-- Prove2me | solution 1 for FoxmanQFT.lemma_E_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:51:55.406486+00:00
-- url     : https://prove2.me/submissions/f9fa1531-aaec-4aba-96d5-c59d9a1c6b3c

import Definitions.hex_2d.hex_e7.Def_FoxmanQFT_Diagrams
import Theorems.hex_b5.hex_6d.Thm_FoxmanQFT_lemma_4_19
import Theorems.hex_70.hex_f1.Thm_FoxmanQFT_eq_4_18
import Theorems.hex_9d.hex_e5.Thm_SemisimpleQFT_lemma_4_22
import Theorems.hex_5d.hex_45.Thm_FoxmanQFT_fact_A_3
import Theorems.hex_4b.hex_63.Thm_SemisimpleQFT_lemma_2_13
import Theorems.hex_2a.hex_aa.Thm_SemisimpleQFT_corollary_4_21
import Definitions.hex_7d.hex_46.Def_FoxmanQFT_PaperBasis

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open scoped BigOperators ComplexConjugate Matrix

open SemisimpleQFT

namespace C423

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

end C423

namespace C423

open SemisimpleQFT FoxmanQFT

variable {n : ℕ}

section PartA

variable {d : ℕ}

lemma leftMul_one_col (D B : Diagram n) :
    leftMul d D B (one n) = if D = B then 1 else 0 := by
  simp [leftMul, comp_one, loops_one]

lemma vec_val (S : Set (Diagram n)) (D : S) :
    ((diagBasis S d).vec D).1 = ((scale d D.1 : ℝ) : ℂ) • leftMul d D.1 := rfl

lemma coord_apply (S : Set (Diagram n)) (x : diagramAlgebra S d) (E : S) :
    (diagBasis S d).coord x E = x.1 E.1 (one n) / ((scale d E.1 : ℝ) : ℂ) := rfl

lemma cc_zero (D : Diagram 0) : cc D = 0 := by
  unfold cc
  rw [Nat.card_eq_zero]
  left
  constructor
  intro q
  induction q using Quotient.inductionOn with
  | h a => exact a.2.elim0

lemma brauer_one_rel (D : Diagram 1) (hD : IsBrauer D) (u : Vertex 1) : D u (false, 0) := by
  obtain ⟨w, hw, hiff⟩ := hD (false, 0)
  have hw' : w = (true, 0) := by
    rcases w with ⟨b, j⟩
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    cases b
    · exact absurd rfl hw
    · rfl
  have h1 : D (false, 0) (true, 0) := (hiff _).mpr (Or.inr hw'.symm)
  rcases u with ⟨b, j⟩
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  cases b
  · exact D.refl' _
  · exact D.symm' h1

lemma cc_brauer_one (D : Diagram 1) (hD : IsBrauer D) : cc D = 1 := by
  unfold cc
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => ?_⟩, ⟨Quotient.mk D (false, 0)⟩⟩
  induction a using Quotient.inductionOn with
  | h u =>
    induction b using Quotient.inductionOn with
    | h v =>
      apply Quotient.sound
      exact D.trans' (brauer_one_rel D hD u) (D.symm' (brauer_one_rel D hD v))

lemma scale_ne_zero_of {S : Set (Diagram n)} (hS : IsStdFamily n d S) (D : Diagram n)
    (hD : D ∈ S) : scale d D ≠ 0 := by
  unfold scale
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · subst h0
    have hcc : (cc D : ℝ) = n := by
      rcases hS with ⟨rfl, h⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h⟩ | ⟨r, hr, rfl, h⟩
      · obtain rfl : n = 0 := by omega
        simp [cc_zero]
      · omega
      · omega
      · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
        · simp [cc_zero]
        · simp [cc_brauer_one D hD.1]
    rw [hcc, sub_self, zero_div, Real.rpow_zero]
    exact one_ne_zero
  · exact (Real.rpow_pos_of_pos (by exact_mod_cast hpos) _).ne'

structure Hyp (n d : ℕ) (S : Set (Diagram n)) : Prop where
  hsc : ∀ D ∈ S, scale d D ≠ 0
  h418 : ∀ D : S, schurInner d ((diagBasis S d).vec D).1 ((diagBasis S d).vec D).1 = (d : ℂ) ^ n

def HypF {d : ℕ} {S : Set (Diagram n)} {Λ J : Type} [Fintype J] [DecidableEq J]
    (F : FourierData (diagramAlgebra S d) Λ J) : Prop :=
  ∀ i j k l : J, F.lab i = F.lab j → F.lab k = F.lab l →
    schurInner d (F.E i j).1 (F.E k l).1 = if i = k ∧ j = l then (schurMult F i : ℂ) else 0

lemma coord_vec {S : Set (Diagram n)} (hS : Hyp n d S) (D E : S) :
    (diagBasis S d).coord ((diagBasis S d).vec D) E = if D = E then 1 else 0 := by
  rw [coord_apply, vec_val, Matrix.smul_apply, leftMul_one_col, smul_eq_mul]
  by_cases h : D = E
  · subst h
    have hs : ((scale d D.1 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hS.hsc D.1 D.2
    rw [if_pos rfl, if_pos rfl, mul_one, div_self hs]
  · have h' : D.1 ≠ E.1 := fun h1 => h (Subtype.ext h1)
    rw [if_neg h', if_neg h, mul_zero, zero_div]

theorem part1 {S : Set (Diagram n)} (hS : Hyp n d S) : compGramBasis S d = 1 := by
  ext D E
  simp only [compGramBasis, Matrix.of_apply, CompBasis.inner, coord_vec hS]
  rw [Finset.sum_eq_single D]
  · by_cases h : D = E
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

lemma schur_vec (S : Set (Diagram n)) (D : S) :
    schur d ((diagBasis S d).vec D).1 = ((scale d D.1 : ℝ) : ℂ) • schurDiagram d D.1 := by
  rw [vec_val, schur_smul, schur_leftMul]

lemma schurInner_vec (S : Set (Diagram n)) (D E : S) :
    schurInner d ((diagBasis S d).vec D).1 ((diagBasis S d).vec E).1 =
      ((scale d D.1 : ℝ) : ℂ) * ((scale d E.1 : ℝ) : ℂ) *
        Matrix.trace ((schurDiagram d D.1).conjTranspose * schurDiagram d E.1) := by
  unfold schurInner
  rw [schur_vec, schur_vec, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.star_def,
    Complex.conj_ofReal]
  ring

theorem part3 {S : Set (Diagram n)} (hS : Hyp n d S) (hd : 0 < d) :
    QAlgorithms.specNorm ((((1 : ℝ) / (d : ℝ) ^ n : ℝ) : ℂ) • schurGramBasis S d - 1) ≤
      (Nat.card S : ℝ) / Real.sqrt d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdn : (0 : ℝ) < (d : ℝ) ^ n := pow_pos hdR n
  have hsq : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdR
  have hent : ∀ D E : S, ‖((((1 : ℝ) / (d : ℝ) ^ n : ℝ) : ℂ) • schurGramBasis S d - 1) D E‖ ≤
      1 / Real.sqrt d := by
    intro D E
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases h : D = E
    · subst h
      have h418 := hS.h418 D
      simp only [schurGramBasis, Matrix.of_apply, Matrix.one_apply_eq]
      rw [h418]
      have : ((((1 : ℝ) / (d : ℝ) ^ n : ℝ) : ℂ) * (d : ℂ) ^ n - 1) = 0 := by
        rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_natCast]
        have : (d : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hd.ne')
        field_simp
        ring
      rw [this, norm_zero]
      positivity
    · have h' : D.1 ≠ E.1 := fun h1 => h (Subtype.ext h1)
      simp only [schurGramBasis, Matrix.of_apply, Matrix.one_apply_ne h, sub_zero]
      rw [schurInner_vec, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0:ℝ) < 1 / (d : ℝ) ^ n)]
      have h422 := ((SemisimpleQFT.lemma_4_22 D.1 E.1).2.2 d hd h')
      calc 1 / (d : ℝ) ^ n * ‖((scale d D.1 : ℝ) : ℂ) * ((scale d E.1 : ℝ) : ℂ) *
            Matrix.trace ((schurDiagram d D.1).conjTranspose * schurDiagram d E.1)‖
          ≤ 1 / (d : ℝ) ^ n * (d : ℝ) ^ ((n : ℝ) - 1 / 2) := by gcongr
        _ = 1 / Real.sqrt d := by
          rw [Real.rpow_sub hdR, Real.rpow_natCast, Real.sqrt_eq_rpow]
          field_simp
  have hA3 := FoxmanQFT.fact_A_3 _ (1 / Real.sqrt d) hent
  rw [Nat.card_eq_fintype_card]
  calc QAlgorithms.specNorm ((((1 : ℝ) / (d : ℝ) ^ n : ℝ) : ℂ) • schurGramBasis S d - 1)
      ≤ 1 / Real.sqrt d * Fintype.card S := hA3
    _ = (Fintype.card S : ℝ) / Real.sqrt d := by ring

end PartA

end C423

namespace C423
open SemisimpleQFT
/-- The map collapsing the middle row of a stack onto the top row. -/
def dis5c_f {n : ℕ} (p : Fin 3 × Fin n) : Vertex n := (decide (p.1 = 2), p.2)

lemma dis5c_f_outer {n : ℕ} (x : Vertex n) : dis5c_f (outer x) = x := by
  obtain ⟨b, i⟩ := x
  cases b <;> rfl

lemma dis5c_f_lower {n : ℕ} (x : Vertex n) : dis5c_f (lower x) = x := by
  obtain ⟨b, i⟩ := x
  cases b <;> rfl

lemma dis5c_f_upper {n : ℕ} (x : Vertex n) : dis5c_f (upper x) = (false, x.2) := by
  obtain ⟨b, i⟩ := x
  cases b <;> rfl

lemma dis5c_outer_lower {n : ℕ} (B : Diagram n) (x : Vertex n) :
    Relation.EqvGen (stackRel (one n) B) (outer x) (lower x) := by
  obtain ⟨b, i⟩ := x
  cases b
  · apply Relation.EqvGen.rel
    left
    exact ⟨(false, i), (true, i), rfl, rfl, rfl⟩
  · exact Relation.EqvGen.refl _

lemma dis5c_comp_one {n : ℕ} (B : Diagram n) : comp (one n) B = B := by
  apply Setoid.ext
  intro x y
  show Relation.EqvGen (stackRel (one n) B) (outer x) (outer y) ↔ B x y
  constructor
  · intro h
    have key : ∀ a b, Relation.EqvGen (stackRel (one n) B) a b → B (dis5c_f a) (dis5c_f b) := by
      intro a b hab
      induction hab with
      | rel a b hab =>
        rcases hab with ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩
        · rw [dis5c_f_upper, dis5c_f_upper]
          have : u.2 = v.2 := huv
          rw [this]
        · rw [dis5c_f_lower, dis5c_f_lower]
          exact huv
      | refl a => exact Setoid.refl' B _
      | symm a b _ ih => exact Setoid.symm' B ih
      | trans a b c _ _ ih1 ih2 => exact Setoid.trans' B ih1 ih2
    have := key _ _ h
    rwa [dis5c_f_outer, dis5c_f_outer] at this
  · intro hxy
    exact Relation.EqvGen.trans _ _ _ (dis5c_outer_lower B x)
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨x, y, rfl, rfl, hxy⟩))
        (Relation.EqvGen.symm _ _ (dis5c_outer_lower B y)))

lemma dis5c_loops_one {n : ℕ} (B : Diagram n) : loops (one n) B = 0 := by
  unfold loops
  rw [Nat.card_eq_zero]
  left
  constructor
  rintro ⟨c, hc⟩
  induction c using Quotient.inductionOn with
  | h a =>
    have ha : a.1 = 1 := hc a rfl
    have h0 : ((0 : Fin 3), a.2).1 = 1 := by
      apply hc
      apply Quotient.sound
      show Relation.EqvGen (stackRel (one n) B) ((0 : Fin 3), a.2) a
      apply Relation.EqvGen.rel
      left
      refine ⟨(false, a.2), (true, a.2), rfl, ?_, rfl⟩
      obtain ⟨a1, a2⟩ := a
      simp only at ha
      subst ha
      rfl
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    exact h01 h0

lemma dis5c_leftMul_one {n : ℕ} (d : ℕ) : leftMul d (one n) = 1 := by
  ext C B
  simp only [leftMul, Matrix.of_apply, dis5c_comp_one, dis5c_loops_one, pow_zero, Matrix.one_apply]
  by_cases h : B = C
  · subst h; simp
  · simp [h, Ne.symm h]


end C423

namespace C423

open SemisimpleQFT FoxmanQFT
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

section PartB

/-! ### Part 2 -/

theorem part2 {d : ℕ} {S : Set (Diagram n)} {Λ J : Type} [Fintype J] [DecidableEq J]
    (F : FourierData (diagramAlgebra S d) Λ J) (hS : Hyp n d S) (hF : HypF F)
    (hm : ∀ i : J, 0 < schurMult F i) : schurGramFourier F = 1 := by
  ext p q
  simp only [schurGramFourier, Matrix.of_apply, FourierData.EI]
  rw [hF p.row p.col q.row q.col p.2 q.2]
  by_cases hpq : p = q
  · subst hpq
    rw [if_pos ⟨rfl, rfl⟩, Matrix.one_apply_eq]
    have hpos : (0 : ℝ) < schurMult F p.row := by exact_mod_cast hm p.row
    have hs : (Real.sqrt (schurMult F p.row) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    have hsq : (Real.sqrt (schurMult F p.row) : ℂ) * (Real.sqrt (schurMult F p.row) : ℂ) =
        (schurMult F p.row : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
      simp
    rw [hsq, div_self]
    exact_mod_cast (hm p.row).ne'
  · have hne : ¬ (p.row = q.row ∧ p.col = q.col) := by
      rintro ⟨h1, h2⟩
      apply hpq
      apply Subtype.ext
      exact Prod.ext h1 h2
    rw [if_neg hne, zero_div, Matrix.one_apply_ne hpq]

/-! ### Non-square Lemma A.4 -/

lemma norm_one_le' {ι : Type*} [Fintype ι] [DecidableEq ι] : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

theorem nonsq_A4 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (N : Matrix ι κ ℂ) (H : Matrix ι ι ℂ) (ε : ℝ) (hNHN : Nᴴ * H * N = 1)
    (hH : ‖H - 1‖ ≤ ε) (hε : ε < 1) : ‖Nᴴ * N - 1‖ ≤ ε / (1 - ε) := by
  have hkey : Nᴴ * N - 1 = Nᴴ * (1 - H) * N := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hNHN]
  have hb : ‖Nᴴ * N - 1‖ ≤ ‖N‖ * ‖N‖ * ε := by
    rw [hkey]
    calc ‖Nᴴ * (1 - H) * N‖ ≤ ‖Nᴴ * (1 - H)‖ * ‖N‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖Nᴴ‖ * ‖1 - H‖ * ‖N‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ ‖N‖ * ε * ‖N‖ := by rw [Matrix.l2_opNorm_conjTranspose, norm_sub_rev]; gcongr
      _ = ‖N‖ * ‖N‖ * ε := by ring
  have hε0 : 0 ≤ ε := le_trans (norm_nonneg _) hH
  have e := Matrix.l2_opNorm_conjTranspose_mul_self N
  have hN2 : ‖N‖ * ‖N‖ ≤ 1 + ‖N‖ * ‖N‖ * ε := by
    calc ‖N‖ * ‖N‖ = ‖Nᴴ * N‖ := e.symm
      _ = ‖(Nᴴ * N - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖Nᴴ * N - 1‖ + ‖(1 : Matrix κ κ ℂ)‖ := norm_add_le _ _
      _ ≤ ‖N‖ * ‖N‖ * ε + 1 := add_le_add hb norm_one_le'
      _ = 1 + ‖N‖ * ‖N‖ * ε := by ring
  have h1ε : 0 < 1 - ε := by linarith
  have hN2' : ‖N‖ * ‖N‖ ≤ 1 / (1 - ε) := by rw [le_div_iff₀ h1ε]; nlinarith
  calc ‖Nᴴ * N - 1‖ ≤ ‖N‖ * ‖N‖ * ε := hb
    _ ≤ 1 / (1 - ε) * ε := by gcongr
    _ = ε / (1 - ε) := by ring

/-- If `Nᴴ H N = 0` and `‖H - 1‖ ≤ ε < 1` then `N = 0`. -/
theorem zero_of_form {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (N : Matrix ι κ ℂ) (H : Matrix ι ι ℂ) (ε : ℝ) (hNHN : Nᴴ * H * N = 0)
    (hH : ‖H - 1‖ ≤ ε) (hε : ε < 1) : N = 0 := by
  have hkey : Nᴴ * N = Nᴴ * (1 - H) * N := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hNHN, sub_zero]
  have e := Matrix.l2_opNorm_conjTranspose_mul_self N
  have hb : ‖N‖ * ‖N‖ ≤ ‖N‖ * ‖N‖ * ε := by
    calc ‖N‖ * ‖N‖ = ‖Nᴴ * N‖ := e.symm
      _ = ‖Nᴴ * (1 - H) * N‖ := by rw [hkey]
      _ ≤ ‖Nᴴ * (1 - H)‖ * ‖N‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖Nᴴ‖ * ‖1 - H‖ * ‖N‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ ‖N‖ * ε * ‖N‖ := by rw [Matrix.l2_opNorm_conjTranspose, norm_sub_rev]; gcongr
      _ = ‖N‖ * ‖N‖ * ε := by ring
  have hN0 : ‖N‖ * ‖N‖ = 0 := by
    have := mul_self_nonneg ‖N‖
    nlinarith
  exact norm_eq_zero.mp (mul_self_eq_zero.mp hN0)

/-! ### Support of the elements of a diagram algebra -/

variable {d : ℕ}

lemma support_of_closed {S : Set (Diagram n)} (hclos : ∀ D B, D ∈ S → B ∈ S → comp D B ∈ S)
    (x : Matrix (Diagram n) (Diagram n) ℂ) (hx : x ∈ diagramAlgebra S d) :
    ∀ C B, B ∈ S → C ∉ S → x C B = 0 := by
  unfold diagramAlgebra at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    intro C B hB hC
    simp only [leftMul, Matrix.of_apply]
    rw [if_neg]
    intro h
    exact hC (h ▸ hclos D B hD hB)
  | algebraMap r =>
    intro C B hB hC
    have hne : C ≠ B := fun h => hC (h ▸ hB)
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero]
  | add x y _ _ ihx ihy =>
    intro C B hB hC
    rw [Matrix.add_apply, ihx C B hB hC, ihy C B hB hC, add_zero]
  | mul x y _ _ ihx ihy =>
    intro C B hB hC
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro E _
    by_cases hE : E ∈ S
    · rw [ihx C E hE hC, zero_mul]
    · rw [ihy E B hB hE, mul_zero]

/-- The Schur representation of an element of the algebra, expanded in the scaled basis. -/
lemma schur_expand {S : Set (Diagram n)} (hS : Hyp n d S)
    (hsupp : ∀ (x : Matrix (Diagram n) (Diagram n) ℂ), x ∈ diagramAlgebra S d →
      ∀ C, C ∉ S → x C (one n) = 0)
    (x : diagramAlgebra S d) :
    schur d x.1 = ∑ D : S, (diagBasis S d).coord x D • schur d ((diagBasis S d).vec D).1 := by
  classical
  rw [show schur d x.1 = ∑ D : Diagram n, x.1 D (one n) • schurDiagram d D from rfl]
  have hsplit : ∑ D : Diagram n, x.1 D (one n) • schurDiagram d D =
      ∑ D ∈ Finset.univ.filter (· ∈ S), x.1 D (one n) • schurDiagram d D := by
    symm
    apply Finset.sum_filter_of_ne
    intro D _ hne
    by_contra hD
    exact hne (by rw [hsupp x.1 x.2 D hD, zero_smul])
  rw [hsplit, Finset.sum_subtype (p := fun D => D ∈ S) (Finset.univ.filter (· ∈ S)) (fun D => by simp)]
  refine Finset.sum_congr rfl (fun D _ => ?_)
  rw [schur_vec, coord_apply, smul_smul]
  congr 1
  have hs : ((scale d D.1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hS.hsc D.1 D.2
  field_simp

end PartB

end C423

namespace C423

open SemisimpleQFT FoxmanQFT
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

section PartC

lemma exists_labeling (X : Diagram n) (d' : ℕ) (hd' : 2 * n ≤ d') :
    ∃ ℓ : Vertex n → Fin d', ∀ u v, ℓ u = ℓ v ↔ X u v := by
  classical
  have hcard : Fintype.card (Quotient X) ≤ Fintype.card (Fin d') := by
    rw [Fintype.card_fin]
    calc Fintype.card (Quotient X) ≤ Fintype.card (Vertex n) := Fintype.card_quotient_le X
      _ = 2 * n := by simp [Fintype.card_prod]
      _ ≤ d' := hd'
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun u => e (Quotient.mk X u), fun u v => ?_⟩
  rw [e.injective.eq_iff]
  exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

lemma sep_key (d' : ℕ) (hd' : 2 * n ≤ d') (X Y : Diagram n) (α β : ℂ) (hα : α ≠ 0)
    (h : α • schurDiagram d' X = β • schurDiagram d' Y) : (∀ u v, Y u v → X u v) ∧ α = β := by
  obtain ⟨ℓ, hℓ⟩ := exists_labeling X d' hd'
  have hlab : ∀ u : Vertex n, lab (fun j => ℓ (false, j)) (fun j => ℓ (true, j)) u = ℓ u := by
    rintro ⟨b, j⟩; cases b <;> rfl
  have hX : schurDiagram d' X (fun j => ℓ (false, j)) (fun j => ℓ (true, j)) = 1 := by
    rw [schur_entry, if_pos]
    intro u v huv
    rw [hlab, hlab]
    exact (hℓ u v).mpr huv
  have he := congrFun (congrFun h (fun j => ℓ (false, j))) (fun j => ℓ (true, j))
  simp only [Matrix.smul_apply, smul_eq_mul, hX, mul_one] at he
  rw [schur_entry] at he
  by_cases hY : ∀ u v : Vertex n, Y u v →
      lab (fun j => ℓ (false, j)) (fun j => ℓ (true, j)) u =
        lab (fun j => ℓ (false, j)) (fun j => ℓ (true, j)) v
  · rw [if_pos hY, mul_one] at he
    refine ⟨fun u v huv => ?_, he⟩
    have := hY u v huv
    rw [hlab, hlab] at this
    exact (hℓ u v).mp this
  · rw [if_neg hY, mul_zero] at he
    exact absurd he hα

theorem schur_sep (d' : ℕ) (hd' : 2 * n ≤ d') (X Y : Diagram n) (α β : ℂ) (hα : α ≠ 0)
    (h : α • schurDiagram d' X = β • schurDiagram d' Y) : X = Y ∧ α = β := by
  obtain ⟨h1, hαβ⟩ := sep_key d' hd' X Y α β hα h
  have hβ : β ≠ 0 := hαβ ▸ hα
  obtain ⟨h2, _⟩ := sep_key d' hd' Y X β α hβ h.symm
  exact ⟨Setoid.ext fun u v => ⟨h2 u v, h1 u v⟩, hαβ⟩

/-- Associativity of the diagram product, with the loop count (via the Schur representation
for a large parameter). -/
theorem comp_assoc_loops (D E B : Diagram n) :
    comp D (comp E B) = comp (comp D E) B ∧
      loops E B + loops D (comp E B) = loops D E + loops (comp D E) B := by
  have hd' : 2 * n ≤ 2 * n + 2 := by omega
  have h1 := schur_mul (d := 2 * n + 2) D E
  have h2 := schur_mul (d := 2 * n + 2) E B
  have h3 := schur_mul (d := 2 * n + 2) (comp D E) B
  have h4 := schur_mul (d := 2 * n + 2) D (comp E B)
  have hassoc : schurDiagram (2 * n + 2) D * (schurDiagram (2 * n + 2) E * schurDiagram (2 * n + 2) B) =
      schurDiagram (2 * n + 2) D * schurDiagram (2 * n + 2) E * schurDiagram (2 * n + 2) B :=
    (Matrix.mul_assoc _ _ _).symm
  rw [h2, Matrix.mul_smul, h4, h1, Matrix.smul_mul, h3, smul_smul, smul_smul] at hassoc
  have hd0 : ((2 * n + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * n + 2 ≠ 0)
  have hne : (((2 * n + 2 : ℕ) : ℂ) ^ loops E B * ((2 * n + 2 : ℕ) : ℂ) ^ loops D (comp E B)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hd0) (pow_ne_zero _ hd0)
  obtain ⟨hX, hc⟩ := schur_sep (2 * n + 2) hd' _ _ _ _ hne hassoc
  refine ⟨hX, ?_⟩
  rw [← pow_add, ← pow_add] at hc
  have : (2 * n + 2) ^ (loops E B + loops D (comp E B)) =
      (2 * n + 2) ^ (loops D E + loops (comp D E) B) := by
    exact_mod_cast hc
  exact Nat.pow_right_injective (by omega : 2 ≤ 2 * n + 2) this

theorem leftMul_mul (d : ℕ) (D E : Diagram n) :
    leftMul d D * leftMul d E = ((d : ℂ) ^ loops D E) • leftMul d (comp D E) := by
  ext C B
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [leftMul, Matrix.of_apply]
  rw [Finset.sum_eq_single (comp E B)]
  · obtain ⟨hc, hl⟩ := comp_assoc_loops D E B
    rw [if_pos rfl, hc]
    by_cases h : comp (comp D E) B = C
    · rw [if_pos h, if_pos h, ← pow_add, ← pow_add, add_comm (loops D (comp E B)), hl]
    · rw [if_neg h, if_neg h]; simp
  · intro F _ hF
    rw [if_neg (Ne.symm hF), mul_zero]
  · simp

variable {d : ℕ}

theorem mem_span_of {S : Set (Diagram n)} (hone : one n ∈ S)
    (hclos : ∀ D B, D ∈ S → B ∈ S → comp D B ∈ S)
    (x : Matrix (Diagram n) (Diagram n) ℂ) (hx : x ∈ diagramAlgebra S d) :
    x ∈ Submodule.span ℂ (leftMul d '' S) := by
  unfold diagramAlgebra at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span hx
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, ← dis5c_leftMul_one d]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨one n, hone, rfl⟩)
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mul x y hx' hy' hx hy =>
    clear hx' hy'
    induction hx using Submodule.span_induction with
    | mem a ha =>
      induction hy using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨D, hD, rfl⟩ := ha
        obtain ⟨E, hE, rfl⟩ := hb
        rw [leftMul_mul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨comp D E, hclos D E hD hE, rfl⟩)
      | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
      | add b c _ _ hb hc => rw [Matrix.mul_add]; exact Submodule.add_mem _ hb hc
      | smul r b _ hb => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ hb
    | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
    | add a c _ _ ha hc => rw [Matrix.add_mul]; exact Submodule.add_mem _ ha hc
    | smul r a _ ha => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ ha

theorem eq_sum_of_mem_span {S : Set (Diagram n)} (x : Matrix (Diagram n) (Diagram n) ℂ)
    (hx : x ∈ Submodule.span ℂ (leftMul d '' S)) :
    x = ∑ D : S, x D.1 (one n) • leftMul d D.1 := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨D, hD, rfl⟩ := ha
    rw [Finset.sum_eq_single ⟨D, hD⟩]
    · simp [leftMul_one_col]
    · intro E _ hE
      rw [leftMul_one_col, if_neg, zero_smul]
      intro h; exact hE (Subtype.ext h.symm)
    · simp
  | zero => simp
  | add a b _ _ ha hb =>
    calc a + b = (∑ D : S, a D.1 (one n) • leftMul d D.1) +
          ∑ D : S, b D.1 (one n) • leftMul d D.1 := by rw [← ha, ← hb]
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun D _ => ?_)
        rw [Matrix.add_apply, add_smul]
  | smul r a _ ha =>
    calc r • a = r • ∑ D : S, a D.1 (one n) • leftMul d D.1 := by rw [← ha]
      _ = _ := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl (fun D _ => ?_)
        rw [Matrix.smul_apply, smul_eq_mul, smul_smul]

theorem eq_zero_of_col {S : Set (Diagram n)} (hone : one n ∈ S)
    (hclos : ∀ D B, D ∈ S → B ∈ S → comp D B ∈ S)
    (x : Matrix (Diagram n) (Diagram n) ℂ) (hx : x ∈ diagramAlgebra S d)
    (h0 : ∀ D ∈ S, x D (one n) = 0) : x = 0 := by
  rw [eq_sum_of_mem_span x (mem_span_of hone hclos x hx)]
  apply Finset.sum_eq_zero
  intro D _
  rw [h0 D.1 D.2, zero_smul]

lemma form_apply {S : Set (Diagram n)} {κ : Type*} [Fintype κ] [DecidableEq κ] (k : ℂ)
    (G : Matrix S S ℂ) (a : κ → S → ℂ) (p q : κ) :
    ((Matrix.of fun D p => a p D)ᴴ * (k • G) * (Matrix.of fun D p => a p D)) p q =
      k * ∑ D : S, ∑ E : S, star (a p D) * G D E * a q E := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun D _ => Finset.sum_congr rfl (fun E _ => ?_))
  ring

lemma gram_apply {S : Set (Diagram n)} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (a : κ → S → ℂ) (p q : κ) :
    ((Matrix.of fun D p => a p D)ᴴ * (Matrix.of fun D p => a p D)) p q =
      ∑ D : S, star (a p D) * a q D := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]

lemma schurInner_expand {S : Set (Diagram n)} (hS : Hyp n d S)
    (hsupp : ∀ (x : Matrix (Diagram n) (Diagram n) ℂ), x ∈ diagramAlgebra S d →
      ∀ C, C ∉ S → x C (one n) = 0)
    (x y : diagramAlgebra S d) :
    schurInner d x.1 y.1 = ∑ D : S, ∑ E : S, star ((diagBasis S d).coord x D) *
      schurGramBasis S d D E * (diagBasis S d).coord y E := by
  unfold schurInner
  rw [schur_expand hS hsupp x, schur_expand hS hsupp y, Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_smul, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun D _ => Finset.sum_congr rfl (fun E _ => ?_))
  simp only [schurGramBasis, Matrix.of_apply, schurInner]
  ring

end PartC

end C423

namespace C423

open SemisimpleQFT FoxmanQFT
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

section PartD

variable {d : ℕ}

theorem mult_pos {S : Set (Diagram n)} {Λ J : Type} [Fintype J] [DecidableEq J]
    (F : FourierData (diagramAlgebra S d) Λ J) (hS : Hyp n d S) (hF : HypF F)
    (hone : one n ∈ S) (hclos : ∀ D B, D ∈ S → B ∈ S → comp D B ∈ S)
    (hd : 0 < d) (hε : (Nat.card S : ℝ) / Real.sqrt d ≤ 1 / 2) (i : J) :
    0 < schurMult F i := by
  have hsupp : ∀ (x : Matrix (Diagram n) (Diagram n) ℂ), x ∈ diagramAlgebra S d →
      ∀ C, C ∉ S → x C (one n) = 0 :=
    fun x hx C hC => support_of_closed hclos x hx C (one n) hone hC
  by_contra hm
  have hm0 : schurMult F i = 0 := by omega
  have h419 := hF i i i i rfl rfl
  rw [if_pos ⟨rfl, rfl⟩, hm0, Nat.cast_zero] at h419
  rw [schurInner_expand hS hsupp (F.E i i) (F.E i i)] at h419
  have hform : (Matrix.of fun (D : S) (p : Unit) => (diagBasis S d).coord (F.E i i) D)ᴴ *
      ((((1 : ℝ) / (d : ℝ) ^ n : ℝ) : ℂ) • schurGramBasis S d) *
      (Matrix.of fun (D : S) (p : Unit) => (diagBasis S d).coord (F.E i i) D) = 0 := by
    ext p q
    rw [form_apply (a := fun (_ : Unit) (D : S) => (diagBasis S d).coord (F.E i i) D),
      Matrix.zero_apply, h419, mul_zero]
  have hHn : ‖((((1 : ℝ) / (d : ℝ) ^ n : ℝ) : ℂ) • schurGramBasis S d) - 1‖ ≤
      (Nat.card S : ℝ) / Real.sqrt d := part3 hS hd
  have hc0 := zero_of_form _ _ _ hform hHn (by linarith)
  have hcol : ∀ D ∈ S, (F.E i i).1 D (one n) = 0 := by
    intro D hD
    have h1 := congrFun (congrFun hc0 ⟨D, hD⟩) ()
    simp only [Matrix.of_apply, Matrix.zero_apply, coord_apply] at h1
    have hs : ((scale d D : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hS.hsc D hD
    exact (div_eq_zero_iff.mp h1).resolve_right hs
  have hE0 : F.E i i = 0 := Subtype.ext (eq_zero_of_col hone hclos _ (F.E i i).2 hcol)
  have hrep := F.rep_E (i := i) (j := i) rfl
  rw [hE0, map_zero] at hrep
  have := congrFun (congrFun hrep i) i
  simp at this

theorem part4 {S : Set (Diagram n)} {Λ J : Type} [Fintype J] [DecidableEq J]
    (F : FourierData (diagramAlgebra S d) Λ J) (hS : Hyp n d S) (hF : HypF F)
    (hone : one n ∈ S) (hclos : ∀ D B, D ∈ S → B ∈ S → comp D B ∈ S)
    (hd : 0 < d) (hε : (Nat.card S : ℝ) / Real.sqrt d ≤ 1 / 2) :
    QAlgorithms.specNorm ((((d : ℝ) ^ n : ℝ) : ℂ) • compGramFourier F - 1) ≤
      2 * (Nat.card S : ℝ) / Real.sqrt d := by
  have hsupp : ∀ (x : Matrix (Diagram n) (Diagram n) ℂ), x ∈ diagramAlgebra S d →
      ∀ C, C ∉ S → x C (one n) = 0 :=
    fun x hx C hC => support_of_closed hclos x hx C (one n) hone hC
  have hm := mult_pos F hS hF hone hclos hd hε
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hε0 : 0 ≤ (Nat.card S : ℝ) / Real.sqrt d := by positivity
  have hs2 : Real.sqrt ((d : ℝ) ^ n) * Real.sqrt ((d : ℝ) ^ n) = (d : ℝ) ^ n :=
    Real.mul_self_sqrt (by positivity)
  set a : F.Idx → S → ℂ := fun p D => (Real.sqrt ((d : ℝ) ^ n) : ℂ) *
    (diagBasis S d).coord (F.EI p) D / (Real.sqrt (schurMult F p.row) : ℂ) with ha
  have hMM : (Matrix.of fun D p => a p D)ᴴ * (Matrix.of fun D p => a p D) =
      (((d : ℝ) ^ n : ℝ) : ℂ) • compGramFourier F := by
    ext p q
    rw [gram_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [compGramFourier, Matrix.of_apply, CompBasis.inner]
    have hterm : ∀ D : S, star (a p D) * a q D =
        ((Real.sqrt ((d : ℝ) ^ n) * Real.sqrt ((d : ℝ) ^ n) : ℝ) : ℂ) /
          ((Real.sqrt (schurMult F p.row) : ℂ) * (Real.sqrt (schurMult F q.row) : ℂ)) *
          ((starRingEnd ℂ) ((diagBasis S d).coord (F.EI p) D) *
            (diagBasis S d).coord (F.EI q) D) := by
      intro D
      simp only [ha, Complex.star_def, map_div₀, map_mul, Complex.conj_ofReal]
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun D _ => hterm D), ← Finset.mul_sum, hs2]
    ring
  have hMHM : (Matrix.of fun D p => a p D)ᴴ *
      ((((1 : ℝ) / (d : ℝ) ^ n : ℝ) : ℂ) • schurGramBasis S d) *
      (Matrix.of fun D p => a p D) = 1 := by
    ext p q
    rw [form_apply, ← part2 F hS hF hm]
    simp only [schurGramFourier, Matrix.of_apply]
    rw [schurInner_expand hS hsupp (F.EI p) (F.EI q)]
    have hterm : ∀ D E : S, star (a p D) * schurGramBasis S d D E * a q E =
        ((Real.sqrt ((d : ℝ) ^ n) * Real.sqrt ((d : ℝ) ^ n) : ℝ) : ℂ) /
          ((Real.sqrt (schurMult F p.row) : ℂ) * (Real.sqrt (schurMult F q.row) : ℂ)) *
          (star ((diagBasis S d).coord (F.EI p) D) * schurGramBasis S d D E *
            (diagBasis S d).coord (F.EI q) E) := by
      intro D E
      simp only [ha, Complex.star_def, map_div₀, map_mul, Complex.conj_ofReal]
      push_cast
      ring
    simp only [hterm, ← Finset.mul_sum]
    rw [hs2]
    have hdn : ((d : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hd.ne')
    push_cast
    field_simp
  have hHn : ‖((((1 : ℝ) / (d : ℝ) ^ n : ℝ) : ℂ) • schurGramBasis S d) - 1‖ ≤
      (Nat.card S : ℝ) / Real.sqrt d := part3 hS hd
  have hA := nonsq_A4 _ _ _ hMHM hHn (by linarith)
  rw [hMM] at hA
  show ‖(((d : ℝ) ^ n : ℝ) : ℂ) • compGramFourier F - 1‖ ≤ 2 * (Nat.card S : ℝ) / Real.sqrt d
  calc _ ≤ ((Nat.card S : ℝ) / Real.sqrt d) / (1 - (Nat.card S : ℝ) / Real.sqrt d) := hA
    _ ≤ 2 * ((Nat.card S : ℝ) / Real.sqrt d) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
    _ = 2 * (Nat.card S : ℝ) / Real.sqrt d := by ring

end PartD

end C423

namespace C423

section Cyc

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma inv_conj_zpow (f π : Equiv.Perm X) (hf : f * f = 1) (h : f * π * f = π⁻¹) (k : ℤ) :
    f * π ^ k = π ^ (-k) * f := by
  have hfi : f⁻¹ = f := inv_eq_of_mul_eq_one_right hf
  have h1 : (f * π * f⁻¹) ^ k = f * π ^ k * f⁻¹ := conj_zpow
  rw [hfi, h, inv_zpow'] at h1
  calc f * π ^ k = f * π ^ k * f * f := by rw [mul_assoc (f * π ^ k), hf, mul_one]
    _ = π ^ (-k) * f := by rw [← h1]

lemma pinv (f g : Equiv.Perm X) (hf : f * f = 1) (hg : g * g = 1) : (g * f)⁻¹ = f * g := by
  rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hf, inv_eq_of_mul_eq_one_right hg]

lemma f_conj (f g : Equiv.Perm X) (hf : f * f = 1) (hg : g * g = 1) :
    f * (g * f) * f = (g * f)⁻¹ := by
  rw [pinv f g hf hg, mul_assoc, mul_assoc, hf, mul_one]

lemma g_conj (f g : Equiv.Perm X) (hf : f * f = 1) (hg : g * g = 1) :
    g * (g * f) * g = (g * f)⁻¹ := by
  rw [pinv f g hf hg, ← mul_assoc, hg, one_mul]

lemma f_zpow_apply (f g : Equiv.Perm X) (hf : f * f = 1) (hg : g * g = 1) (a : X)
    (ha : g a = a) (k : ℤ) : f (((g * f) ^ k) a) = ((g * f) ^ (-k - 1)) a := by
  have h1 := inv_conj_zpow f (g * f) hf (f_conj f g hf hg) k
  have h2 : f a = ((g * f)⁻¹) a := by
    rw [pinv f g hf hg, Equiv.Perm.mul_apply, ha]
  calc f (((g * f) ^ k) a) = (f * (g * f) ^ k) a := rfl
    _ = ((g * f) ^ (-k) * f) a := by rw [h1]
    _ = ((g * f) ^ (-k)) (f a) := rfl
    _ = ((g * f) ^ (-k) * (g * f)⁻¹) a := by rw [h2]; rfl
    _ = ((g * f) ^ (-k - 1)) a := by rw [← zpow_neg_one, ← zpow_add]; ring_nf

lemma g_zpow_apply (f g : Equiv.Perm X) (hf : f * f = 1) (hg : g * g = 1) (a : X)
    (ha : g a = a) (k : ℤ) : g (((g * f) ^ k) a) = ((g * f) ^ (-k)) a := by
  have h1 := inv_conj_zpow g (g * f) hg (g_conj f g hf hg) k
  calc g (((g * f) ^ k) a) = (g * (g * f) ^ k) a := rfl
    _ = ((g * f) ^ (-k) * g) a := by rw [h1]
    _ = ((g * f) ^ (-k)) (g a) := rfl
    _ = ((g * f) ^ (-k)) a := by rw [ha]

lemma zpow_apply_eq_iff (π : Equiv.Perm X) (a : X) (i j : ℤ) :
    (π ^ i) a = (π ^ j) a ↔ ((MulAction.period π a : ℕ) : ℤ) ∣ (i - j) := by
  rw [← MulAction.zpow_smul_eq_iff_period_dvd, Equiv.Perm.smul_def]
  have e : (π ^ j) ((π ^ (i - j)) a) = (π ^ i) a := by
    rw [← Equiv.Perm.mul_apply, ← zpow_add, add_sub_cancel]
  rw [← e]
  exact (π ^ j).injective.eq_iff

lemma zpow_apply_eq_self_iff (π : Equiv.Perm X) (a : X) (i : ℤ) :
    (π ^ i) a = a ↔ ((MulAction.period π a : ℕ) : ℤ) ∣ i := by
  rw [← MulAction.zpow_smul_eq_iff_period_dvd, Equiv.Perm.smul_def]

lemma div_cases (L : ℕ) (k : ℤ) :
    (((L : ℤ) ∣ 2 * k) → ((L : ℤ) ∣ k ∨ (L : ℤ) ∣ (k - ((L / 2 : ℕ) : ℤ)))) ∧
    (((L : ℤ) ∣ 2 * k + 1) → (L : ℤ) ∣ (k - ((L / 2 : ℕ) : ℤ))) := by
  rcases Nat.even_or_odd' L with ⟨q, rfl | rfl⟩
  · have hq : (2 * q) / 2 = q := by omega
    rw [hq]
    constructor
    · rintro ⟨c, hc⟩
      push_cast at hc
      have hk : k = q * c := by linarith
      rcases Int.even_or_odd' c with ⟨t, rfl | rfl⟩
      · left; exact ⟨t, by push_cast; rw [hk]; ring⟩
      · right; exact ⟨t, by push_cast; rw [hk]; ring⟩
    · rintro ⟨c, hc⟩
      push_cast at hc
      exfalso
      have : (2 : ℤ) * (q * c) = 2 * k + 1 := by linarith
      omega
  · have hq : (2 * q + 1) / 2 = q := by omega
    rw [hq]
    have key : ∀ m : ℤ, ((2 * q + 1 : ℕ) : ℤ) ∣ 2 * m → ((2 * q + 1 : ℕ) : ℤ) ∣ m := by
      intro m hm
      have e : m = (q + 1) * (2 * m) - m * ((2 * q + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e]
      exact dvd_sub (dvd_mul_of_dvd_right hm _) (dvd_mul_left _ _)
    constructor
    · intro h; left; exact key k h
    · intro h
      apply key
      have e : 2 * (k - (q : ℤ)) = (2 * k + 1) - ((2 * q + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e]
      exact dvd_sub h dvd_rfl

theorem cyc_main (f g : Equiv.Perm X) (hf : f * f = 1) (hg : g * g = 1) (a : X)
    (ha : g a = a) (hfa : f a ≠ a) :
    ∃ b : X, b ≠ a ∧ (f b = b ∨ g b = b) ∧ (∃ k : ℤ, ((g * f) ^ k) a = b) ∧
      ∀ k : ℤ, (f (((g * f) ^ k) a) = ((g * f) ^ k) a ∨ g (((g * f) ^ k) a) = ((g * f) ^ k) a) →
        ((g * f) ^ k) a = a ∨ ((g * f) ^ k) a = b := by
  set L := MulAction.period (g * f) a with hLdef
  have hL : 0 < L := MulAction.period_pos_of_orderOf_pos (orderOf_pos (g * f)) a
  have hfix_f : ∀ k : ℤ, f (((g * f) ^ k) a) = ((g * f) ^ k) a ↔ (L : ℤ) ∣ 2 * k + 1 := by
    intro k
    rw [f_zpow_apply f g hf hg a ha, zpow_apply_eq_iff]
    constructor
    · intro h
      have : (L : ℤ) ∣ -(-k - 1 - k) := dvd_neg.mpr h
      convert this using 1; ring
    · intro h
      have : (L : ℤ) ∣ -(2 * k + 1) := dvd_neg.mpr h
      convert this using 1; ring
  have hfix_g : ∀ k : ℤ, g (((g * f) ^ k) a) = ((g * f) ^ k) a ↔ (L : ℤ) ∣ 2 * k := by
    intro k
    rw [g_zpow_apply f g hf hg a ha, zpow_apply_eq_iff]
    constructor
    · intro h
      have : (L : ℤ) ∣ -(-k - k) := dvd_neg.mpr h
      convert this using 1; ring
    · intro h
      have : (L : ℤ) ∣ -(2 * k) := dvd_neg.mpr h
      convert this using 1; ring
  have ha0 : ((g * f) ^ (0 : ℤ)) a = a := by simp
  refine ⟨((g * f) ^ ((L / 2 : ℕ) : ℤ)) a, ?_, ?_, ⟨_, rfl⟩, ?_⟩
  · intro h
    rw [zpow_apply_eq_self_iff] at h
    have h1 : L / 2 < L := Nat.div_lt_self hL (by norm_num)
    have h2 : L / 2 = 0 := by
      by_contra hne
      have := Int.le_of_dvd (by omega) h
      omega
    have hL1 : L = 1 := by omega
    apply hfa
    have := (hfix_f 0).mpr (by rw [hL1]; simp)
    simpa using this
  · rcases Nat.even_or_odd' L with ⟨q, hq | hq⟩
    · right
      rw [hfix_g]
      exact ⟨1, by rw [hq]; push_cast; omega⟩
    · left
      rw [hfix_f]
      exact ⟨1, by rw [hq]; push_cast; omega⟩
  · intro k hk
    rcases hk with hk | hk
    · right
      rw [hfix_f] at hk
      rw [zpow_apply_eq_iff]
      exact (div_cases L k).2 hk
    · rw [hfix_g] at hk
      rcases (div_cases L k).1 hk with h | h
      · left
        rw [zpow_apply_eq_self_iff]
        exact h
      · right
        rw [zpow_apply_eq_iff]
        exact h

theorem class_iff (r : X → X → Prop) (f g : Equiv.Perm X) (hf : f * f = 1) (hg : g * g = 1)
    (hr1 : ∀ x y, r x y → y = x ∨ y = f x ∨ y = g x)
    (hr2 : ∀ x, Relation.EqvGen r x (f x)) (hr3 : ∀ x, Relation.EqvGen r x (g x))
    (a : X) (ha : g a = a) (b : X) :
    Relation.EqvGen r a b ↔ ∃ k : ℤ, ((g * f) ^ k) a = b := by
  have hff : ∀ x, f (f x) = x := fun x => by
    rw [← Equiv.Perm.mul_apply, hf, Equiv.Perm.one_apply]
  have hgg : ∀ x, g (g x) = x := fun x => by
    rw [← Equiv.Perm.mul_apply, hg, Equiv.Perm.one_apply]
  constructor
  · intro h
    have key : ∀ x y, Relation.EqvGen r x y →
        ((∃ k : ℤ, ((g * f) ^ k) a = x) ↔ (∃ k : ℤ, ((g * f) ^ k) a = y)) := by
      have clos : ∀ x, (∃ k : ℤ, ((g * f) ^ k) a = x) →
          (∃ k : ℤ, ((g * f) ^ k) a = f x) ∧ (∃ k : ℤ, ((g * f) ^ k) a = g x) := by
        rintro x ⟨k, rfl⟩
        exact ⟨⟨-k - 1, (f_zpow_apply f g hf hg a ha k).symm⟩,
          ⟨-k, (g_zpow_apply f g hf hg a ha k).symm⟩⟩
      intro x y hxy
      induction hxy with
      | rel x y hxy =>
        constructor
        · intro hx
          rcases hr1 x y hxy with rfl | rfl | rfl
          · exact hx
          · exact (clos x hx).1
          · exact (clos x hx).2
        · intro hy
          rcases hr1 x y hxy with rfl | rfl | rfl
          · exact hy
          · have := (clos _ hy).1; rwa [hff] at this
          · have := (clos _ hy).2; rwa [hgg] at this
      | refl x => exact Iff.rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
    exact (key a b h).mp ⟨0, by simp⟩
  · rintro ⟨k, rfl⟩
    have step : ∀ x, Relation.EqvGen r x ((g * f) x) := fun x =>
      Relation.EqvGen.trans _ _ _ (hr2 x) (hr3 (f x))
    have step' : ∀ x, Relation.EqvGen r x ((g * f)⁻¹ x) := by
      intro x
      rw [pinv f g hf hg]
      exact Relation.EqvGen.trans _ _ _ (hr3 x) (hr2 (g x))
    induction k using Int.induction_on with
    | zero => simpa using Relation.EqvGen.refl a
    | succ i ih =>
      have e : ((g * f) ^ ((i : ℤ) + 1)) a = (g * f) (((g * f) ^ (i : ℤ)) a) := by
        rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]
      rw [e]
      exact Relation.EqvGen.trans _ _ _ ih (step _)
    | pred i ih =>
      have e : ((g * f) ^ (-(i : ℤ) - 1)) a = (g * f)⁻¹ (((g * f) ^ (-(i : ℤ))) a) := by
        rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      rw [e]
      exact Relation.EqvGen.trans _ _ _ ih (step' _)

end Cyc

end C423

namespace C423

open SemisimpleQFT

variable {n : ℕ}

section BrauerClosure

noncomputable def pt {D : Diagram n} (hD : IsBrauer D) (v : Vertex n) : Vertex n :=
  Classical.choose (hD v)

lemma pt_ne {D : Diagram n} (hD : IsBrauer D) (v : Vertex n) : pt hD v ≠ v :=
  (Classical.choose_spec (hD v)).1

lemma pt_iff {D : Diagram n} (hD : IsBrauer D) (v u : Vertex n) :
    D v u ↔ u = v ∨ u = pt hD v :=
  (Classical.choose_spec (hD v)).2 u

lemma pt_rel {D : Diagram n} (hD : IsBrauer D) (v : Vertex n) : D v (pt hD v) :=
  (pt_iff hD v _).mpr (Or.inr rfl)

lemma pt_pt {D : Diagram n} (hD : IsBrauer D) (v : Vertex n) : pt hD (pt hD v) = v := by
  rcases (pt_iff hD (pt hD v) v).mp (D.symm' (pt_rel hD v)) with h | h
  · exact absurd h.symm (pt_ne hD v)
  · exact h.symm

def upInv (a : Fin 3 × Fin n) : Vertex n := (decide (a.1 = 1), a.2)
def loInv (a : Fin 3 × Fin n) : Vertex n := (decide (a.1 = 2), a.2)

lemma upInv_upper (u : Vertex n) : upInv (upper u) = u := by
  rcases u with ⟨b, j⟩; cases b <;> simp [upper, upInv]
lemma loInv_lower (u : Vertex n) : loInv (lower u) = u := by
  rcases u with ⟨b, j⟩; cases b <;> simp [lower, loInv]
lemma upper_upInv (a : Fin 3 × Fin n) (h : a.1 ≠ 2) : upper (upInv a) = a := by
  rcases a with ⟨r, j⟩; fin_cases r <;> simp_all [upper, upInv]
lemma lower_loInv (a : Fin 3 × Fin n) (h : a.1 ≠ 0) : lower (loInv a) = a := by
  rcases a with ⟨r, j⟩; fin_cases r <;> simp_all [lower, loInv]
lemma upper_row (u : Vertex n) : (upper u).1 ≠ 2 := by
  rcases u with ⟨b, j⟩; cases b <;> simp [upper]
lemma lower_row (u : Vertex n) : (lower u).1 ≠ 0 := by
  rcases u with ⟨b, j⟩; cases b <;> simp [lower]

noncomputable def iota1 {D : Diagram n} (hD : IsBrauer D) (a : Fin 3 × Fin n) : Fin 3 × Fin n :=
  if a.1 = 2 then a else upper (pt hD (upInv a))

noncomputable def iota2 {D : Diagram n} (hD : IsBrauer D) (a : Fin 3 × Fin n) : Fin 3 × Fin n :=
  if a.1 = 0 then a else lower (pt hD (loInv a))

lemma iota1_inv {D : Diagram n} (hD : IsBrauer D) (a : Fin 3 × Fin n) :
    iota1 hD (iota1 hD a) = a := by
  unfold iota1
  by_cases h : a.1 = 2
  · simp [h]
  · rw [if_neg h, if_neg (upper_row _), upInv_upper, pt_pt, upper_upInv a h]

lemma iota2_inv {D : Diagram n} (hD : IsBrauer D) (a : Fin 3 × Fin n) :
    iota2 hD (iota2 hD a) = a := by
  unfold iota2
  by_cases h : a.1 = 0
  · simp [h]
  · rw [if_neg h, if_neg (lower_row _), loInv_lower, pt_pt, lower_loInv a h]

lemma iota1_fix_iff {D : Diagram n} (hD : IsBrauer D) (a : Fin 3 × Fin n) :
    iota1 hD a = a ↔ a.1 = 2 := by
  unfold iota1
  constructor
  · intro h
    by_contra h2
    rw [if_neg h2] at h
    have := congrArg upInv h
    rw [upInv_upper] at this
    exact pt_ne hD _ this
  · intro h; rw [if_pos h]

lemma iota2_fix_iff {D : Diagram n} (hD : IsBrauer D) (a : Fin 3 × Fin n) :
    iota2 hD a = a ↔ a.1 = 0 := by
  unfold iota2
  constructor
  · intro h
    by_contra h2
    rw [if_neg h2] at h
    have := congrArg loInv h
    rw [loInv_lower] at this
    exact pt_ne hD _ this
  · intro h; rw [if_pos h]

noncomputable def perm1 {D : Diagram n} (hD : IsBrauer D) : Equiv.Perm (Fin 3 × Fin n) :=
  Function.Involutive.toPerm (iota1 hD) (iota1_inv hD)

noncomputable def perm2 {D : Diagram n} (hD : IsBrauer D) : Equiv.Perm (Fin 3 × Fin n) :=
  Function.Involutive.toPerm (iota2 hD) (iota2_inv hD)

lemma perm1_apply {D : Diagram n} (hD : IsBrauer D) (a : Fin 3 × Fin n) :
    perm1 hD a = iota1 hD a := rfl

lemma perm2_apply {D : Diagram n} (hD : IsBrauer D) (a : Fin 3 × Fin n) :
    perm2 hD a = iota2 hD a := rfl

lemma perm1_sq {D : Diagram n} (hD : IsBrauer D) : perm1 hD * perm1 hD = 1 := by
  refine Equiv.ext fun a => ?_
  simp only [Equiv.Perm.mul_apply, perm1_apply, iota1_inv, Equiv.Perm.one_apply]

lemma perm2_sq {D : Diagram n} (hD : IsBrauer D) : perm2 hD * perm2 hD = 1 := by
  refine Equiv.ext fun a => ?_
  simp only [Equiv.Perm.mul_apply, perm2_apply, iota2_inv, Equiv.Perm.one_apply]

lemma stack_r1 {D1 D2 : Diagram n} (hD1 : IsBrauer D1) (hD2 : IsBrauer D2)
    (x y : Fin 3 × Fin n) (h : stackRel D1 D2 x y) :
    y = x ∨ y = perm1 hD1 x ∨ y = perm2 hD2 x := by
  rcases h with ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩
  · rcases (pt_iff hD1 u v).mp huv with rfl | rfl
    · left; rfl
    · right; left
      rw [perm1_apply]; unfold iota1; rw [if_neg (upper_row u), upInv_upper]
  · rcases (pt_iff hD2 u v).mp huv with rfl | rfl
    · left; rfl
    · right; right
      rw [perm2_apply]; unfold iota2; rw [if_neg (lower_row u), loInv_lower]

lemma stack_r2 {D1 : Diagram n} (hD1 : IsBrauer D1) (D2 : Diagram n) (x : Fin 3 × Fin n) :
    Relation.EqvGen (stackRel D1 D2) x (perm1 hD1 x) := by
  rw [perm1_apply]
  by_cases h : x.1 = 2
  · unfold iota1; rw [if_pos h]; exact Relation.EqvGen.refl _
  · apply Relation.EqvGen.rel
    left
    refine ⟨upInv x, pt hD1 (upInv x), upper_upInv x h, ?_, pt_rel hD1 _⟩
    unfold iota1; rw [if_neg h]

lemma stack_r3 (D1 : Diagram n) {D2 : Diagram n} (hD2 : IsBrauer D2) (x : Fin 3 × Fin n) :
    Relation.EqvGen (stackRel D1 D2) x (perm2 hD2 x) := by
  rw [perm2_apply]
  by_cases h : x.1 = 0
  · unfold iota2; rw [if_pos h]; exact Relation.EqvGen.refl _
  · apply Relation.EqvGen.rel
    right
    refine ⟨loInv x, pt hD2 (loInv x), lower_loInv x h, ?_, pt_rel hD2 _⟩
    unfold iota2; rw [if_neg h]

lemma outer_inj (u w : Vertex n) (h : outer u = outer w) : u = w := by
  rcases u with ⟨b, j⟩
  rcases w with ⟨b', j'⟩
  simp only [outer, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  subst h2
  cases b <;> cases b' <;> simp_all

lemma outer_row_false (j : Fin n) : (outer ((false, j) : Vertex n)).1 = 0 := rfl
lemma outer_row_true (j : Fin n) : (outer ((true, j) : Vertex n)).1 = 2 := rfl

/-- In the stack of two Brauer diagrams, the class of an outer vertex contains exactly one other
outer vertex. -/
theorem brauer_pair {D1 D2 : Diagram n} (hD1 : IsBrauer D1) (hD2 : IsBrauer D2) (v : Vertex n) :
    ∃ w, w ≠ v ∧ ∀ u, comp D1 D2 v u ↔ (u = v ∨ u = w) := by
  have hf := perm1_sq hD1
  have hg := perm2_sq hD2
  have hr1 := stack_r1 hD1 hD2
  have hr2 := stack_r2 hD1 D2
  have hr3 := stack_r3 D1 hD2
  have hfixf : ∀ x, perm1 hD1 x = x ↔ x.1 = 2 := iota1_fix_iff hD1
  have hfixg : ∀ x, perm2 hD2 x = x ↔ x.1 = 0 := iota2_fix_iff hD2
  have houter : ∀ y : Fin 3 × Fin n, (perm1 hD1 y = y ∨ perm2 hD2 y = y) →
      ∃ w, outer w = y := by
    intro y hy
    apply nonmid_outer
    rcases hy with hy | hy
    · rw [(hfixf y).mp hy]; decide
    · rw [(hfixg y).mp hy]; decide
  have hfo : ∀ u : Vertex n, perm1 hD1 (outer u) = outer u ∨ perm2 hD2 (outer u) = outer u := by
    rintro ⟨b, j⟩
    cases b
    · right; rw [hfixg]; rfl
    · left; rw [hfixf]; rfl
  have pair : ∀ (F G : Equiv.Perm (Fin 3 × Fin n)), F * F = 1 → G * G = 1 →
      (∀ x y, stackRel D1 D2 x y → y = x ∨ y = F x ∨ y = G x) →
      (∀ x, Relation.EqvGen (stackRel D1 D2) x (F x)) →
      (∀ x, Relation.EqvGen (stackRel D1 D2) x (G x)) →
      (∀ y, (perm1 hD1 y = y ∨ perm2 hD2 y = y) ↔ (F y = y ∨ G y = y)) →
      G (outer v) = outer v → F (outer v) ≠ outer v →
      ∃ w, w ≠ v ∧ ∀ u, comp D1 D2 v u ↔ (u = v ∨ u = w) := by
    intro F G hF hG hr1' hr2' hr3' hFG hGa hFa
    obtain ⟨b, hba, hbfix, ⟨k0, hk0⟩, huniq⟩ := cyc_main F G hF hG (outer v) hGa hFa
    obtain ⟨w, rfl⟩ := houter b ((hFG b).mpr hbfix)
    refine ⟨w, fun h => hba (by rw [h]), fun u => ?_⟩
    show Relation.EqvGen (stackRel D1 D2) (outer v) (outer u) ↔ _
    rw [class_iff _ F G hF hG hr1' hr2' hr3' (outer v) hGa]
    constructor
    · rintro ⟨k, hk⟩
      have := huniq k (by rw [hk]; exact (hFG _).mp (hfo u))
      rw [hk] at this
      rcases this with h | h
      · left; exact outer_inj _ _ h
      · right; exact outer_inj _ _ h
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨k0, hk0⟩
  rcases v with ⟨b, j⟩
  cases b
  · refine pair (perm1 hD1) (perm2 hD2) hf hg hr1 hr2 hr3 (fun y => Iff.rfl)
      ((hfixg _).mpr rfl) (fun h => ?_)
    have := (hfixf _).mp h
    rw [outer_row_false] at this
    exact absurd this (by decide)
  · refine pair (perm2 hD2) (perm1 hD1) hg hf (fun x y h => ?_) hr3 hr2 (fun y => Or.comm)
      ((hfixf _).mpr rfl) (fun h => ?_)
    · rcases hr1 x y h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · have := (hfixg _).mp h
      rw [outer_row_true] at this
      exact absurd this (by decide)

theorem brauer_comp {D1 D2 : Diagram n} (hD1 : IsBrauer D1) (hD2 : IsBrauer D2) :
    IsBrauer (comp D1 D2) := fun v => brauer_pair hD1 hD2 v

end BrauerClosure

end C423

namespace C423

open SemisimpleQFT

variable {n : ℕ}

section WalledClosure

def wt (r : ℕ) (v : Vertex n) : ℤ := (if v.2.val < r then 1 else -1) * (if v.1 then -1 else 1)

lemma walled_cond_iff (r : ℕ) (u v : Vertex n) :
    ((u.2.val < r ↔ v.2.val < r) ↔ u.1 ≠ v.1) ↔ wt r u + wt r v = 0 := by
  rcases u with ⟨b, j⟩
  rcases v with ⟨b', j'⟩
  simp only [wt]
  by_cases h1 : j.val < r <;> by_cases h2 : j'.val < r <;> cases b <;> cases b' <;> simp [h1, h2]

lemma walled_wt {r : ℕ} {D : Diagram n} (hD : IsWalled r D) (u : Vertex n) :
    wt r u + wt r (pt hD.1 u) = 0 :=
  (walled_cond_iff r u (pt hD.1 u)).mp (hD.2 u (pt hD.1 u) (pt_rel hD.1 u) (pt_ne hD.1 u).symm)

theorem walled_pair {r : ℕ} {D1 D2 : Diagram n} (hD1 : IsWalled r D1) (hD2 : IsWalled r D2)
    (v w : Vertex n) (hvw : w ≠ v) (hiff : ∀ u, comp D1 D2 v u ↔ (u = v ∨ u = w)) :
    wt r v + wt r w = 0 := by
  classical
  have hmemC : ∀ x, x ∈ Finset.univ.filter (fun x => Relation.EqvGen (stackRel D1 D2) (outer v) x)
      ↔ Relation.EqvGen (stackRel D1 D2) (outer v) x := by
    intro x; simp
  set C := Finset.univ.filter (fun x => Relation.EqvGen (stackRel D1 D2) (outer v) x) with hC
  set A : Fin 3 × Fin n → ℤ := fun x => if x.1 ≠ 2 then wt r (upInv x) else 0 with hAdef
  set B : Fin 3 × Fin n → ℤ := fun x => if x.1 ≠ 0 then wt r (loInv x) else 0 with hBdef
  have hA : ∑ x ∈ C, A x = 0 := by
    refine Finset.sum_involution (fun x _ => perm1 hD1.1 x) ?_ ?_ ?_ ?_
    · intro x _
      by_cases h : x.1 = 2
      · have hx : perm1 hD1.1 x = x := (iota1_fix_iff hD1.1 x).mpr h
        simp only [hx, hAdef, h]
        simp
      · have hfx : perm1 hD1.1 x = upper (pt hD1.1 (upInv x)) := by
          rw [perm1_apply]; unfold iota1; rw [if_neg h]
        simp only [hAdef, if_pos h, hfx, if_pos (upper_row _), upInv_upper]
        exact walled_wt hD1 (upInv x)
    · intro x _ hne heq
      have h2 : x.1 = 2 := (iota1_fix_iff hD1.1 x).mp heq
      exact hne (by simp [hAdef, h2])
    · intro x hx
      rw [hmemC] at hx ⊢
      exact Relation.EqvGen.trans _ _ _ hx (stack_r2 hD1.1 D2 x)
    · intro x _
      simp only [perm1_apply, iota1_inv]
  have hB : ∑ x ∈ C, B x = 0 := by
    refine Finset.sum_involution (fun x _ => perm2 hD2.1 x) ?_ ?_ ?_ ?_
    · intro x _
      by_cases h : x.1 = 0
      · have hx : perm2 hD2.1 x = x := (iota2_fix_iff hD2.1 x).mpr h
        simp only [hx, hBdef, h]
        simp
      · have hfx : perm2 hD2.1 x = lower (pt hD2.1 (loInv x)) := by
          rw [perm2_apply]; unfold iota2; rw [if_neg h]
        simp only [hBdef, if_pos h, hfx, if_pos (lower_row _), loInv_lower]
        exact walled_wt hD2 (loInv x)
    · intro x _ hne heq
      have h2 : x.1 = 0 := (iota2_fix_iff hD2.1 x).mp heq
      exact hne (by simp [hBdef, h2])
    · intro x hx
      rw [hmemC] at hx ⊢
      exact Relation.EqvGen.trans _ _ _ hx (stack_r3 D1 hD2.1 x)
    · intro x _
      simp only [perm2_apply, iota2_inv]
  have hsum : ∑ x ∈ C, (A x + B x) = 0 := by rw [Finset.sum_add_distrib, hA, hB, add_zero]
  have hsub : ({outer v, outer w} : Finset (Fin 3 × Fin n)) ⊆ C := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [hmemC]
    rcases hx with rfl | rfl
    · exact Relation.EqvGen.refl _
    · exact (hiff w).mpr (Or.inr rfl)
  have hzero : ∀ x ∈ C, x ∉ ({outer v, outer w} : Finset (Fin 3 × Fin n)) → A x + B x = 0 := by
    intro x hx hnot
    by_cases h1 : x.1 = 1
    · rcases x with ⟨r', j⟩
      simp only at h1
      subst h1
      simp only [hAdef, hBdef, upInv, loInv, wt]
      rcases lt_or_ge j.val r with h | h
      · simp [h]
      · simp [h, not_lt.mpr h]
    · obtain ⟨u, rfl⟩ := nonmid_outer x h1
      rw [hmemC] at hx
      rcases (hiff u).mp hx with rfl | rfl <;> simp at hnot
  have hAB : ∀ u : Vertex n, A (outer u) + B (outer u) = wt r u := by
    rintro ⟨b, j⟩
    cases b <;> simp [hAdef, hBdef, outer, upInv, loInv]
  rw [← Finset.sum_subset hsub hzero,
    Finset.sum_pair (fun h => hvw (outer_inj _ _ h).symm), hAB, hAB] at hsum
  exact hsum

theorem walled_comp (r : ℕ) {D1 D2 : Diagram n} (hD1 : IsWalled r D1) (hD2 : IsWalled r D2) :
    IsWalled r (comp D1 D2) := by
  refine ⟨brauer_comp hD1.1 hD2.1, fun u u' huu' hne => ?_⟩
  obtain ⟨w, hw, hiff⟩ := brauer_pair hD1.1 hD2.1 u
  have hu' : u' = w := ((hiff u').mp huu').resolve_left (Ne.symm hne)
  subst hu'
  exact (walled_cond_iff r u u').mpr (walled_pair hD1 hD2 u u' hw hiff)

lemma one_brauer : IsBrauer (one n) := by
  rintro ⟨b, j⟩
  refine ⟨(!b, j), by cases b <;> simp, fun u => ?_⟩
  rcases u with ⟨b', j'⟩
  show j = j' ↔ _
  cases b <;> cases b' <;> simp [eq_comm]

lemma one_walled (r : ℕ) : IsWalled r (one n) := by
  refine ⟨one_brauer, fun u v huv hne => ?_⟩
  have h2 : u.2 = v.2 := huv
  have h1 : u.1 ≠ v.1 := by
    intro h; apply hne; exact Prod.ext h h2
  rw [h2]
  simp [h1]

theorem std_closed {d : ℕ} {S : Set (Diagram n)} (hS : IsStdFamily n d S) :
    one n ∈ S ∧ ∀ D B, D ∈ S → B ∈ S → comp D B ∈ S := by
  rcases hS with ⟨rfl, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _⟩ | ⟨r, _, rfl, _⟩
  · exact ⟨trivial, fun _ _ _ _ => trivial⟩
  · refine ⟨fun i _ => rfl, fun D B hD hB i hi => ?_⟩
    show Relation.EqvGen (stackRel D B) (outer (false, i)) (outer (true, i))
    refine Relation.EqvGen.trans _ ((1 : Fin 3), i) _ ?_ ?_
    · exact Relation.EqvGen.rel _ _ (Or.inl ⟨(false, i), (true, i), rfl, rfl, hD i hi⟩)
    · exact Relation.EqvGen.rel _ _ (Or.inr ⟨(false, i), (true, i), rfl, rfl, hB i hi⟩)
  · exact ⟨one_brauer, fun D B hD hB => brauer_comp hD hB⟩
  · exact ⟨one_walled r, fun D B hD hB => walled_comp r hD hB⟩

end WalledClosure

end C423


namespace C423

open SemisimpleQFT FoxmanQFT
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

section PartF

lemma entry_le_norm {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (p q : ι) :
    ‖M p q‖ ≤ ‖M‖ := by
  have h1 := Matrix.l2_opNorm_mulVec M (EuclideanSpace.single q (1 : ℂ))
  rw [PiLp.norm_single, norm_one, mul_one] at h1
  have h2 := PiLp.norm_apply_le ((EuclideanSpace.equiv ι ℂ).symm
    (M.mulVec (EuclideanSpace.single q (1 : ℂ)).ofLp)) p
  refine le_trans (le_of_eq ?_) (h2.trans h1)
  congr 1
  simp

lemma norm_unit_matrix (M : Matrix Unit Unit ℂ) : ‖M‖ = ‖M () ()‖ := by
  have hM : M = Matrix.diagonal (fun _ => M () ()) := by
    ext u v; cases u; cases v; simp
  calc ‖M‖ = ‖Matrix.diagonal (fun _ : Unit => M () ())‖ := by rw [← hM]
    _ = ‖M () ()‖ := by rw [Matrix.l2_opNorm_diagonal, pi_norm_const]

lemma inner_self_eq {S : Set (Diagram n)} {d : ℕ} (x : diagramAlgebra S d) :
    (diagBasis S d).inner x x = (((diagBasis S d).norm x ^ 2 : ℝ) : ℂ) := by
  unfold CompBasis.inner CompBasis.norm
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => by positivity))]
  push_cast
  refine Finset.sum_congr rfl (fun D _ => ?_)
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

variable {d : ℕ}

theorem nice_pos {S : Set (Diagram n)} {Λ J : Type} [Fintype J] [DecidableEq J]
    (F : FourierData (diagramAlgebra S d) Λ J) (hS : Hyp n d S) (hF : HypF F)
    (hone : one n ∈ S) (hclos : ∀ D B, D ∈ S → B ∈ S → comp D B ∈ S)
    (hd : 0 < d) (hε : (Nat.card S : ℝ) / Real.sqrt d ≤ 1 / 2) :
    QAlgorithms.specNorm (F.gram (diagBasis S d) - 1) ≤ 6 * ((Nat.card S : ℝ) / Real.sqrt d) := by
  have hsupp : ∀ (x : Matrix (Diagram n) (Diagram n) ℂ), x ∈ diagramAlgebra S d →
      ∀ C, C ∉ S → x C (one n) = 0 :=
    fun x hx C hC => support_of_closed hclos x hx C (one n) hone hC
  have hm := mult_pos F hS hF hone hclos hd hε
  set ε := (Nat.card S : ℝ) / Real.sqrt d with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdn : (0 : ℝ) < (d : ℝ) ^ n := pow_pos hdR n
  set e : F.Idx → ℝ := fun p => (diagBasis S d).norm (F.EI p) with he
  set K : Matrix F.Idx F.Idx ℂ := (((d : ℝ) ^ n : ℝ) : ℂ) • compGramFourier F with hK
  have hK1 : ‖K - 1‖ ≤ 2 * ε := by
    have := part4 F hS hF hone hclos hd hε
    have e2 : 2 * (Nat.card S : ℝ) / Real.sqrt d = 2 * ε := by rw [hεdef]; ring
    rw [← e2]; exact this
  -- the diagonal entries of K
  set κ : F.Idx → ℝ := fun p => (d : ℝ) ^ n * e p ^ 2 / (schurMult F p.row : ℝ) with hκ
  have hKpp : ∀ p, K p p = (κ p : ℂ) := by
    intro p
    have hmp : (0 : ℝ) < schurMult F p.row := by exact_mod_cast hm p.row
    simp only [hK, Matrix.smul_apply, smul_eq_mul, compGramFourier, Matrix.of_apply,
      inner_self_eq, hκ, he]
    have hsq : (Real.sqrt (schurMult F p.row) : ℂ) * (Real.sqrt (schurMult F p.row) : ℂ) =
        (schurMult F p.row : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hmp.le]; simp
    rw [hsq]
    push_cast
    ring
  -- lower bound κ p ≥ 2/3
  have hκlow : ∀ p, 2 / 3 ≤ κ p := by
    intro p
    have hmp : (0 : ℝ) < schurMult F p.row := by exact_mod_cast hm p.row
    have h419 := hF p.row p.col p.row p.col p.2 p.2
    rw [if_pos ⟨rfl, rfl⟩, schurInner_expand hS hsupp] at h419
    set c : Unit → S → ℂ := fun _ D => (diagBasis S d).coord (F.E p.row p.col) D with hc
    have hform := form_apply (κ := Unit) (((1 : ℝ) / (d : ℝ) ^ n : ℝ) : ℂ) (schurGramBasis S d) c () ()
    simp only [hc] at hform
    rw [h419] at hform
    have hcc := gram_apply (κ := Unit) c () ()
    simp only [hc] at hcc
    have hnorm_c : ‖(Matrix.of fun D p => c p D)‖ * ‖(Matrix.of fun D p => c p D)‖ = e p ^ 2 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, norm_unit_matrix]
      simp only [hc] at *
      rw [hcc]
      have : ∑ D : S, star ((diagBasis S d).coord (F.E p.row p.col) D) *
          (diagBasis S d).coord (F.E p.row p.col) D =
          (((diagBasis S d).norm (F.EI p) ^ 2 : ℝ) : ℂ) := by
        rw [← inner_self_eq]; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hH : ‖((((1 : ℝ) / (d : ℝ) ^ n : ℝ) : ℂ) • schurGramBasis S d)‖ ≤ 1 + ε := by
      have h3 : ‖((((1 : ℝ) / (d : ℝ) ^ n : ℝ) : ℂ) • schurGramBasis S d) - 1‖ ≤ ε := part3 hS hd
      calc _ = ‖(((((1 : ℝ) / (d : ℝ) ^ n : ℝ) : ℂ) • schurGramBasis S d) - 1) + 1‖ := by
            rw [sub_add_cancel]
        _ ≤ ε + 1 := (norm_add_le _ _).trans (add_le_add h3 norm_one_le')
        _ = 1 + ε := by ring
    have hbound : ‖(((1 : ℝ) / (d : ℝ) ^ n : ℝ) : ℂ) * (schurMult F p.row : ℂ)‖ ≤ (1 + ε) * e p ^ 2 := by
      rw [← hform]
      refine (entry_le_norm _ () ()).trans ?_
      calc _ ≤ ‖(Matrix.of fun D p => c p D)ᴴ * ((((1 : ℝ) / (d : ℝ) ^ n : ℝ) : ℂ) •
              schurGramBasis S d)‖ * ‖(Matrix.of fun D p => c p D)‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖(Matrix.of fun D p => c p D)ᴴ‖ * ‖((((1 : ℝ) / (d : ℝ) ^ n : ℝ) : ℂ) •
              schurGramBasis S d)‖ * ‖(Matrix.of fun D p => c p D)‖ := by
            gcongr; exact Matrix.l2_opNorm_mul _ _
        _ = ‖((((1 : ℝ) / (d : ℝ) ^ n : ℝ) : ℂ) • schurGramBasis S d)‖ *
              (‖(Matrix.of fun D p => c p D)‖ * ‖(Matrix.of fun D p => c p D)‖) := by
            rw [Matrix.l2_opNorm_conjTranspose]; ring
        _ ≤ (1 + ε) * e p ^ 2 := by rw [hnorm_c]; gcongr
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      Complex.norm_natCast] at hbound
    -- m ≤ d^n (1+ε) e²
    have hm_le : (schurMult F p.row : ℝ) ≤ (d : ℝ) ^ n * ((1 + ε) * e p ^ 2) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hdn] at hbound
      linarith
    simp only [hκ]
    rw [le_div_iff₀ hmp]
    nlinarith
  -- the scaling
  set t : F.Idx → ℝ := fun p => Real.sqrt (schurMult F p.row) / (Real.sqrt ((d : ℝ) ^ n) * e p)
    with ht
  have ht2 : ∀ p, t p ^ 2 = 1 / κ p := by
    intro p
    have hmp : (0 : ℝ) < schurMult F p.row := by exact_mod_cast hm p.row
    simp only [ht, hκ]
    rw [div_pow, mul_pow, Real.sq_sqrt hmp.le, Real.sq_sqrt hdn.le]
    field_simp
  have hgram : F.gram (diagBasis S d) =
      Matrix.diagonal (fun p => (t p : ℂ)) * K * Matrix.diagonal (fun p => (t p : ℂ)) := by
    ext p q
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [FourierData.gram, Matrix.of_apply, hK, Matrix.smul_apply, smul_eq_mul,
      compGramFourier, ht, he]
    have hmp : (0 : ℝ) < schurMult F p.row := by exact_mod_cast hm p.row
    have hmq : (0 : ℝ) < schurMult F q.row := by exact_mod_cast hm q.row
    have hs : (0 : ℝ) < Real.sqrt ((d : ℝ) ^ n) := Real.sqrt_pos.mpr hdn
    have h1 : (Real.sqrt (schurMult F p.row) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hmp).ne'
    have h2 : (Real.sqrt (schurMult F q.row) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hmq).ne'
    have h3 : (Real.sqrt ((d : ℝ) ^ n) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have hs2c : ((Real.sqrt ((d : ℝ) ^ n) : ℝ) : ℂ) ^ 2 = (d : ℂ) ^ n := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hdn.le]; push_cast; ring
    by_cases hep : (diagBasis S d).norm (F.EI p) = 0
    · simp [hep]
    by_cases heq : (diagBasis S d).norm (F.EI q) = 0
    · simp [heq]
    have h4 : ((diagBasis S d).norm (F.EI p) : ℂ) ≠ 0 := by exact_mod_cast hep
    have h5 : ((diagBasis S d).norm (F.EI q) : ℂ) ≠ 0 := by exact_mod_cast heq
    push_cast
    field_simp
    rw [hs2c]
  -- norm bounds
  have hTT : ‖Matrix.diagonal (fun p => (t p : ℂ))‖ * ‖Matrix.diagonal (fun p => (t p : ℂ))‖ ≤ 3 / 2 := by
    rw [Matrix.l2_opNorm_diagonal, ← sq]
    have hb : ‖(fun p => (t p : ℂ))‖ ≤ Real.sqrt (3 / 2) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr (fun p => ?_)
      rw [Complex.norm_real, Real.norm_eq_abs]
      apply Real.abs_le_sqrt
      rw [ht2]
      have := hκlow p
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    calc ‖(fun p => (t p : ℂ))‖ ^ 2 ≤ Real.sqrt (3 / 2) ^ 2 := by gcongr
      _ = 3 / 2 := Real.sq_sqrt (by norm_num)
  have hdiag : ‖Matrix.diagonal (fun p => (t p : ℂ)) * Matrix.diagonal (fun p => (t p : ℂ)) - 1‖ ≤
      3 * ε := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one, Matrix.diagonal_sub,
      Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun p => ?_)
    have hk := hκlow p
    have hent : ‖(κ p : ℂ) - 1‖ ≤ 2 * ε := by
      have := entry_le_norm (K - 1) p p
      rw [Matrix.sub_apply, Matrix.one_apply_eq, hKpp] at this
      exact this.trans hK1
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hent
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, ← sq, ht2]
    have hk0 : 0 < κ p := by linarith
    rw [show 1 / κ p - 1 = (1 - κ p) / κ p by field_simp, abs_div, abs_of_pos hk0,
      div_le_iff₀ hk0, abs_sub_comm]
    nlinarith [abs_nonneg (κ p - 1)]
  show ‖F.gram (diagBasis S d) - 1‖ ≤ 6 * ε
  have hsplit : F.gram (diagBasis S d) - 1 =
      Matrix.diagonal (fun p => (t p : ℂ)) * (K - 1) * Matrix.diagonal (fun p => (t p : ℂ)) +
      (Matrix.diagonal (fun p => (t p : ℂ)) * Matrix.diagonal (fun p => (t p : ℂ)) - 1) := by
    rw [hgram, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    abel
  rw [hsplit]
  calc _ ≤ ‖Matrix.diagonal (fun p => (t p : ℂ)) * (K - 1) * Matrix.diagonal (fun p => (t p : ℂ))‖ +
        ‖Matrix.diagonal (fun p => (t p : ℂ)) * Matrix.diagonal (fun p => (t p : ℂ)) - 1‖ :=
        norm_add_le _ _
    _ ≤ ‖Matrix.diagonal (fun p => (t p : ℂ))‖ * ‖K - 1‖ * ‖Matrix.diagonal (fun p => (t p : ℂ))‖ +
        3 * ε := by
        gcongr
        refine (Matrix.l2_opNorm_mul _ _).trans ?_
        gcongr
        exact Matrix.l2_opNorm_mul _ _
    _ = (‖Matrix.diagonal (fun p => (t p : ℂ))‖ * ‖Matrix.diagonal (fun p => (t p : ℂ))‖) *
        ‖K - 1‖ + 3 * ε := by ring
    _ ≤ 3 / 2 * (2 * ε) + 3 * ε := by gcongr
    _ = 6 * ε := by ring

end PartF

end C423

namespace C423

open SemisimpleQFT FoxmanQFT
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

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

lemma star_exists {S : Set (Diagram n)} (hop : ∀ D ∈ S, op D ∈ S) {Λ J : Type*} [Fintype J]
    [DecidableEq J] (F : FourierData (diagramAlgebra S d) Λ J) (hF : IsOrthogonalForm F)
    (x : Matrix (Diagram n) (Diagram n) ℂ) (hx : x ∈ diagramAlgebra S d) :
    ∃ (y : Matrix (Diagram n) (Diagram n) ℂ) (hy : y ∈ diagramAlgebra S d),
      F.rep ⟨y, hy⟩ = (F.rep ⟨x, hx⟩)ᴴ ∧ schur d y = (schur d x)ᴴ := by
  have hx' := hx
  unfold diagramAlgebra at hx'
  induction hx' using Algebra.adjoin_induction with
  | mem x hmem =>
    obtain ⟨D, hD, rfl⟩ := hmem
    have hop := hop D hD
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

lemma schur_E_star {S : Set (Diagram n)} (hS : ∀ D ∈ S, op D ∈ S) {Λ J : Type*} [Fintype J]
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
    (F : FourierData (diagramAlgebra S d) Λ J) (hS : ∀ D ∈ S, op D ∈ S) (hF : IsOrthogonalForm F)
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

section PartH

variable {d : ℕ}

theorem hyp_std {S : Set (Diagram n)} (hS : IsStdFamily n d S) : Hyp n d S :=
  ⟨fun D hD => scale_ne_zero_of hS D hD, fun D => FoxmanQFT.eq_4_18 hS D⟩

theorem hyp_pos {S : Set (Diagram n)} (hd : 0 < d) : Hyp n d S := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨fun D _ => ?_, fun D => ?_⟩
  · unfold scale; exact (Real.rpow_pos_of_pos hdR _).ne'
  · rw [schurInner_vec, SemisimpleQFT.corollary_4_21]
    simp only [join, sup_idem]
    unfold scale
    rw [← Complex.ofReal_mul, ← Real.rpow_add hdR]
    have e1 : ((n : ℝ) - cc D.1) / 2 + ((n : ℝ) - cc D.1) / 2 = (n : ℝ) - cc D.1 := by ring
    rw [e1]
    have h2 : ((d : ℝ) ^ ((n : ℝ) - cc D.1)) * (d : ℝ) ^ (cc D.1) = (d : ℝ) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hdR]
      congr 1; ring
    have h3 := congrArg (fun x : ℝ => (x : ℂ)) h2
    push_cast at h3
    exact h3

theorem hypF_of {S : Set (Diagram n)} {Λ J : Type} [Fintype J] [DecidableEq J]
    (F : FourierData (diagramAlgebra S d) Λ J) (hop : ∀ D ∈ S, op D ∈ S)
    (hF : IsOrthogonalForm F) : HypF F :=
  fun i j k l hij hkl => lem419 F hop hF i j k l hij hkl

theorem kappa_facts {S : Set (Diagram n)} {Λ J : Type} [Fintype J] [DecidableEq J]
    (F : FourierData (diagramAlgebra S d) Λ J) (hS : Hyp n d S) (hF : HypF F)
    (hone : one n ∈ S) (hclos : ∀ D B, D ∈ S → B ∈ S → comp D B ∈ S)
    (hd : 0 < d) (hε : (Nat.card S : ℝ) / Real.sqrt d ≤ 1 / 2) :
    ∀ p : F.Idx, 0 < schurMult F p.row ∧
      2 / 3 ≤ (d : ℝ) ^ n * (diagBasis S d).norm (F.EI p) ^ 2 / (schurMult F p.row : ℝ) ∧
      |(d : ℝ) ^ n * (diagBasis S d).norm (F.EI p) ^ 2 / (schurMult F p.row : ℝ) - 1| ≤
        2 * ((Nat.card S : ℝ) / Real.sqrt d) := by
  have hsupp : ∀ (x : Matrix (Diagram n) (Diagram n) ℂ), x ∈ diagramAlgebra S d →
      ∀ C, C ∉ S → x C (one n) = 0 :=
    fun x hx C hC => support_of_closed hclos x hx C (one n) hone hC
  have hm := mult_pos F hS hF hone hclos hd hε
  set ε := (Nat.card S : ℝ) / Real.sqrt d with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdn : (0 : ℝ) < (d : ℝ) ^ n := pow_pos hdR n
  set e : F.Idx → ℝ := fun p => (diagBasis S d).norm (F.EI p) with he
  set K : Matrix F.Idx F.Idx ℂ := (((d : ℝ) ^ n : ℝ) : ℂ) • compGramFourier F with hK
  have hK1 : ‖K - 1‖ ≤ 2 * ε := by
    have := part4 F hS hF hone hclos hd hε
    have e2 : 2 * (Nat.card S : ℝ) / Real.sqrt d = 2 * ε := by rw [hεdef]; ring
    rw [← e2]; exact this
  -- the diagonal entries of K
  set κ : F.Idx → ℝ := fun p => (d : ℝ) ^ n * e p ^ 2 / (schurMult F p.row : ℝ) with hκ
  have hKpp : ∀ p, K p p = (κ p : ℂ) := by
    intro p
    have hmp : (0 : ℝ) < schurMult F p.row := by exact_mod_cast hm p.row
    simp only [hK, Matrix.smul_apply, smul_eq_mul, compGramFourier, Matrix.of_apply,
      inner_self_eq, hκ, he]
    have hsq : (Real.sqrt (schurMult F p.row) : ℂ) * (Real.sqrt (schurMult F p.row) : ℂ) =
        (schurMult F p.row : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hmp.le]; simp
    rw [hsq]
    push_cast
    ring
  -- lower bound κ p ≥ 2/3
  have hκlow : ∀ p, 2 / 3 ≤ κ p := by
    intro p
    have hmp : (0 : ℝ) < schurMult F p.row := by exact_mod_cast hm p.row
    have h419 := hF p.row p.col p.row p.col p.2 p.2
    rw [if_pos ⟨rfl, rfl⟩, schurInner_expand hS hsupp] at h419
    set c : Unit → S → ℂ := fun _ D => (diagBasis S d).coord (F.E p.row p.col) D with hc
    have hform := form_apply (κ := Unit) (((1 : ℝ) / (d : ℝ) ^ n : ℝ) : ℂ) (schurGramBasis S d) c () ()
    simp only [hc] at hform
    rw [h419] at hform
    have hcc := gram_apply (κ := Unit) c () ()
    simp only [hc] at hcc
    have hnorm_c : ‖(Matrix.of fun D p => c p D)‖ * ‖(Matrix.of fun D p => c p D)‖ = e p ^ 2 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, norm_unit_matrix]
      simp only [hc] at *
      rw [hcc]
      have : ∑ D : S, star ((diagBasis S d).coord (F.E p.row p.col) D) *
          (diagBasis S d).coord (F.E p.row p.col) D =
          (((diagBasis S d).norm (F.EI p) ^ 2 : ℝ) : ℂ) := by
        rw [← inner_self_eq]; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hH : ‖((((1 : ℝ) / (d : ℝ) ^ n : ℝ) : ℂ) • schurGramBasis S d)‖ ≤ 1 + ε := by
      have h3 : ‖((((1 : ℝ) / (d : ℝ) ^ n : ℝ) : ℂ) • schurGramBasis S d) - 1‖ ≤ ε := part3 hS hd
      calc _ = ‖(((((1 : ℝ) / (d : ℝ) ^ n : ℝ) : ℂ) • schurGramBasis S d) - 1) + 1‖ := by
            rw [sub_add_cancel]
        _ ≤ ε + 1 := (norm_add_le _ _).trans (add_le_add h3 norm_one_le')
        _ = 1 + ε := by ring
    have hbound : ‖(((1 : ℝ) / (d : ℝ) ^ n : ℝ) : ℂ) * (schurMult F p.row : ℂ)‖ ≤ (1 + ε) * e p ^ 2 := by
      rw [← hform]
      refine (entry_le_norm _ () ()).trans ?_
      calc _ ≤ ‖(Matrix.of fun D p => c p D)ᴴ * ((((1 : ℝ) / (d : ℝ) ^ n : ℝ) : ℂ) •
              schurGramBasis S d)‖ * ‖(Matrix.of fun D p => c p D)‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖(Matrix.of fun D p => c p D)ᴴ‖ * ‖((((1 : ℝ) / (d : ℝ) ^ n : ℝ) : ℂ) •
              schurGramBasis S d)‖ * ‖(Matrix.of fun D p => c p D)‖ := by
            gcongr; exact Matrix.l2_opNorm_mul _ _
        _ = ‖((((1 : ℝ) / (d : ℝ) ^ n : ℝ) : ℂ) • schurGramBasis S d)‖ *
              (‖(Matrix.of fun D p => c p D)‖ * ‖(Matrix.of fun D p => c p D)‖) := by
            rw [Matrix.l2_opNorm_conjTranspose]; ring
        _ ≤ (1 + ε) * e p ^ 2 := by rw [hnorm_c]; gcongr
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      Complex.norm_natCast] at hbound
    -- m ≤ d^n (1+ε) e²
    have hm_le : (schurMult F p.row : ℝ) ≤ (d : ℝ) ^ n * ((1 + ε) * e p ^ 2) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hdn] at hbound
      linarith
    simp only [hκ]
    rw [le_div_iff₀ hmp]
    nlinarith
  intro p
  refine ⟨hm p.row, hκlow p, ?_⟩
  have hent := entry_le_norm (K - 1) p p
  rw [Matrix.sub_apply, Matrix.one_apply_eq, hKpp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hent
  exact hent.trans hK1

end PartH

end C423

namespace C423

open SemisimpleQFT FoxmanQFT

variable {n : ℕ}

section PartI

lemma walled_op (r : ℕ) (D : Diagram n) (hD : IsWalled r D) : IsWalled r (op D) := by
  refine ⟨brauer_op D hD.1, ?_⟩
  intro u v huv hne
  have hne' : flip u ≠ flip v := by
    intro h; apply hne; rw [← flip_flip u, h, flip_flip]
  have := hD.2 (flip u) (flip v) huv hne'
  simp only [flip] at this
  rw [this]
  cases u.1 <;> cases v.1 <;> simp

lemma strand_rel {D : Diagram n} {j : Fin n} (h : HasStrand j D) : D (false, j) (true, j) :=
  (h (true, j)).mpr (Or.inr rfl)

lemma strand_true {D : Diagram n} {j : Fin n} (h : HasStrand j D) (u : Vertex n) :
    D (true, j) u ↔ (u = (false, j) ∨ u = (true, j)) := by
  rw [← h u]
  exact ⟨fun h1 => D.trans' (strand_rel h) h1, fun h1 => D.trans' (D.symm' (strand_rel h)) h1⟩

lemma strand_one (j : Fin n) : HasStrand j (one n) := by
  intro u
  rcases u with ⟨b, i⟩
  show j = i ↔ _
  cases b <;> simp [eq_comm]

lemma strand_op {D : Diagram n} {j : Fin n} (h : HasStrand j D) : HasStrand j (op D) := by
  intro u
  show D (flip (false, j)) (flip u) ↔ _
  have e : flip ((false, j) : Vertex n) = (true, j) := rfl
  rw [e, strand_true h]
  rcases u with ⟨b, i⟩
  cases b <;> simp [flip]

lemma strand_comp {D B : Diagram n} {j : Fin n} (hD : HasStrand j D) (hB : HasStrand j B) :
    HasStrand j (comp D B) := by
  -- the stack class of `(0, j)` is the column `j`
  have key : ∀ x y, Relation.EqvGen (stackRel D B) x y → (x.2 = j ↔ y.2 = j) := by
    have hD' : ∀ u v : Vertex n, D u v → (u.2 = j ↔ v.2 = j) := by
      intro u v huv
      constructor
      · intro hu
        have hu' : u = (false, j) ∨ u = (true, j) := by
          rcases u with ⟨b, i⟩; simp only at hu; subst hu; cases b <;> simp
        rcases hu' with rfl | rfl
        · rcases (hD v).mp huv with rfl | rfl <;> rfl
        · rcases (strand_true hD v).mp huv with rfl | rfl <;> rfl
      · intro hv
        have hv' : v = (false, j) ∨ v = (true, j) := by
          rcases v with ⟨b, i⟩; simp only at hv; subst hv; cases b <;> simp
        rcases hv' with rfl | rfl
        · rcases (hD u).mp (D.symm' huv) with rfl | rfl <;> rfl
        · rcases (strand_true hD u).mp (D.symm' huv) with rfl | rfl <;> rfl
    have hB' : ∀ u v : Vertex n, B u v → (u.2 = j ↔ v.2 = j) := by
      intro u v huv
      constructor
      · intro hu
        have hu' : u = (false, j) ∨ u = (true, j) := by
          rcases u with ⟨b, i⟩; simp only at hu; subst hu; cases b <;> simp
        rcases hu' with rfl | rfl
        · rcases (hB v).mp huv with rfl | rfl <;> rfl
        · rcases (strand_true hB v).mp huv with rfl | rfl <;> rfl
      · intro hv
        have hv' : v = (false, j) ∨ v = (true, j) := by
          rcases v with ⟨b, i⟩; simp only at hv; subst hv; cases b <;> simp
        rcases hv' with rfl | rfl
        · rcases (hB u).mp (B.symm' huv) with rfl | rfl <;> rfl
        · rcases (strand_true hB u).mp (B.symm' huv) with rfl | rfl <;> rfl
    intro x y h
    induction h with
    | rel x y hxy =>
      rcases hxy with ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩
      · exact hD' u v huv
      · exact hB' u v huv
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  intro u
  show Relation.EqvGen (stackRel D B) (outer (false, j)) (outer u) ↔ _
  constructor
  · intro h
    have h2 := (key _ _ h).mp rfl
    rcases u with ⟨b, i⟩
    simp only [outer] at h2
    subst h2
    cases b <;> simp
  · rintro (rfl | rfl)
    · exact Relation.EqvGen.refl _
    · refine Relation.EqvGen.trans _ ((1 : Fin 3), j) _ ?_ ?_
      · exact Relation.EqvGen.rel _ _ (Or.inl ⟨(false, j), (true, j), rfl, rfl, strand_rel hD⟩)
      · exact Relation.EqvGen.rel _ _ (Or.inr ⟨(false, j), (true, j), rfl, rfl, strand_rel hB⟩)

lemma col_comp {D B : Diagram n} {j : Fin n} (hD : D (false, j) (true, j))
    (hB : B (false, j) (true, j)) : comp D B (false, j) (true, j) := by
  show Relation.EqvGen (stackRel D B) (outer (false, j)) (outer (true, j))
  refine Relation.EqvGen.trans _ ((1 : Fin 3), j) _ ?_ ?_
  · exact Relation.EqvGen.rel _ _ (Or.inl ⟨(false, j), (true, j), rfl, rfl, hD⟩)
  · exact Relation.EqvGen.rel _ _ (Or.inr ⟨(false, j), (true, j), rfl, rfl, hB⟩)

/-- A set of diagrams containing the identity, closed under the product and under `op`. -/
structure Good (S : Set (Diagram n)) : Prop where
  one_mem : one n ∈ S
  comp_mem : ∀ D B, D ∈ S → B ∈ S → comp D B ∈ S
  op_mem : ∀ D ∈ S, op D ∈ S

theorem good_partition (t : ℕ) : Good (partitionLevel n t) := by
  refine ⟨⟨fun j _ => strand_one j, fun _ j _ => rfl⟩, ?_, ?_⟩
  · intro D B hD hB
    exact ⟨fun j hj => strand_comp (hD.1 j hj) (hB.1 j hj),
      fun ht j hj => col_comp (hD.2 ht j hj) (hB.2 ht j hj)⟩
  · intro D hD
    exact ⟨fun j hj => strand_op (hD.1 j hj), fun ht j hj => D.symm' (hD.2 ht j hj)⟩

theorem good_brauer (t : ℕ) : Good (brauerLevel n t) := by
  refine ⟨⟨one_brauer, fun j _ => strand_one j⟩, ?_, ?_⟩
  · intro D B hD hB
    exact ⟨brauer_comp hD.1 hB.1, fun j hj => strand_comp (hD.2 j hj) (hB.2 j hj)⟩
  · intro D hD
    exact ⟨brauer_op D hD.1, fun j hj => strand_op (hD.2 j hj)⟩

theorem good_walled (r t : ℕ) : Good (walledLevel r n t) := by
  refine ⟨⟨one_walled r, fun j _ => strand_one j⟩, ?_, ?_⟩
  · intro D B hD hB
    exact ⟨walled_comp r hD.1 hB.1, fun j hj => strand_comp (hD.2 j hj) (hB.2 j hj)⟩
  · intro D hD
    exact ⟨walled_op r D hD.1, fun j hj => strand_op (hD.2 j hj)⟩

theorem incl_partition1 (hn : 1 ≤ n) : partitionLevel n (2 * n - 1) ⊆ partitionLevel n (2 * n) := by
  intro D _
  refine ⟨fun j hj => ?_, fun h => ?_⟩
  · have := j.2; omega
  · omega

theorem incl_partition2 (hn : 1 ≤ n) :
    partitionLevel n (2 * n - 2) ⊆ partitionLevel n (2 * n - 1) := by
  intro D hD
  refine ⟨fun j hj => ?_, fun _ j hj => ?_⟩
  · have := j.2; omega
  · exact strand_rel (hD.1 j (by omega))

theorem incl_brauer : brauerLevel n (n - 1) ⊆ brauerLevel n n := by
  intro D hD
  exact ⟨hD.1, fun j hj => by have := j.2; omega⟩

theorem incl_walled (r s : ℕ) (hrs : r ≤ s) :
    walledLevel r (r + s) (r + s - 1) ⊆ walledLevel r (r + s) (r + s) := by
  intro D hD
  refine ⟨hD.1, fun j hj => ?_⟩
  exfalso
  have hj2 := j.2
  unfold walledSizes at hj
  split_ifs at hj with h
  · simp only at hj; omega
  · simp only at hj; omega

end PartI

end C423

namespace C423

open SemisimpleQFT FoxmanQFT

variable {n : ℕ}

section PartJ

variable {V : Type} {B : Bratteli V}

lemma restrict_eq_trunc {t : ℕ} (P : B.Path (t + 1)) (h : t ≤ t + 1) :
    restrict P t h = P.trunc := by
  apply Subtype.ext
  funext i
  rfl

lemma path_ext_trunc {t : ℕ} (P R : B.Path (t + 1)) (h1 : P.trunc = R.trunc)
    (h2 : P.last = R.last) : P = R := by
  apply Subtype.ext
  funext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · exact h2
  · exact congrArg (fun Q : B.Path t => Q.1 k) h1

def snocPath {t : ℕ} (Q : B.Path t) (ν : V) (hv : B.vert (t + 1) ν) (he : B.edge t Q.last ν) :
    B.Path (t + 1) :=
  ⟨Fin.snoc (α := fun _ => V) Q.1 ν, by
    intro i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simpa using hv
    · simpa using Q.2.1 k, by
    intro i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simpa [Fin.succ_last, Bratteli.Path.last] using he
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact Q.2.2 k⟩

lemma snoc_trunc {t : ℕ} (Q : B.Path t) (ν : V) (hv : B.vert (t + 1) ν)
    (he : B.edge t Q.last ν) : (snocPath Q ν hv he).trunc = Q := by
  apply Subtype.ext
  funext k
  simp [snocPath, Bratteli.Path.trunc]

lemma snoc_last {t : ℕ} (Q : B.Path t) (ν : V) (hv : B.vert (t + 1) ν)
    (he : B.edge t Q.last ν) : (snocPath Q ν hv he).last = ν := by
  simp [snocPath, Bratteli.Path.last]

theorem orth_down [Finite V] {level : ℕ → Set (Diagram n)} {d t : ℕ}
    (G : GTSystem (t + 1) (fun t => diagramAlgebra (level t) d) B)
    (hincl : level t ⊆ level (t + 1))
    (hsucc : ∀ σ, B.vert t σ → ∃ ν, B.vert (t + 1) ν ∧ B.edge t σ ν)
    (htop : IsOrthogonalForm (S := level (t + 1)) (d := d) (G.F (t + 1) le_rfl)) :
    IsOrthogonalForm (S := level t) (d := d) (G.F t (Nat.le_succ t)) := by
  intro D hD
  ext Q Q'
  rw [Matrix.conjTranspose_apply]
  by_cases hl : (G.F t (Nat.le_succ t)).lab Q = (G.F t (Nat.le_succ t)).lab Q'
  · have hlast : Q.last = Q'.last := by
      have := congrArg Subtype.val hl
      rwa [G.lab_eq, G.lab_eq] at this
    have hvert : B.vert t Q.last := by
      have := Q.2.1 (Fin.last t)
      simpa [Bratteli.Path.last] using this
    obtain ⟨ν, hν, he⟩ := hsucc Q.last hvert
    have he' : B.edge t Q'.last ν := hlast ▸ he
    have hPl : (snocPath Q ν hν he).last = (snocPath Q' ν hν he').last := by
      rw [snoc_last, snoc_last]
    have htr : (snocPath Q ν hν he).trunc.last = (snocPath Q' ν hν he').trunc.last := by
      rw [snoc_trunc, snoc_trunc, hlast]
    have hx : leftMul d (op D.1) ∈ diagramAlgebra (level t) d := (diag (level t) d ⟨op D.1, hD⟩).2
    have hx' : leftMul d (op D.1) ∈ diagramAlgebra (level (t + 1)) d :=
      (diag (level (t + 1)) d ⟨op D.1, hincl hD⟩).2
    have hy : leftMul d D.1 ∈ diagramAlgebra (level t) d := (diag (level t) d D).2
    have hy' : leftMul d D.1 ∈ diagramAlgebra (level (t + 1)) d :=
      (diag (level (t + 1)) d ⟨D.1, hincl D.2⟩).2
    have a1 := (G.adapted t le_rfl (leftMul d (op D.1)) hx hx' _ _ hPl).1 htr
    have a2 := (G.adapted t le_rfl (leftMul d D.1) hy hy' _ _ hPl.symm).1 htr.symm
    rw [snoc_trunc, snoc_trunc] at a1 a2
    have hT := htop ⟨D.1, hincl D.2⟩ (hincl hD)
    have hT' := congrFun (congrFun hT (snocPath Q ν hν he)) (snocPath Q' ν hν he')
    rw [Matrix.conjTranspose_apply] at hT'
    show (G.F t _).rep ⟨leftMul d (op D.1), hx⟩ Q Q' =
      star ((G.F t _).rep ⟨leftMul d D.1, hy⟩ Q' Q)
    rw [← a1, ← a2]
    exact hT'
  · rw [(G.F t _).rep_block _ Q Q' hl, (G.F t _).rep_block _ Q' Q (Ne.symm hl), star_zero]

theorem mult_le [Finite V] {level : ℕ → Set (Diagram n)} {d t : ℕ}
    (G : GTSystem (t + 1) (fun t => diagramAlgebra (level t) d) B)
    (hincl : level t ⊆ level (t + 1)) (P : B.Path (t + 1)) :
    schurMult (G.F (t + 1) le_rfl) P ≤ schurMult (G.F t (Nat.le_succ t)) P.trunc := by
  have hx : ((G.F t (Nat.le_succ t)).E P.trunc P.trunc).1 ∈ diagramAlgebra (level t) d :=
    ((G.F t (Nat.le_succ t)).E P.trunc P.trunc).2
  have hmono : diagramAlgebra (level t) d ≤ diagramAlgebra (level (t + 1)) d :=
    Algebra.adjoin_mono (Set.image_mono hincl)
  have hx' := hmono hx
  have hrepX : ∀ R' : B.Path (t + 1),
      (G.F (t + 1) le_rfl).rep ⟨((G.F t (Nat.le_succ t)).E P.trunc P.trunc).1, hx'⟩ P R' =
        if P = R' then 1 else 0 := by
    intro R'
    by_cases hl : P.last = R'.last
    · by_cases htr : P.trunc.last = R'.trunc.last
      · rw [(G.adapted t le_rfl _ hx hx' P R' hl).1 htr]
        have e : (⟨((G.F t (Nat.le_succ t)).E P.trunc P.trunc).1, hx⟩ : diagramAlgebra (level t) d)
            = (G.F t (Nat.le_succ t)).E P.trunc P.trunc := rfl
        rw [e, (G.F t (Nat.le_succ t)).rep_E rfl, Matrix.single_apply]
        by_cases h : P = R'
        · subst h; simp
        · rw [if_neg h, if_neg]
          rintro ⟨_, h2⟩
          exact h (path_ext_trunc P R' h2 hl)
      · rw [(G.adapted t le_rfl _ hx hx' P R' hl).2 htr, if_neg]
        rintro rfl
        exact htr rfl
    · have hlab : (G.F (t + 1) le_rfl).lab P ≠ (G.F (t + 1) le_rfl).lab R' := by
        intro h
        apply hl
        have := congrArg Subtype.val h
        rwa [G.lab_eq, G.lab_eq] at this
      rw [(G.F (t + 1) le_rfl).rep_block _ P R' hlab, if_neg]
      rintro rfl
      exact hl rfl
  have hprod : (G.F (t + 1) le_rfl).E P P *
      ⟨((G.F t (Nat.le_succ t)).E P.trunc P.trunc).1, hx'⟩ = (G.F (t + 1) le_rfl).E P P := by
    apply (G.F (t + 1) le_rfl).rep_injective
    rw [map_mul, (G.F (t + 1) le_rfl).rep_E rfl]
    ext R R'
    rw [Matrix.mul_apply, Finset.sum_eq_single P]
    · rw [hrepX, Matrix.single_apply, Matrix.single_apply]
      by_cases hR : P = R
      · subst hR; by_cases h : P = R' <;> simp [h]
      · simp [hR]
    · intro k _ hk
      rw [Matrix.single_apply, if_neg, zero_mul]
      rintro ⟨_, h⟩
      exact hk h.symm
    · simp
  unfold schurMult
  have e1 : ((G.F (t + 1) le_rfl).E P P).1 =
      ((G.F (t + 1) le_rfl).E P P).1 * ((G.F t (Nat.le_succ t)).E P.trunc P.trunc).1 := by
    conv_lhs => rw [← hprod]
    rfl
  rw [e1, schur_mul_adjoin (level (t + 1)) _ ((G.F (t + 1) le_rfl).E P P).2]
  exact Matrix.rank_mul_le_right _ _

end PartJ

end C423

namespace C423

open SemisimpleQFT FoxmanQFT

variable {n : ℕ}

section PartK

lemma succ_partition (n t : ℕ) (σ : Shape n) (h : (partitionBratteli n).vert t σ) :
    ∃ ν, (partitionBratteli n).vert (t + 1) ν ∧ (partitionBratteli n).edge t σ ν := by
  refine ⟨σ, ?_, ?_⟩
  · show σ.size ≤ (t + 1) / 2
    have : σ.size ≤ t / 2 := h
    omega
  · show (if t % 2 = 0 then (σ = σ ∨ AddBox σ σ) else (σ = σ ∨ AddBox σ σ))
    split_ifs <;> exact Or.inl rfl

lemma addBox0 {N : ℕ} (σ : Shape N) (h : σ.size < N) : ∃ ν : Shape N, AddBox σ ν := by
  have hN : 0 < N := by omega
  have h0 : ((σ.1 ⟨0, hN⟩ : Fin (N + 1)) : ℕ) ≤ σ.size := by
    unfold Shape.size
    exact Finset.single_le_sum (f := fun i => ((σ.1 i : Fin (N + 1)) : ℕ))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  let f : Fin N → Fin (N + 1) := fun i =>
    if i = ⟨0, hN⟩ then ⟨((σ.1 ⟨0, hN⟩ : Fin (N + 1)) : ℕ) + 1, by omega⟩ else σ.1 i
  have hf : ∀ i j : Fin N, i ≤ j → f j ≤ f i := by
    intro i j hij
    by_cases hj : j = ⟨0, hN⟩
    · have hi : i = ⟨0, hN⟩ := by
        apply Fin.ext
        have h1 := Fin.le_def.mp hij
        rw [hj] at h1
        simp at h1
        simpa using h1
      rw [hi, hj]
    · by_cases hi : i = ⟨0, hN⟩
      · have hle := σ.2 ⟨0, hN⟩ j (by rw [Fin.le_def]; simp)
        simp only [f, hj, hi, if_true, if_false]
        rw [Fin.le_def] at hle ⊢
        simp only
        omega
      · simp only [f, hj, hi, if_false]
        exact σ.2 i j hij
  refine ⟨⟨f, hf⟩, fun i => ?_, ?_⟩
  · show σ.1 i ≤ f i
    simp only [f]
    split_ifs with hi
    · subst hi; rw [Fin.le_def]; simp
    · exact le_rfl
  · unfold Shape.size
    show ∑ i : Fin N, ((f i : Fin (N + 1)) : ℕ) = ∑ i : Fin N, ((σ.1 i : Fin (N + 1)) : ℕ) + 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hN⟩ : Fin N)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hN⟩ : Fin N))]
    have hrest : ∑ x ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N), ((f x : Fin (N + 1)) : ℕ) =
        ∑ x ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N), ((σ.1 x : Fin (N + 1)) : ℕ) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [f, Finset.ne_of_mem_erase hx]
    rw [hrest]
    simp only [f, if_true]
    omega

lemma succ_brauer (n t : ℕ) (ht : t + 1 ≤ n) (σ : Shape n) (h : (brauerBratteli n).vert t σ) :
    ∃ ν, (brauerBratteli n).vert (t + 1) ν ∧ (brauerBratteli n).edge t σ ν := by
  have h' : σ.size ≤ t ∧ σ.size % 2 = t % 2 := h
  obtain ⟨ν, hν⟩ := addBox0 σ (by omega)
  refine ⟨ν, ?_, Or.inl hν⟩
  show ν.size ≤ t + 1 ∧ ν.size % 2 = (t + 1) % 2
  rw [hν.2]
  omega

lemma ws_step (r s t : ℕ) (hrs : r ≤ s) (ht : t + 1 ≤ r + s) :
    ((walledSizes r (t + 1)).1 = (walledSizes r t).1 + 1 ∧
        (walledSizes r (t + 1)).2 = (walledSizes r t).2 ∨
      (walledSizes r (t + 1)).1 = (walledSizes r t).1 ∧
        (walledSizes r (t + 1)).2 = (walledSizes r t).2 + 1) ∧
    (walledSizes r (t + 1)).1 ≤ r ∧ (walledSizes r (t + 1)).2 ≤ s := by
  unfold walledSizes
  by_cases h1 : t + 1 ≤ 2 * r
  · have h2 : t ≤ 2 * r := by omega
    rw [if_pos h1, if_pos h2]
    simp only
    rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
    · omega
    · omega
  · rw [if_neg h1]
    by_cases h2 : t ≤ 2 * r
    · rw [if_pos h2]
      simp only
      omega
    · rw [if_neg h2]
      simp only
      exact ⟨Or.inr ⟨trivial, by omega⟩, le_rfl, by omega⟩

lemma succ_walled (r s t : ℕ) (hrs : r ≤ s) (ht : t + 1 ≤ r + s)
    (σ : Shape (r + s) × Shape (r + s)) (h : (walledBratteli r (r + s)).vert t σ) :
    ∃ ν, (walledBratteli r (r + s)).vert (t + 1) ν ∧ (walledBratteli r (r + s)).edge t σ ν := by
  have h' : σ.1.size ≤ (walledSizes r t).1 ∧ σ.2.size ≤ (walledSizes r t).2 ∧
      (walledSizes r t).1 - σ.1.size = (walledSizes r t).2 - σ.2.size := h
  obtain ⟨hstep, ha, hb⟩ := ws_step r s t hrs ht
  rcases hstep with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · obtain ⟨ν1, hν1⟩ := addBox0 σ.1 (by omega)
    refine ⟨(ν1, σ.2), ?_, ?_⟩
    · show ν1.size ≤ (walledSizes r (t + 1)).1 ∧ σ.2.size ≤ (walledSizes r (t + 1)).2 ∧
        (walledSizes r (t + 1)).1 - ν1.size = (walledSizes r (t + 1)).2 - σ.2.size
      rw [hν1.2, e1, e2]
      omega
    · show (if (walledSizes r (t + 1)).1 = (walledSizes r t).1 + 1 then
        (AddBox σ.1 ν1 ∧ σ.2 = σ.2) ∨ (σ.1 = ν1 ∧ AddBox σ.2 σ.2) else
        (AddBox ν1 σ.1 ∧ σ.2 = σ.2) ∨ (σ.1 = ν1 ∧ AddBox σ.2 σ.2))
      rw [if_pos e1]
      exact Or.inl ⟨hν1, rfl⟩
  · obtain ⟨ν2, hν2⟩ := addBox0 σ.2 (by omega)
    refine ⟨(σ.1, ν2), ?_, ?_⟩
    · show σ.1.size ≤ (walledSizes r (t + 1)).1 ∧ ν2.size ≤ (walledSizes r (t + 1)).2 ∧
        (walledSizes r (t + 1)).1 - σ.1.size = (walledSizes r (t + 1)).2 - ν2.size
      rw [hν2.2, e1, e2]
      omega
    · show (if (walledSizes r (t + 1)).1 = (walledSizes r t).1 + 1 then
        (AddBox σ.1 σ.1 ∧ σ.2 = ν2) ∨ (σ.1 = σ.1 ∧ AddBox ν2 σ.2) else
        (AddBox σ.1 σ.1 ∧ σ.2 = ν2) ∨ (σ.1 = σ.1 ∧ AddBox σ.2 ν2))
      rw [if_neg (by omega)]
      exact Or.inr ⟨rfl, hν2⟩

lemma abs_sqrt_sub_one_le (x : ℝ) (hx : 0 ≤ x) : |Real.sqrt x - 1| ≤ |x - 1| := by
  have hs := Real.sqrt_nonneg x
  have hsq := Real.sq_sqrt hx
  have e : x - 1 = (Real.sqrt x - 1) * (Real.sqrt x + 1) := by nlinarith [hsq]
  rw [e, abs_mul, abs_of_pos (by linarith : 0 < Real.sqrt x + 1)]
  have := abs_nonneg (Real.sqrt x - 1)
  nlinarith

variable {V : Type} {B : Bratteli V}

theorem E6_general [Finite V] {level : ℕ → Set (Diagram n)} {d m t : ℕ}
    (hm : t + 1 = m) (htm : t ≤ m)
    (G : GTSystem m (fun t => diagramAlgebra (level t) d) B)
    (hgt : Good (level m)) (hgl : Good (level t)) (hincl : level t ⊆ level m)
    (hsucc : ∀ σ, B.vert t σ → ∃ ν, B.vert (t + 1) ν ∧ B.edge t σ ν)
    (htop : IsOrthogonalForm (S := level m) (d := d) (G.F m le_rfl))
    (hd : 0 < d) (hε : (Nat.card (level m) : ℝ) / Real.sqrt d ≤ 1 / 2)
    (p : (G.F m le_rfl).Idx) (q : (G.F t htm).Idx) (hrow : restrict p.row t htm = q.row) :
    |(diagBasis (level m) d).norm ((G.F m le_rfl).EI p) ^ 2 /
        (diagBasis (level t) d).norm ((G.F t htm).EI q) ^ 2 -
      (schurMult (G.F m le_rfl) p.row : ℝ) / schurMult (G.F t htm) q.row| ≤
        6 * ((Nat.card (level m) : ℝ) / Real.sqrt d) ∧
    |(diagBasis (level m) d).norm ((G.F m le_rfl).EI p) /
        (diagBasis (level t) d).norm ((G.F t htm).EI q) -
      Real.sqrt ((schurMult (G.F m le_rfl) p.row : ℝ) / schurMult (G.F t htm) q.row)| ≤
        6 * ((Nat.card (level m) : ℝ) / Real.sqrt d) := by
  subst hm
  rw [restrict_eq_trunc] at hrow
  have hHt : Hyp n d (level (t + 1)) := hyp_pos hd
  have hHl : Hyp n d (level t) := hyp_pos hd
  have hFt : HypF (G.F (t + 1) le_rfl) := hypF_of _ hgt.op_mem htop
  have hFl : HypF (G.F t htm) := hypF_of _ hgl.op_mem (orth_down G hincl hsucc htop)
  have hcard : (Nat.card (level t) : ℝ) ≤ Nat.card (level (t + 1)) := by
    exact_mod_cast Nat.card_mono (Set.toFinite _) hincl
  have hsqd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hεl : (Nat.card (level t) : ℝ) / Real.sqrt d ≤
      (Nat.card (level (t + 1)) : ℝ) / Real.sqrt d :=
    div_le_div_of_nonneg_right hcard hsqd.le
  obtain ⟨hma, hka, hka1⟩ :=
    kappa_facts (G.F (t + 1) le_rfl) hHt hFt hgt.one_mem hgt.comp_mem hd hε p
  obtain ⟨hmb, hkb, hkb1⟩ :=
    kappa_facts (G.F t htm) hHl hFl hgl.one_mem hgl.comp_mem hd (hεl.trans hε) q
  have hle : schurMult (G.F (t + 1) le_rfl) p.row ≤ schurMult (G.F t htm) q.row := by
    rw [← hrow]; exact mult_le G hincl p.row
  set ε := (Nat.card (level (t + 1)) : ℝ) / Real.sqrt d with hεdef
  set εl := (Nat.card (level t) : ℝ) / Real.sqrt d with hεldef
  set a := (diagBasis (level (t + 1)) d).norm ((G.F (t + 1) le_rfl).EI p) with hadef
  set b := (diagBasis (level t) d).norm ((G.F t htm).EI q) with hbdef
  set ma : ℝ := (schurMult (G.F (t + 1) le_rfl) p.row : ℝ) with hmadef
  set mb : ℝ := (schurMult (G.F t htm) q.row : ℝ) with hmbdef
  have hmaR : 0 < ma := by rw [hmadef]; exact_mod_cast hma
  have hmbR : 0 < mb := by rw [hmbdef]; exact_mod_cast hmb
  have hleR : ma ≤ mb := by rw [hmadef, hmbdef]; exact_mod_cast hle
  have hD : (0 : ℝ) < (d : ℝ) ^ n := pow_pos (by exact_mod_cast hd) n
  set ka := (d : ℝ) ^ n * a ^ 2 / ma with hkadef
  set kb := (d : ℝ) ^ n * b ^ 2 / mb with hkbdef
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0' : 0 ≤ b := Real.sqrt_nonneg _
  have hb0 : 0 < b := by
    rcases hb0'.lt_or_eq with h | h
    · exact h
    · exfalso
      have : kb = 0 := by rw [hkbdef, ← h]; simp
      linarith
  have hkb0 : 0 < kb := by linarith
  have hx1 : |ka / kb - 1| ≤ 6 * ε := by
    rw [show ka / kb - 1 = (ka - kb) / kb by field_simp, abs_div, abs_of_pos hkb0,
      div_le_iff₀ hkb0]
    have htri : |ka - kb| ≤ |ka - 1| + |kb - 1| := by
      calc |ka - kb| = |(ka - 1) - (kb - 1)| := by ring_nf
        _ ≤ |ka - 1| + |kb - 1| := abs_sub _ _
    have hε0 : 0 ≤ ε := by positivity
    nlinarith
  have hab2 : a ^ 2 / b ^ 2 = (ka / kb) * (ma / mb) := by
    rw [hkadef, hkbdef]
    field_simp
  have hrr0 : 0 ≤ ma / mb := by positivity
  have hrr1 : ma / mb ≤ 1 := by rw [div_le_one hmbR]; exact hleR
  have hx0 : 0 ≤ ka / kb := by positivity
  constructor
  · rw [hab2]
    calc |ka / kb * (ma / mb) - ma / mb| = (ma / mb) * |ka / kb - 1| := by
          rw [show ka / kb * (ma / mb) - ma / mb = (ma / mb) * (ka / kb - 1) by ring, abs_mul,
            abs_of_nonneg hrr0]
      _ ≤ 1 * |ka / kb - 1| := by gcongr
      _ ≤ 6 * ε := by linarith
  · have hab : a / b = Real.sqrt (ka / kb) * Real.sqrt (ma / mb) := by
      rw [← Real.sqrt_mul hx0, ← hab2, ← div_pow, Real.sqrt_sq (div_nonneg ha0 hb0.le)]
    rw [hab]
    have hs1 : Real.sqrt (ma / mb) ≤ 1 := Real.sqrt_le_one.mpr hrr1
    have hs0 : 0 ≤ Real.sqrt (ma / mb) := Real.sqrt_nonneg _
    calc |Real.sqrt (ka / kb) * Real.sqrt (ma / mb) - Real.sqrt (ma / mb)|
        = Real.sqrt (ma / mb) * |Real.sqrt (ka / kb) - 1| := by
          rw [show Real.sqrt (ka / kb) * Real.sqrt (ma / mb) - Real.sqrt (ma / mb) =
            Real.sqrt (ma / mb) * (Real.sqrt (ka / kb) - 1) by ring, abs_mul, abs_of_nonneg hs0]
      _ ≤ 1 * |Real.sqrt (ka / kb) - 1| := by gcongr
      _ ≤ |ka / kb - 1| := by rw [one_mul]; exact abs_sqrt_sub_one_le _ hx0
      _ ≤ 6 * ε := hx1

end PartK

end C423

open FoxmanQFT
open SemisimpleQFT

theorem solution :
    ∃ C : ℝ,
      (∀ (n d : ℕ), 1 ≤ n → 2 * n < d + 2 →
        (Nat.card (partitionLevel n (2 * n)) : ℝ) / Real.sqrt d ≤ 1 / 2 →
        ∀ G : ChainGT (2 * n) (partitionLevel n) d (partitionBratteli n), IsPaperBasisPartition G →
        ∀ (p : (G.F (2 * n) le_rfl).Idx) (q : (G.F (2 * n - 1) (by omega)).Idx),
          restrict p.row (2 * n - 1) (by omega) = q.row →
          restrict p.col (2 * n - 1) (by omega) = q.col →
          let a := (diagBasis (partitionLevel n (2 * n)) d).norm ((G.F (2 * n) le_rfl).EI p)
          let b := (diagBasis (partitionLevel n (2 * n - 1)) d).norm
            ((G.F (2 * n - 1) (by omega)).EI q)
          let rr := (schurMult (G.F (2 * n) le_rfl) p.row : ℝ) /
            schurMult (G.F (2 * n - 1) (by omega)) q.row
          let δ := (Nat.card (partitionLevel n (2 * n)) : ℝ) / Real.sqrt d
          |a ^ 2 / b ^ 2 - rr| ≤ C * δ ∧ |a / b - Real.sqrt rr| ≤ C * δ) ∧
      (∀ (n d : ℕ), 1 ≤ n → 2 * n < d + 2 →
        (Nat.card (partitionLevel n (2 * n - 1)) : ℝ) / Real.sqrt d ≤ 1 / 2 →
        ∀ G : ChainGT (2 * n - 1) (partitionLevel n) d (partitionBratteli n),
          IsPaperBasisPartition G →
        ∀ (p : (G.F (2 * n - 1) le_rfl).Idx) (q : (G.F (2 * n - 2) (by omega)).Idx),
          restrict p.row (2 * n - 2) (by omega) = q.row →
          restrict p.col (2 * n - 2) (by omega) = q.col →
          let a := (diagBasis (partitionLevel n (2 * n - 1)) d).norm
            ((G.F (2 * n - 1) le_rfl).EI p)
          let b := (diagBasis (partitionLevel n (2 * n - 2)) d).norm
            ((G.F (2 * n - 2) (by omega)).EI q)
          let rr := (schurMult (G.F (2 * n - 1) le_rfl) p.row : ℝ) /
            schurMult (G.F (2 * n - 2) (by omega)) q.row
          let δ := (Nat.card (partitionLevel n (2 * n - 1)) : ℝ) / Real.sqrt d
          |a ^ 2 / b ^ 2 - rr| ≤ C * δ ∧ |a / b - Real.sqrt rr| ≤ C * δ) ∧
      (∀ (n d : ℕ), 1 ≤ n → n < d → (Nat.card (brauerLevel n n) : ℝ) / Real.sqrt d ≤ 1 / 2 →
        ∀ G : ChainGT n (brauerLevel n) d (brauerBratteli n), IsPaperBasisBrauer G →
        ∀ (p : (G.F n le_rfl).Idx) (q : (G.F (n - 1) (by omega)).Idx),
          restrict p.row (n - 1) (by omega) = q.row → restrict p.col (n - 1) (by omega) = q.col →
          let a := (diagBasis (brauerLevel n n) d).norm ((G.F n le_rfl).EI p)
          let b := (diagBasis (brauerLevel n (n - 1)) d).norm ((G.F (n - 1) (by omega)).EI q)
          let rr := (schurMult (G.F n le_rfl) p.row : ℝ) / schurMult (G.F (n - 1) (by omega)) q.row
          let δ := (Nat.card (brauerLevel n n) : ℝ) / Real.sqrt d
          |a ^ 2 / b ^ 2 - rr| ≤ C * δ ∧ |a / b - Real.sqrt rr| ≤ C * δ) ∧
      (∀ (r s d : ℕ), r ≤ s → 1 ≤ r + s → r + s < d + 2 → 0 < d →
        (Nat.card (walledLevel r (r + s) (r + s)) : ℝ) / Real.sqrt d ≤ 1 / 2 →
        ∀ G : ChainGT (r + s) (walledLevel r (r + s)) d (walledBratteli r (r + s)),
          IsWalledOrthoBasis G →
        ∀ (p : (G.F (r + s) le_rfl).Idx) (q : (G.F (r + s - 1) (by omega)).Idx),
          restrict p.row (r + s - 1) (by omega) = q.row →
          restrict p.col (r + s - 1) (by omega) = q.col →
          let a := (diagBasis (walledLevel r (r + s) (r + s)) d).norm ((G.F (r + s) le_rfl).EI p)
          let b := (diagBasis (walledLevel r (r + s) (r + s - 1)) d).norm
            ((G.F (r + s - 1) (by omega)).EI q)
          let rr := (schurMult (G.F (r + s) le_rfl) p.row : ℝ) /
            schurMult (G.F (r + s - 1) (by omega)) q.row
          let δ := (Nat.card (walledLevel r (r + s) (r + s)) : ℝ) / Real.sqrt d
          |a ^ 2 / b ^ 2 - rr| ≤ C * δ ∧ |a / b - Real.sqrt rr| ≤ C * δ) := by
  refine ⟨6, ?_, ?_, ?_, ?_⟩
  · intro n d hn hd hε G hG p q hrow _
    exact C423.E6_general (by omega) _ G (C423.good_partition _) (C423.good_partition _)
      (C423.incl_partition1 hn) (fun σ hσ => C423.succ_partition n _ σ hσ) hG.1 (by omega) hε
      p q hrow
  · intro n d hn hd hε G hG p q hrow _
    exact C423.E6_general (by omega) _ G (C423.good_partition _) (C423.good_partition _)
      (C423.incl_partition2 hn) (fun σ hσ => C423.succ_partition n _ σ hσ) hG.1 (by omega) hε
      p q hrow
  · intro n d hn hd hε G hG p q hrow _
    exact C423.E6_general (by omega) _ G (C423.good_brauer _) (C423.good_brauer _)
      C423.incl_brauer (fun σ hσ => C423.succ_brauer n _ (by omega) σ hσ) hG.1 (by omega) hε
      p q hrow
  · intro r s d hrs hrs1 hd hd0 hε G hG p q hrow _
    exact C423.E6_general (by omega) _ G (C423.good_walled _ _) (C423.good_walled _ _)
      (C423.incl_walled r s hrs) (fun σ hσ => C423.succ_walled r s _ hrs (by omega) σ hσ) hG.1
      hd0 hε p q hrow
