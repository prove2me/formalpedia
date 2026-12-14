-- Prove2me | solution 1 for LocalLindbladLearn.eq_22
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T05:43:43.432303+00:00
-- url     : https://prove2.me/submissions/b792d50e-cf48-40a6-bd33-0f76feda0771

import Mathlib
import Definitions.hex_83.hex_b0.Def_LindbladTolerant_Testing_PauliLib
import Definitions.hex_67.hex_13.Def_LocalLindbladLearn_ChiMatrix
import Definitions.hex_dc.hex_ef.Def_LocalLindbladLearn_PTM
set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal
open LindbladTolerant.Testing ArbLindbladLearn
open LocalLindbladLearn
noncomputable section

namespace LocalPauliRecovery

variable {n : ℕ}

open LindbladTolerant.Testing.PL

def overlap (a : Pauli n) (X : Op (Qubits n)) : ℂ :=
  (∑ i, ∑ j, star (pauliMatrix a i j) * X i j) / (2 : ℂ)^n

lemma overlap_pauli (a b : Pauli n) :
    overlap a (pauliMatrix b) = if a = b then 1 else 0 := by
  unfold overlap
  have h (i j : Qubits n) : star (pauliMatrix a i j) = pauliMatrix a j i :=
    (pauliMatrix_isHermitian a).apply j i
  simp_rw [h]
  rw [Finset.sum_comm]
  change (pauliMatrix a * pauliMatrix b).trace / _ = _
  rw [trace_pauli_mul]
  split <;> simp

lemma overlap_one (a : Pauli n) :
    overlap a 1 = if a = 0 then 1 else 0 := by
  rw [← pauliMatrix_zero, overlap_pauli]

lemma chi_lr (a b : Pauli n) (A B : Op (Qubits n)) :
    chiCoeff (leftRight A B) a b = overlap a A * overlap b B := by
  unfold chiCoeff
  rw [mul_comm (overlap a A) (overlap b B)]
  unfold overlap
  rw [div_mul_div_comm, pow_two]
  congr 1
  simp only [Fintype.sum_prod_type, leftRight, star_mul', Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro j _
  ring

def project (a b : Pauli n) : Super (Qubits n) (Qubits n) →ₗ[ℂ] ℂ where
  toFun X := chiCoeff X a b
  map_add' X Y := by
    simp only [chiCoeff, Matrix.add_apply, mul_add, Finset.sum_add_distrib, add_div]
  map_smul' r X := by
    simp only [chiCoeff, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul,
      ← mul_div_assoc, Finset.mul_sum]
    simp only [mul_left_comm]

lemma project_lr (a b : Pauli n) (A B : Op (Qubits n)) :
    project a b (leftRight A B) = overlap a A * overlap b B := chi_lr a b A B

end LocalPauliRecovery

namespace LocalPauliRecovery

open LindbladTolerant.Testing.PL

variable {n : ℕ}

def synth : Matrix (Pauli n) (Pauli n) ℂ →ₗ[ℂ] Super (Qubits n) (Qubits n) where
  toFun M := ∑ i, ∑ j, M i j • leftRight (pauliMatrix i) (pauliMatrix j)
  map_add' M N := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r M := by simp only [Matrix.smul_apply, RingHom.id_apply, smul_eq_mul, mul_smul,
    Finset.smul_sum]

lemma project_synth (M : Matrix (Pauli n) (Pauli n) ℂ) (a b : Pauli n) :
    project a b (synth M) = M a b := by
  change project a b (∑ i, ∑ j, M i j • leftRight (pauliMatrix i) (pauliMatrix j)) = _
  simp only [map_sum, map_smul, project_lr, overlap_pauli, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
  · intro i _ hi
    simp [Ne.symm hi]

lemma synth_surj : Function.Surjective (synth (n := n)) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
  · intro M N h
    ext a b : 1
    rw [← project_synth M, ← project_synth N, h]
  · simp [Super, Module.finrank_matrix, Pauli, Qubits, ← mul_pow]

def letter (a b : Fin 4) := ofBits (zBit a + zBit b) (xBit a + xBit b)

lemma xor_mulLabel (a b : Pauli n) :
    pxor a b = fun i => mulLabel (a i) (b i) := by
  have hl : ∀ a b : Fin 4, letter a b = mulLabel a b := by decide
  exact funext fun i => hl (a i) (b i)

lemma xor_cancel (a b : Pauli n) : pxor a (pxor a b) = b := by
  have hl : ∀ a b : Fin 4, letter a (letter a b) = b := by decide
  exact funext fun i => hl (a i) (b i)

lemma xor_comm (a b : Pauli n) : pxor a b = pxor b a := by
  funext i
  unfold pxor
  rw [add_comm (zBit (a i)), add_comm (xBit (a i))]

lemma phase (a b : Pauli n) : xi a b = ∏ i, mulPhase (a i) (b i) := by
  unfold xi
  rw [pauliMatrix_mul a b, ← xor_mulLabel, Matrix.mul_smul, Matrix.trace_smul,
    trace_pauli_mul, if_pos rfl, smul_eq_mul, mul_div_cancel_right₀ _ (by simp)]

lemma phase_norm (a b : Pauli n) : ‖xi a b‖ = 1 := by
  rw [phase, norm_prod]
  apply Finset.prod_eq_one
  intro i _
  unfold mulPhase
  split_ifs <;> simp

lemma phase_ne (a b : Pauli n) : xi a b ≠ 0 := by
  have h := phase_norm a b
  intro he
  simp [he] at h

lemma pauli_mul (a b : Pauli n) :
    pauliMatrix a * pauliMatrix b = xi a b • pauliMatrix (pxor a b) := by
  rw [pauliMatrix_mul, phase, xor_mulLabel]

def sp (a b : Fin 4) : ZMod 2 := zBit a * xBit b + xBit a * zBit b

lemma sign_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  revert a b
  decide

lemma sign_prod (a w : Pauli n) : sgn (symp a w) = ∏ i, sgn (sp (a i) (w i)) := by
  unfold symp
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp [sgn]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, sign_add, ih]; rfl

lemma phase_swap (a b : Pauli n) :
    xi a b = (sgn (symp a b) : ℂ) * xi b a := by
  rw [phase, phase, sign_prod, Int.cast_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have h (p q : Fin 4) : mulPhase p q = (sgn (sp p q) : ℂ) * mulPhase q p := by
    fin_cases p <;> fin_cases q <;> simp (config := {decide := true}) [mulPhase, sgn]
  exact h _ _

lemma commute (a w : Pauli n) :
    pauliMatrix a * pauliMatrix w = (sgn (symp a w) : ℂ) • (pauliMatrix w * pauliMatrix a) := by
  rw [pauli_mul, pauli_mul w a, phase_swap a w, xor_comm a w, mul_smul]

lemma mem_local (S : Finset (Fin n)) (a : Pauli n) :
    support a ⊆ S ↔ ∀ i, i ∈ S ∨ a i = 0 := by
  simp only [support, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  grind

lemma char_orthogonal (S : Finset (Fin n)) (a b : Pauli n) :
    ∑ w ∈ localLabels S, sgn (symp a w) * sgn (symp b w) =
      if restrict a S = restrict b S then (4 : ℤ) ^ S.card else 0 := by
  let f (i : Fin n) (j : Fin 4) :=
    if i ∈ S ∨ j = 0 then sgn (sp (a i) j) * sgn (sp (b i) j) else 0
  have hf (i : Fin n) :
      ∑ j, f i j = if restrict a S i = restrict b S i then (if i ∈ S then 4 else 1) else 0 := by
    by_cases hi : i ∈ S
    · simp only [f, restrict, hi, true_or, if_true]
      have h : ∀ p q : Fin 4, ∑ j : Fin 4, sgn (sp p j) * sgn (sp q j) =
          if p = q then 4 else 0 := by decide
      exact h _ _
    · simp [f, hi, restrict, sp, sgn, xBit, zBit]
  calc
    _ = ∑ w : Pauli n, ∏ i, f i (w i) := by
      rw [localLabels, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro w _
      simp only [mem_local, f, Finset.prod_ite_zero, Finset.mem_univ, forall_const,
        sign_prod, Finset.prod_mul_distrib]
    _ = ∏ i, ∑ j, f i j := (Fintype.prod_sum (κ := fun _ : Fin n => Fin 4) f).symm
    _ = _ := by
      simp only [hf, Finset.prod_ite_zero, Finset.mem_univ, forall_const, ← funext_iff,
        Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

lemma restrict_of_local {S : Finset (Fin n)} {a : Pauli n} (ha : support a ⊆ S) :
    restrict a S = a := by
  funext i
  unfold restrict
  rcases (mem_local S a).mp ha i with hi | hi
  · simp [hi]
  · simp [hi]

lemma hadamard (S : Finset (Fin n)) :
    (hadamardS S)ᵀ * hadamardS S = ((4 : ℤ) ^ S.card) • 1 := by
  ext a b : 1
  have h := char_orthogonal S a.val b.val
  rw [Finset.sum_subtype (localLabels S) (p := fun p => support p ⊆ S)
    (by simp [localLabels]), restrict_of_local a.property, restrict_of_local b.property] at h
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, if_congr Subtype.ext_iff rfl rfl]
  exact h

lemma restrict_phase {S : Finset (Fin n)} {u a b : Pauli n}
    (hu : support u ⊆ S) (h : restrict a S = b) :
    xi a (pxor a u) = xi b (pxor b u) := by
  subst b
  rw [phase, phase]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · simp [pxor, restrict, hi]
  · have hui := ((mem_local S u).mp hu i).resolve_left hi
    have h₀ : ∀ p : Fin 4, letter p 0 = p := by decide
    change mulPhase (a i) (letter (a i) (u i)) =
      mulPhase (restrict a S i) (letter (restrict a S i) (u i))
    rw [hui, h₀, h₀, mulPhase_self, mulPhase_self]

def act (X : Op (Qubits n)) : Super (Qubits n) (Qubits n) →ₗ[ℂ] Op (Qubits n) where
  toFun g := applySuper g X
  map_add' g h := by
    ext i j : 1
    simp only [applySuper, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r g := by
    ext i j : 1
    simp only [applySuper, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum, mul_assoc]

lemma act_lr (A B X : Op (Qubits n)) : act X (leftRight A B) = A * X * B := by
  change applySuper _ _ = _
  ext i j : 1
  simp only [applySuper, leftRight, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_right_comm]

lemma ptm_lr (w u a b : Pauli n) :
    ptmC (leftRight (pauliMatrix a) (pauliMatrix b)) (pxor w u) w =
      if b = pxor a u then xi (pxor w u) w * xi a b * (sgn (symp a w) : ℂ) else 0 := by
  change (pauliMatrix (pxor w u) * act (pauliMatrix w) _).trace / _ = _
  rw [act_lr, commute a w, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.mul_assoc (pauliMatrix w), ← Matrix.mul_assoc,
    pauli_mul (pxor w u) w, xor_comm (pxor w u) w, xor_cancel, pauli_mul a b,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, trace_pauli_mul]
  have h : u = pxor a b ↔ b = pxor a u := by
    constructor
    · rintro rfl
      rw [xor_cancel]
    · rintro rfl
      rw [xor_cancel]
  rw [if_congr h rfl rfl]
  split
  · field_simp
  · simp

lemma ptm_synth (M : Matrix (Pauli n) (Pauli n) ℂ) (u w : Pauli n) :
    (xi (pxor w u) w)⁻¹ * ptmC (synth M) (pxor w u) w =
      ∑ a, M a (pxor a u) * xi a (pxor a u) * (sgn (symp a w) : ℂ) := by
  have h : ptmC (synth M) (pxor w u) w =
      ∑ i, ∑ j, M i j * ptmC (leftRight (pauliMatrix i) (pauliMatrix j)) (pxor w u) w := by
    change (pauliMatrix (pxor w u) *
      act (pauliMatrix w) (∑ i, ∑ j, M i j • leftRight (pauliMatrix i) (pauliMatrix j))).trace /
      _ = _
    simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Finset.sum_div]
    simp only [ptmC, ← mul_div_assoc]
    rfl
  rw [h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [ptm_lr, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  field_simp [phase_ne]

lemma inversion (Φ : Super (Qubits n) (Qubits n)) (S : Finset (Fin n)) (u b : Pauli n)
    (hu : support u ⊆ S) (hb : support b ⊆ S) :
    localExtSum (chiCoeff Φ) S u b = eq22Inv (ptmC Φ) S u b := by
  obtain ⟨M, rfl⟩ := synth_surj Φ
  have hm (a c : Pauli n) : chiCoeff (synth M) a c = M a c := project_synth M a c
  unfold localExtSum eq22Inv
  simp_rw [hm, ptm_synth, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  have h := congrArg (fun z : ℤ => (z : ℂ)) (char_orthogonal S a b)
  simp only [Int.cast_sum, Int.cast_mul, apply_ite (fun z : ℤ => (z : ℂ)),
    Int.cast_pow, Int.cast_ofNat, Int.cast_zero, restrict_of_local hb] at h
  simp_rw [mul_assoc (M a (pxor a u) * xi a (pxor a u)), ← Finset.mul_sum]
  rw [h]
  by_cases he : restrict a S = b
  · rw [if_pos he, if_pos he, restrict_phase hu he]
    field_simp [phase_ne]
  · rw [if_neg he, if_neg he, mul_zero, mul_zero]

end LocalPauliRecovery

theorem solution {n : ℕ} (Φ : Super (Qubits n) (Qubits n)) :
    (∀ (S : Finset (Fin n)) (u b : Pauli n), support u ⊆ S → support b ⊆ S →
        localExtSum (chiCoeff Φ) S u b = eq22Inv (ptmC Φ) S u b) ∧
      ∀ S : Finset (Fin n), (hadamardS S)ᵀ * hadamardS S = ((4 : ℤ) ^ S.card) • 1 := by
  exact ⟨LocalPauliRecovery.inversion Φ, LocalPauliRecovery.hadamard⟩
