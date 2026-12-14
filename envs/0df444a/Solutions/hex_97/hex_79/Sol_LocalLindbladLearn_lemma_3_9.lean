-- Prove2me | solution 1 for LocalLindbladLearn.lemma_3_9
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T05:47:20.519984+00:00
-- url     : https://prove2.me/submissions/bd3ed558-17a8-42e7-91a6-71bb2eddf6d5

import Mathlib
import Definitions.hex_b0.hex_4e.Def_LocalLindbladLearn_Recovery
import Definitions.hex_8d.hex_70.Def_ArbLindbladLearn_IsLindbladCoeffs
import Definitions.hex_6d.hex_8b.Def_ArbLindbladLearn_Supplement_IsKLocal
import Definitions.hex_83.hex_b0.Def_LindbladTolerant_Testing_PauliLib
import Definitions.hex_67.hex_13.Def_LocalLindbladLearn_ChiMatrix
import Definitions.hex_dc.hex_ef.Def_LocalLindbladLearn_PTM
set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal
open LindbladTolerant.Testing ArbLindbladLearn ArbLindbladLearn.Supplement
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

namespace LocalPauliRecovery
variable {n : ℕ}
lemma dissipative (c : Coeffs n) (a b : Pauli n) (ha : a ≠ 0) (hb : b ≠ 0) :
    chiCoeff (gen c) a b = c.γ a b := by
  change project a b (gen c) = _
  simp only [gen, map_add, map_sum, map_smul, map_sub, project_lr,
    overlap_pauli, overlap_one, if_neg ha, if_neg hb, smul_eq_mul,
    mul_zero, zero_mul, sub_zero, add_zero, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single_of_mem a (by simp [ha])]
  · rw [Finset.sum_eq_single_of_mem b (by simp [hb])]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
  · intro i _ hi
    simp [Ne.symm hi]

end LocalPauliRecovery


namespace LocalPauliRecovery
open LindbladTolerant.Testing.PL
variable {n k : ℕ}

lemma gen_hermitian (c : Coeffs n) (hc : IsLindbladCoeffs c) (X : Op (Qubits n))
    (hX : X.IsHermitian) : (act X (gen c)).IsHermitian := by
  unfold Matrix.IsHermitian
  simp only [gen, map_add, map_sum, map_smul, map_sub, act_lr,
    Matrix.conjTranspose_add, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.mul_one, Matrix.one_mul, hX.eq, (pauliMatrix_isHermitian _).eq]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro a _
    simp
    module
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    have h : star (c.γ b a) = c.γ a b :=
      hc.1.apply ⟨a, (Finset.mem_filter.mp ha).2⟩ ⟨b, (Finset.mem_filter.mp hb).2⟩
    rw [h]
    simp only [star_div₀, star_one, star_ofNat, Matrix.mul_assoc, add_comm]

lemma ptm_real (c : Coeffs n) (hc : IsLindbladCoeffs c) (v w : Pauli n) :
    (ptmL c v w : ℂ) = ptmC (gen c) v w := by
  unfold ptmL ptmC
  rw [← Complex.conj_eq_iff_re]
  have h : (applySuper (gen c) (pauliMatrix w)).IsHermitian :=
    gen_hermitian c hc _ (pauliMatrix_isHermitian w)
  rw [map_div₀, map_pow, map_ofNat]
  congr 1
  change star _ = _
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, h.eq,
    (pauliMatrix_isHermitian v).eq, Matrix.trace_mul_comm]

lemma xor_supp (a b : Pauli n) :
    support (pxor a b) ⊆ pairSupport a b := by
  rw [xor_mulLabel]
  exact support_mulLabel_subset a b

lemma inv_stable (c : Coeffs n) (hc : IsLindbladCoeffs c) (η : ℝ) (L : Pauli n → Pauli n → ℝ)
    (hL : ∀ p ∈ Tk n k, |L p.1 p.2 - ptmL c p.1 p.2| ≤ η)
    (S : Finset (Fin n)) (hS : S.card ≤ k) (u b : Pauli n)
    (hu : support u ⊆ S) (hb : support b ⊆ S) :
    ‖eq22Inv (fun v w => (L v w : ℂ)) S u b - localExtSum (chiCoeff (gen c)) S u b‖ ≤ η := by
  rw [inversion _ S u b hu hb, eq22Inv, eq22Inv, ← mul_sub, norm_mul,
    norm_div, norm_one, norm_mul, phase_norm, norm_pow, Complex.norm_ofNat, one_mul,
    ← Finset.sum_sub_distrib, one_div, inv_mul_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  have hcard : (localLabels S).card = 4 ^ S.card := card_support_subset S
  calc
    _ ≤ ∑ _ ∈ localLabels S, η := by
      apply Finset.sum_le_sum
      intro w hw
      have hw' := (Finset.mem_filter.mp hw).2
      have hpair : pairSupport (pxor w u) w ⊆ S :=
        Finset.union_subset ((xor_supp w u).trans (Finset.union_subset hw' hu)) hw'
      have h := hL (pxor w u, w)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.card_le_card hpair).trans hS⟩)
      have hsign : ‖(sgn (symp b w) : ℂ)‖ = 1 := by unfold sgn; split <;> simp
      rw [← sub_mul, ← mul_sub, ← ptm_real c hc, norm_mul, norm_mul, norm_inv, phase_norm,
        hsign, inv_one, one_mul, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact h
    _ = _ := by simp [hcard]

end LocalPauliRecovery

namespace LocalPauliRecovery
open LindbladTolerant.Testing.PL
variable {n k : ℕ}

lemma candidate_size {b d : Pauli n} (h : IsCandidate k b d) :
    1 ≤ pairWeight b d ∧ pairWeight b d ≤ k := by
  rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact (Finset.mem_filter.mp h).2.2.2
  · simpa [pairWeight, pairSupport, support, weight] using (Finset.mem_filter.mp h).2
  · simpa [pairWeight, pairSupport, support, weight] using (Finset.mem_filter.mp h).2

lemma restrict_left (b d : Pauli n) : restrict b (pairSupport b d) = b :=
  restrict_of_local Finset.subset_union_left

lemma common_extension {a b d : Pauli n}
    (h : restrict a (pairSupport b d) = b) :
    pairSupport b d ⊆ pairSupport a (pxor a (pxor b d)) := by
  intro i hi
  have ha : a i = b i := by simpa [restrict, hi] using congrFun h i
  have hd : pxor a (pxor b d) i = d i := by
    change letter (a i) (pxor b d i) = d i
    rw [ha]
    exact congrFun (xor_cancel b d) i
  simpa only [pairSupport, Finset.mem_union, support, Finset.mem_filter, ha, hd] using hi

lemma outside_eq {a b d : Pauli n} {i : Fin n} (hi : i ∉ pairSupport b d) :
    pxor a (pxor b d) i = a i := by
  simp only [pairSupport, Finset.mem_union, support, Finset.mem_filter,
    Finset.mem_univ, true_and, not_or, not_not] at hi
  have h : ∀ x : Fin 4, letter x (letter 0 0) = x := by decide
  change letter (a i) (letter (b i) (d i)) = _
  rw [hi.1, hi.2, h]

lemma strict_extension {a b d : Pauli n} (ha : a ≠ b)
    (h : restrict a (pairSupport b d) = b) :
    a ≠ 0 ∧ pxor a (pxor b d) ≠ 0 ∧
    pairWeight b d < pairWeight a (pxor a (pxor b d)) := by
  have hn : ¬ support a ⊆ pairSupport b d := by
    intro hs
    exact ha ((restrict_of_local hs).symm.trans h)
  rw [Finset.subset_iff] at hn
  push Not at hn
  obtain ⟨i, hi, hi'⟩ := hn
  have hai := (Finset.mem_filter.mp hi).2
  refine ⟨fun he => hai (congrFun he i), fun he => hai ?_, ?_⟩
  · exact (outside_eq hi').symm.trans (congrFun he i)
  · exact Finset.card_lt_card ⟨common_extension h, fun hs =>
      hi' (hs (Finset.mem_union_left _ hi))⟩

lemma alias_data {a b d e : Pauli n} (h : (a, e) ∈ aliases k b d) :
    e = pxor a (pxor b d) ∧ restrict a (pairSupport b d) = b ∧ a ≠ b ∧
      pairSupport b d ⊆ pairSupport a e := by
  obtain ⟨_, hu, ht, he⟩ := Finset.mem_filter.mp h
  change pxor a e = pxor b d at hu
  change restrict a (pairSupport b d) = restrict b (pairSupport b d) at he
  rw [restrict_left] at he
  have heq : e = pxor a (pxor b d) := by rw [← hu, xor_cancel]
  subst e
  refine ⟨rfl, he, ?_, common_extension he⟩
  intro h'
  subst a
  simp [xor_cancel] at ht

lemma local_exact (c : Coeffs n) (hloc : IsKLocal k c) (b d : Pauli n) :
    localExtSum (chiCoeff (gen c)) (pairSupport b d) (pxor b d) b =
      chiCoeff (gen c) b d + ∑ p ∈ aliases k b d, chiCoeff (gen c) p.1 p.2 := by
  classical
  let A := (Finset.univ.filter fun a : Pauli n => restrict a (pairSupport b d) = b)
  let f (a : Pauli n) := pxor a (pxor b d)
  let g (a : Pauli n) := chiCoeff (gen c) a (f a)
  have hb : b ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, restrict_left b d⟩
  change (∑ a ∈ A, g a) = _
  rw [← Finset.add_sum_erase _ _ hb]
  apply congrArg₂ (· + ·)
  · simp [g, f, xor_cancel]
  let T := (A.erase b).filter fun a => (a, f a) ∈ Gammak n k
  calc
    _ = ∑ a ∈ T, g a := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro a ha ht
      obtain ⟨hne, hs⟩ := Finset.mem_erase.mp ha
      obtain ⟨ha₀, hf₀, hw⟩ := strict_extension hne (Finset.mem_filter.mp hs).2
      unfold g
      rw [dissipative _ _ _ ha₀ hf₀]
      by_contra hγ
      exact ht (Finset.mem_filter.mpr ⟨ha, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ha₀, hf₀, by exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hw),
          hloc.2 a (f a) ha₀ hf₀ hγ⟩⟩)
    _ = _ := by
      apply Finset.sum_nbij' (fun a => (a, f a)) Prod.fst
      · intro a ha
        obtain ⟨ha', hγ⟩ := Finset.mem_filter.mp ha
        obtain ⟨hne, hs⟩ := Finset.mem_erase.mp ha'
        have h := (Finset.mem_filter.mp hs).2
        refine Finset.mem_filter.mpr ⟨hγ, xor_cancel _ _, (strict_extension hne h).2.2, ?_⟩
        exact h.trans (restrict_left b d).symm
      · rintro ⟨a, e⟩ he
        obtain ⟨hf, hr, hn, _⟩ := alias_data he
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hn, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hr⟩⟩, ?_⟩
        simpa only [hf] using (Finset.mem_filter.mp he).1
      · intros; rfl
      · rintro ⟨a, e⟩ he
        exact Prod.ext rfl (alias_data he).1.symm
      · intros; rfl

end LocalPauliRecovery

namespace LocalPauliRecovery
variable {n k : ℕ}

lemma alias_count (k : ℕ) (b d : Pauli n) (r : ℕ) :
    ((aliases k b d).filter (fun p => pairWeight p.1 p.2 = r)).card ≤
      Bsr n (pairWeight b d) r := by
  let S := pairSupport b d
  let U := Finset.powersetCard (r - S.card) Sᶜ
  let T (R : Finset (Fin n)) := Fintype.piFinset (fun i =>
    if i ∈ R then (Finset.univ : Finset (Fin 4)).erase 0 else {b i})
  have hT (R : Finset (Fin n)) : (T R).card = 3 ^ R.card := by
    unfold T
    rw [Fintype.card_piFinset]
    have h (i : Fin n) : (if i ∈ R then (Finset.univ : Finset (Fin 4)).erase 0
        else {b i}).card = if i ∈ R then 3 else 1 := by
      split <;> simp [Finset.card_erase_of_mem]
    simp only [h, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  calc
    _ ≤ (U.biUnion T).card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · rintro ⟨a, e⟩ ha
        obtain ⟨ha', hr⟩ := Finset.mem_filter.mp ha
        obtain ⟨hf, hb, _, hs⟩ := alias_data ha'
        change pairWeight a e = r at hr
        change S ⊆ pairSupport a e at hs
        subst e
        let R := pairSupport a (pxor a (pxor b d)) \ S
        have hR : R ∈ U := by
          apply Finset.mem_powersetCard.mpr
          refine ⟨fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2, ?_⟩
          unfold R
          rw [Finset.card_sdiff_of_subset hs]
          exact congrArg (· - S.card) hr
        refine Finset.mem_biUnion.mpr ⟨R, hR, ?_⟩
        apply Fintype.mem_piFinset.mpr
        intro i
        change a i ∈ if i ∈ R then (Finset.univ : Finset (Fin 4)).erase 0 else {b i}
        by_cases hi : i ∈ S
        · have h' : a i = b i := by simpa [restrict, show i ∈ pairSupport b d from hi] using congrFun hb i
          have hr' : i ∉ R := fun he => (Finset.mem_sdiff.mp he).2 hi
          simp [hr', h']
        · have hi' : i ∉ pairSupport b d := hi
          have he : i ∈ R ↔ a i ≠ 0 := by
            simp [R, hi, pairSupport, support, outside_eq hi']
          have hz : b i = 0 := by
            simp [pairSupport, support] at hi'
            exact hi'.1
          by_cases h : a i = 0
          · simp [he, h, hz]
          · simp [he, h]
      · rintro ⟨a, e⟩ ha ⟨a', e'⟩ ha' (he : a = a')
        subst a'
        exact Prod.ext rfl ((alias_data (Finset.mem_filter.mp ha).1).1.trans
          (alias_data (Finset.mem_filter.mp ha').1).1.symm)
    _ ≤ ∑ R ∈ U, (T R).card := Finset.card_biUnion_le
    _ = ∑ _ ∈ U, 3 ^ (r - S.card) := by
      apply Finset.sum_congr rfl
      intro R hR
      rw [hT, (Finset.mem_powersetCard.mp hR).2]
    _ = _ := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
      unfold U Bsr
      rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]
      rfl

lemma dense_factor (k : ℕ) (b d : Pauli n) :
    1 + ∑ p ∈ aliases k b d, Fden n k (pairWeight p.1 p.2) ≤
      Fden n k (pairWeight b d) := by
  let s := pairWeight b d
  let r (p : Pauli n × Pauli n) := pairWeight p.1 p.2
  have h : ∀ p ∈ aliases k b d, r p ∈ Finset.Ioc s k := by
    intro p hp
    have ha := Finset.mem_filter.mp hp
    exact Finset.mem_Ioc.mpr ⟨ha.2.2.1, (Finset.mem_filter.mp ha.1).2.2.2.2⟩
  conv_rhs => rw [Fden]
  rw [← Finset.sum_fiberwise_of_maps_to h,
    Finset.sum_attach _ (fun t => Bsr n s t * Fden n k t)]
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro t _
  calc
    _ = ∑ _ ∈ (aliases k b d).filter (fun p => r p = t), Fden n k t := by
      apply Finset.sum_congr rfl
      intro p hp
      exact congrArg (Fden n k) (Finset.mem_filter.mp hp).2
    _ ≤ _ := by
      rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (alias_count k b d t)

variable (c : Coeffs n) (hc : IsLindbladCoeffs c) (hloc : IsKLocal k c)
    (η : ℝ) (L : Pauli n → Pauli n → ℝ)
    (hL : ∀ p ∈ Tk n k, |L p.1 p.2 - ptmL c p.1 p.2| ≤ η)

include hL in
lemma eta_nn : 0 ≤ η := by
  have h : ((0, 0) : Pauli n × Pauli n) ∈ Tk n k := by
    simp [Tk, pairWeight, pairSupport, support]
  exact (abs_nonneg _).trans (hL _ h)

include hc hloc hL in
lemma residual_bound (b d : Pauli n) (hb : IsCandidate k b d) (A : Pauli n → Pauli n → ℂ) :
    ‖hatLocalSum L b d - ∑ p ∈ aliases k b d, A p.1 p.2 - chiCoeff (gen c) b d‖ ≤
      η + ∑ p ∈ aliases k b d, ‖A p.1 p.2 - chiCoeff (gen c) p.1 p.2‖ := by
  have h := inv_stable c hc η L hL (pairSupport b d) (candidate_size hb).2
    (pxor b d) b (xor_supp _ _) Finset.subset_union_left
  rw [local_exact c hloc] at h
  let X := chiCoeff (gen c)
  change ‖hatLocalSum L b d - (X b d + ∑ p ∈ aliases k b d, X p.1 p.2)‖ ≤ η at h
  have he :
      hatLocalSum L b d - ∑ p ∈ aliases k b d, A p.1 p.2 - X b d =
      (hatLocalSum L b d - (X b d + ∑ p ∈ aliases k b d, X p.1 p.2)) -
        ∑ p ∈ aliases k b d, (A p.1 p.2 - X p.1 p.2) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add h (norm_sum_le _ _))

include hc hloc hL in
lemma dense_bound (f : ℕ) (b d : Pauli n) (hb : IsCandidate k b d)
    (hf : k < pairWeight b d + f) :
    ‖alg2Aux k L f b d - chiCoeff (gen c) b d‖ ≤ (Fden n k (pairWeight b d) : ℝ) * η := by
  induction f generalizing b d with
  | zero => have := (candidate_size hb).2; omega
  | succ f ih =>
    rw [alg2Aux, if_pos hb]
    refine (residual_bound c hc hloc η L hL b d hb (alg2Aux k L f)).trans ?_
    calc
      _ ≤ η + ∑ p ∈ aliases k b d, (Fden n k (pairWeight p.1 p.2) : ℝ) * η := by
        apply add_le_add le_rfl
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hg, _, ht, _⟩ := Finset.mem_filter.mp hp
        exact ih p.1 p.2 (Or.inl hg) (by omega)
      _ = (1 + ∑ p ∈ aliases k b d, (Fden n k (pairWeight p.1 p.2) : ℝ)) * η := by
        rw [add_mul, one_mul, Finset.sum_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (eta_nn c η L hL)
        exact_mod_cast dense_factor k b d

lemma degree_count (b d : Pauli n) (hb : IsCandidate k b d) :
    ((aliases k b d).filter (fun p => c.γ p.1 p.2 ≠ 0)).card ≤ ddis k c := by
  classical
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < (pairSupport b d).card from (candidate_size hb).1)
  unfold ddis
  refine le_trans ?_ (Finset.le_sup (f := fun i : Fin n =>
    ((Gammak n k).filter fun p => c.γ p.1 p.2 ≠ 0 ∧ i ∈ pairSupport p.1 p.2).card)
    (Finset.mem_univ i))
  apply Finset.card_le_card
  rintro ⟨a, e⟩ hp
  obtain ⟨ha, hn⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, hn, (alias_data ha).2.2.2 hi⟩

lemma level_sum (D k s : ℕ) :
    alg3E η D k s = 2 * (∑ j ∈ Finset.range (k + 1 - s), (2 * (D : ℝ)) ^ j) * η := by
  by_cases h : k + 1 ≤ s
  · rw [alg3E, if_pos h, Nat.sub_eq_zero_of_le h]
    simp
  · rw [alg3E, if_neg h, level_sum D k (s + 1)]
    have he : k + 1 - s = (k + 1 - (s + 1)) + 1 := by omega
    rw [he, Finset.sum_range_succ', pow_zero]
    simp_rw [pow_succ', ← Finset.mul_sum]
    ring
termination_by k + 1 - s

lemma level_antitone (D k : ℕ) (hη : 0 ≤ η) :
    Antitone (alg3E η D k) := by
  intro s t h
  rw [level_sum, level_sum]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hη
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le_sub_left h _))
    (fun _ _ _ => by positivity)

lemma level_nn (D k s : ℕ) (hη : 0 ≤ η) : 0 ≤ alg3E η D k s := by
  rw [level_sum]
  positivity

variable (D : ℕ) (hD : ddis k c ≤ D)

include hc hloc hL hD in
lemma sparse_bound (f : ℕ) (b d : Pauli n) (hb : IsCandidate k b d)
    (hf : k < pairWeight b d + f) :
    ‖alg3Aux k D η L f b d - chiCoeff (gen c) b d‖ ≤ alg3E η D k (pairWeight b d) ∧
      ((b, d) ∈ Gammak n k → c.γ b d = 0 → alg3Aux k D η L f b d = 0) := by
  classical
  have hη := eta_nn c η L hL
  induction f generalizing b d with
  | zero => have := (candidate_size hb).2; omega
  | succ f ih =>
    let A := alg3Aux k D η L f
    let R := hatLocalSum L b d - ∑ p ∈ aliases k b d, A p.1 p.2
    let s := pairWeight b d
    have hstep : ∀ p ∈ aliases k b d,
        ‖A p.1 p.2 - chiCoeff (gen c) p.1 p.2‖ ≤ alg3E η D k (s + 1) ∧
        (c.γ p.1 p.2 = 0 → A p.1 p.2 = 0) := by
      intro p hp
      obtain ⟨hg, _, ht, _⟩ := Finset.mem_filter.mp hp
      have hi := ih p.1 p.2 (Or.inl hg) (by omega)
      exact ⟨hi.1.trans (level_antitone η D k hη ht), hi.2 hg⟩
    have hR : ‖R - chiCoeff (gen c) b d‖ ≤ alg3Tau η D k s := by
      refine (residual_bound c hc hloc η L hL b d hb A).trans (add_le_add le_rfl ?_)
      let U := (aliases k b d).filter (fun p => c.γ p.1 p.2 ≠ 0)
      calc
        _ = ∑ p ∈ U, ‖A p.1 p.2 - chiCoeff (gen c) p.1 p.2‖ := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro p hp hp'
          have hz : c.γ p.1 p.2 = 0 := by
            by_contra he
            exact hp' (Finset.mem_filter.mpr ⟨hp, he⟩)
          obtain ⟨ha, he, _⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          rw [(hstep p hp).2 hz, dissipative c p.1 p.2 ha he, hz, sub_zero, norm_zero]
        _ ≤ ∑ _ ∈ U, alg3E η D k (s + 1) := Finset.sum_le_sum
          (fun p hp => (hstep p (Finset.mem_filter.mp hp).1).1)
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (level_nn η D k _ hη)
          exact_mod_cast (degree_count c b d hb).trans hD
    rw [alg3Aux, if_pos hb]
    have hs : s ≤ k := (candidate_size hb).2
    have ht : alg3E η D k s = 2 * alg3Tau η D k s := by
      rw [alg3E, if_neg (by omega)]
      rfl
    have ht' := le_trans (norm_nonneg _) hR
    change ‖(if IsBoundary k b d then R else if alg3Tau η D k s < ‖R‖ then R else 0)
        - chiCoeff (gen c) b d‖ ≤ alg3E η D k s ∧ _
    constructor
    · rw [ht]
      split_ifs with h₁ h₂
      · linarith
      · linarith
      · rw [zero_sub, norm_neg]
        calc
          _ = ‖R - (R - chiCoeff (gen c) b d)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖R‖ + ‖R - chiCoeff (gen c) b d‖ := norm_sub_le _ _
          _ ≤ _ := by linarith
    · intro hg hz
      obtain ⟨ha, he, _⟩ := (Finset.mem_filter.mp hg).2
      have hn : ¬ IsBoundary k b d := by simp [IsBoundary, ha, he]
      rw [dissipative c b d ha he, hz, sub_zero] at hR
      exact (if_neg hn).trans (if_neg (not_lt.mpr hR))

end LocalPauliRecovery


open LocalPauliRecovery

-- The recursions and the degree bound also cover empty candidate sets.
set_option linter.unusedVariables false in
theorem solution {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (hk : 1 ≤ k) (c : Coeffs n)
    (hc : IsLindbladCoeffs c) (hloc : IsKLocal k c) (η : ℝ) (Lhat : Pauli n → Pauli n → ℝ)
    (hL : ∀ p ∈ Tk n k, |Lhat p.1 p.2 - ptmL c p.1 p.2| ≤ η) (D : ℕ) (hD : ddis k c ≤ D) :
    (∀ S : Finset (Fin n), S.card ≤ k → ∀ u b : Pauli n, support u ⊆ S → support b ⊆ S →
        ‖eq22Inv (fun v w => (Lhat v w : ℂ)) S u b - localExtSum (chiCoeff (gen c)) S u b‖ ≤ η) ∧
      (∀ p ∈ candidates n k, ‖alg2Chi k Lhat p.1 p.2 - chiCoeff (gen c) p.1 p.2‖ ≤ (Kden n k : ℝ) * η) ∧
      (∀ p ∈ candidates n k, ‖alg3Chi k D η Lhat p.1 p.2 - chiCoeff (gen c) p.1 p.2‖ ≤ Kdeg D k * η) ∧
      ∀ p ∈ candidates n k, ‖recChi k D η Lhat p.1 p.2 - chiCoeff (gen c) p.1 p.2‖ ≤ Krec n k D * η := by
  classical
  have hη := eta_nn c η Lhat hL
  have ha : ∀ p ∈ candidates n k,
      ‖alg2Chi k Lhat p.1 p.2 - chiCoeff (gen c) p.1 p.2‖ ≤ (Kden n k : ℝ) * η := by
    intro p hp
    have hb := (Finset.mem_filter.mp hp).2
    refine (dense_bound c hc hloc η Lhat hL (k + 1) p.1 p.2 hb (by omega)).trans ?_
    apply mul_le_mul_of_nonneg_right _ hη
    exact_mod_cast (Finset.le_sup (f := Fden n k) (Finset.mem_Icc.mpr (candidate_size hb)))
  have hb : ∀ p ∈ candidates n k,
      ‖alg3Chi k D η Lhat p.1 p.2 - chiCoeff (gen c) p.1 p.2‖ ≤ Kdeg D k * η := by
    intro p hp
    have hcand := (Finset.mem_filter.mp hp).2
    refine (sparse_bound c hc hloc η Lhat hL D hD (k + 1) p.1 p.2 hcand (by omega)).1.trans ?_
    refine (level_antitone η D k hη (candidate_size hcand).1).trans ?_
    rw [level_sum, Nat.add_sub_cancel]
    exact le_rfl
  refine ⟨inv_stable c hc η Lhat hL, ha, hb, ?_⟩
  intro p hp
  unfold recChi Krec
  split
  · rename_i h
    rw [min_eq_right h]
    exact ha p hp
  · rename_i h
    rw [min_eq_left (le_of_not_ge h)]
    exact hb p hp
