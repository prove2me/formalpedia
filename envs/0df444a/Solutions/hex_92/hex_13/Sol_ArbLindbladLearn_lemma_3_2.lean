-- Prove2me | solution 1 for ArbLindbladLearn.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T05:44:49.461772+00:00
-- url     : https://prove2.me/submissions/6ed4b078-dad0-43ea-b95a-4070009aaa05

import Mathlib
import Definitions.hex_83.hex_b0.Def_LindbladTolerant_Testing_PauliLib
import Definitions.hex_b2.hex_72.Def_ArbLindbladLearn_StrengthLE
import Definitions.hex_c9.hex_c0.Def_ArbLindbladLearn_chiCoeff
import Definitions.hex_8d.hex_70.Def_ArbLindbladLearn_IsLindbladCoeffs

set_option autoImplicit false
open scoped ComplexOrder Matrix
open LindbladTolerant.Testing ArbLindbladLearn
noncomputable section

namespace BellResponse
open LindbladTolerant.Testing.PL
variable {n : ℕ}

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
  unfold chiCoeff overlap
  rw [div_mul_div_comm, pow_two]
  congr 1
  conv_rhs => rw [mul_comm]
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

lemma hamiltonian (c : Coeffs n) (a : Pauli n) (ha : a ≠ 0) :
    (c.h a : ℂ) = Complex.I / 2 * (chiCoeff (gen c) a 0 - chiCoeff (gen c) 0 a) := by
  change _ = _ * (project a 0 (gen c) - project 0 a (gen c))
  rw [← LinearMap.sub_apply]
  simp only [gen, map_add, map_sum, map_smul, map_sub, LinearMap.sub_apply, project_lr,
    overlap_pauli, overlap_one, if_neg ha, if_true, smul_eq_mul, mul_zero,
    zero_mul, one_mul, mul_one, sub_zero]
  have h : ∀ i ∈ Finset.univ.filter (fun a : Pauli n => a ≠ 0), (0 : Pauli n) ≠ i :=
    fun _ hi => (Finset.mem_filter.mp hi).2.symm
  rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun a : Pauli n => a ≠ 0))
    (f := fun i => ∑ j ∈ Finset.univ.filter (fun a : Pauli n => a ≠ 0), _)]
  · rw [Finset.sum_eq_single_of_mem a (by simp [ha])]
    · simp
      ring_nf
      simp [Complex.I_sq]
    · intro i _ hi
      simp [Ne.symm hi]
  · intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    simp [h i hi, h j hj]


/-- Finite Parseval identity from the row completeness relation. -/
lemma energy {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (P : I → J → ℂ) (d : ℝ) (x : J → ℂ)
    (h : ∀ a b, ∑ i, star (P i a) * P i b = if a = b then (d : ℂ) else 0) :
    ∑ i, ‖∑ a, P i a * x a‖ ^ 2 = d * ∑ a, ‖x a‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.sq_norm, Complex.normSq_eq_conj_mul_self,
    ← Complex.star_def, Complex.ofReal_mul, star_sum, star_mul', Finset.sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  have step (b : J) :
      (∑ i, star (P i a) * star (x a) * (P i b * x b)) =
      (if a = b then (d : ℂ) else 0) * (star (x a) * x b) := by
    rw [← h a b, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [step]
  simp

lemma base_complete (x y : Qubits n × Qubits n) :
    ∑ a : Pauli n, star (pauliMatrix a x.1 x.2) * pauliMatrix a y.1 y.2 =
      if x = y then (2 : ℂ)^n else 0 := by
  simp only [(pauliMatrix_isHermitian _).apply, pauli_sum_mul, Prod.ext_iff, and_comm]

lemma pr_complete (x y : (Qubits n × Qubits n) × (Qubits n × Qubits n)) :
    ∑ p : Pauli n × Pauli n,
      star (star (leftRight (pauliMatrix p.1) (pauliMatrix p.2) x.1 x.2)) *
        star (leftRight (pauliMatrix p.1) (pauliMatrix p.2) y.1 y.2) =
      if x = y then ((((2:ℝ)^n)^2 : ℝ) : ℂ) else 0 := by
  rw [Fintype.sum_prod_type]
  have step (a b : Pauli n) :
      star (star (leftRight (pauliMatrix a) (pauliMatrix b) x.1 x.2)) *
        star (leftRight (pauliMatrix a) (pauliMatrix b) y.1 y.2) =
      (star (pauliMatrix a y.1.1 y.2.1) * pauliMatrix a x.1.1 x.2.1) *
      (star (pauliMatrix b y.2.2 y.1.2) * pauliMatrix b x.2.2 x.1.2) := by
    simp only [leftRight, star_star, star_mul']
    ring
  simp only [step, ← Finset.mul_sum, ← Finset.sum_mul, (pauliMatrix_isHermitian _).apply,
    pauli_sum_mul, Prod.ext_iff, Complex.ofReal_pow, Complex.ofReal_ofNat]
  split_ifs <;> first | ring1 | solve_by_elim | grind

lemma chi_energy (g : Super (Qubits n) (Qubits n)) :
    (∑ a, ∑ b, ‖chiCoeff g a b‖ ^ 2) * ((2:ℝ)^n)^2 =
      ∑ ij, ∑ rs, ‖g ij rs‖ ^ 2 := by
  have h := energy (J := (Qubits n × Qubits n) × (Qubits n × Qubits n))
    (fun (p : Pauli n × Pauli n) x => star (leftRight (pauliMatrix p.1) (pauliMatrix p.2) x.1 x.2))
    (((2:ℝ)^n)^2) (fun x => g x.1 x.2) (@pr_complete n)
  simp only [Fintype.sum_prod_type] at h
  simp only [Fintype.sum_prod_type, chiCoeff, norm_div, norm_pow, Complex.norm_ofNat, div_pow, ← Finset.sum_div]
  rw [h]
  field_simp

lemma adj_energy (g : Super (Qubits n) (Qubits n)) :
    ∑ a, ∑ r, ∑ s, ‖applySuper gᴴ (pauliMatrix a) r s‖^2 =
      (2:ℝ)^n * ∑ ij, ∑ rs, ‖g ij rs‖ ^ 2 := by
  have aux (r s : Qubits n) :
      ∑ a, ‖applySuper gᴴ (pauliMatrix a) r s‖^2 =
        (2:ℝ)^n * ∑ ij, ‖g ij (r,s)‖ ^ 2 := by
    have h := energy (fun (a : Pauli n) (x : Qubits n × Qubits n) => pauliMatrix a x.1 x.2)
      ((2:ℝ)^n) (fun x => star (g x (r,s))) (by simpa using @base_complete n)
    simpa only [applySuper, Matrix.conjTranspose_apply, Fintype.sum_prod_type, norm_star,
      mul_comm] using h
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => aux r s

open scoped Matrix.Norms.L2Operator in
lemma pauli_opNorm (a : Pauli n) : opNorm (pauliMatrix a) = 1 := by
  rw [opNorm, Matrix.l2_opNorm_toEuclideanCLM]
  have h : ‖pauliMatrix a‖ * ‖pauliMatrix a‖ = 1 := by
    rw [← CStarRing.norm_star_mul_self, Matrix.star_eq_conjTranspose,
      (pauliMatrix_isHermitian a).eq, pauliMatrix_mul_self, norm_one]
  nlinarith [norm_nonneg (pauliMatrix a)]

lemma column_bound (A : Op (Qubits n)) (s : Qubits n) :
    (∑ r, ‖A r s‖ ^ 2) ≤ opNorm A ^ 2 := by
  have hs : ‖WithLp.toLp 2 (Pi.single s (1 : ℂ) : Qubits n → ℂ)‖ = 1 := by
    change ‖EuclideanSpace.single s (1:ℂ)‖ = 1
    simp
  have h := (Matrix.toEuclideanCLM (n := Qubits n) (𝕜 := ℂ) A).le_opNorm
    (WithLp.toLp 2 (Pi.single s (1 : ℂ) : Qubits n → ℂ))
  rw [hs, mul_one, Matrix.toEuclideanCLM_toLp, Matrix.mulVec_single_one] at h
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [EuclideanSpace.norm_sq_eq] at hh
  exact hh

lemma strength_energy (c : Coeffs n) (Λ : ℝ) (hΛ : StrengthLE c Λ) :
    (∑ a, ∑ b, ‖chiCoeff (gen c) a b‖ ^ 2) ≤ Λ ^ 2 := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (2:ℝ)^n by positivity)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < ((2:ℝ)^n)^2 by positivity)
  rw [mul_assoc, chi_energy, ← adj_energy]
  have card : (Fintype.card (Pauli n) : ℝ) = ((2:ℝ)^n)^2 := by
    rw [← pow_mul, mul_comm n 2, pow_mul]
    simp [Pauli]
    norm_num
  rw [← card, mul_comm _ (Fintype.card (Pauli n) : ℝ), ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun a _ => ?_
  have h := hΛ (pauliMatrix a)
  rw [pauli_opNorm, mul_one] at h
  rw [Finset.sum_comm, ← card_qubits (n := n), ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun s _ => le_trans (column_bound _ _) (pow_le_pow_left₀
    (show 0 ≤ opNorm _ from norm_nonneg _) h 2)

def nonid (n : ℕ) : Finset (Pauli n) := Finset.univ.filter (fun a => a ≠ 0)

lemma edge_bound (c : Coeffs n) (a : Pauli n) (ha : a ≠ 0) :
    2 * |c.h a| ^ 2 ≤ ‖chiCoeff (gen c) a 0‖ ^ 2 + ‖chiCoeff (gen c) 0 a‖ ^ 2 := by
  have e := congrArg Complex.re (hamiltonian c a ha)
  simp at e
  rw [sq_abs, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, e]
  nlinarith [sq_nonneg ((chiCoeff (gen c) a 0).im + (chiCoeff (gen c) 0 a).im),
    sq_nonneg (chiCoeff (gen c) a 0).re, sq_nonneg (chiCoeff (gen c) 0 a).re]

lemma split_at_zero (f : Pauli n → ℝ) :
    ∑ a, f a = (∑ a ∈ nonid n, f a) + f 0 := by
  simpa [nonid, Finset.sum_filter] using
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Pauli n => a ≠ 0) f).symm

lemma coeff_energy (c : Coeffs n) :
    2 * (∑ a ∈ nonid n, |c.h a| ^ 2) +
      (∑ a ∈ nonid n, ∑ b ∈ nonid n, ‖c.γ a b‖ ^ 2) ≤
      ∑ a, ∑ b, ‖chiCoeff (gen c) a b‖ ^ 2 := by
  have e := Finset.sum_le_sum (s := nonid n) fun a ha =>
    edge_bound c a (Finset.mem_filter.mp ha).2
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at e
  have hD : (∑ a ∈ nonid n, ∑ b ∈ nonid n, ‖c.γ a b‖ ^ 2) =
      ∑ a ∈ nonid n, ∑ b ∈ nonid n, ‖chiCoeff (gen c) a b‖ ^ 2 := by
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    rw [dissipative c a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2]
  rw [hD, split_at_zero]
  simp_rw [split_at_zero (fun b => ‖chiCoeff (gen c) _ b‖ ^ 2), Finset.sum_add_distrib]
  linarith [sq_nonneg ‖chiCoeff (gen c) 0 0‖]

lemma count_energy {I : Type} (s : Finset I) (f : I → ℝ) (η : ℝ) (hη : 0 < η) :
    ((s.filter (fun i => η ≤ f i)).card : ℝ) * η ^ 2 ≤ ∑ i ∈ s, (f i) ^ 2 := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact le_trans (Finset.sum_le_sum (fun i hi =>
    pow_le_pow_left₀ hη.le (Finset.mem_filter.mp hi).2 2))
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ =>
      sq_nonneg (f i))

end BellResponse
open BellResponse
-- The public statement includes positivity of γ, though this bound needs only the strength assumption.
set_option linter.unusedVariables false in
open Classical in
theorem solution {n : ℕ} (c : Coeffs n) (hc : IsLindbladCoeffs c) (Λ : ℝ)
    (hΛ : StrengthLE c Λ) :
    (2 * ∑ a ∈ Finset.univ.filter (fun a : Pauli n => a ≠ 0), |c.h a| ^ 2 +
        ∑ a ∈ Finset.univ.filter (fun a : Pauli n => a ≠ 0),
          ∑ b ∈ Finset.univ.filter (fun b : Pauli n => b ≠ 0), ‖c.γ a b‖ ^ 2 ≤
      ∑ a : Pauli n, ∑ b : Pauli n, ‖chiCoeff (gen c) a b‖ ^ 2 ∧
    ∑ a : Pauli n, ∑ b : Pauli n, ‖chiCoeff (gen c) a b‖ ^ 2 ≤ Λ ^ 2) ∧
    ∀ η : ℝ, 0 < η →
      2 * ((Finset.univ.filter (fun a : Pauli n => a ≠ 0 ∧ η ≤ |c.h a|)).card : ℝ) +
        ((Finset.univ.filter (fun p : Pauli n × Pauli n =>
          p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ η ≤ ‖c.γ p.1 p.2‖)).card : ℝ) ≤ Λ ^ 2 / η ^ 2 := by
  have el := coeff_energy c
  have eu := strength_energy c Λ hΛ
  refine ⟨⟨el, eu⟩, ?_⟩
  intro η hη
  apply (le_div_iff₀ (sq_pos_of_pos hη)).2
  refine le_trans ?_ (le_trans el eu)
  have h := count_energy (nonid n) (fun a => |c.h a|) η hη
  have p := count_energy (nonid n ×ˢ nonid n) (fun ab => ‖c.γ ab.1 ab.2‖) η hη
  have e : nonid n ×ˢ nonid n =
      Finset.univ.filter (fun ab : Pauli n × Pauli n => ab.1 ≠ 0 ∧ ab.2 ≠ 0) := by
    ext
    simp [nonid]
  rw [Finset.sum_product, e] at p
  simp only [nonid, Finset.filter_filter, and_assoc] at h p ⊢
  linarith
