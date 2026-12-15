-- Prove2me | solution 1 for HadamardTransform.sum_sign_dotBits
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:44:08.448087+00:00
-- url     : https://prove2.me/submissions/18a9c0c3-ce1d-4a4b-ba3b-034be69e7650

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates

open QAlgorithms Finset
open scoped Matrix

noncomputable def sgn (b : Bool) : ℂ := if b then -1 else 1

theorem sgn_add (x y : Bool) : sgn (x + y) = sgn x * sgn y := by
  rw [Bool.add_eq_xor]; cases x <;> cases y <;> simp [sgn]

theorem sgn_sum {n : ℕ} (s : Finset (Fin n)) (b : Fin n → Bool) :
    sgn (∑ k ∈ s, b k) = ∏ k ∈ s, sgn (b k) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [sgn]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, ← ih, sgn_add]

theorem dotBits_comm {n : ℕ} (i j : Qubits n) : dotBits i j = dotBits j i := by
  simp only [dotBits]
  exact Finset.sum_congr rfl fun k _ => Bool.and_comm _ _

theorem dotBits_add_right {n : ℕ} (i j l : Qubits n) :
    dotBits i j + dotBits i l = dotBits i (fun k => j k + l k) := by
  simp only [dotBits]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Bool.add_eq_xor]
  cases i k <;> cases j k <;> cases l k <;> simp

theorem sum_sgn_dotBits {n : ℕ} (m : Qubits n) :
    ∑ i : Qubits n, sgn (dotBits i m) = if m = (fun _ => false) then (2 ^ n : ℂ) else 0 := by
  classical
  have hstep : ∀ i : Qubits n, sgn (dotBits i m) = ∏ k : Fin n, sgn (i k && m k) := by
    intro i; rw [dotBits, sgn_sum]
  rw [Finset.sum_congr rfl fun i _ => hstep i]
  rw [← Fintype.piFinset_univ,
    ← Finset.prod_univ_sum (fun _ => (Finset.univ : Finset Bool))
      (fun (k : Fin n) (b : Bool) => sgn (b && m k))]
  by_cases hm : m = (fun _ => false)
  · subst hm; simp [sgn]
  · rw [if_neg hm]
    obtain ⟨k, hk⟩ : ∃ k, m k = true := by
      by_contra h
      push_neg at h
      exact hm (funext fun k => by simpa using h k)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk, sgn])

theorem hadamardN_apply (n : ℕ) (j i : Qubits n) :
    hadamardN n j i = sgn (dotBits i j) * (((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ) := by
  simp only [hadamardN, Matrix.of_apply, sgn]
  by_cases h : dotBits i j <;> simp [h]

theorem coeff_sq (n : ℕ) : ((((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ)) ^ 2 * (2 ^ n : ℂ) = 1 := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : (((Real.sqrt 2)⁻¹ ^ n : ℝ)) ^ 2 = ((2:ℝ) ^ n)⁻¹ := by
    rw [← pow_mul, mul_comm, pow_mul, inv_pow, h2, ← inv_pow]
  have hc : ((((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ)) ^ 2 = (((((Real.sqrt 2)⁻¹ ^ n : ℝ)) ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hc, hr]; push_cast; field_simp

/-- The `n`-fold Hadamard transform is its own inverse. -/
theorem hadamardN_mul_self (n : ℕ) : hadamardN n * hadamardN n = 1 := by
  ext j l
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ i : Qubits n, hadamardN n j i * hadamardN n i l
      = sgn (dotBits i (fun k => j k + l k)) * ((((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ)) ^ 2 := by
    intro i
    simp only [hadamardN_apply, dotBits_comm l i]
    rw [← dotBits_add_right i j l, sgn_add]
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_mul, sum_sgn_dotBits]
  by_cases hjl : j = l
  · subst hjl
    have hz : (fun k => j k + j k) = (fun _ : Fin n => false) := by
      funext k; simp only [Bool.add_eq_xor]; cases j k <;> simp
    rw [hz, if_pos rfl, if_pos rfl, mul_comm]
    exact coeff_sq n
  · have hne : (fun k => j k + l k) ≠ (fun _ : Fin n => false) := by
      intro h
      apply hjl
      funext k
      have hk := congrFun h k
      simp only [Bool.add_eq_xor] at hk
      cases hjk : j k <;> cases hlk : l k <;> simp [hjk, hlk] at hk ⊢
    rw [if_neg hne, if_neg hjl, zero_mul]

/-- The `n`-fold Hadamard transform is Hermitian. -/
theorem hadamardN_isHermitian (n : ℕ) : (hadamardN n).IsHermitian := by
  ext j i
  simp only [Matrix.conjTranspose_apply, hadamardN_apply, dotBits_comm i j]
  rw [star_mul', ← Complex.conj_conj (sgn (dotBits j i))]
  simp only [sgn]
  by_cases h : dotBits j i <;> simp [h, Complex.conj_ofReal]

/-- The `n`-fold Hadamard transform is unitary. -/
theorem hadamardN_conjTranspose_mul_self (n : ℕ) :
    (hadamardN n)ᴴ * hadamardN n = 1 := by
  rw [(hadamardN_isHermitian n).eq, hadamardN_mul_self]


theorem solution (n : ℕ) (m : Qubits n) :
    ∑ i : Qubits n, (if dotBits i m then (-1 : ℂ) else 1)
      = if m = (fun _ => false) then (2 ^ n : ℂ) else 0 := by
  simpa only [sgn] using sum_sgn_dotBits m
