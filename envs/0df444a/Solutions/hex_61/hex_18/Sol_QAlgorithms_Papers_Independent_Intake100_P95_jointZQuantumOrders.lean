-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P95.jointZQuantumOrders
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T14:31:22.396991+00:00
-- url     : https://prove2.me/submissions/848b0727-1b19-4250-ab3b-d92fc9c6f179

import Definitions.hex_ad.hex_c6.Def_QAlgorithms_Papers_Independent_Intake100_P95

open QAlgorithms.Papers.Independent.Intake100.P95
open QAlgorithms.Papers.Independent.Information100.P32 (Op)

/-- The Kronecker product of diagonal one-qubit matrices is diagonal. -/
theorem localRevJ_kronAll_diagonal {n : ℕ} (f : Fin n → Bool → ℂ) :
    QAlgorithms.kronAll (fun q => Matrix.diagonal (f q)) =
      Matrix.diagonal (fun b : QAlgorithms.Qubits n => ∏ q, f q (b q)) := by
  ext y z
  simp only [QAlgorithms.kronAll, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases h : y = z
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨q, hq⟩ : ∃ q, y q ≠ z q := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

/-- `Z` on wire `k` is diagonal with entry `-1` exactly where bit `k` is set. -/
theorem localRevJ_embeddedPauliZ {n : ℕ} (k : Fin n) :
    embeddedPauli k 2 = Matrix.diagonal (fun b : QAlgorithms.Qubits n =>
      if b k then (-1 : ℂ) else 1) := by
  have : (fun l => if l = k then QAlgorithms.Papers.Independent.Information100.P10.pauli 2
      else (1 : Matrix Bool Bool ℂ)) =
      fun l => Matrix.diagonal (fun a : Bool => if l = k then (if a then (-1 : ℂ) else 1) else 1) := by
    funext l
    by_cases hl : l = k
    · simp [hl, QAlgorithms.Papers.Independent.Information100.P10.pauli, QAlgorithms.pauliZ]
    · simp [hl]
  unfold embeddedPauli
  rw [this, localRevJ_kronAll_diagonal]
  congr 1; funext b
  rw [Finset.prod_ite_eq' Finset.univ k]; simp

/-- The real eigenvalue of `F_z` on a basis state. -/
noncomputable def localRevJ_fz {n : ℕ} (b : QAlgorithms.Qubits n) : ℝ :=
  ∑ k : Fin n, if b k then (-1 / 2 : ℝ) else 1 / 2

theorem localRevJ_collectiveZ {n : ℕ} :
    collectiveZ n = Matrix.diagonal (fun b : QAlgorithms.Qubits n => (localRevJ_fz b : ℂ)) := by
  unfold collectiveZ
  simp only [localRevJ_embeddedPauliZ]
  ext a b
  by_cases h : a = b
  · subst h
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
      localRevJ_fz]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> norm_num
  · simp [Matrix.sum_apply, Matrix.diagonal_apply_ne _ h]

theorem localRevJ_jointZ {n : ℕ} (phi : ℝ) :
    jointZ n phi = Matrix.diagonal (fun b : QAlgorithms.Qubits n =>
      Complex.exp (-Complex.I * (phi : ℂ) * (localRevJ_fz b : ℂ))) := by
  unfold jointZ individualZRotation QAlgorithms.Papers.Independent.Next46.P21.zRotation
    QAlgorithms.Papers.Independent.Next46.P21.zPhase
  rw [localRevJ_kronAll_diagonal]
  congr 1; funext b
  unfold localRevJ_fz
  push_cast
  rw [Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun k _ => ?_
  split_ifs <;> congr 1 <;> push_cast <;> ring

theorem localRevJ_entry {n : ℕ} {T : Op (QAlgorithms.Qubits n)} {p : ℤ} (h : HasOrder T p)
    (i j : QAlgorithms.Qubits n) (hij : T i j ≠ 0) :
    localRevJ_fz i - localRevJ_fz j = p := by
  have := congrFun (congrFun h i) j
  unfold QAlgorithms.Papers.Independent.Advance50.P38.comm at this
  rw [localRevJ_collectiveZ, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, smul_eq_mul] at this
  have h1 : ((localRevJ_fz i : ℂ) - localRevJ_fz j) * T i j = p * T i j := by
    linear_combination this
  have h2 := mul_right_cancel₀ hij h1
  exact_mod_cast h2

theorem localRevJ_part1 {n : ℕ} (T : Op (QAlgorithms.Qubits n)) (p : ℤ) (h : HasOrder T p)
    (phi : ℝ) :
    adjointConjugation (jointZ n phi) T = Complex.exp (-Complex.I * (p : ℂ) * (phi : ℂ)) • T := by
  unfold adjointConjugation
  rw [localRevJ_jointZ, Matrix.diagonal_conjTranspose]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, Pi.star_apply]
  by_cases hij : T i j = 0
  · simp [hij]
  · have he := localRevJ_entry h i j hij
    rw [Complex.star_def, ← Complex.exp_conj, mul_comm _ (T i j), mul_assoc, ← Complex.exp_add,
      mul_comm (T i j)]
    congr 2
    have : (p : ℂ) = (localRevJ_fz i : ℂ) - (localRevJ_fz j : ℂ) := by exact_mod_cast he.symm
    rw [this]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    ring

theorem localRevJ_exp_neg_one (x : ℝ) :
    Complex.exp (-Complex.I * (x : ℂ)) = -1 ↔ OddPi x := by
  constructor
  · intro h
    have h1 : Complex.exp (-Complex.I * (x : ℂ) + Real.pi * Complex.I) = 1 := by
      rw [Complex.exp_add, h, Complex.exp_pi_mul_I]; norm_num
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
    refine ⟨-m, ?_⟩
    have h2 : ((x : ℂ) - Real.pi + 2 * m * Real.pi) * Complex.I = 0 := by
      linear_combination (-1 : ℂ) * hm
    rcases mul_eq_zero.mp h2 with h3 | h3
    · have h4 : ((x - Real.pi + 2 * m * Real.pi : ℝ) : ℂ) = 0 := by push_cast; exact h3
      have h5 := Complex.ofReal_eq_zero.mp h4
      push_cast; linarith
    · exact absurd h3 Complex.I_ne_zero
  · rintro ⟨z, rfl⟩
    have : -Complex.I * (((2 * (z : ℝ) + 1) * Real.pi : ℝ) : ℂ) =
        (-(z + 1) : ℤ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]; norm_num

theorem solution {n : ℕ} (hn : 0 < n) :
    (∀ (T : QAlgorithms.Papers.Independent.Information100.P32.Op (QAlgorithms.Qubits n)) (p : ℤ),
      HasOrder T p → ∀ phi : ℝ,
      adjointConjugation (jointZ n phi) T = Complex.exp (-Complex.I * (p : ℂ) * (phi : ℂ)) • T) ∧
    (∀ (T : QAlgorithms.Papers.Independent.Information100.P32.Op (QAlgorithms.Qubits n)) (p : ℤ),
      HasOrder T p → T ≠ 0 → ∀ phi : ℝ,
      (adjointConjugation (jointZ n phi) T = -T ↔ OddPi ((p : ℝ) * phi))) ∧
    (∀ (r : ℕ), 0 < r → ∀ (m : ℕ)
      (T : Fin m → QAlgorithms.Papers.Independent.Information100.P32.Op (QAlgorithms.Qubits n))
      (p : Fin m → ℤ) (c : Fin m → ℂ),
      (∀ a, HasOrder (T a) (p a)) →
      (∀ a, ∃ q : ℕ, p a = (r : ℤ) * (2 * (q : ℤ) + 1) ∨
        p a = -(r : ℤ) * (2 * (q : ℤ) + 1)) →
      adjointConjugation (jointZ n (Real.pi / r)) (∑ a, c a • T a) = -(∑ a, c a • T a)) := by
  have hexp : ∀ (p : ℤ) (phi : ℝ), -Complex.I * (p : ℂ) * (phi : ℂ) =
      -Complex.I * (((p : ℝ) * phi : ℝ) : ℂ) := by intros; push_cast; ring
  refine ⟨localRevJ_part1, ?_, ?_⟩
  · intro T p h hT phi
    rw [localRevJ_part1 T p h, hexp, ← localRevJ_exp_neg_one]
    constructor
    · intro he
      obtain ⟨i, j, hij⟩ : ∃ i j, T i j ≠ 0 := by
        by_contra hc; push Not at hc; exact hT (Matrix.ext hc)
      have := congrFun (congrFun he i) j
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply] at this
      have h2 : (Complex.exp (-Complex.I * (((p : ℝ) * phi : ℝ) : ℂ)) + 1) * T i j = 0 := by
        linear_combination this
      rcases mul_eq_zero.mp h2 with h3 | h3
      · linear_combination h3
      · exact absurd h3 hij
    · intro he; rw [he, neg_one_smul]
  · intro r hr m T p c hT hp
    have hK : ∀ a, adjointConjugation (jointZ n (Real.pi / r)) (T a) = -T a := by
      intro a
      rw [localRevJ_part1 _ _ (hT a), hexp]
      have hodd : OddPi ((p a : ℝ) * (Real.pi / r)) := by
        have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
        obtain ⟨q, hq | hq⟩ := hp a
        · refine ⟨q, ?_⟩
          rw [hq]; push_cast; field_simp
        · refine ⟨-(q : ℤ) - 1, ?_⟩
          rw [hq]; push_cast; field_simp; ring
      rw [(localRevJ_exp_neg_one _).mpr hodd, neg_one_smul]
    unfold adjointConjugation at hK ⊢
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hK a, smul_neg]
