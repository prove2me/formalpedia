-- Prove2me | solution 1 for ConstGapCircuits.CG.pauli_anticomm
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:46:06.728646+00:00
-- url     : https://prove2.me/submissions/a3e9ad22-eb50-4323-bded-e232665e3cab

import Definitions.hex_f5.hex_55.Def_ConstGapCircuits_CG_pauliComb

open scoped ComplexOrder
namespace ConstGapCircuits.PAULib
open ConstGapCircuits ConstGapCircuits.CG Matrix


def tens {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : Mat n :=
  fun x y => ∏ i, M i (x i) (y i)

theorem pauli_eq_tens {n : ℕ} (p : Fin n → Fin 4) : pauli p = tens (fun i => pauliSingle (p i)) := rfl

theorem tens_mul {n : ℕ} (M N : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tens M * tens N = tens (fun i => M i * N i) := by
  ext x z
  simp only [tens, Matrix.mul_apply]
  rw [Finset.prod_univ_sum]
  rw [Fintype.piFinset_univ]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [← Finset.prod_mul_distrib]

theorem tens_smul {n : ℕ} (c : Fin n → ℂ) (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tens (fun i => c i • M i) = (∏ i, c i) • tens M := by
  ext x z
  simp only [tens, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib]

theorem tens_one {n : ℕ} : tens (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext x y
  simp only [tens, Matrix.one_apply]
  rw [Finset.prod_boole]
  by_cases h : x = y
  · subst h; simp
  · have : ¬ ∀ i, x i = y i := fun h' => h (funext h')
    simp [h, this]


def letterPhase : Fin 4 → Fin 4 → ℕ := ![![0, 0, 0, 0], ![0, 0, 1, 3], ![0, 3, 0, 1], ![0, 1, 3, 0]]

theorem letter_mul (a b : Fin 4) :
    pauliSingle a * pauliSingle b = Complex.I ^ (letterPhase a b) • pauliSingle (letterMul a b) := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliSingle, letterMul, letterPhase, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

theorem letter_swap (a b : Fin 4) :
    pauliSingle a * pauliSingle b =
      (if letterAnti a b = true then (-1 : ℂ) else 1) • (pauliSingle b * pauliSingle a) := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliSingle, letterAnti, Matrix.mul_apply, Fin.sum_univ_two]

theorem letter_herm (a : Fin 4) : (pauliSingle a)ᴴ = pauliSingle a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliSingle, Matrix.conjTranspose_apply]

theorem pauli_zero {n : ℕ} : pauli (0 : Fin n → Fin 4) = 1 := by
  rw [pauli_eq_tens]
  have : (fun i : Fin n => pauliSingle ((0 : Fin n → Fin 4) i)) = fun _ => 1 := by
    funext i; simp [pauliSingle]
  rw [this, tens_one]

theorem pauli_mul {n : ℕ} (p q : Fin n → Fin 4) :
    pauli p * pauli q = (∏ i, Complex.I ^ (letterPhase (p i) (q i))) • pauli (pmul p q) := by
  rw [pauli_eq_tens, pauli_eq_tens, tens_mul, pauli_eq_tens, ← tens_smul]
  congr 1
  funext i
  exact letter_mul _ _

theorem pauli_mul_phase {n : ℕ} (p q : Fin n → Fin 4) :
    ∃ k : Fin 4, pauli p * pauli q = (Complex.I ^ (k : ℕ)) • pauli (pmul p q) := by
  refine ⟨⟨(∑ i, letterPhase (p i) (q i)) % 4, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
  rw [pauli_mul, Finset.prod_pow_eq_pow_sum, Complex.I_pow_eq_pow_mod]

theorem pauli_swap {n : ℕ} (p q : Fin n → Fin 4) :
    pauli p * pauli q = ((-1 : ℂ) ^ (Finset.univ.filter fun i => letterAnti (p i) (q i) = true).card) •
      (pauli q * pauli p) := by
  rw [pauli_eq_tens, pauli_eq_tens, tens_mul, tens_mul]
  have : (fun i => pauliSingle (p i) * pauliSingle (q i)) = fun i =>
      (if letterAnti (p i) (q i) = true then (-1 : ℂ) else 1) • (pauliSingle (q i) * pauliSingle (p i)) := by
    funext i; exact letter_swap _ _
  rw [this, tens_smul, Finset.prod_ite]
  simp

theorem pauli_anti {n : ℕ} (p q : Fin n → Fin 4) (h : anti p q) :
    pauli p * pauli q = -(pauli q * pauli p) := by
  rw [pauli_swap, Odd.neg_one_pow h]; simp

theorem pauli_comm {n : ℕ} (p q : Fin n → Fin 4) (h : ¬ anti p q) :
    pauli p * pauli q = pauli q * pauli p := by
  rw [pauli_swap]
  unfold anti at h
  rw [Nat.not_odd_iff_even] at h
  rw [Even.neg_one_pow h]; simp

theorem pmul_self {n : ℕ} (p : Fin n → Fin 4) : pmul p p = 0 := by
  funext i; simp only [pmul]; generalize p i = a; fin_cases a <;> rfl

theorem pauli_sq {n : ℕ} (p : Fin n → Fin 4) : pauli p * pauli p = 1 := by
  rw [pauli_mul, pmul_self, pauli_zero]
  have : ∀ i, letterPhase (p i) (p i) = 0 := by
    intro i; generalize p i = a; fin_cases a <;> rfl
  simp [this]

theorem pauli_herm {n : ℕ} (p : Fin n → Fin 4) : (pauli p).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauli]
  rw [star_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have h := congrFun (congrFun (letter_herm (p i)) (x i)) (y i)
  simpa [Matrix.conjTranspose_apply] using h

end ConstGapCircuits.PAULib

open ConstGapCircuits

theorem solution {n : ℕ} (p q : Fin n → Fin 4) :
    (CG.anti p q → pauli p * pauli q = -(pauli q * pauli p)) ∧
    (¬ CG.anti p q → pauli p * pauli q = pauli q * pauli p) ∧
    pauli p * pauli p = 1 ∧ (pauli p).IsHermitian ∧
    ∃ k : Fin 4, pauli p * pauli q = (Complex.I ^ (k : ℕ)) • pauli (CG.pmul p q) :=
  ⟨PAULib.pauli_anti p q, PAULib.pauli_comm p q, PAULib.pauli_sq p, PAULib.pauli_herm p,
    PAULib.pauli_mul_phase p q⟩
