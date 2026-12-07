-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P37.hadamard_bellFlag_preparation
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T14:58:00.897408+00:00
-- url     : https://prove2.me/submissions/184c7e05-b356-4a06-b808-7a38f3629212

import Mathlib
import Definitions.hex_f8.hex_4a.Def_QAlgorithms_Papers_Independent_Intakenext100_P37

open QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P37
open QAlgorithms.Papers.Independent.Information100.P21 (Op)
open QAlgorithms.Papers.Independent.Dependency50.P24 (Key xForm transposeSecond)
open scoped Matrix ComplexConjugate BigOperators ComplexOrder

namespace BellFlagAux

theorem cfc_sqrt_of_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : Matrix ι ι ℂ) (ha : a.IsHermitian) (c : ℝ) (hc : 0 < c)
    (h : a * a = c • a) : cfc Real.sqrt a = (Real.sqrt c)⁻¹ • a := by
  have hsa : IsSelfAdjoint a := ha
  have hspec : ∀ x ∈ spectrum ℝ a, x * x = c * x := by
    have h1 : cfc (fun x : ℝ => x * x) a = cfc (fun x : ℝ => c * x) a := by
      rw [cfc_const_mul_id c a hsa, ← h]
      rw [cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) a, cfc_id' ℝ a]
    have h2 := eqOn_of_cfc_eq_cfc h1 (ha := hsa)
    exact fun x hx => h2 hx
  have heq : (spectrum ℝ a).EqOn Real.sqrt (fun x => (Real.sqrt c)⁻¹ * x) := by
    intro x hx
    have hx2 := hspec x hx
    have : x = 0 ∨ x = c := by
      have : x * (x - c) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    rcases this with rfl | rfl
    · simp
    · field_simp
      rw [Real.sq_sqrt hc.le]
  rw [cfc_congr heq, cfc_const_mul_id _ a hsa]


noncomputable def H2 : Op (Fin 2) :=
  fun i j : Fin 2 => QAlgorithms.hadamard (decide (i = 1)) (decide (j = 1))

theorem s2c : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem s2sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by rw [sq, s2c]

theorem s2ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  have : 0 < Real.sqrt 2 := by positivity
  exact_mod_cast this.ne'

theorem H2_apply (i j : Fin 2) :
    H2 i j = if i = 1 ∧ j = 1 then -((Real.sqrt 2 : ℂ)⁻¹) else (Real.sqrt 2 : ℂ)⁻¹ := by
  fin_cases i <;> fin_cases j <;> simp [H2, QAlgorithms.hadamard]

theorem entrySum_H2 : entrySum H2 = 2 * Real.sqrt 2 := by
  have h : ‖((Real.sqrt 2 : ℂ))⁻¹‖ = (Real.sqrt 2)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp only [entrySum, Fin.sum_univ_two, H2_apply]
  simp [h]
  have : (0:ℝ) < Real.sqrt 2 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num)]; ring

noncomputable def X1 : Op (Fin 2 × Fin 2) := ((entrySum H2)⁻¹ : ℂ) • weightedSwap H2

theorem X1_apply (x y : Fin 2 × Fin 2) :
    X1 x y = if x.1 = y.2 ∧ x.2 = y.1 then
      (if x.1 = 1 ∧ x.2 = 1 then -(1/4 : ℂ) else 1/4) else 0 := by
  simp only [X1, entrySum_H2, Matrix.smul_apply, weightedSwap, H2_apply, smul_eq_mul]
  have := s2c
  have := s2ne
  split_ifs <;> push_cast <;> field_simp <;> simp [s2sq] <;> ring_nf

theorem cfc_sqrt_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → Prop) [DecidablePred p]
    (c : ℝ) (hc : 0 < c) :
    cfc Real.sqrt (Matrix.diagonal fun i => if p i then (c : ℂ) else 0) =
      Matrix.diagonal fun i => if p i then (Real.sqrt c : ℂ) else 0 := by
  have hH : (Matrix.diagonal fun i => if p i then (c : ℂ) else 0).IsHermitian := by
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    ext i; by_cases h : p i <;> simp [h]
  rw [cfc_sqrt_of_mul_self _ hH c hc]
  · ext i j
    have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    by_cases hij : i = j
    · subst hij
      by_cases h : p i <;> simp [h, Matrix.diagonal_apply]
      have : (Real.sqrt c)⁻¹ * c = Real.sqrt c := by
        field_simp; rw [Real.sq_sqrt hc.le]
      exact_mod_cast this
    · simp [Matrix.diagonal_apply, hij]
  · ext i j
    by_cases hij : i = j
    · subst hij
      by_cases h : p i <;> simp [h, Matrix.diagonal_apply]
    · simp [Matrix.diagonal_apply, hij]

theorem X1X1h : X1 * X1ᴴ = Matrix.diagonal fun _ => if True then ((1/16 : ℝ) : ℂ) else 0 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, X1_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Matrix.diagonal_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> norm_num

theorem X1hX1 : X1ᴴ * X1 = Matrix.diagonal fun _ => if True then ((1/16 : ℝ) : ℂ) else 0 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, X1_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Matrix.diagonal_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> norm_num

noncomputable def X2 : Op (Fin 2 × Fin 2) :=
  ((((2 : ℕ) : ℝ)⁻¹ : ℂ) • transposeSecond (weightedSwap H2))ᴴ

theorem X2_apply (x y : Fin 2 × Fin 2) :
    X2 x y = if x.1 = x.2 ∧ y.1 = y.2 then
      (if x.1 = 1 ∧ y.1 = 1 then -(Real.sqrt 2 : ℂ)⁻¹ / 2 else (Real.sqrt 2 : ℂ)⁻¹ / 2) else 0 := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  simp only [X2, Matrix.conjTranspose_apply, Matrix.smul_apply, transposeSecond, weightedSwap,
    H2_apply, smul_eq_mul]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp <;> ring

theorem X2X2h : X2 * X2ᴴ = Matrix.diagonal fun x => if x.1 = x.2 then ((1/4 : ℝ) : ℂ) else 0 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, X2_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Matrix.diagonal_apply]
  have := s2ne
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp <;> field_simp <;>
    simp [s2sq] <;> ring_nf

theorem X2hX2 : X2ᴴ * X2 = Matrix.diagonal fun x => if x.1 = x.2 then ((1/4 : ℝ) : ℂ) else 0 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, X2_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Matrix.diagonal_apply]
  have := s2ne
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp <;> field_simp <;>
    simp [s2sq] <;> ring_nf

theorem sqrt16 : Real.sqrt (1/16) = 1/4 := by
  rw [show (1/16 : ℝ) = (1/4)^2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem sqrt4 : Real.sqrt (1/4) = 1/2 := by
  rw [show (1/4 : ℝ) = (1/2)^2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem sq1 : cfc Real.sqrt (X1 * X1ᴴ) = Matrix.diagonal fun _ => ((1/4 : ℝ) : ℂ) := by
  rw [X1X1h, cfc_sqrt_diag _ _ (by norm_num), sqrt16]; simp

theorem sq2 : cfc Real.sqrt (X1ᴴ * X1) = Matrix.diagonal fun _ => ((1/4 : ℝ) : ℂ) := by
  rw [X1hX1, cfc_sqrt_diag _ _ (by norm_num), sqrt16]; simp

theorem sq3 : cfc Real.sqrt (X2 * X2ᴴ) =
    Matrix.diagonal fun x => if x.1 = x.2 then ((1/2 : ℝ) : ℂ) else 0 := by
  rw [X2X2h, cfc_sqrt_diag _ _ (by norm_num), sqrt4]

theorem sq4 : cfc Real.sqrt (X2ᴴ * X2) =
    Matrix.diagonal fun x => if x.1 = x.2 then ((1/2 : ℝ) : ℂ) else 0 := by
  rw [X2hX2, cfc_sqrt_diag _ _ (by norm_num), sqrt4]

theorem X1h_apply (x y : Fin 2 × Fin 2) : X1ᴴ x y = X1 x y := by
  rw [Matrix.conjTranspose_apply, X1_apply, X1_apply]
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> norm_num

theorem X2h_apply (x y : Fin 2 × Fin 2) : X2ᴴ x y = X2 x y := by
  rw [Matrix.conjTranspose_apply, X2_apply, X2_apply]
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

theorem sq1e [inst : DecidableEq (Fin 2 × Fin 2)] (x y : Fin 2 × Fin 2) :
    cfc Real.sqrt (X1 * X1ᴴ) x y = if x = y then (1/4 : ℂ) else 0 := by
  obtain rfl : inst = instDecidableEqProd := Subsingleton.elim _ _
  rw [sq1, Matrix.diagonal_apply]; push_cast; rfl

theorem sq2e [inst : DecidableEq (Fin 2 × Fin 2)] (x y : Fin 2 × Fin 2) :
    cfc Real.sqrt (X1ᴴ * X1) x y = if x = y then (1/4 : ℂ) else 0 := by
  obtain rfl : inst = instDecidableEqProd := Subsingleton.elim _ _
  rw [sq2, Matrix.diagonal_apply]; push_cast; rfl

theorem sq3e [inst : DecidableEq (Fin 2 × Fin 2)] (x y : Fin 2 × Fin 2) :
    cfc Real.sqrt (X2 * X2ᴴ) x y = if x = y ∧ x.1 = x.2 then (1/2 : ℂ) else 0 := by
  obtain rfl : inst = instDecidableEqProd := Subsingleton.elim _ _
  rw [sq3, Matrix.diagonal_apply]; push_cast
  by_cases h : x = y <;> simp [h]

theorem sq4e [inst : DecidableEq (Fin 2 × Fin 2)] (x y : Fin 2 × Fin 2) :
    cfc Real.sqrt (X2ᴴ * X2) x y = if x = y ∧ x.1 = x.2 then (1/2 : ℂ) else 0 := by
  obtain rfl : inst = instDecidableEqProd := Subsingleton.elim _ _
  rw [sq4, Matrix.diagonal_apply]; push_cast
  by_cases h : x = y <;> simp [h]

theorem flag0 (x y : Fin 2 × Fin 2) :
    hadamardFlag 0 x y = (if x = y then (1/4 : ℂ) else 0) + X1 x y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  simp only [hadamardFlag, X1_apply, pureDensity, pairKet, ket]
  have := s2ne
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
  all_goals (try simp)
  all_goals (try field_simp)
  all_goals (try simp [s2sq])
  all_goals ring_nf

theorem flag1 (x y : Fin 2 × Fin 2) :
    hadamardFlag 1 x y = (if x = y then (1/4 : ℂ) else 0) - X1 x y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  simp only [hadamardFlag, X1_apply, pureDensity, pairKet, ket]
  have := s2ne
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
  all_goals (try simp)
  all_goals (try field_simp)
  all_goals (try simp [s2sq])
  all_goals ring_nf

theorem two_sub_sqrt2 : 0 ≤ 2 - Real.sqrt 2 := by
  have : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  linarith

theorem rp : ((Real.sqrt (2 + Real.sqrt 2) : ℝ) : ℂ) ^ 2 = 2 + (Real.sqrt 2 : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring

theorem rm : ((Real.sqrt (2 - Real.sqrt 2) : ℝ) : ℂ) ^ 2 = 2 - (Real.sqrt 2 : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt two_sub_sqrt2]; push_cast; ring

theorem rpm : ((Real.sqrt (2 + Real.sqrt 2) : ℝ) : ℂ) * ((Real.sqrt (2 - Real.sqrt 2) : ℝ) : ℂ) =
    (Real.sqrt 2 : ℂ) := by
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
  congr 2
  have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  nlinarith

theorem rmp : ((Real.sqrt (2 - Real.sqrt 2) : ℝ) : ℂ) * ((Real.sqrt (2 + Real.sqrt 2) : ℝ) : ℂ) =
    (Real.sqrt 2 : ℂ) := by rw [mul_comm, rpm]

theorem flag2 (x y : Fin 2 × Fin 2) :
    hadamardFlag 2 x y = (if x = y ∧ x.1 = x.2 then (1/2 : ℂ) else 0) + X2 x y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  simp only [hadamardFlag, X2_apply, pureDensity, chiKet]
  have := s2ne
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
  all_goals (try simp)
  all_goals (try field_simp)
  all_goals (try simp [s2sq, rp, rm, rpm, rmp, map_ofNat])
  all_goals (try ring_nf)
  all_goals (try simp [s2sq, rp, rm, rpm, rmp])
  all_goals (try ring_nf)
  all_goals (try simp [s2sq])
  all_goals (try ring_nf)

theorem flag3 (x y : Fin 2 × Fin 2) :
    hadamardFlag 3 x y = (if x = y ∧ x.1 = x.2 then (1/2 : ℂ) else 0) - X2 x y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  simp only [hadamardFlag, X2_apply, pureDensity, chiKet]
  have := s2ne
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
  all_goals (try simp)
  all_goals (try field_simp)
  all_goals (try simp [s2sq, rp, rm, rpm, rmp, map_ofNat])
  all_goals (try ring_nf)
  all_goals (try simp [s2sq, rp, rm, rpm, rmp])
  all_goals (try ring_nf)
  all_goals (try simp [s2sq])
  all_goals (try ring_nf)

theorem blockA : xForm X1 = (1/2 : ℂ) •
    (Matrix.kronecker (pureDensity (pairKet false 1)) (hadamardFlag 0) +
     Matrix.kronecker (pureDensity (pairKet false (-1))) (hadamardFlag 1)) := by
  ext ⟨⟨a, b⟩, x⟩ ⟨⟨e, f⟩, y⟩
  simp only [xForm, sq1e, sq2e, X1h_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.kronecker_apply, flag0, flag1, pureDensity, pairKet, Matrix.of_apply, smul_eq_mul]
  have := s2ne
  fin_cases a <;> fin_cases b <;> fin_cases e <;> fin_cases f
  all_goals simp [flag0, flag1]
  all_goals (try field_simp)
  all_goals (try split_ifs)
  all_goals (try simp [s2sq])
  all_goals (try ring_nf)
  all_goals (try simp [s2sq])
  all_goals (try ring_nf)

theorem blockB : flipAlice (xForm X2) = (1/2 : ℂ) •
    (Matrix.kronecker (pureDensity (pairKet true 1)) (hadamardFlag 2) +
     Matrix.kronecker (pureDensity (pairKet true (-1))) (hadamardFlag 3)) := by
  ext ⟨⟨a, b⟩, x⟩ ⟨⟨e, f⟩, y⟩
  simp only [flipAlice, xForm, sq3e, sq4e, X2h_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.kronecker_apply, flag2, flag3, pureDensity, pairKet, Matrix.of_apply, smul_eq_mul]
  have := s2ne
  fin_cases a <;> fin_cases b <;> fin_cases e <;> fin_cases f
  all_goals simp [flag2, flag3]
  all_goals (try field_simp)
  all_goals (try split_ifs)
  all_goals (try simp [s2sq])
  all_goals (try ring_nf)
  all_goals (try simp [s2sq])
  all_goals (try ring_nf)

theorem pd_psd {I : Type*} [Fintype I] (psi : EuclideanSpace ℂ I) :
    (pureDensity psi).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star (WithLp.ofLp psi)

theorem hw : hadamardWeight =
    ![weightOne H2 / 2, weightOne H2 / 2, weightTwo H2 / 2, weightTwo H2 / 2] := rfl

theorem rho_eq : rhoHadamard = privateMixture (weightOne H2) (weightTwo H2) (xForm X1) (xForm X2) :=
  rfl

theorem flag_trace (i : Fin 4) : (hadamardFlag i).trace = 1 := by
  have := s2ne
  fin_cases i <;>
    simp [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two, flag0, flag1, flag2, flag3,
      X1_apply, X2_apply] <;> ring

theorem flag_psd (i : Fin 4) : (hadamardFlag i).PosSemidef := by
  fin_cases i
  · exact ((pd_psd _).add (pd_psd _)).smul (by rw [Complex.le_def]; norm_num)
  · exact ((pd_psd _).add (pd_psd _)).smul (by rw [Complex.le_def]; norm_num)
  · exact pd_psd _
  · exact pd_psd _

theorem pair_norm (odd : Bool) (ph : ℂ) (hph : ‖ph‖ = 1) : ‖pairKet odd ph‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  have h2 : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ ^ 2 = 1/2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
      Real.sq_sqrt (by norm_num)]; norm_num
  cases odd <;>
    simp [pairKet, Fintype.sum_prod_type, Fin.sum_univ_two, norm_mul, mul_pow, h2, hph] <;> norm_num

end BellFlagAux

open BellFlagAux in
theorem solution :
    rhoHadamard = ∑ i : Fin 4, (hadamardWeight i : ℂ) •
      Matrix.kronecker (pureDensity (((![pairKet false 1, pairKet false (-1), pairKet true 1, pairKet true (-1)]) i))) (hadamardFlag i) ∧
    (∀ i, 0 ≤ hadamardWeight i) ∧ (∑ i, hadamardWeight i) = 1 ∧
    (∀ i, ‖((![pairKet false 1, pairKet false (-1), pairKet true 1, pairKet true (-1)]) i)‖ = 1 ∧ IsDensityMatrix (hadamardFlag i)) := by
  have hpos : 0 < entrySum H2 := by rw [entrySum_H2]; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rho_eq, privateMixture, blockA, blockB, Fin.sum_univ_four, hw]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    push_cast
    module
  · intro i
    fin_cases i <;> simp [hw, weightOne, weightTwo] <;> positivity
  · rw [Fin.sum_univ_four]
    simp only [hw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, weightOne, weightTwo]
    field_simp
    ring
  · intro i
    refine ⟨?_, flag_psd i, flag_trace i⟩
    fin_cases i <;> simp [pair_norm]
