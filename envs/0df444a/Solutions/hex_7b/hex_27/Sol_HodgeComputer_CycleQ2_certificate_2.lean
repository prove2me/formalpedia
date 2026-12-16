-- Prove2me | solution 2 for HodgeComputer.CycleQ2.certificate
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-16T06:31:32.7907+00:00
-- url     : https://prove2.me/submissions/507c9eb2-fc39-4e10-b56e-cfae8993f088
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_f4.hex_1a.Thm_HodgeComputer_CycleQ2_normalDerivative_relPrime
import Definitions.hex_84.hex_5c.Def_HodgeComputerCycleQ2GradedLinear
import Theorems.hex_05.hex_82.Thm_HodgeComputer_CycleQ2_normalChart_graded_linear_system
import Theorems.hex_f1.hex_87.Thm_HodgeComputer_NormalChart_certificate_of_residue_at_pole
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Definitions.hex_ae.hex_65.Def_HodgeComputerCycleQ2
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open HodgeComputer HodgeComputer.CycleQ2 MvPolynomial

-- Adapted from shivm's Prove2Me submission a515619d-4b87-4a3a-8537-17887f484b6c
-- and pageman's 69fe4a81-17e5-4a57-9c8b-1cfbdc055080 and cb53af3d-5254-4a89-aea7-8bd0724f8eae.
-- Apache 2.0. Direct specialization to the polynomial graded system.
private theorem F_homogeneous : F.IsHomogeneous 6 := by
  unfold F
  exact (((((((((isHomogeneous_X_pow 0 6).add (((((isHomogeneous_X_pow 0 3).mul (isHomogeneous_X ℂ (1 : Fin 6))).mul (isHomogeneous_X ℂ (3 : Fin 6))).mul (isHomogeneous_X ℂ (4 : Fin 6))).mul (isHomogeneous_C (Fin 6) (1 / 2 : ℂ)))).add (((((isHomogeneous_X ℂ (0 : Fin 6)).mul (isHomogeneous_X_pow 2 3)).mul (isHomogeneous_X ℂ (3 : Fin 6))).mul (isHomogeneous_X ℂ (5 : Fin 6))).mul (isHomogeneous_C (Fin 6) (1 / 2 : ℂ)))).add (isHomogeneous_X_pow 1 6)).add (((((isHomogeneous_X_pow 1 3).mul (isHomogeneous_X ℂ (2 : Fin 6))).mul (isHomogeneous_X ℂ (4 : Fin 6))).mul (isHomogeneous_X ℂ (5 : Fin 6))).mul (isHomogeneous_C (Fin 6) (1 / 2 : ℂ)))).add (isHomogeneous_X_pow 2 6)).add (isHomogeneous_X_pow 3 6)).add (isHomogeneous_X_pow 4 6)).add (isHomogeneous_X_pow 5 6))

private theorem A_homogeneous : A.IsHomogeneous 12 := by
  unfold A
  exact ((((((isHomogeneous_X_pow 0 2).mul (isHomogeneous_X_pow 1 2)).mul (isHomogeneous_X_pow 2 3)).mul (isHomogeneous_X_pow 3 2)).mul (isHomogeneous_X_pow 4 2)).mul (isHomogeneous_X ℂ (5 : Fin 6)))

private theorem F_nonzero : F ≠ 0 := by
  intro h
  have hx := congrArg (MvPolynomial.eval (fun _ : Fin 6 => (1 : ℂ))) h
  norm_num [F, n] at hx

private theorem normal_nonzero : NormalChart.normal F ≠ 0 := by
  intro hz
  have hcp := normalDerivative_relPrime
  rw [hz] at hcp
  have hu : IsUnit F := isRelPrime_zero_right.mp hcp
  have hd := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2
  have h6 := F_homogeneous.totalDegree F_nonzero
  omega

namespace CycleQ2GradedBridge
lemma pderiv0_X0 : pderiv (0 : Fin 6) (X 0 : AmbientPoly 5) = 1 := by simp [pderiv_X_self]
lemma pderiv0_X1 : pderiv (0 : Fin 6) (X (1 : Fin 6) : AmbientPoly 5) = 0 := by simp [pderiv_X_of_ne]
lemma pderiv0_X2 : pderiv (0 : Fin 6) (X (2 : Fin 6) : AmbientPoly 5) = 0 := by simp [pderiv_X_of_ne]
lemma pderiv0_X3 : pderiv (0 : Fin 6) (X (3 : Fin 6) : AmbientPoly 5) = 0 := by simp [pderiv_X_of_ne]
lemma pderiv0_X4 : pderiv (0 : Fin 6) (X (4 : Fin 6) : AmbientPoly 5) = 0 := by simp [pderiv_X_of_ne]
lemma pderiv0_X5 : pderiv (0 : Fin 6) (X (5 : Fin 6) : AmbientPoly 5) = 0 := by simp [pderiv_X_of_ne]

lemma d0F :
    pderiv (0 : Fin 6) (F : AmbientPoly 5) =
      X 0 ^ 2 * X 1 * X 3 * X 4 * C (1 / 2 : ℂ) * 3 + X 0 ^ 5 * 6 +
        X 3 * C (1 / 2 : ℂ) * X 2 ^ 3 * X 5 := by
  simp only [F, n, Derivation.map_add, pderiv_mul, pderiv_pow, pderiv_C_mul, pderiv_C,
    pderiv0_X0, pderiv0_X1, pderiv0_X2, pderiv0_X3, pderiv0_X4, pderiv0_X5, mul_zero, zero_mul,
    add_zero, zero_add, mul_one, one_mul, Nat.cast_ofNat,
    show (6 : ℕ) - 1 = 5 from by decide, show (3 : ℕ) - 1 = 2 from by decide]
  ring

lemma pderiv0_three : pderiv (0 : Fin 6) (3 : AmbientPoly 5) = 0 := by
  have : (3 : AmbientPoly 5) = 1 + 1 + 1 := by norm_num
  rw [this, Derivation.map_add, Derivation.map_add, pderiv_one]
  simp

lemma pderiv0_six : pderiv (0 : Fin 6) (6 : AmbientPoly 5) = 0 := by
  have : (6 : AmbientPoly 5) = 3 + 3 := by norm_num
  rw [this, Derivation.map_add, pderiv0_three]
  simp

lemma d00F :
    pderiv (0 : Fin 6) (pderiv (0 : Fin 6) (F : AmbientPoly 5)) =
      X 0 * X 1 * X 3 * X 4 * C (1 / 2 : ℂ) * 3 * 2 + X 0 ^ 4 * 6 * 5 := by
  rw [d0F]
  simp only [Derivation.map_add, pderiv_mul, pderiv_pow, pderiv_C_mul, pderiv_C, pderiv0_three,
    pderiv0_X0, pderiv0_X1, pderiv0_X2, pderiv0_X3, pderiv0_X4, pderiv0_X5, pderiv0_three,
    pderiv0_six,
    mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, Nat.cast_ofNat,
    show (2 : ℕ) - 1 = 1 from by decide, show (5 : ℕ) - 1 = 4 from by decide]
  ring

def PF0 : AmbientPoly 5 := NormalChart.normal (F : AmbientPoly 5)

def dBGoal : AmbientPoly 5 :=
  C (2⁻¹ : ℂ) * (X 0 * X 1 ^ 2 * X 2 ^ 3 * X 3 ^ 2 * X 4 ^ 2 * X 5 * 2)

def PGoal : AmbientPoly 5 :=
  X 0 ^ 2 * X 1 * X 3 * X 4 * C (1 / 2 : ℂ) * 3 + X 0 ^ 5 * 6 +
    X 3 * C (1 / 2 : ℂ) * X 2 ^ 3 * X 5

def P00Goal : AmbientPoly 5 :=
  X 0 * X 1 * X 3 * X 4 * C (1 / 2 : ℂ) * 3 * 2 + X 0 ^ 4 * 6 * 5

lemma d0B_ann :
    pderiv (0 : Fin 6)
        (C (2⁻¹ : ℂ) * (X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 3 * X 3 ^ 2 * X 4 ^ 2 * X 5 : AmbientPoly 5)) =
      dBGoal := by
  unfold dBGoal
  rw [pderiv_C_mul]
  simp only [Derivation.map_add, pderiv_mul, pderiv_pow, pderiv_C, pderiv0_X0, pderiv0_X1,
    pderiv0_X2, pderiv0_X3, pderiv0_X4, pderiv0_X5, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, one_mul, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from by decide]
  ring

lemma PF_eq : PF0 = PGoal := by
  unfold PF0 NormalChart.normal PGoal
  exact d0F

lemma P00_eq : pderiv (0 : Fin 6) PF0 = P00Goal := by
  unfold PF0 NormalChart.normal P00Goal
  exact d00F

lemma dB_eq : pderiv (0 : Fin 6) chartPole = dBGoal := by
  unfold chartPole A n
  exact d0B_ann

lemma source_eq_probe : PF0 * pderiv (0 : Fin 6) chartPole - chartPole * pderiv (0 : Fin 6) PF0 = explicitSource := by
  rw [dB_eq, P00_eq, PF_eq]
  unfold PGoal dBGoal P00Goal explicitSource chartPole A n
  ring

lemma nat_coe (k : ℕ) : (k : AmbientPoly 5) = C (k : ℂ) := by
  simp

lemma coeff1 : (C ((1 / 2 : ℂ) ^ 2) * C (2 : ℂ) : AmbientPoly 5) = C (2⁻¹ : ℂ) := by
  rw [← RingHom.map_mul]
  norm_num

lemma coeff18 : (C (1 / 2 : ℂ) * C (18 : ℂ) : AmbientPoly 5) = C (9 : ℂ) := by
  rw [← RingHom.map_mul]
  norm_num

lemma coeff9 : (C (-9 : ℂ) : AmbientPoly 5) = -C (9 : ℂ) := by
  rw [← RingHom.map_neg]

lemma source_sparse : explicitSource = sparseSource := by
  let m1 : AmbientPoly 5 := X 0 * X 1 ^ 2 * X 2 ^ 6 * X 3 ^ 3 * X 4 ^ 2 * X 5 ^ 2
  let m2 : AmbientPoly 5 := X 0 ^ 6 * X 1 ^ 2 * X 2 ^ 3 * X 3 ^ 2 * X 4 ^ 2 * X 5
  have h2 : (2 : AmbientPoly 5) = C (2 : ℂ) := nat_coe 2
  have h18 : (18 : AmbientPoly 5) = C (18 : ℂ) := nat_coe 18
  have e1 : explicitSource =
      m1 * (C ((1 / 2 : ℂ) ^ 2) * C (2 : ℂ)) - m2 * (C (1 / 2 : ℂ) * C (18 : ℂ)) := by
    unfold explicitSource m1 m2
    rw [h2, h18]
    simp only [← map_pow]
    ring
  have e2 : sparseSource = m1 * C (2⁻¹ : ℂ) + m2 * C (-9 : ℂ) := by
    unfold sparseSource m1 m2
    ring
  rw [e1, e2, coeff1, coeff18, coeff9]
  ring


theorem liftGraded (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n)
    (h : gradedLinear S W Q = gradedInhomogeneous S) :
    NormalChart.residue F chartPole S W = F ^ 2 * Q := by
  let D : AmbientPoly 5 := chartDivergence S W
  let T : AmbientPoly 5 := (F : AmbientPoly 5) ^ 2 * (Q : AmbientPoly 5)
  let U : AmbientPoly 5 := (S : AmbientPoly 5) ^ 2
  change D - T = (-1 : AmbientPoly 5) * (U * sparseSource) at h
  change U * (PF0 * pderiv (0 : Fin 6) chartPole - chartPole * pderiv (0 : Fin 6) PF0) +
    D = T
  rw [source_eq_probe, source_sparse]
  calc
    _ = U * sparseSource + ((-1 : AmbientPoly 5) * (U * sparseSource) + T) := by
      rw [← h]
      ring
    _ = _ := by ring

end CycleQ2GradedBridge

theorem solution :
    HodgeComputer.HasCertificate
      (n := HodgeComputer.CycleQ2.n)
      HodgeComputer.CycleQ2.F
      HodgeComputer.CycleQ2.A
      HodgeComputer.CycleQ2.d
      HodgeComputer.CycleQ2.q  := by
  obtain ⟨S, W, Q, hS, hShom, _, hFS, hWhom, _, heq⟩ := normalChart_graded_linear_system
  have hres := CycleQ2GradedBridge.liftGraded S W Q heq
  refine ⟨NormalChart.denominator F S, NormalChart.numerator F (MvPolynomial.C ((2 : ℂ)⁻¹) * A) S W, Q, ?_⟩
  exact HodgeComputer.NormalChart.certificate_of_residue_at_pole 2 (by decide) F A S W Q
    F_nonzero F_homogeneous A_homogeneous normal_nonzero normalDerivative_relPrime
    hS hShom hFS hWhom hres

