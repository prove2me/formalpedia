-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P13.bellDiagonal_onlyPauli
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:06:22.12392+00:00
-- url     : https://prove2.me/submissions/d59e0f4d-1648-447a-9b2c-5317fb2f691c

import Definitions.hex_18.hex_01.Def_QAlgorithms_Papers_Independent_Intakethird100_P13
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ext
import Mathlib.Tactic.LinearCombination
set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexConjugate
open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P13

private def xor4 : Fin 4 → Fin 4 → Fin 4 :=
  ![![0,1,2,3],![1,0,3,2],![2,3,0,1],![3,2,1,0]]

private theorem sum_xor4 (f : Fin 4 → ℝ) (k h : Fin 4) :
    ∑ j, f (xor4 j (xor4 k h)) = ∑ j, f j := by
  fin_cases k <;> fin_cases h <;> simp [xor4, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;> ring

private def newLaw (w : Fin 4 → ℝ) (p : Fin 4 → Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun j => (1/4:ℝ) * ∑ k, ∑ h, w h * p (xor4 j (xor4 k h)) k

private theorem newLaw_prob (w : Fin 4 → ℝ) (hw : FourOutcomeLaw w)
    (p : Fin 4 → Fin 4 → ℝ) (hp : ClassicalTeleportationLaw p) :
    FourOutcomeLaw (newLaw w p) := by
  constructor
  · intro j
    apply mul_nonneg (by norm_num : (0:ℝ)≤1/4)
    apply Finset.sum_nonneg
    intro k hk
    apply Finset.sum_nonneg
    intro h hh
    exact mul_nonneg (hw.1 h) ((hp k).1 _)
  · unfold newLaw
    rw [← Finset.mul_sum]
    have hsum : (∑ j, ∑ k, ∑ h, w h * p (xor4 j (xor4 k h)) k) = (4:ℝ) := by
      rw [Finset.sum_comm]
      have hinner (k : Fin 4) : (∑ j, ∑ h, w h * p (xor4 j (xor4 k h)) k) = 1 := by
        rw [Finset.sum_comm]
        calc
          _ = ∑ h, w h * (∑ j, p j k) := by
            apply Finset.sum_congr rfl
            intro h hh
            rw [← Finset.mul_sum, sum_xor4 (fun l => p l k) k h]
          _ = 1 := by simp [(hp k).2, hw.2]
      simp_rw [hinner]
      norm_num
    rw [hsum]
    norm_num

set_option maxHeartbeats 2000000 in
private theorem bell_formula (w : Fin 4 → ℝ) (p : Fin 4 → Fin 4 → ℝ) :
    noisyTeleport (teleportationBellMixture w) p = pauliMixture (newLaw w p) := by
  have hc2 : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hc4 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)^4 = 1/4 := by
    rw [inv_pow, show (4:ℕ)=2*2 from rfl, pow_mul, hc2]
    norm_num
  have hI6 : Complex.I ^ 6 = -1 := by
    rw [show (6:ℕ)=2*3 from rfl, pow_mul, Complex.I_sq]
    norm_num
  funext rho
  ext a b
  cases a <;> cases b <;>
    simp [noisyTeleport, teleportationBellMixture, qubitBellBranch,
      teleportationBellProjector, teleportationBellAmplitude, teleportationPauli,
      QAlgorithms.QubitChannels.sigma, pauliX, pauliY, pauliZ, pauliMixture,
      newLaw, xor4, Fin.sum_univ_succ, Fintype.sum_bool, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Matrix.mul_apply,
      Matrix.conjTranspose_apply, map_sum, map_mul] <;>
    ring_nf <;> norm_num [hc4, Complex.I_sq, hI6] <;> ring

theorem solution (w : Fin 4 → ℝ) (hw : FourOutcomeLaw w)
    (p : Fin 4 → Fin 4 → ℝ) (hp : ClassicalTeleportationLaw p) :
    IsPauli (noisyTeleport (teleportationBellMixture w) p) := by
  exact ⟨newLaw w p, newLaw_prob w hw p hp, bell_formula w p⟩
