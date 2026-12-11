-- Prove2me | solution 1 for Suzuki2026.equiv_invariance
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:10:47.666306+00:00
-- url     : https://prove2.me/submissions/7ad44289-fa57-40c0-bcb5-74f65b7fb551

import Definitions.hex_bb.hex_21.Def_Suzuki2026_Defs
import Mathlib

open Matrix

namespace SuzukiAuxE
open Suzuki2026

variable {n : ℕ}

theorem chi_real (i : Fin n) (x : Bits n) :
    chi i x = (((if x i then -1 else 1 : ℝ)) : ℂ) := by
  unfold chi; split_ifs <;> simp

theorem re_chi_mul (i : Fin n) (x : Bits n) (z : ℂ) :
    (chi i x * z).re = (if x i then -1 else 1 : ℝ) * z.re := by
  rw [chi_real, Complex.re_ofReal_mul]

def bitsEquiv (π : Equiv.Perm (Fin n)) (t : Bits n) : Bits n ≃ Bits n where
  toFun x := permBits π (xorBits x t)
  invFun y := xorBits (permBits π.symm y) t
  left_inv x := by funext k; simp [permBits, xorBits]
  right_inv y := by funext k; simp [permBits, xorBits]

theorem chi_mul_chi (π : Equiv.Perm (Fin n)) (t x : Bits n) (i : Fin n) :
    chi i x * chi i t = chi (π i) (permBits π (xorBits x t)) := by
  unfold chi permBits xorBits
  simp only [Equiv.symm_apply_apply]
  cases x i <;> cases t i <;> simp

theorem trace_map_star {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℂ) :
    (A.map star * B.map star).trace = star ((A * B).trace) := by
  simp [Matrix.trace, Matrix.mul_apply]

end SuzukiAuxE

open Suzuki2026

theorem solution {n k : ℕ} (ρ : Bits n → Matrix (Fin k) (Fin k) ℂ)
    (O : Fin n → Matrix (Fin k) (Fin k) ℂ) (π : Equiv.Perm (Fin n)) (t : Bits n)
    (U : Matrix (Fin k) (Fin k) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin k) ℂ) (anti : Bool) :
    avgBias (equivStates ρ π t U anti) (equivObs O π t U anti) = avgBias ρ O := by
  have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hconj : ∀ A B : Matrix (Fin k) (Fin k) ℂ,
      (U * A * star U * (U * B * star U)).trace = (A * B).trace := by
    intro A B
    have e : U * A * star U * (U * B * star U) = U * (A * B) * star U := by
      calc U * A * star U * (U * B * star U)
          = U * A * (star U * U) * B * star U := by simp only [Matrix.mul_assoc]
        _ = U * (A * B) * star U := by
            rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have htrace : ∀ A B : Matrix (Fin k) (Fin k) ℂ,
      ((conjTheta U anti A) * (conjTheta U anti B)).trace.re = (A * B).trace.re := by
    intro A B
    unfold conjTheta
    cases anti
    · simp only [Bool.false_eq_true, if_false]
      rw [hconj]
    · simp only [if_true]
      rw [hconj, SuzukiAuxE.trace_map_star]
      simp
  have hterm : ∀ (i : Fin n) (x : Bits n),
      (chi i x * (equivStates ρ π t U anti x * equivObs O π t U anti i).trace).re
        = (chi (π i) (SuzukiAuxE.bitsEquiv π t x) *
            (ρ (SuzukiAuxE.bitsEquiv π t x) * O (π i)).trace).re := by
    intro i x
    unfold equivStates equivObs
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc,
      SuzukiAuxE.chi_mul_chi π t x i]
    rw [SuzukiAuxE.re_chi_mul, htrace]
    show _ = (chi (π i) (permBits π (xorBits x t)) *
            (ρ (permBits π (xorBits x t)) * O (π i)).trace).re
    rw [SuzukiAuxE.re_chi_mul]
  unfold avgBias
  congr 1
  simp_rw [hterm]
  rw [← Equiv.sum_comp π (fun j => ∑ x, (chi j x * (ρ x * O j).trace).re)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp (SuzukiAuxE.bitsEquiv π t)
    (fun y => (chi (π i) y * (ρ y * O (π i)).trace).re)]
