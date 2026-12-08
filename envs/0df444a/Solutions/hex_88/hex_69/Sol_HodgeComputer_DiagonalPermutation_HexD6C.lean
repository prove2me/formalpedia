-- Prove2me | solution 1 for HodgeComputer.DiagonalPermutation.HexD6C
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T11:45:12.723183+00:00
-- url     : https://prove2.me/submissions/d1bed1c1-03f2-4423-8ad7-cc0c09d41753

import Theorems.hex_bf.hex_68.Thm_HodgeComputer_DiagonalPermutation_HexD6Zero
import Definitions.hex_e2.hex_a4.Def_HodgeComputerDiagonalPermutationHexGridDefs
import Definitions.hex_8b.hex_62.Def_HodgeComputerDiagonalPermutation
import Definitions.hex_4b.hex_1e.Def_HodgeComputerDiagonalPermutationHexExprs
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic

set_option autoImplicit false

set_option allowUnsafeReducibility true
attribute [reducible] HodgeComputer.DiagonalPermutation.n

noncomputable section

-- ===================================================================
-- C BRIDGE (obligation (f)): HexD6Zero (Z) -> HexD6C (C).
-- Map lemmas: each Z poly maps to its C expr times the scale.
-- ===================================================================












lemma hmap_Rz : MvPolynomial.map (algebraMap ℤ ℂ) Rz =
    MvPolynomial.C (77077 : ℂ) * res0expr := by
  simp only [Rz, Rzg0, Rzg1, Rzc0, Rzc1, Rzc2, Rzc3, Rzc4, Rzc5, Rzc6, Rzc7, Rzc8, res0expr, map_add, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X] <;> (try simp only [← MvPolynomial.C_mul, mul_add, ← mul_assoc]) <;> (try simp only [map_ofNat, map_neg]) <;> (try norm_num) <;> (try simp only [map_ofNat]) <;> ring

lemma C_div7_5005 : MvPolynomial.C ((1:ℂ)/7) * (5005 : MvPolynomial (Fin 6) ℂ) = 715 := by
  rw [show (5005 : MvPolynomial (Fin 6) ℂ) = MvPolynomial.C (5005:ℂ) from (map_natCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 6) ℂ) 5005).symm]
  rw [← MvPolynomial.C_mul]
  have h : ((1:ℂ)/7) * (5005:ℂ) = (715:ℂ) := by norm_num
  rw [h]
  exact (map_natCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 6) ℂ) 715)

lemma C_div13_5005 : MvPolynomial.C ((1:ℂ)/13) * (5005 : MvPolynomial (Fin 6) ℂ) = 385 := by
  rw [show (5005 : MvPolynomial (Fin 6) ℂ) = MvPolynomial.C (5005:ℂ) from (map_natCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 6) ℂ) 5005).symm]
  rw [← MvPolynomial.C_mul]
  have h : ((1:ℂ)/13) * (5005:ℂ) = (385:ℂ) := by norm_num
  rw [h]
  exact (map_natCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 6) ℂ) 385)

lemma C_div11_5005 : MvPolynomial.C ((1:ℂ)/11) * (5005 : MvPolynomial (Fin 6) ℂ) = 455 := by
  rw [show (5005 : MvPolynomial (Fin 6) ℂ) = MvPolynomial.C (5005:ℂ) from (map_natCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 6) ℂ) 5005).symm]
  rw [← MvPolynomial.C_mul]
  have h : ((1:ℂ)/11) * (5005:ℂ) = (455:ℂ) := by norm_num
  rw [h]
  exact (map_natCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 6) ℂ) 455)

-- The hmap_Fz goal, after the expansion phases, carries the RHS coefficients
-- in the form `5005 * (m * C (1/k))` (5005 leftmost, C innermost) -- the
-- plain C_div lemmas (`C (1/k) * 5005`) never match that nesting. These
-- helpers match the actual nesting.
-- The hmap_Fz goal, after ring_nf, is left-nested with coefficients last:
-- `(m * C (1/k)) * 5005`. These helpers match that exact nesting (the earlier
-- right-nested `5005 * (p * C (1/k))` form never occurs).
lemma mul_C_div7_5005 (m : MvPolynomial (Fin 6) ℂ) :
    (m * MvPolynomial.C ((1:ℂ)/7)) * (5005 : MvPolynomial (Fin 6) ℂ) = m * 715 := by
  rw [mul_assoc, C_div7_5005]

lemma mul_C_div11_5005 (m : MvPolynomial (Fin 6) ℂ) :
    (m * MvPolynomial.C ((1:ℂ)/11)) * (5005 : MvPolynomial (Fin 6) ℂ) = m * 455 := by
  rw [mul_assoc, C_div11_5005]

lemma mul_C_div13_5005 (m : MvPolynomial (Fin 6) ℂ) :
    (m * MvPolynomial.C ((1:ℂ)/13)) * (5005 : MvPolynomial (Fin 6) ℂ) = m * 385 := by
  rw [mul_assoc, C_div13_5005]

lemma hmap_Fz : MvPolynomial.map (algebraMap ℤ ℂ) Fz =
    MvPolynomial.C (1001 : ℂ) * HodgeComputer.DiagonalPermutation.F := by
  simp only [Fz, Fzg0, Fzg1, Fzc0, Fzc1, Fzc2, Fzc3, Fzc4, Fzc5, Fzc6, Fzc7, Fzc8, Fzc9, Fzc10, Fzc11, HodgeComputer.DiagonalPermutation.F, map_add, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X] <;> (try simp only [-MvPolynomial.C_mul, mul_add, ← mul_assoc]) <;> (try simp only [map_ofNat]) <;> (try norm_num) <;> (try simp only [map_ofNat, map_neg, map_one]) <;> (simp only [mul_assoc] <;> simp) <;> ring_nf
  (repeat rw [mul_C_div7_5005])
  (repeat rw [mul_C_div11_5005])
  (repeat rw [mul_C_div13_5005])

lemma hmap_Qz : MvPolynomial.map (algebraMap ℤ ℂ) Qz =
    MvPolynomial.C (77 : ℂ) * q0expr := by
  simp only [Qz, Qzg0, Qzc0, Qzc1, Qzc2, q0expr, map_add, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X] <;> (try simp only [← MvPolynomial.C_mul, mul_add, ← mul_assoc]) <;> (try simp only [map_ofNat, map_neg]) <;> (try norm_num) <;> (try simp only [map_ofNat]) <;> ring

lemma hmap_Rzr : MvPolynomial.map (algebraMap ℤ ℂ) Rzr =
    MvPolynomial.C (77077 : ℂ) * r0expr := by
  simp only [Rzr, Rzrg0, Rzrg1, Rzrg2, Rzrg3, Rzrg4, Rzrg5, Rzrg6, Rzrg7, Rzrc0, Rzrc1, Rzrc2, Rzrc3, Rzrc4, Rzrc5, Rzrc6, Rzrc7, Rzrc8, Rzrc9, Rzrc10, Rzrc11, Rzrc12, Rzrc13, Rzrc14, Rzrc15, Rzrc16, Rzrc17, Rzrc18, Rzrc19, Rzrc20, Rzrc21, Rzrc22, Rzrc23, Rzrc24, Rzrc25, Rzrc26, Rzrc27, Rzrc28, Rzrc29, Rzrc30, Rzrc31, Rzrc32, Rzrc33, Rzrc34, Rzrc35, Rzrc36, Rzrc37, Rzrc38, Rzrc39, Rzrc40, Rzrc41, Rzrc42, Rzrc43, Rzrc44, Rzrc45, Rzrc46, Rzrc47, Rzrc48, Rzrc49, Rzrc50, Rzrc51, Rzrc52, Rzrc53, Rzrc54, Rzrc55, Rzrc56, Rzrc57, Rzrc58, Rzrc59, Rzrc60, Rzrc61, Rzrc62, r0expr, r0expr_c0, r0expr_c1, r0expr_c2, r0expr_c3, r0expr_c4, r0expr_c5, r0expr_c6, r0expr_c7, map_add, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X] <;> (try simp only [← MvPolynomial.C_mul, mul_add, ← mul_assoc]) <;> (try simp only [map_ofNat, map_neg]) <;> (try norm_num) <;> (try simp only [map_ofNat]) <;> ring

theorem solution : res0expr =
    HodgeComputer.DiagonalPermutation.F * q0expr + r0expr := by
  have h := congrArg (MvPolynomial.map (algebraMap ℤ ℂ)) HodgeComputer.DiagonalPermutation.HexD6Zero
  simp only [D6, hmap_Rz, hmap_Fz, hmap_Qz, hmap_Rzr, map_sub, map_mul, map_zero, map_ofNat, -MvPolynomial.C_mul, ← mul_assoc] at h
  have h2 : (77077 : MvPolynomial (Fin 6) ℂ) * (res0expr -
      (HodgeComputer.DiagonalPermutation.F * q0expr + r0expr)) = 0 := by
    linear_combination h
  have hC : (77077 : MvPolynomial (Fin 6) ℂ) ≠ 0 := by
    norm_num
  have hQ := (mul_eq_zero.mp h2).resolve_left hC
  exact sub_eq_zero.mp hQ
