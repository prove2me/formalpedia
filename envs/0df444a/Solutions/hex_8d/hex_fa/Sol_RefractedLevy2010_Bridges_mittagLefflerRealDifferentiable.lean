-- Prove2me | solution 1 for RefractedLevy2010.Bridges.mittagLefflerRealDifferentiable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:10:00.085812+00:00
-- url     : https://prove2.me/submissions/24790c5e-5f2a-4c25-ab69-b44a89c9692c

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_9a.hex_f6.Thm_RefractedLevy2010_Bridges_mittagLefflerRealSummable
open Set Filter RefractedLevy2010
open scoped Topology
noncomputable section

theorem solution (β : ℝ) (hβ : 0 < β) : Differentiable ℝ (mittagLeffler β) := by
  intro y
  let R := |y|+1
  let S := Ioo (-R) R
  have hR : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg y]
  have hy : y ∈ S := abs_lt.mp (by dsimp [R]; linarith : |y| < R)
  let K (n : ℕ) := Real.Gamma (β*(n:ℝ)+1)
  let f (n : ℕ) (z : ℝ) := z^n/K n
  let D (n : ℕ) (z : ℝ) := (n:ℝ)*z^(n-1)/K n
  have hK (n : ℕ) : 0 < K n := Real.Gamma_pos_of_pos (by change 0 < β*(n:ℝ)+1; positivity)
  have hsum := Bridges.mittagLefflerRealSummable β hβ (2*R)
  have hdf (n : ℕ) (z : ℝ) (_ : z ∈ S) : HasDerivAt (f n) (D n z) z := by
    simpa only [f,D,id_eq,Pi.pow_apply,mul_one] using ((hasDerivAt_id z).pow n).div_const (K n)
  have hBound (n : ℕ) (z : ℝ) (hz : z ∈ S) : ‖D n z‖ ≤ (2*R)^n/K n := by
    have hZ : |z| ≤ R := (abs_lt.mpr hz).le
    have hN : n ≤ 2^n := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hp : 1 ≤ 2^n := Nat.one_le_two_pow
        simp only [pow_succ]
        omega
    have hNr : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast hN
    have hp : |z|^(n-1) ≤ R^n :=
      (pow_le_pow_left₀ (abs_nonneg _) hZ _).trans
        (pow_le_pow_right₀ hR (Nat.sub_le _ _))
    dsimp only [D]
    rw [Real.norm_eq_abs,abs_div,abs_mul,abs_pow,abs_of_pos (hK n),abs_of_nonneg (Nat.cast_nonneg _),mul_pow]
    exact div_le_div_of_nonneg_right (mul_le_mul hNr hp (pow_nonneg (abs_nonneg _) _) (by positivity)) (hK n).le
  have hSum' : Summable (fun n => (2*R)^n/K n) := hsum
  exact (hasDerivAt_tsum_of_isPreconnected hSum' isOpen_Ioo (convex_Ioo _ _).isPreconnected
    hdf hBound hy (Bridges.mittagLefflerRealSummable β hβ y) hy).differentiableAt
