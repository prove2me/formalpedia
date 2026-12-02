-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.hasSum_centralBinom_mul_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:13:01.174095+00:00
-- url     : https://prove2.me/submissions/9e14bbbd-8b9f-4986-9b34-a9c1dd6a8aa2

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
section
namespace SquareMaximality
namespace ClosedWalk
open Filter Finset
open scoped Topology
private lemma multichoose_succ_mul (r : ℝ) (n : ℕ) :
    (n + 1 : ℝ) * Ring.multichoose r (n + 1) =
      (r + n) * Ring.multichoose r n := by
  apply mul_left_cancel₀ (a := (n.factorial : ℝ)) (by positivity)
  calc
    (n.factorial : ℝ) * ((n + 1 : ℝ) * Ring.multichoose r (n + 1)) =
        ((n + 1).factorial : ℝ) * Ring.multichoose r (n + 1) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          ring
    _ = (ascPochhammer ℕ (n + 1)).smeval r := by
          simpa [nsmul_eq_mul] using
            (Ring.factorial_nsmul_multichoose_eq_ascPochhammer r (n + 1))
    _ = (ascPochhammer ℕ n).smeval r * (r + n) := by
          rw [ascPochhammer_succ_right, Polynomial.smeval_mul,
            Polynomial.smeval_add, Polynomial.smeval_X,
            Polynomial.smeval_natCast]
          simp
    _ = (n.factorial : ℝ) * ((r + n) * Ring.multichoose r n) := by
          rw [← Ring.factorial_nsmul_multichoose_eq_ascPochhammer]
          simp only [nsmul_eq_mul]
          ring
private lemma four_pow_mul_multichoose_half (n : ℕ) :
    (4 : ℝ) ^ n * Ring.multichoose (1 / 2 : ℝ) n = Nat.centralBinom n := by
  induction n with
  | zero => simp [Nat.centralBinom_zero]
  | succ n ih =>
      apply mul_left_cancel₀ (a := (n + 1 : ℝ)) (by positivity)
      calc
        (n + 1 : ℝ) *
            ((4 : ℝ) ^ (n + 1) * Ring.multichoose (1 / 2 : ℝ) (n + 1)) =
            (4 : ℝ) ^ n * 4 *
              ((n + 1 : ℝ) * Ring.multichoose (1 / 2 : ℝ) (n + 1)) := by
                rw [pow_succ]
                ring
        _ = (4 : ℝ) ^ n * 4 *
              (((1 / 2 : ℝ) + n) * Ring.multichoose (1 / 2 : ℝ) n) := by
                rw [multichoose_succ_mul]
        _ = (2 * (2 * n + 1) : ℝ) *
              ((4 : ℝ) ^ n * Ring.multichoose (1 / 2 : ℝ) n) := by
                ring
        _ = (2 * (2 * n + 1) : ℝ) * Nat.centralBinom n := by rw [ih]
        _ = (n + 1 : ℝ) * Nat.centralBinom (n + 1) := by
              exact_mod_cast (Nat.succ_mul_centralBinom_succ n).symm
private lemma choose_neg_half_mul_neg_four_pow (n : ℕ) :
    Ring.choose (-1 / 2 : ℝ) n * (-4 : ℝ) ^ n = Nat.centralBinom n := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Ring.choose_neg']
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul,
    Int.cast_negOnePow_natCast]
  rw [show (-4 : ℝ) = (-1) * 4 by ring, mul_pow]
  have hs : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (-1 : ℝ) ^ n * Ring.multichoose (1 / 2 : ℝ) n *
        ((-1 : ℝ) ^ n * 4 ^ n) =
        ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
          (4 ^ n * Ring.multichoose (1 / 2 : ℝ) n) := by ring
    _ = 4 ^ n * Ring.multichoose (1 / 2 : ℝ) n := by rw [hs, one_mul]
    _ = Nat.centralBinom n := four_pow_mul_multichoose_half n
private lemma choose_neg_half_term (x : ℝ) (n : ℕ) :
    Ring.choose (-1 / 2 : ℝ) n * (-4 * x) ^ n =
      (Nat.centralBinom n : ℝ) * x ^ n := by
  rw [mul_pow, ← mul_assoc, choose_neg_half_mul_neg_four_pow]
end ClosedWalk
end SquareMaximality
end

set_option autoImplicit true
open SquareMaximality
open SquareMaximality.ClosedWalk
open Filter Finset
open scoped Topology
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {x : ℝ} (hx : |4 * x| < 1) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) * x ^ n)
      (1 / Real.sqrt (1 - 4 * x)) := by
  have hmem : (-4 * x : ℝ) ∈ Metric.eball 0 1 := by
    simp only [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, ENNReal.ofReal_lt_one]
    simpa [abs_mul, mul_comm] using hx
  have h :=
    (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (-1 / 2 : ℝ))).hasSum_sub hmem
  have h' : HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) * x ^ n)
      ((1 + -4 * x) ^ (-1 / 2 : ℝ)) := h.congr fun n ↦ by
    simp only [binomialSeries_apply, sub_zero, smul_eq_mul, List.ofFn_const,
      List.prod_replicate, choose_neg_half_term]
  have hbase : 0 < 1 - 4 * x := by
    rw [abs_lt] at hx
    linarith
  have hrpow : (1 + -4 * x) ^ (-1 / 2 : ℝ) = 1 / Real.sqrt (1 - 4 * x) := by
    rw [show 1 + -4 * x = 1 - 4 * x by ring,
      show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hbase.le,
      ← Real.sqrt_eq_rpow]
    rw [one_div]
  rwa [hrpow] at h'
end SquareMaximality.ClosedWalk
