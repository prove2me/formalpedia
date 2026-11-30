-- Prove2me | solution 1 for Auto.aux_scaledIteratedDeriv_modulated_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:57:33.229858+00:00
-- url     : https://prove2.me/submissions/f376463b-7dd4-4a8d-80e8-917384d52f0b

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_b0.hex_c4.Thm_Auto_aux_fourierPhase_contDiff
public import Theorems.hex_92.hex_fc.Thm_Auto_aux_scaledIteratedDeriv_fourierPhase_sub_one_le
public import Theorems.hex_c2.hex_d4.Thm_Auto_aux_scaledIteratedDeriv_le_maxUpTo

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (rhoHat : ℝ → ℂ)
    (hrhoHat : ContDiff ℝ N rhoHat) (hrhoHatSupport : HasCompactSupport rhoHat)
    (xi y : ℝ) (hxi : |xi| ≤ 1) (hsmall : 2 * Real.pi * |y| ≤ 1) :
    (2 * Real.pi)⁻¹ ^ N *
        ‖iteratedDeriv N
          (fun u : ℝ => rhoHat u * ((Real.fourierChar (u * y)).1 - 1)) xi‖ ≤
      (1 + (2 * Real.pi)⁻¹) ^ N *
        aux_maxUpTo
          (fun nu => (2 * Real.pi)⁻¹ ^ nu *
            sSup (Set.range fun u : ℝ => ‖iteratedDeriv nu rhoHat u‖)) N *
        (2 * Real.pi * |y|) := by
  let M : ℝ := aux_maxUpTo
    (fun nu => (2 * Real.pi)⁻¹ ^ nu *
      sSup (Set.range fun u : ℝ => ‖iteratedDeriv nu rhoHat u‖)) N
  let a : ℝ := 2 * Real.pi * |y|
  let q : ℝ := (2 * Real.pi)⁻¹
  have ha : 0 ≤ a := by
    dsimp [a]
    positivity
  have hq : 0 ≤ q := by
    dsimp [q]
    positivity
  have hphaseCont : ContDiffAt ℝ N
      (fun u : ℝ => (Real.fourierChar (u * y)).1 - 1) xi :=
    ((aux_fourierPhase_contDiff N y).sub contDiff_const).contDiffAt
  have hM : 0 ≤ M := by
    have hzero := aux_scaledIteratedDeriv_le_maxUpTo N 0 rhoHat hrhoHat
      hrhoHatSupport zero_le xi
    have hzero' : ‖rhoHat xi‖ ≤ M := by
      simpa only [pow_zero, one_mul, iteratedDeriv_zero] using hzero
    exact (norm_nonneg (rhoHat xi)).trans hzero'
  change q ^ N *
      ‖iteratedDeriv N
        (rhoHat * fun u : ℝ => (Real.fourierChar (u * y)).1 - 1) xi‖ ≤
      (1 + q) ^ N * M * a
  rw [iteratedDeriv_mul hrhoHat.contDiffAt hphaseCont]
  calc
    q ^ N *
        ‖∑ i ∈ Finset.range (N + 1),
          ↑(N.choose i) * iteratedDeriv i rhoHat xi *
            iteratedDeriv (N - i)
              (fun u : ℝ => (Real.fourierChar (u * y)).1 - 1) xi‖ ≤
        q ^ N * ∑ i ∈ Finset.range (N + 1),
          ‖↑(N.choose i) * iteratedDeriv i rhoHat xi *
            iteratedDeriv (N - i)
              (fun u : ℝ => (Real.fourierChar (u * y)).1 - 1) xi‖ := by
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hq _)
    _ = ∑ i ∈ Finset.range (N + 1), q ^ N *
          ‖↑(N.choose i) * iteratedDeriv i rhoHat xi *
            iteratedDeriv (N - i)
              (fun u : ℝ => (Real.fourierChar (u * y)).1 - 1) xi‖ := by
      rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ Finset.range (N + 1),
        (N.choose i : ℝ) * (q ^ (N - i) * (M * a)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hiN : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hRho := aux_scaledIteratedDeriv_le_maxUpTo N i rhoHat hrhoHat
        hrhoHatSupport hiN xi
      have hPhase := aux_scaledIteratedDeriv_fourierPhase_sub_one_le (N - i) xi y
        (by omega) hsmall
      have hterm :
          q ^ N *
              ‖↑(N.choose i) * iteratedDeriv i rhoHat xi *
                iteratedDeriv (N - i)
                  (fun u : ℝ => (Real.fourierChar (u * y)).1 - 1) xi‖ =
            (N.choose i : ℝ) *
              (q ^ i * ‖iteratedDeriv i rhoHat xi‖) *
              (q ^ (N - i) *
                ‖iteratedDeriv (N - i)
                  (fun u : ℝ => (Real.fourierChar (u * y)).1 - 1) xi‖) := by
        rw [norm_mul, norm_mul, norm_natCast]
        have hpow : q ^ N = q ^ i * q ^ (N - i) := by
          rw [← pow_add, Nat.add_sub_of_le hiN]
        rw [hpow]
        ring
      rw [hterm]
      calc
        (N.choose i : ℝ) * (q ^ i * ‖iteratedDeriv i rhoHat xi‖) *
            (q ^ (N - i) *
              ‖iteratedDeriv (N - i)
                (fun u : ℝ => (Real.fourierChar (u * y)).1 - 1) xi‖) =
            (N.choose i : ℝ) *
              ((q ^ i * ‖iteratedDeriv i rhoHat xi‖) *
                (q ^ (N - i) *
                  ‖iteratedDeriv (N - i)
                    (fun u : ℝ => (Real.fourierChar (u * y)).1 - 1) xi‖)) := by
          ring
        _ ≤ (N.choose i : ℝ) * (M * (q ^ (N - i) * a)) := by
          apply mul_le_mul_of_nonneg_left
          · exact mul_le_mul hRho hPhase (by positivity) hM
          · positivity
        _ = (N.choose i : ℝ) * (q ^ (N - i) * (M * a)) := by ring
    _ = ∑ i ∈ Finset.range (N + 1),
        ((N.choose i : ℝ) * q ^ (N - i)) * (M * a) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = (∑ i ∈ Finset.range (N + 1),
        (N.choose i : ℝ) * q ^ (N - i)) * (M * a) :=
      (Finset.sum_mul _ _ _).symm
    _ = (1 + q) ^ N * M * a := by
      have hsum : (∑ i ∈ Finset.range (N + 1),
          (N.choose i : ℝ) * q ^ (N - i)) = (1 + q) ^ N := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using (add_pow (1 : ℝ) q N).symm
      rw [hsum]
      ring
end Auto
