-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_16_1_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:51:56.670025+00:00
-- url     : https://prove2.me/submissions/cc489787-731a-40f1-b0a0-f616db516bd9

import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_e7.hex_f2.Def_RNotes_PartI_Chapter16_Entry_16_1_3
import Mathlib
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_a0.hex_ca.Def_RNotes_PartII_Chapter01_Entry_1_4_6
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_16_1_3`

Title: Fourier Gaussian integral of a reciprocal q-product.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 16, Entry 16.1.3, p. 368, eq. (16.1.5).
Follows from: `RNotes.PartI.Chapter16.Entry_16_1_3_Proof.entry_16_1_3 (a m k) (hk : k ≠ 0) (ha : ‖a‖ < 1) : literalStatement a m k`, statement def `RNotes.PartI.Chapter16.Entry_16_1_3.literalStatement` (display (16.1.5), corrected so that the right side multiplies by the product, as in the node). The stub imports only the statement module `RNotes.PartI.Chapter16.Entry_16_1_3`; the proof is in `RNotes.PartI.Chapter16.Entry_16_1_3_Proof`, which must be imported.
Public helpers there: `F_integrable`, `reciprocal_euler_pointwise`.
Difference: the node adds `Integrable f` and nonvanishing of the denominator for every `x`; the rnote statement has neither.
Difference: rnote writes the nome as `Complex.exp (-2 * (k : ℂ) ^ 2)` and other exponentials as `Complex.exp` of complex arguments; the node uses casts of `Real.exp` (equal by `Complex.ofReal_exp` and `push_cast`).
Difference: rnote `qPochhammerInfinity` is the platform `qPochInf` (same product, name only).
-/
open MeasureTheory
open scoped BigOperators
namespace RamanujanLostNotebook.PartI
open RNotes
open RNotes.PartII.Chapter01
open Filter
open scoped Topology ENNReal

private theorem entry1613_qbin_zero (q z : ℂ) (n : ℕ) :
    qBinomialTerm 0 q z n = z ^ n / Upstream.finiteQPoch q q n := by
  have hz : Upstream.finiteQPoch (0 : ℂ) q n = 1 := by
    rw [RNotes.finiteQPoch_eq_prod_range]
    simp
  rw [qBinomialTerm, qBinomialCoefficient, hz]
  ring

private theorem entry1613_reciprocal (q z : ℂ)
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => z ^ n / Upstream.finiteQPoch q q n)
      (1 / qPochInf z q) := by
  have h := (qBinomialSeries_summable 0 q z hq hz).hasSum
  change HasSum (qBinomialTerm 0 q z) (qBinomialSeries 0 q z) at h
  rw [qBinomialTheorem 0 q z hq hz, zero_mul] at h
  have hp : qPochhammerInfinity 0 q = 1 := by
    simp [qPochhammerInfinity, qPochhammerFactor]
  rw [hp] at h
  change HasSum (fun n : ℕ => z ^ n / Upstream.finiteQPoch q q n)
    (1 / qPochhammerInfinity z q)
  have hfun : qBinomialTerm 0 q z =
      (fun n : ℕ => z ^ n / Upstream.finiteQPoch q q n) :=
    funext (entry1613_qbin_zero q z)
  rw [hfun] at h
  exact h

private theorem entry1613_complex_gaussian (c : ℂ) :
    (∫ x : ℝ, Complex.exp ((-1 : ℂ) * (x : ℂ) ^ 2 + 2 * c * (x : ℂ) + 0)) =
      (Real.sqrt Real.pi : ℂ) * Complex.exp (c ^ 2) := by
  have hsqrt : (Real.pi : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    <;> norm_num
  rw [integral_cexp_quadratic (b := (-1 : ℂ)) (by norm_num) (2 * c) 0]
  rw [show (Real.pi : ℂ) / -(-1 : ℂ) = (Real.pi : ℂ) by norm_num, hsqrt]
  rw [show (0 : ℂ) - (2 * c) ^ 2 / (4 * (-1 : ℂ)) = c ^ 2 by ring]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes
open RNotes.PartII.Chapter01
open Filter
open scoped Topology ENNReal
theorem solution (a : ℂ) (m k : ℝ) (hk : k ≠ 0) (ha : ‖a‖ < 1) :
    let q : ℂ := (Real.exp (-2 * k ^ 2) : ℂ)
    let f : ℝ → ℂ := fun x =>
      (Real.exp (-(x ^ 2) + 2 * m * x) : ℂ) / qPochInf (a * Complex.exp (2 * Complex.I * (k : ℂ) * (x : ℂ))) q
    Integrable f ∧ (∀ x : ℝ, qPochInf (a * Complex.exp (2 * Complex.I * (k : ℂ) * (x : ℂ))) q ≠ 0) ∧
      (∫ x : ℝ, f x) =
        (Real.sqrt Real.pi : ℂ) * (Real.exp (m ^ 2) : ℂ) * qPochInf (-a * Complex.exp (-((k : ℂ) ^ 2) + 2 * Complex.I * (m : ℂ) * (k : ℂ))) q := by
  classical
  let q : ℂ := (Real.exp (-2 * k ^ 2) : ℂ)
  let p : ℝ → ℂ := fun x => Complex.exp (2 * Complex.I * (k : ℂ) * (x : ℂ))
  let g : ℝ → ℂ := fun x => (Real.exp (-(x ^ 2) + 2 * m * x) : ℂ)
  let f : ℝ → ℂ := fun x => g x / qPochInf (a * p x) q
  change Integrable f ∧ (∀ x : ℝ, qPochInf (a * p x) q ≠ 0) ∧
    (∫ x : ℝ, f x) =
      (Real.sqrt Real.pi : ℂ) * (Real.exp (m ^ 2) : ℂ) *
        qPochInf (-a * Complex.exp (-((k : ℂ) ^ 2) +
          2 * Complex.I * (m : ℂ) * (k : ℂ))) q
  let b : ℕ → ℂ := fun n => a ^ n / Upstream.finiteQPoch q q n
  let T : ℕ → ℝ → ℂ := fun n x => b n * (g x * (p x) ^ n)
  let c : ℕ → ℂ := fun n => (m : ℂ) + Complex.I * (k : ℂ) * (n : ℂ)
  have hqnorm : ‖q‖ = Real.exp (-2 * k ^ 2) := by
    change ‖(Real.exp (-2 * k ^ 2) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hq : ‖q‖ < 1 := by
    rw [hqnorm]
    apply Real.exp_lt_one_iff.mpr
    have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
    nlinarith
  have hqe : q = Complex.exp (-2 * (k : ℂ) ^ 2) := by
    dsimp [q]
    rw [Complex.ofReal_exp]
    apply congrArg Complex.exp
    push_cast <;> ring
  have hp (x : ℝ) : ‖p x‖ = 1 := by
    dsimp [p]
    rw [Complex.norm_exp]
    have hre : (2 * Complex.I * (k : ℂ) * (x : ℂ)).re = 0 := by
      norm_num [Complex.mul_re, Complex.mul_im]
    rw [hre, Real.exp_zero]
  have hz (x : ℝ) : ‖a * p x‖ < 1 := by
    rw [norm_mul, hp, mul_one]
    exact ha
  have hden (x : ℝ) : qPochInf (a * p x) q ≠ 0 := by
    change qPochhammerInfinity (a * p x) q ≠ 0
    exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ (hz x) hq

  -- Reciprocal Euler series, with its genuine HasSum evidence at every x.
  have hpoint (x : ℝ) : HasSum (fun n : ℕ => T n x) (f x) := by
    have he := (entry1613_reciprocal q (a * p x) hq (hz x)).mul_left (g x)
    have ht : (fun n : ℕ => g x * ((a * p x) ^ n / Upstream.finiteQPoch q q n)) =
        (fun n : ℕ => T n x) := by
      funext n
      dsimp [T, b]
      rw [mul_pow]
      ring
    rw [ht] at he
    change HasSum (fun n : ℕ => T n x) (g x / qPochInf (a * p x) q)
    simpa only [div_eq_mul_inv, one_mul] using he
  have hf_eq : f = (fun x : ℝ => ∑' n : ℕ, T n x) := by
    funext x
    exact (hpoint x).tsum_eq.symm
  have hb : Summable (fun n : ℕ => ‖b n‖) := by
    simpa only [entry1613_qbin_zero, b] using
      (qBinomialSeries_norm_summable 0 q a hq ha)

  -- Express the summands as complex shifted Gaussians.
  have hTform (n : ℕ) (x : ℝ) :
      T n x = b n * Complex.exp ((-1 : ℂ) * (x : ℂ) ^ 2 +
        2 * c n * (x : ℂ) + 0) := by
    change b n * ((Real.exp (-(x ^ 2) + 2 * m * x) : ℂ) *
      Complex.exp (2 * Complex.I * (k : ℂ) * (x : ℂ)) ^ n) = _
    rw [← Complex.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_add]
    apply congrArg (fun z : ℂ => b n * z)
    apply congrArg Complex.exp
    dsimp [c]
    push_cast <;> ring
  have hTi (n : ℕ) : Integrable (T n) := by
    rw [show T n = (fun x : ℝ => b n * Complex.exp ((-1 : ℂ) *
      (x : ℂ) ^ 2 + 2 * c n * (x : ℂ) + 0)) from funext (hTform n)]
    exact (integrable_cexp_quadratic' (b := (-1 : ℂ))
      (by norm_num) (2 * c n) 0).const_mul (b n)
  have hTnorm (n : ℕ) (x : ℝ) :
      ‖T n x‖ = ‖b n‖ * Real.exp (-(x ^ 2) + 2 * m * x) := by
    change ‖b n * ((Real.exp (-(x ^ 2) + 2 * m * x) : ℂ) * (p x) ^ n)‖ = _
    rw [norm_mul, norm_mul, norm_pow, hp, one_pow, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hL1 (n : ℕ) :
      (∫ x : ℝ, ‖T n x‖) = ‖b n‖ * (∫ x : ℝ, Real.exp (-(x ^ 2) + 2 * m * x)) := by
    simp_rw [hTnorm n]
    rw [integral_const_mul]
  have hsum : Summable (fun n : ℕ => ∫ x : ℝ, ‖T n x‖) := by
    simpa only [hL1] using hb.mul_right (∫ x : ℝ, Real.exp (-(x ^ 2) + 2 * m * x))

  -- The integrand is measurable as a pointwise limit of continuous sums.
  have hTc (n : ℕ) : Continuous (T n) := by
    dsimp [T, g, p]
    fun_prop
  have hfm : Measurable f := by
    refine measurable_of_tendsto_metrizable
      (f := fun N : ℕ => fun x : ℝ => ∑ n ∈ Finset.range N, T n x) ?_ ?_
    · intro N
      exact (continuous_finsetSum _ (fun n _ => hTc n)).measurable
    · exact tendsto_pi_nhds.2 (fun x => (hpoint x).tendsto_sum_nat)
  have hfint : Integrable f := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    calc
      (∫⁻ x : ℝ, ‖f x‖ₑ) ≤ ∫⁻ x : ℝ, (∑' n : ℕ, ‖T n x‖ₑ) := by
        apply lintegral_mono
        intro x
        change ‖f x‖ₑ ≤ (∑' n : ℕ, ‖T n x‖ₑ)
        rw [← (hpoint x).tsum_eq]
        exact enorm_tsum_le_tsum_enorm
      _ = ∑' n : ℕ, (∫⁻ x : ℝ, ‖T n x‖ₑ) :=
        lintegral_tsum (fun n => (hTi n).aestronglyMeasurable.enorm)
      _ = ∑' n : ℕ, ENNReal.ofReal (∫ x : ℝ, ‖T n x‖) := by
        apply tsum_congr
        intro n
        exact (ofReal_integral_norm_eq_lintegral_enorm (hTi n)).symm
      _ < ∞ := hsum.tsum_ofReal_lt_top

  -- Evaluate the integrated series by Euler's entire parameter identity.
  -- Using the parameter with +k² makes the triangular power an ordinary
  -- natural power, so no branch of complex logarithm is needed.
  let w : ℂ := a * Complex.exp ((k : ℂ) ^ 2 + 2 * Complex.I * (m : ℂ) * (k : ℂ))
  have hw :
      -w * q = -a * Complex.exp (-((k : ℂ) ^ 2) + 2 * Complex.I * (m : ℂ) * (k : ℂ)) := by
    dsimp [w]
    rw [hqe]
    calc
      _ = -a * (Complex.exp ((k : ℂ) ^ 2 + 2 * Complex.I * (m : ℂ) * (k : ℂ)) *
          Complex.exp (-2 * (k : ℂ) ^ 2)) := by ring
      _ = _ := by
        rw [← Complex.exp_add]
        rw [show (k : ℂ) ^ 2 + 2 * Complex.I * (m : ℂ) * (k : ℂ) +
          -2 * (k : ℂ) ^ 2 = -((k : ℂ) ^ 2) + 2 * Complex.I * (m : ℂ) * (k : ℂ) by ring]
  have hexp (n : ℕ) :
      Complex.exp ((c n) ^ 2) =
        (Real.exp (m ^ 2) : ℂ) *
          Complex.exp ((k : ℂ) ^ 2 + 2 * Complex.I * (m : ℂ) * (k : ℂ)) ^ n *
          q ^ RNotesQseries.triangular n := by
    have htri : (2 : ℂ) * (RNotesQseries.triangular n : ℂ) =
        (n : ℂ) * ((n : ℂ) + 1) := by
      exact_mod_cast RNotesQseries.two_mul_triangular n
    have halg : (c n) ^ 2 =
        (m : ℂ) ^ 2 + (n : ℂ) * ((k : ℂ) ^ 2 +
          2 * Complex.I * (m : ℂ) * (k : ℂ)) +
          (RNotesQseries.triangular n : ℂ) * (-2 * (k : ℂ) ^ 2) := by
      dsimp [c]
      linear_combination ((k : ℂ) ^ 2 * (n : ℂ) ^ 2) * Complex.I_sq +
        (k : ℂ) ^ 2 * htri
    rw [hqe, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    apply congrArg Complex.exp
    simpa only [Complex.ofReal_pow] using halg
  have hTint (n : ℕ) :
      (∫ x : ℝ, T n x) =
        ((Real.sqrt Real.pi : ℂ) * (Real.exp (m ^ 2) : ℂ)) *
          Entry_1_4_6.eulerParameterTerm q w n := by
    simp_rw [hTform n]
    rw [integral_const_mul, entry1613_complex_gaussian, hexp n]
    unfold Entry_1_4_6.eulerParameterTerm
    dsimp [b, w]
    rw [mul_pow]
    ring
  have hprod :
      Entry_1_4_6.eulerParameterSeries q w =
        qPochInf (-a * Complex.exp (-((k : ℂ) ^ 2) +
          2 * Complex.I * (m : ℂ) * (k : ℂ))) q := by
    change Entry_1_4_6.eulerParameterSeries q w =
      qPochhammerInfinity (-a * Complex.exp (-((k : ℂ) ^ 2) +
        2 * Complex.I * (m : ℂ) * (k : ℂ))) q
    rw [Entry_1_4_6.eulerParameterSeries_eq_product q w hq, hw]
  refine ⟨hfint, hden, ?_⟩
  calc
    (∫ x : ℝ, f x) = ∫ x : ℝ, (∑' n : ℕ, T n x) := by rw [hf_eq]
    _ = ∑' n : ℕ, (∫ x : ℝ, T n x) :=
      (integral_tsum_of_summable_integral_norm hTi hsum).symm
    _ = ∑' n : ℕ, (((Real.sqrt Real.pi : ℂ) * (Real.exp (m ^ 2) : ℂ)) *
          Entry_1_4_6.eulerParameterTerm q w n) := tsum_congr hTint
    _ = ((Real.sqrt Real.pi : ℂ) * (Real.exp (m ^ 2) : ℂ)) *
          Entry_1_4_6.eulerParameterSeries q w := by
      unfold Entry_1_4_6.eulerParameterSeries
      rw [tsum_mul_left]
    _ = _ := by rw [hprod]
