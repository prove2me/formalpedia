-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_16_1_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:50:43.715315+00:00
-- url     : https://prove2.me/submissions/49d75ec5-b98e-4a3c-8b4e-c00eb268d5f0

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_87.hex_ed.Def_RNotes_PartI_Chapter16_Entry_16_1_1
import Mathlib
import Definitions.hex_86.hex_33.Def_RNotes_PartII_Chapter01_Entry_1_4_8
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_16_1_1`

Title: Gaussian integral of one growing q-product.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 16, Entry 16.1.1, p. 367, eq. (16.1.3).
Follows from: `RNotes.PartI.Chapter16.Entry_16_1_1_Proof.entry_16_1_1 (a q m k) (h_dom : printedDomain a k q) (hk : k ≠ 0) (hrho : rho a m k < 1) : literalStatement a q m k`, statement def `RNotes.PartI.Chapter16.Entry_16_1_1.literalStatement` (display (16.1.3)). The stub imports only the statement module `RNotes.PartI.Chapter16.Entry_16_1_1`; the proof is in `RNotes.PartI.Chapter16.Entry_16_1_1_Proof`, which must be imported.
Difference: in rnote `q` is a free parameter with `q = Complex.exp (-2 * k ^ 2)` inside `printedDomain`; the node defines `q` by `let`. `rho a m k = ‖a‖ * Real.exp (2 * m * k - k ^ 2)` is the node's `hgeom`.
Difference: the node adds `Integrable f`, `Summable s` and `qPoch q q n ≠ 0`; the rnote statement has none of them.
Difference: rnote `finiteQFactorial q n = ∏ j < n, (1 - q ^ (j + 1))` versus platform `qPoch q q n = ∏ j < n, (1 - q * q ^ j)` (equal by `pow_succ`).
Difference: rnote writes the nome as `Complex.exp (-2 * (k : ℂ) ^ 2)` and other exponentials as `Complex.exp` of complex arguments; the node uses casts of `Real.exp` (equal by `Complex.ofReal_exp` and `push_cast`).
Difference: rnote `qPochhammerInfinity` is the platform `qPochInf` (same product, name only).
-/
open MeasureTheory
open scoped BigOperators
namespace RamanujanLostNotebook.PartI
open RNotes.PartII.Chapter01
open scoped Topology ENNReal

private theorem entry1611_qPoch_eq (a q : ℂ) (n : ℕ) :
    qPoch a q n = RNotes.Upstream.finiteQPoch a q n := by
  rw [qPoch, RNotes.finiteQPoch_eq_prod_range]

private theorem entry1611_gaussian_integral (c : ℝ) :
    (∫ x : ℝ, Real.exp (-(x ^ 2) + 2 * c * x)) =
      Real.sqrt Real.pi * Real.exp (c ^ 2) := by
  have hbase : (∫ x : ℝ, Real.exp (-(x ^ 2))) = Real.sqrt Real.pi := by
    simpa only [neg_one_mul, div_one] using integral_gaussian (1 : ℝ)
  calc
    (∫ x : ℝ, Real.exp (-(x ^ 2) + 2 * c * x)) =
        ∫ x : ℝ, Real.exp (c ^ 2) * Real.exp (-((x - c) ^ 2)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by
        change Real.exp (-(x ^ 2) + 2 * c * x) =
          Real.exp (c ^ 2) * Real.exp (-((x - c) ^ 2))
        rw [← Real.exp_add]
        congr 1
        ring)
    _ = Real.exp (c ^ 2) * (∫ x : ℝ, Real.exp (-((x - c) ^ 2))) :=
      integral_const_mul _ _
    _ = Real.exp (c ^ 2) * (∫ x : ℝ, Real.exp (-(x ^ 2))) := by
      rw [integral_sub_right_eq_self (fun x : ℝ => Real.exp (-(x ^ 2))) c]
    _ = Real.sqrt Real.pi * Real.exp (c ^ 2) := by rw [hbase, mul_comm]

private theorem entry1611_gaussian_integrable (c : ℝ) :
    Integrable (fun x : ℝ => (Real.exp (-(x ^ 2) + 2 * c * x) : ℂ)) := by
  have heq :
      (fun x : ℝ => (Real.exp (-(x ^ 2) + 2 * c * x) : ℂ)) =
        (fun x : ℝ => Complex.exp (-(1 : ℂ) * (x : ℂ) ^ 2 +
          (2 * (c : ℂ)) * (x : ℂ) + 0)) := by
    funext x
    rw [Complex.ofReal_exp]
    congr 1
    push_cast <;> ring
  rw [heq]
  exact integrable_cexp_quadratic (b := (1 : ℂ)) (by norm_num) (2 * (c : ℂ)) 0

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartII.Chapter01
open scoped Topology ENNReal
theorem solution (a : ℂ) (m k : ℝ) (hk : k ≠ 0) (ha : ‖a‖ < 1)
    (hgeom : ‖a‖ * Real.exp (2 * m * k - k ^ 2) < 1) :
    let q : ℂ := (Real.exp (-2 * k ^ 2) : ℂ)
    let f : ℝ → ℂ := fun x =>
      (Real.exp (-(x ^ 2) + 2 * m * x) : ℂ) * qPochInf (-a * q * (Real.exp (2 * k * x) : ℂ)) q
    let s : ℕ → ℂ := fun n =>
      (Real.exp ((m + (n : ℝ) * k) ^ 2) : ℂ) * a ^ n * q ^ (n * (n + 1) / 2) / qPoch q q n
    Integrable f ∧ Summable s ∧ (∀ n : ℕ, qPoch q q n ≠ 0) ∧
      (∫ x : ℝ, f x) = (Real.sqrt Real.pi : ℂ) * ∑' n : ℕ, s n := by
  classical
  let q : ℂ := (Real.exp (-2 * k ^ 2) : ℂ)
  let f : ℝ → ℂ := fun x =>
    (Real.exp (-(x ^ 2) + 2 * m * x) : ℂ) *
      qPochInf (-a * q * (Real.exp (2 * k * x) : ℂ)) q
  let s : ℕ → ℂ := fun n =>
    (Real.exp ((m + (n : ℝ) * k) ^ 2) : ℂ) * a ^ n *
      q ^ (n * (n + 1) / 2) / qPoch q q n
  change Integrable f ∧ Summable s ∧ (∀ n : ℕ, qPoch q q n ≠ 0) ∧
      (∫ x : ℝ, f x) = (Real.sqrt Real.pi : ℂ) * ∑' n : ℕ, s n
  let b : ℕ → ℂ := fun n =>
    a ^ n * q ^ (n * (n + 1) / 2) / qPoch q q n
  let T : ℕ → ℝ → ℂ := fun n x =>
    b n * (Real.exp (-(x ^ 2) + 2 * (m + (n : ℝ) * k) * x) : ℂ)
  have hqnorm : ‖q‖ = Real.exp (-2 * k ^ 2) := by
    change ‖(Real.exp (-2 * k ^ 2) : ℂ)‖ = Real.exp (-2 * k ^ 2)
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hq : ‖q‖ < 1 := by
    rw [hqnorm]
    apply Real.exp_lt_one_iff.mpr
    have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
    nlinarith
  have hden (n : ℕ) : qPoch q q n ≠ 0 := by
    rw [entry1611_qPoch_eq]
    exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one q q hq hq n
  have hsform (n : ℕ) :
      s n = (Real.exp ((m + (n : ℝ) * k) ^ 2) : ℂ) * b n := by
    dsimp [s, b]
    ring
  have hpoint (x : ℝ) : HasSum (fun n : ℕ => T n x) (f x) := by
    let z : ℂ := a * (Real.exp (2 * k * x) : ℂ)
    have hp :
        Entry_1_4_6.eulerParameterSeries q z =
          qPochInf (-a * q * (Real.exp (2 * k * x) : ℂ)) q := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product q z hq]
      change RNotes.qPochhammerInfinity (-z * q) q =
        RNotes.qPochhammerInfinity (-a * q * (Real.exp (2 * k * x) : ℂ)) q
      congr 1
      dsimp [z]
      ring
    have he :
        HasSum (Entry_1_4_6.eulerParameterTerm q z)
          (qPochInf (-a * q * (Real.exp (2 * k * x) : ℂ)) q) := by
      rw [← hp]
      exact (Entry_1_4_8.eulerParameterSeries_summable q z hq).hasSum
    have hterm (n : ℕ) :
        T n x = (Real.exp (-(x ^ 2) + 2 * m * x) : ℂ) *
          Entry_1_4_6.eulerParameterTerm q z n := by
      have hpow : (Real.exp (2 * k * x) : ℂ) ^ n =
          (Real.exp ((n : ℝ) * (2 * k * x)) : ℂ) := by
        rw [Real.exp_nat_mul, Complex.ofReal_pow]
      have hcomb :
          (Real.exp (-(x ^ 2) + 2 * m * x) : ℂ) *
            (Real.exp (2 * k * x) : ℂ) ^ n =
          (Real.exp (-(x ^ 2) + 2 * (m + (n : ℝ) * k) * x) : ℂ) := by
        rw [hpow, ← Complex.ofReal_mul, ← Real.exp_add]
        rw [show -(x ^ 2) + 2 * m * x + (n : ℝ) * (2 * k * x) =
          -(x ^ 2) + 2 * (m + (n : ℝ) * k) * x by ring]
      calc
        T n x = b n * ((Real.exp (-(x ^ 2) + 2 * m * x) : ℂ) *
            (Real.exp (2 * k * x) : ℂ) ^ n) := by
          change b n * (Real.exp (-(x ^ 2) + 2 * (m + (n : ℝ) * k) * x) : ℂ) = _
          rw [hcomb]
        _ = (Real.exp (-(x ^ 2) + 2 * m * x) : ℂ) *
            Entry_1_4_6.eulerParameterTerm q z n := by
          rw [Entry_1_4_6.eulerParameterTerm, ← entry1611_qPoch_eq]
          dsimp [b, z, RNotesQseries.triangular]
          rw [mul_pow]
          ring
    rw [show (fun n : ℕ => T n x) = (fun n : ℕ =>
      (Real.exp (-(x ^ 2) + 2 * m * x) : ℂ) *
        Entry_1_4_6.eulerParameterTerm q z n) from funext hterm]
    exact he.mul_left _
  have hf_eq : f = (fun x : ℝ => ∑' n : ℕ, T n x) := by
    funext x
    exact (hpoint x).tsum_eq.symm

  -- The natural triangular exponent is cast only after doubling it in ℕ.
  have hsn (n : ℕ) :
      ‖s n‖ = Real.exp (m ^ 2) *
        (‖a‖ * Real.exp (2 * m * k - k ^ 2)) ^ n *
          ‖(qPoch q q n)⁻¹‖ := by
    have htN : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
      RNotesQseries.two_mul_triangular n
    have htR : (2 : ℝ) * ((n * (n + 1) / 2 : ℕ) : ℝ) =
        (n : ℝ) * ((n : ℝ) + 1) := by
      exact_mod_cast htN
    have hexp :
        Real.exp ((m + (n : ℝ) * k) ^ 2) *
          (Real.exp (-2 * k ^ 2)) ^ (n * (n + 1) / 2) =
        Real.exp (m ^ 2) * (Real.exp (2 * m * k - k ^ 2)) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      linear_combination (-k ^ 2) * htR
    rw [hsform, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    dsimp [b]
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_pow, hqnorm]
    calc
      _ = (Real.exp ((m + (n : ℝ) * k) ^ 2) *
          (Real.exp (-2 * k ^ 2)) ^ (n * (n + 1) / 2)) *
          ‖a‖ ^ n * ‖(qPoch q q n)⁻¹‖ := by ring
      _ = _ := by
        rw [hexp, mul_pow]
        ring

  obtain ⟨C, hC⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq
      (RNotes.eulerPochhammerInfinity_ne_zero q hq)
  have hC' (n : ℕ) : ‖(qPoch q q n)⁻¹‖ ≤ C := by
    rw [entry1611_qPoch_eq]
    exact hC n
  have hgeom' : Summable (fun n : ℕ =>
      (‖a‖ * Real.exp (2 * m * k - k ^ 2)) ^ n) :=
    summable_geometric_of_lt_one (by positivity) hgeom
  have hmajor : Summable (fun n : ℕ =>
      (Real.exp (m ^ 2) * C) * (‖a‖ * Real.exp (2 * m * k - k ^ 2)) ^ n) :=
    hgeom'.mul_left _
  have hsnorm : Summable (fun n : ℕ => ‖s n‖) := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_ hmajor
    intro n
    rw [hsn]
    calc
      _ ≤ Real.exp (m ^ 2) * (‖a‖ * Real.exp (2 * m * k - k ^ 2)) ^ n * C :=
        mul_le_mul_of_nonneg_left (hC' n) (by positivity)
      _ = _ := by ring

  -- Each term is an integrable, shifted real Gaussian times a complex scalar.
  have hTi (n : ℕ) : Integrable (T n) := by
    exact (entry1611_gaussian_integrable (m + (n : ℝ) * k)).const_mul (b n)
  have hTint (n : ℕ) :
      (∫ x : ℝ, T n x) = (Real.sqrt Real.pi : ℂ) * s n := by
    change (∫ x : ℝ, b n *
      (Real.exp (-(x ^ 2) + 2 * (m + (n : ℝ) * k) * x) : ℂ)) = _
    rw [integral_const_mul, integral_complex_ofReal, entry1611_gaussian_integral, hsform]
    push_cast <;> ring
  have hTnorm (n : ℕ) :
      (∫ x : ℝ, ‖T n x‖) = Real.sqrt Real.pi * ‖s n‖ := by
    have hN :
        (fun x : ℝ => ‖T n x‖) = fun x : ℝ =>
          ‖b n‖ * Real.exp (-(x ^ 2) + 2 * (m + (n : ℝ) * k) * x) := by
      funext x
      change ‖b n * (Real.exp (-(x ^ 2) + 2 * (m + (n : ℝ) * k) * x) : ℂ)‖ = _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [show (∫ x : ℝ, ‖T n x‖) = ∫ x : ℝ,
          ‖b n‖ * Real.exp (-(x ^ 2) + 2 * (m + (n : ℝ) * k) * x) from
        congrArg (fun g : ℝ → ℝ => ∫ x : ℝ, g x) hN]
    rw [integral_const_mul, entry1611_gaussian_integral, hsform, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    ring
  have hsum : Summable (fun n : ℕ => ∫ x : ℝ, ‖T n x‖) := by
    simpa only [hTnorm] using hsnorm.mul_left (Real.sqrt Real.pi)

  -- Measurability follows from the pointwise Euler expansion, not from
  -- assigning a value to a divergent series.
  have hTc (n : ℕ) : Continuous (T n) := by
    dsimp [T]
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

  refine ⟨hfint, hsnorm.of_norm, hden, ?_⟩
  calc
    (∫ x : ℝ, f x) = ∫ x : ℝ, (∑' n : ℕ, T n x) := by rw [hf_eq]
    _ = ∑' n : ℕ, (∫ x : ℝ, T n x) :=
      (integral_tsum_of_summable_integral_norm hTi hsum).symm
    _ = ∑' n : ℕ, (Real.sqrt Real.pi : ℂ) * s n := tsum_congr hTint
    _ = (Real.sqrt Real.pi : ℂ) * ∑' n : ℕ, s n := by rw [tsum_mul_left]
