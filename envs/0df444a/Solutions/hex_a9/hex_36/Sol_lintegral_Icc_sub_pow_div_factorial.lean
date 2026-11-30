-- Prove2me | solution 1 for lintegral_Icc_sub_pow_div_factorial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:43.245476+00:00
-- url     : https://prove2.me/submissions/ceada338-5b85-4507-8977-b78c7e12e140

module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
public import Definitions.hex_e4.hex_98.Def_StdSimplexMeasure_PositiveSimplex_Basic

set_option autoImplicit true
@[expose] public section
open MeasureTheory
open scoped Classical
public section
noncomputable section
theorem _root_.solution (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    ∫⁻ t in Set.Icc (0 : ℝ) r,
        ENNReal.ofReal (r - t) ^ n / Nat.factorial n =
      ENNReal.ofReal r ^ (n + 1) / Nat.factorial (n + 1) := by
  have hint : ∫ t in Set.Icc (0 : ℝ) r, (r - t) ^ n = r ^ (n + 1) / (n + 1) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr]
    change (∫ t in (0 : ℝ)..r, (fun x : ℝ => x ^ n) (r - t)) = _
    calc
      _ = ∫ x in r - r..r - 0, x ^ n :=
        intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ n) r
      _ = _ := by simp [integral_pow]
  let q : ℝ := Nat.factorial n
  have hq : 0 < q := by positivity
  have hnonneg : ∀ t ∈ Set.Icc (0 : ℝ) r, 0 ≤ (r - t) ^ n / q := by
    intro t ht
    exact div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) hq.le
  have hintg : IntegrableOn (fun t : ℝ => (r - t) ^ n / q) (Set.Icc 0 r) :=
    Continuous.integrableOn_Icc (by fun_prop)
  calc
    (∫⁻ t in Set.Icc (0 : ℝ) r,
        ENNReal.ofReal (r - t) ^ n / Nat.factorial n) =
        ∫⁻ t in Set.Icc (0 : ℝ) r, ENNReal.ofReal ((r - t) ^ n / q) := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro t ht
      change ENNReal.ofReal (r - t) ^ n / Nat.factorial n =
        ENNReal.ofReal ((r - t) ^ n / q)
      symm
      rw [ENNReal.ofReal_div_of_pos hq, ENNReal.ofReal_pow (sub_nonneg.mpr ht.2)]
      simp [q]
    _ = ENNReal.ofReal (∫ t in Set.Icc (0 : ℝ) r, (r - t) ^ n / q) := by
      rw [ofReal_integral_eq_lintegral_ofReal hintg]
      filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Icc] with t ht
      exact hnonneg t ht
    _ = ENNReal.ofReal r ^ (n + 1) / Nat.factorial (n + 1) := by
      rw [integral_div, hint]
      unfold q
      rw [ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < Nat.factorial n)]
      rw [ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < n + 1),
        ENNReal.ofReal_pow hr]
      have hn1 : (0 : ℝ) < n + 1 := by exact_mod_cast Nat.succ_pos n
      have hfac : (0 : ℝ) < Nat.factorial n := by positivity
      calc
        ENNReal.ofReal r ^ (n + 1) / ENNReal.ofReal (n + 1) /
            ENNReal.ofReal (Nat.factorial n : ℝ) =
            ENNReal.ofReal (r ^ (n + 1) / (n + 1) / Nat.factorial n) := by
          rw [ENNReal.ofReal_div_of_pos hfac, ENNReal.ofReal_div_of_pos hn1,
            ENNReal.ofReal_pow hr]
        _ = ENNReal.ofReal (r ^ (n + 1) / Nat.factorial (n + 1)) := by
          congr 1
          rw [Nat.factorial_succ]
          push_cast
          field_simp
        _ = ENNReal.ofReal r ^ (n + 1) / Nat.factorial (n + 1) := by
          rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow hr]
          simp
