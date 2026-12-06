-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.windowPowerMomentEnvelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T03:19:45.713493+00:00
-- url     : https://prove2.me/submissions/3c4ab055-def2-4801-b76f-5d32c63b6827

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Positivity

set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal BigOperators

/-- The power moment of an upper envelope over a random number of unit
windows follows from a uniform unit-window moment bound and the count
moment. Independence of the windows is unnecessary. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure ℕ) [SFinite μ]
    (Z : Ω × ℕ → ℝ) (hZ : Measurable Z) (hZ0 : ∀ p, 0 ≤ Z p)
    (H : ℕ → Ω → ℝ) (n : ℕ) (hn : 1 ≤ n) (C : ℝ) (hC : 0 ≤ C)
    (hH0 : ∀ k, ∀ᵐ w ∂P, 0 ≤ H k w)
    (hHint : ∀ k, Integrable (fun w => H k w ^ n) P)
    (hHmean : ∀ k, (∫ w, H k w ^ n ∂P) ≤ C)
    (hbound : ∀ m : ℕ, ∀ᵐ w ∂P, Z (w,m) ≤ ∑ k ∈ Finset.range (m+1), H k w)
    (hcount : (∫⁻ m, ENNReal.ofReal (((m : ℝ)+1)^n) ∂μ) < ⊤) :
    Integrable (fun p => Z p ^ n) (P.prod μ) := by
  have hZpow : Measurable (fun p => Z p ^ n) := hZ.pow_const n
  refine ⟨hZpow.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => pow_nonneg (hZ0 p) _)]
  rw [lintegral_prod_symm' _ hZpow.ennreal_ofReal]
  have hdom (m : ℕ) : (∫⁻ w, ENNReal.ofReal (Z (w,m)^n) ∂P) ≤
      ENNReal.ofReal (C * (((m:ℝ)+1)^n)) := by
    let S := Finset.range (m+1)
    let K : ℝ := ((m : ℝ)+1)^(n-1)
    let L := fun w : Ω => K * ∑ k ∈ S, H k w ^ n
    have hLInt : Integrable L P := (integrable_finsetSum S fun k _ => hHint k).const_mul K
    have hnon : ∀ᵐ w ∂P, ∀ k : ℕ, 0 ≤ H k w := ae_all_iff.2 hH0
    have hL0 : 0 ≤ᵐ[P] L := hnon.mono fun w hw =>
      mul_nonneg (by dsimp [K]; positivity) (Finset.sum_nonneg fun k _ => pow_nonneg (hw k) _)
    have hle : ∀ᵐ w ∂P, Z (w,m)^n ≤ L w := by
      filter_upwards [hbound m, hnon] with w hw hw0
      apply (pow_le_pow_left₀ (hZ0 (w,m)) hw n).trans
      have hJ := pow_sum_le_card_mul_sum_pow (s := S) (f := fun k => H k w)
        (fun k _ => hw0 k) (n-1)
      simpa [L, K, S, Nat.sub_add_cancel hn, Nat.cast_add, Nat.cast_one] using hJ
    calc
      _ ≤ ∫⁻ w, ENNReal.ofReal (L w) ∂P :=
        lintegral_mono_ae (hle.mono fun _ h => ENNReal.ofReal_le_ofReal h)
      _ = ENNReal.ofReal (∫ w, L w ∂P) := (ofReal_integral_eq_lintegral_ofReal hLInt hL0).symm
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        change (∫ w, K * ∑ k ∈ S, H k w ^ n ∂P) ≤ _
        rw [integral_const_mul, integral_finsetSum S (fun k _ => hHint k)]
        have hh := Finset.sum_le_sum (fun k (_ : k ∈ S) => hHmean k)
        calc
          _ ≤ K * ∑ _k ∈ S, C := mul_le_mul_of_nonneg_left hh (by dsimp [K]; positivity)
          _ = _ := by
            simp only [Finset.sum_const, nsmul_eq_mul, S, Finset.card_range, Nat.cast_add,
              Nat.cast_one, K, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
            ac_rfl
  refine lt_of_le_of_lt (lintegral_mono hdom) ?_
  simp_rw [ENNReal.ofReal_mul hC]
  rw [lintegral_const_mul _ (measurable_of_countable (fun m : ℕ =>
    ENNReal.ofReal (((m : ℝ)+1)^n)))]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hcount
