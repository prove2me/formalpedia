-- Prove2me | solution 1 for Kyprianou.Ch06.boundedPredictableRewardSumVariance
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:44:18.912011+00:00
-- url     : https://prove2.me/submissions/0f373e16-b205-4ee5-95d6-b566161c7a66

import Theorems.hex_b9.hex_4f.Thm_Martingale_integral_sq_sum_eq_sum_integral_sq
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

/-- The variance of a sum of centered bounded predictable rewards is at most
the common reward bound times the expected total reward. -/
theorem solution {Ω : Type} {m : MeasurableSpace Ω}
    (P : Measure Ω) [IsFiniteMeasure P] (F : Filtration ℕ m)
    (Y C : ℕ → Ω → ℝ) (δ : ℝ) (n : ℕ)
    (hY : ∀ i, MemLp (Y i) 2 P) (hC : ∀ i, MemLp (C i) 2 P)
    (hAdapt : ∀ i, StronglyMeasurable[F (i+1)] (Y i))
    (hPred : ∀ i, StronglyMeasurable[F i] (C i))
    (hMean : ∀ i, P[Y i | F i] =ᵐ[P] C i)
    (hBound : ∀ i, ∀ᵐ w ∂P, 0 ≤ Y i w ∧ Y i w ≤ δ) :
    (∫ w, (∑ i ∈ Finset.range n, (Y i w-C i w))^2 ∂P) ≤
      δ * ∫ w, ∑ i ∈ Finset.range n, Y i w ∂P := by
  let V (i : ℕ) := Y i - C i
  have hiY (i : ℕ) : Integrable (Y i) P := (hY i).integrable (by norm_num)
  have hiC (i : ℕ) : Integrable (C i) P := (hC i).integrable (by norm_num)
  have hV (i : ℕ) : MemLp (V i) 2 P := (hY i).sub (hC i)
  have hA (i : ℕ) : StronglyMeasurable[F (i+1)] (V i) :=
    (hAdapt i).sub ((hPred i).mono (F.mono (Nat.le_succ i)))
  have hM (i : ℕ) : P[V i | F i] =ᵐ[P] 0 := by
    have h := condExp_sub (hiY i) (hiC i) (F i)
    rw [condExp_of_stronglyMeasurable (F.le i) (hPred i) (hiC i)] at h
    filter_upwards [h,hMean i] with w hw hc
    change P[V i | F i] w = 0
    rw [hw]
    change P[Y i | F i] w - C i w = 0
    rw [hc,sub_self]
  have hcross (i : ℕ) : (∫ w, C i w*Y i w ∂P) =
      ∫ w, (C i w)^2 ∂P := by
    have hprod : Integrable (C i * Y i) P := (hC i).integrable_mul (hY i)
    have h := condExp_mul_of_stronglyMeasurable_left (hPred i) hprod (hiY i)
    calc
      (∫ w, C i w*Y i w ∂P) = ∫ w, P[C i * Y i | F i] w ∂P :=
        (integral_condExp (F.le i)).symm
      _ = ∫ w, (C i w)^2 ∂P := by
        apply integral_congr_ae
        filter_upwards [h,hMean i] with w hw hc
        rw [hw]
        change C i w * P[Y i | F i] w = _
        rw [hc,pow_two]
  have hvar (i : ℕ) : (∫ w, (V i w)^2 ∂P) ≤ δ*∫ w, Y i w ∂P := by
    have hprod : Integrable (C i * Y i) P := (hC i).integrable_mul (hY i)
    have hsqY := (hY i).integrable_sq
    have hsqC := (hC i).integrable_sq
    have h2 : Integrable (fun w => 2*(C i w*Y i w)) P := hprod.const_mul 2
    have he : (∫ w, (V i w)^2 ∂P) = (∫ w, (Y i w)^2 ∂P) -
        ∫ w, (C i w)^2 ∂P := by
      calc
        (∫ w, (V i w)^2 ∂P) =
            ∫ w, ((Y i w)^2 + (C i w)^2) - 2*(C i w*Y i w) ∂P := by
          apply integral_congr_ae
          filter_upwards with w
          dsimp [V]
          ring
        _ = _ := by
          have hsub := integral_sub (hsqY.add hsqC) h2
          change (∫ w, (Y i w)^2 + (C i w)^2 - 2*(C i w*Y i w) ∂P) =
            (∫ w, (Y i w)^2 + (C i w)^2 ∂P) - (∫ w, 2*(C i w*Y i w) ∂P) at hsub
          rw [hsub,integral_add hsqY hsqC,integral_const_mul,hcross]
          ring
    have hsq : (∫ w, (Y i w)^2 ∂P) ≤ δ * ∫ w, Y i w ∂P := by
      rw [← integral_const_mul]
      apply integral_mono_ae hsqY ((hiY i).const_mul δ)
      filter_upwards [hBound i] with w hw
      nlinarith [mul_nonneg hw.1 (sub_nonneg.mpr hw.2)]
    have hpos : 0 ≤ ∫ w, (C i w)^2 ∂P :=
      integral_nonneg fun w => sq_nonneg _
    linarith
  change (∫ w, (∑ i ∈ Finset.range n, V i w)^2 ∂P) ≤ _
  rw [Martingale.integral_sq_sum_eq_sum_integral_sq P F V hV hA hM,
    integral_finsetSum _ (fun i _ => hiY i), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hvar i
