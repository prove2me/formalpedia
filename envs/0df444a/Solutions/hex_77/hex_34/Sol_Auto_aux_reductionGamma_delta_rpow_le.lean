-- Prove2me | solution 1 for Auto.aux_reductionGamma_delta_rpow_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:58:00.617272+00:00
-- url     : https://prove2.me/submissions/5b4103fe-858d-49ca-babe-9ae6637f2d50

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_39.hex_2a.Thm_Auto_aux_reductionGamma_delta_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (D : ReductionData) (h : ℕ) (w : aux_ReductionGaussianExpansionWitness (n := n) D h)
    (b : ReductionScaleTriple D.a × Fin 8) (hb : b ∈ w.bracket.B) (m : Fin 2 → ℕ) :
    Real.rpow (geometricDelta (aux_reductionGamma hn D h w b hb m) : ℝ)
      (2 - (2 : ℝ) ^ ((2 : ℤ) - (n : ℤ) + 1)) ≤
      16 * Real.rpow ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ))
        (2 - (2 : ℝ) ^ ((2 : ℤ) - (n : ℤ) + 1)) := by
  let q : ℝ := 2 - (2 : ℝ) ^ ((2 : ℤ) - (n : ℤ) + 1)
  have hindex : (2 : ℤ) - (n : ℤ) + 1 ≤ 1 := by omega
  have hpowle : (2 : ℝ) ^ ((2 : ℤ) - (n : ℤ) + 1) ≤ 2 := by
    calc
      (2 : ℝ) ^ ((2 : ℤ) - (n : ℤ) + 1) ≤ (2 : ℝ) ^ (1 : ℤ) :=
        zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) hindex
      _ = 2 := by norm_num
  have hq0 : 0 ≤ q := by
    dsimp [q]
    linarith [zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((2 : ℤ) - (n : ℤ) + 1)]
  have hq2 : q ≤ 2 := by
    dsimp [q]
    have hpow0 : 0 ≤ (2 : ℝ) ^ ((2 : ℤ) - (n : ℤ) + 1) := by positivity
    linarith
  have hdeltaNat : geometricDelta (aux_reductionGamma hn D h w b hb m) ≤
      4 * (1 + h + m 0 + m 1) := by
    calc
      geometricDelta (aux_reductionGamma hn D h w b hb m) ≤ 1 + 2 * (1 + h) + m 0 + m 1 :=
        aux_reductionGamma_delta_le hn D h w b hb m
      _ ≤ 4 * (1 + h + m 0 + m 1) := by omega
  have hdelta : (geometricDelta (aux_reductionGamma hn D h w b hb m) : ℝ) ≤
      4 * ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) := by
    have hdeltaNat' : geometricDelta (aux_reductionGamma hn D h w b hb m) ≤
        4 * (h + 1 + m 0 + m 1) := by
      simpa [Nat.add_comm] using hdeltaNat
    exact_mod_cast hdeltaNat'
  have hbase : 1 ≤ (geometricDelta (aux_reductionGamma hn D h w b hb m) : ℝ) := by
    have hbaseNat : 1 ≤ geometricDelta (aux_reductionGamma hn D h w b hb m) := by
      unfold geometricDelta
      omega
    exact_mod_cast hbaseNat
  have hH : 1 ≤ (h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ) := by
    have hh : 0 ≤ (h : ℝ) := Nat.cast_nonneg _
    have hm0 : 0 ≤ (m 0 : ℝ) := Nat.cast_nonneg _
    have hm1 : 0 ≤ (m 1 : ℝ) := Nat.cast_nonneg _
    linarith
  change Real.rpow (geometricDelta (aux_reductionGamma hn D h w b hb m) : ℝ) q ≤
    16 * Real.rpow ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) q
  calc
    Real.rpow (geometricDelta (aux_reductionGamma hn D h w b hb m) : ℝ) q ≤
        Real.rpow (4 * ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ))) q :=
      Real.rpow_le_rpow (by positivity) hdelta hq0
    _ = Real.rpow 4 q * Real.rpow ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) q :=
      Real.mul_rpow (by positivity) (by positivity)
    _ ≤ 16 * Real.rpow ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) q := by
      apply mul_le_mul_of_nonneg_right
        (show Real.rpow 4 q ≤ 16 by
          calc
            Real.rpow 4 q ≤ Real.rpow 4 (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hq2
            _ = 16 := by norm_num)
        (Real.rpow_nonneg (by positivity) _)
end Auto
