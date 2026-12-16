-- Prove2me | solution 1 for GlobalTheory.RSThetaLow.exists_tsum_zpow_le_low
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T03:21:41.284361+00:00
-- url     : https://prove2.me/submissions/d377ab6f-4948-49c5-b2dc-9505b1a8824c

import Mathlib
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DifferentiableIntegralMulCpow
import Definitions.hex_49.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegrableOnAbsDetRpowLeOneFundamentalDomain
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.ThetaPoisson GroundTheory.Global GroundTheory.Global.IdeleGroup
open GlobalTheory.UnitaryBC GlobalTheory.ShortVecDecay
open scoped ComplexConjugate nonZeroDivisors ContDiff ENNReal
open GlobalTheory GlobalTheory.RSThetaLow
theorem solution {T s : ℝ} (hT : 1 < T) (hs : 0 < s) : ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ u : ℝ, 0 < u →
    ∑' n : ℤ, (if T ^ n * u ≤ 1 then ENNReal.ofReal ((T ^ n * u) ^ s) else 0) ≤ B := by
  set r : ℝ≥0∞ := ENNReal.ofReal (T ^ (-s)) with hrdef
  have hT0 : 0 < T := by linarith
  have hr : r < 1 := by
    rw [hrdef, ENNReal.ofReal_lt_one]
    exact Real.rpow_lt_one_of_one_lt_of_neg hT (by linarith)
  let g : ℤ → ℝ≥0∞ := fun k => if 0 ≤ k then r ^ k.toNat else 0
  have hg : ∑' k, g k = ∑' n : ℕ, r ^ n := by
    rw [← (Nat.cast_injective (R := ℤ)).tsum_eq]
    · simp [g]
    · intro k hk
      by_cases h0 : 0 ≤ k
      · exact ⟨k.toNat, Int.toNat_of_nonneg h0⟩
      · exact absurd (by simp [g, h0]) hk
  refine ⟨∑' k, g k, ?_, ?_⟩
  · rw [hg, ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt hr).ne'
  · intro u hu
    set n0 : ℤ := ⌊Real.logb T u⁻¹⌋ with hn0
    have hup : 0 < u⁻¹ := inv_pos.2 hu
    have hmax : ∀ n : ℤ, T ^ n * u ≤ 1 → n ≤ n0 := by
      intro n hn
      apply Int.le_floor.2
      rw [Real.le_logb_iff_rpow_le hT hup, Real.rpow_intCast]
      calc T ^ n = T ^ n * u * u⁻¹ := by field_simp
        _ ≤ 1 * u⁻¹ := by gcongr
        _ = u⁻¹ := one_mul _
    have hn0le : T ^ n0 * u ≤ 1 := by
      have h1 : T ^ (n0 : ℝ) ≤ T ^ (Real.logb T u⁻¹) :=
        Real.rpow_le_rpow_of_exponent_le hT.le (Int.floor_le _)
      rw [Real.rpow_intCast, Real.rpow_logb hT0 hT.ne' hup] at h1
      calc T ^ n0 * u ≤ u⁻¹ * u := by gcongr
        _ = 1 := inv_mul_cancel₀ hu.ne'
    rw [← (Equiv.subLeft n0).tsum_eq]
    refine ENNReal.tsum_le_tsum (fun k => ?_)
    simp only [Equiv.subLeft_apply]
    by_cases hk : 0 ≤ k
    · simp only [g, hk, if_true]
      split_ifs with hc
      · rw [hrdef, ← ENNReal.ofReal_pow (Real.rpow_nonneg hT0.le _)]
        apply ENNReal.ofReal_le_ofReal
        have e1 : T ^ (n0 - k) * u = (T ^ k.toNat)⁻¹ * (T ^ n0 * u) := by
          rw [zpow_sub₀ hT0.ne', ← Int.toNat_of_nonneg hk, zpow_natCast]
          simp only [Int.toNat_natCast]
          field_simp
        rw [e1]
        have hw0 : 0 ≤ T ^ n0 * u := by positivity
        calc ((T ^ k.toNat)⁻¹ * (T ^ n0 * u)) ^ s ≤ ((T ^ k.toNat)⁻¹) ^ s := by
              apply Real.rpow_le_rpow (by positivity) _ hs.le
              calc (T ^ k.toNat)⁻¹ * (T ^ n0 * u) ≤ (T ^ k.toNat)⁻¹ * 1 := by gcongr
                _ = _ := mul_one _
          _ = (T ^ (-s)) ^ k.toNat := by
              rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast,
                ← Real.rpow_mul hT0.le, ← Real.rpow_mul hT0.le, ← Real.rpow_neg hT0.le]
              congr 1; ring
      · exact bot_le
    · simp only [g, hk, if_false]
      have : ¬ (T ^ (n0 - k) * u ≤ 1) := fun h => by have := hmax _ h; omega
      simp [this]
