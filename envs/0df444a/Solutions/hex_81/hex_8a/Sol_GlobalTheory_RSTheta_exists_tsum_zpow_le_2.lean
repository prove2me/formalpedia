-- Prove2me | solution 2 for GlobalTheory.RSTheta.exists_tsum_zpow_le
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T03:22:34.463799+00:00
-- url     : https://prove2.me/submissions/c0beb18a-63db-42e1-b3a8-23185fe545c1

import Mathlib
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysOfMemSmoothSpan
import Definitions.hex_64.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TsumOneAddNormRpowNegLeEuclidean
import Definitions.hex_4b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MeasurePreservingToMixedPiSymm
import Definitions.hex_b2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFundamentalDomainIUnion
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DifferentiableIntegralMulCpow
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
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC GlobalTheory.ThetaPoisson GlobalTheory.ShortVecDecay
  GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open scoped ComplexConjugate nonZeroDivisors ENNReal
open GlobalTheory GlobalTheory.RSTheta
theorem solution {T s : ℝ} (hT : 1 < T) (hs : 0 < s) : ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ u : ℝ, 0 < u →
    ∑' n : ℤ, (if 1 ≤ T ^ n * u then ENNReal.ofReal ((T ^ n * u) ^ (-s)) else 0) ≤ B := by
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
    set n0 : ℤ := ⌈Real.logb T u⁻¹⌉ with hn0
    have hup : 0 < u⁻¹ := inv_pos.2 hu
    have hmin : ∀ n : ℤ, 1 ≤ T ^ n * u → n0 ≤ n := by
      intro n hn
      apply Int.ceil_le.2
      rw [Real.logb_le_iff_le_rpow hT hup, Real.rpow_intCast]
      calc u⁻¹ = 1 * u⁻¹ := (one_mul _).symm
        _ ≤ T ^ n * u * u⁻¹ := by gcongr
        _ = T ^ n := by field_simp
    have hn0le : 1 ≤ T ^ n0 * u := by
      have h1 : T ^ (Real.logb T u⁻¹) ≤ T ^ (n0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hT.le (Int.le_ceil _)
      rw [Real.rpow_intCast, Real.rpow_logb hT0 hT.ne' hup] at h1
      calc (1:ℝ) = u⁻¹ * u := (inv_mul_cancel₀ hu.ne').symm
        _ ≤ T ^ n0 * u := by gcongr
    rw [← (Equiv.addLeft n0).tsum_eq]
    refine ENNReal.tsum_le_tsum (fun k => ?_)
    change (if 1 ≤ T ^ (n0 + k) * u then ENNReal.ofReal ((T ^ (n0 + k) * u) ^ (-s)) else 0) ≤ g k
    by_cases hk : 0 ≤ k
    · simp only [g, hk, if_true]
      by_cases hc : 1 ≤ T ^ (n0 + k) * u
      · rw [if_pos hc, hrdef, ← ENNReal.ofReal_pow (Real.rpow_nonneg hT0.le _)]
        apply ENNReal.ofReal_le_ofReal
        have e1 : T ^ (n0 + k) * u = T ^ k.toNat * (T ^ n0 * u) := by
          rw [zpow_add₀ hT0.ne', ← Int.toNat_of_nonneg hk, zpow_natCast]
          simp only [Int.toNat_natCast]
          ring
        rw [e1]
        calc (T ^ k.toNat * (T ^ n0 * u)) ^ (-s) ≤ (T ^ k.toNat) ^ (-s) := by
              apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
              calc T ^ k.toNat = T ^ k.toNat * 1 := (mul_one _).symm
                _ ≤ T ^ k.toNat * (T ^ n0 * u) := by gcongr
          _ = (T ^ (-s)) ^ k.toNat := by
              rw [← Real.rpow_natCast, ← Real.rpow_natCast,
                ← Real.rpow_mul hT0.le, ← Real.rpow_mul hT0.le]
              congr 1; ring
      · rw [if_neg hc]; exact bot_le
    · simp only [g, hk, if_false]
      have : ¬ (1 ≤ T ^ (n0 + k) * u) := fun h => by have := hmin _ h; omega
      simp [this]
