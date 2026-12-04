-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WuDec.big_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:27:49.059828+00:00
-- url     : https://prove2.me/submissions/acaeb189-eca1-47c3-8df8-fcac7468771c

import Mathlib
import Definitions.hex_d8.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUniq
import Definitions.hex_3c.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_QuotRaw
import Definitions.hex_9b.hex_70.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ProductDecompositionHolds
import Definitions.hex_09.hex_fd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_HaarWN
import Definitions.hex_55.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WFLStepsLocHNProps
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUniqGen
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.WFL Formalism.QuantumDeterminants
open scoped InnerProductSpace ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WuDec
open Classical Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.WuDecay
namespace Formalism.L2.SG.Pf.WuDec
theorem _root_.solution (x y N : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hN : N = 2 * x + y + 1) (hN1 : 1801 ≤ N) :
    120 * N ^ 3 ≤ 16 * N ^ 19 ∧
    2 * (2 * (x ^ 2 + x + 1)) * ((2 * x + y) * (x * (x - 1) + 2 * x * (y + 1) + x ^ 2) + 4 * (y + x) * (x + 1)) +
      4 * (y + x) * (x + 1) + 3 ≤ 16 * N ^ 19 / (8 * Real.sqrt (2 * (x + 1))) ∧
    9 * (x + 1) * N ^ 2 + 3 * (4 * (y + x) * (x + 1)) + 3 ≤ 16 * N ^ 19 / (8 * Real.sqrt (2 * (x + 1))) := by
  have hN0 : 0 ≤ N := by linarith
  have hN1' : 1 ≤ N := by linarith
  have hxN : x ≤ N := by linarith
  have hyN : y ≤ N := by linarith
  have hx1 : x + 1 ≤ N := by linarith
  have hyx : y + x ≤ N := by linarith
  have hNN : N ≤ N * N := le_mul_of_one_le_right hN0 hN1'
  have eN2 : N ^ 2 = N * N := by ring
  have hNN2 : 1801 * N ≤ N * N := mul_le_mul_of_nonneg_right hN1 hN0
  have hs0 : 0 < Real.sqrt (2 * (x + 1)) := Real.sqrt_pos.mpr (by linarith)
  have hsN : Real.sqrt (2 * (x + 1)) ≤ N :=
    calc Real.sqrt (2 * (x + 1)) ≤ Real.sqrt (N ^ 2) := Real.sqrt_le_sqrt (by rw [eN2]; linarith)
      _ = N := Real.sqrt_sq hN0
  have h12 : 1 ≤ N ^ 12 := one_le_pow₀ hN1'
  have h13 : 150 ≤ N ^ 13 := by
    calc (150 : ℝ) ≤ N * 1 := by linarith
      _ ≤ N * N ^ 12 := mul_le_mul_of_nonneg_left h12 hN0
      _ = N ^ 13 := by ring
  have h2 : 0 ≤ N ^ 2 := pow_nonneg hN0 2
  have h3 : 1 ≤ N ^ 3 := one_le_pow₀ hN1'
  have h3' : 0 ≤ N ^ 3 := pow_nonneg hN0 3
  have h5 : 1 ≤ N ^ 5 := one_le_pow₀ hN1'
  have h6 : 0 ≤ N ^ 6 := pow_nonneg hN0 6
  have h613 : 150 * N ^ 6 ≤ N ^ 13 * N ^ 6 := mul_le_mul_of_nonneg_right h13 h6
  have e19 : N ^ 13 * N ^ 6 = N ^ 19 := by ring
  have hR : 300 * N ^ 5 ≤ 16 * N ^ 19 / (8 * Real.sqrt (2 * (x + 1))) := by
    rw [le_div_iff₀ (by linarith)]
    have hm : 300 * N ^ 5 * (8 * Real.sqrt (2 * (x + 1))) ≤ 300 * N ^ 5 * (8 * N) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e1 : 300 * N ^ 5 * (8 * N) = 2400 * N ^ 6 := by ring
    linarith
  have hxx : x * x ≤ N * N := mul_le_mul hxN hxN hx hN0
  have hxy : x * y ≤ N * N := mul_le_mul hxN hyN hy hN0
  have hxy0 : 0 ≤ x * y := mul_nonneg hx hy
  have hxx0 : 0 ≤ x * x := mul_nonneg hx hx
  have hC1 : (y + x) * (x + 1) ≤ N * N := mul_le_mul hyx hx1 (by linarith) hN0
  have hC10 : 0 ≤ (y + x) * (x + 1) := mul_nonneg (by linarith) (by linarith)
  have hA : 2 * (2 * (x ^ 2 + x + 1)) ≤ 12 * N ^ 2 := by
    have ex : x ^ 2 = x * x := by ring
    rw [ex, eN2]
    linarith
  have hA0 : 0 ≤ 2 * (2 * (x ^ 2 + x + 1)) := by
    have ex : x ^ 2 = x * x := by ring
    rw [ex]
    linarith
  have eB : x * (x - 1) + 2 * x * (y + 1) + x ^ 2 = 2 * (x * x) + x + 2 * (x * y) := by ring
  have hB1 : x * (x - 1) + 2 * x * (y + 1) + x ^ 2 ≤ 6 * N ^ 2 := by
    rw [eB, eN2]
    linarith
  have hB0 : 0 ≤ x * (x - 1) + 2 * x * (y + 1) + x ^ 2 := by
    rw [eB]
    linarith
  have eC : 4 * (y + x) * (x + 1) = 4 * ((y + x) * (x + 1)) := by ring
  have hC : 4 * (y + x) * (x + 1) ≤ 4 * N ^ 2 := by
    rw [eC, eN2]
    linarith
  have hC0 : 0 ≤ 4 * (y + x) * (x + 1) := by
    rw [eC]
    linarith
  have hD : 2 * x + y ≤ N := by linarith
  have hD0 : 0 ≤ 2 * x + y := by linarith
  have hDB := mul_le_mul hD hB1 hB0 hN0
  have hDB0 := mul_nonneg hD0 hB0
  have h23 : N ^ 2 ≤ N ^ 2 * N := le_mul_of_one_le_right h2 hN1'
  have e3 : N * (6 * N ^ 2) = 6 * N ^ 3 := by ring
  have e3' : N ^ 2 * N = N ^ 3 := by ring
  have hB : (2 * x + y) * (x * (x - 1) + 2 * x * (y + 1) + x ^ 2) + 4 * (y + x) * (x + 1)
      ≤ 10 * N ^ 3 := by linarith
  have hB0' : 0 ≤ (2 * x + y) * (x * (x - 1) + 2 * x * (y + 1) + x ^ 2) + 4 * (y + x) * (x + 1) := by
    linarith
  have hAB := mul_le_mul hA hB hB0' (by linarith)
  have e5 : 12 * N ^ 2 * (10 * N ^ 3) = 120 * N ^ 5 := by ring
  have h25 : N ^ 2 ≤ N ^ 2 * N ^ 3 := le_mul_of_one_le_right h2 h3
  have e5' : N ^ 2 * N ^ 3 = N ^ 5 := by ring
  have h35 : N ^ 3 ≤ N ^ 3 * N ^ 2 := le_mul_of_one_le_right h3' (one_le_pow₀ hN1')
  have e5'' : N ^ 3 * N ^ 2 = N ^ 5 := by ring
  have h36 : N ^ 3 ≤ N ^ 3 * N ^ 3 := le_mul_of_one_le_right h3' h3
  have e6 : N ^ 3 * N ^ 3 = N ^ 6 := by ring
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · have hAB' : 2 * (2 * (x ^ 2 + x + 1)) *
        ((2 * x + y) * (x * (x - 1) + 2 * x * (y + 1) + x ^ 2) + 4 * (y + x) * (x + 1)) ≤ 120 * N ^ 5 := by
      linarith
    linarith
  · have h9 : (x + 1) * N ^ 2 ≤ N * N ^ 2 := mul_le_mul_of_nonneg_right hx1 h2
    have e9 : N * N ^ 2 = N ^ 3 := by ring
    have e9' : 9 * (x + 1) * N ^ 2 = 9 * ((x + 1) * N ^ 2) := by ring
    rw [e9']
    linarith
end Formalism.L2.SG.Pf.WuDec
