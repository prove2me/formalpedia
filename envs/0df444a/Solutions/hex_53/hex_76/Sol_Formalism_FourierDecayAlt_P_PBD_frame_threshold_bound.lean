-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBD.frame_threshold_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:31:46.690979+00:00
-- url     : https://prove2.me/submissions/1f0d5e75-ea9f-4a91-bfec-35ba61fb24a5

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_33.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameThresholdBoundHolds
import Theorems.hex_00.hex_67.Thm_Formalism_FourierDecayAlt_P_PBD_pow_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBD
open Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.PBD
theorem _root_.solution : FrameThresholdBound := by
  intro ι _ G C de de' T T' l w hg hI hC hA
  have hN : 0 ≤ G.N := by unfold Sz.Glob.N; positivity
  have hkg : 0 < 2 * Real.pi / G.g := by positivity
  have key : ∀ (n : ℕ) (Q cg : ℝ), 0 ≤ Q → Q ≤ Real.exp 1 → 0 ≤ cg → cg ≤ (28 * G.N / G.lenI) ^ n →
      Q * cg ≤ C * (C * (G.N / G.lenI)) ^ n := by
    intro n Q cg h0 h1 h2 h3
    have hx : 0 ≤ G.N / G.lenI := div_nonneg hN hI.le
    rw [mul_div_assoc] at h3
    calc Q * cg ≤ Real.exp 1 * (28 * (G.N / G.lenI)) ^ n := mul_le_mul h1 h3 h2 (by positivity)
      _ ≤ C * (C * (G.N / G.lenI)) ^ n := pow_bound C _ n hx hC
  refine ⟨fun b s Q cg hb h0 h1 h2 h3 => ?_, fun b Q cg hb h0 h1 h2 h3 => ?_⟩
  · have hA' := hA (decide (b = 1 ∧ s + 1 = 1))
    have hk := key (2 * (b - 1) + s) Q cg h0 h1 h2 h3
    have hz : (2 * Real.pi / G.g) ^ (-(S6.nuBlock G.r b s)) =
        (2 * Real.pi / G.g) ^ (2 * (b - 1) + s) * ((2 * Real.pi / G.g) ^ (2 * G.r + 2 - 1))⁻¹ := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hkg.ne']
      congr 1
      unfold S6.nuBlock
      omega
    have hn : 2 * (b - 1) + (s + 1) - 1 = 2 * (b - 1) + s := by omega
    unfold J.thrS Sz.lamThreshold Sz.Glob.m
    rw [hn, hz, show C * (2 * Real.pi / G.g) * G.N / G.lenI = (C * (G.N / G.lenI)) * (2 * Real.pi / G.g) by ring,
      mul_pow]
    have hP : 0 ≤ (2 * Real.pi / G.g) ^ (2 * (b - 1) + s) * ((2 * Real.pi / G.g) ^ (2 * G.r + 2 - 1))⁻¹ *
        J.supA G de de' T T' l (decide (b = 1 ∧ s + 1 = 1)) w := mul_nonneg (by positivity) hA'
    calc (2 * Real.pi / G.g) ^ (2 * (b - 1) + s) * ((2 * Real.pi / G.g) ^ (2 * G.r + 2 - 1))⁻¹ * Q * cg *
          J.supA G de de' T T' l (decide (b = 1 ∧ s + 1 = 1)) w
        = ((2 * Real.pi / G.g) ^ (2 * (b - 1) + s) * ((2 * Real.pi / G.g) ^ (2 * G.r + 2 - 1))⁻¹ *
          J.supA G de de' T T' l (decide (b = 1 ∧ s + 1 = 1)) w) * (Q * cg) := by ring
      _ ≤ ((2 * Real.pi / G.g) ^ (2 * (b - 1) + s) * ((2 * Real.pi / G.g) ^ (2 * G.r + 2 - 1))⁻¹ *
          J.supA G de de' T T' l (decide (b = 1 ∧ s + 1 = 1)) w) * (C * (C * (G.N / G.lenI)) ^ (2 * (b - 1) + s)) :=
          mul_le_mul_of_nonneg_left hk hP
      _ = C * (((2 * Real.pi / G.g) ^ (2 * G.r + 2 - 1))⁻¹ * J.supA G de de' T T' l (decide (b = 1 ∧ s + 1 = 1)) w) *
          ((C * (G.N / G.lenI)) ^ (2 * (b - 1) + s) * (2 * Real.pi / G.g) ^ (2 * (b - 1) + s)) := by ring
  · have hA' := hA false
    have hk := key (2 * (b - 1)) Q cg h0 h1 h2 h3
    have hz : (2 * Real.pi / G.g) ^ (-(2 * S6.nuBlock G.r b ((G.r : ℤ) + 2 - b))) =
        (2 * Real.pi / G.g) ^ (2 * b - 1) * ((2 * Real.pi / G.g) ^ (2 * G.r + 2 - 1))⁻¹ := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hkg.ne']
      congr 1
      unfold S6.nuBlock
      omega
    unfold J.thrP Sz.lamPrimeSq Sz.Glob.m
    apply Real.sqrt_le_sqrt
    rw [hz, show C * G.N / G.lenI = C * (G.N / G.lenI) by ring]
    have hP : 0 ≤ (2 * Real.pi / G.g) ^ (2 * b - 1) * ((2 * Real.pi / G.g) ^ (2 * G.r + 2 - 1))⁻¹ *
        J.supA G de de' T T' l false w * (√(T * T'))⁻¹ := mul_nonneg (mul_nonneg (by positivity) hA') (by positivity)
    calc (2 * Real.pi / G.g) ^ (2 * b - 1) * ((2 * Real.pi / G.g) ^ (2 * G.r + 2 - 1))⁻¹ * Q * cg *
          J.supA G de de' T T' l false w * (√(T * T'))⁻¹
        = ((2 * Real.pi / G.g) ^ (2 * b - 1) * ((2 * Real.pi / G.g) ^ (2 * G.r + 2 - 1))⁻¹ *
          J.supA G de de' T T' l false w * (√(T * T'))⁻¹) * (Q * cg) := by ring
      _ ≤ ((2 * Real.pi / G.g) ^ (2 * b - 1) * ((2 * Real.pi / G.g) ^ (2 * G.r + 2 - 1))⁻¹ *
          J.supA G de de' T T' l false w * (√(T * T'))⁻¹) * (C * (C * (G.N / G.lenI)) ^ (2 * (b - 1))) :=
          mul_le_mul_of_nonneg_left hk hP
      _ = C * (((2 * Real.pi / G.g) ^ (2 * G.r + 2 - 1))⁻¹ * J.supA G de de' T T' l false w) *
          (2 * Real.pi / G.g) ^ (2 * b - 1) * (√(T * T'))⁻¹ * (C * (G.N / G.lenI)) ^ (2 * (b - 1)) := by ring
end Formalism.FourierDecayAlt.P.PBD
