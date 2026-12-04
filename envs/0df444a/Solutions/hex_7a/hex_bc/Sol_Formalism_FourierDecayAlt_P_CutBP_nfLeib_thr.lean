-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.nfLeib_thr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:00:19.278516+00:00
-- url     : https://prove2.me/submissions/237d59d0-756d-4726-b24a-b45014d6c72c

import Definitions.hex_d1.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeib
import Definitions.hex_04.hex_51.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointLeibnizExpansion
import Definitions.hex_c0.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeibAsm
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution (Cb c₃ R Kk W o κ A : ℝ) (hR : 0 ≤ R) (hK : 0 ≤ Kk) (hW : 0 ≤ W) (ho0 : 0 ≤ o) (hκ0 : 0 ≤ κ)
    (ho : o ≤ Cb * W * (2 * R + Kk + 1)) (hκ : κ ≤ Cb * (R + 1) * o)
    (hA : (max Cb 0 ^ 2 + 5 * max Cb 0 + max c₃ 0) * (R + 1) ^ 4 *
      (W * (2 * R + Kk + 1) ^ 2 + (2 * R + Kk + 1) ^ 3) ≤ A) :
    c₃ * (R + 1) ^ 2 * (R * (2 * R + Kk + 1) + 1) ≤ A - (κ + 3 * (R + 1) * o + (2 * R + 2) * o) := by
  have hM : Cb ≤ max Cb 0 := le_max_left _ _
  have hM0 : 0 ≤ max Cb 0 := le_max_right _ _
  have hc : c₃ ≤ max c₃ 0 := le_max_left _ _
  have hc0 : 0 ≤ max c₃ 0 := le_max_right _ _
  set M := max Cb 0 with hMd
  set c := max c₃ 0 with hcd
  set T := 2 * R + Kk + 1 with hTd
  clear_value M c T
  have hTR : R + 1 ≤ T := by rw [hTd]; linarith
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hR1 : 1 ≤ R + 1 := by linarith
  have hR0 : 0 ≤ R + 1 := by linarith
  have ho' : o ≤ M * W * T := by
    have : Cb * W * T ≤ M * W * T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM hW) hT0
    linarith
  have hκ' : κ ≤ M * (R + 1) * o :=
    hκ.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM hR0) ho0)
  have hR2 : R + 1 ≤ (R + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hR1 hR0
    linarith
  have hR4 : (R + 1) ^ 2 ≤ (R + 1) ^ 4 := by
    have h1 : 1 ≤ (R + 1) ^ 2 := by linarith
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg (R + 1))
    linarith
  have hR14 : R + 1 ≤ (R + 1) ^ 4 := hR2.trans hR4
  have hT2 : T ≤ T ^ 2 := by
    have := mul_le_mul_of_nonneg_left hT1 hT0
    linarith
  have hT3 : T ^ 2 ≤ T ^ 3 := by
    have := mul_le_mul_of_nonneg_left hT1 (sq_nonneg T)
    linarith
  have hRT : R * T + 1 ≤ T ^ 2 := by
    have := mul_le_mul_of_nonneg_right hTR hT0
    linarith
  have hRT0 : 0 ≤ R * T + 1 := by
    have := mul_nonneg hR hT0
    linarith
  have hX0 : 0 ≤ (R + 1) ^ 2 * (R * T + 1) := mul_nonneg (sq_nonneg _) hRT0
  have hXY : (R + 1) ^ 2 * (R * T + 1) ≤ (R + 1) ^ 4 * T ^ 3 :=
    mul_le_mul hR4 (hRT.trans hT3) hRT0 (by positivity)
  have h1 : c₃ * (R + 1) ^ 2 * (R * T + 1) ≤ c * ((R + 1) ^ 4 * T ^ 3) := by
    have e1 := mul_le_mul_of_nonneg_right hc hX0
    have e2 := mul_le_mul_of_nonneg_left hXY hc0
    calc c₃ * (R + 1) ^ 2 * (R * T + 1) = c₃ * ((R + 1) ^ 2 * (R * T + 1)) := by ring
      _ ≤ c * ((R + 1) ^ 4 * T ^ 3) := e1.trans e2
  have hMR : 0 ≤ (M + 5) * (R + 1) := mul_nonneg (by linarith) hR0
  have h3 := mul_le_mul_of_nonneg_left ho' hMR
  have hS : 0 ≤ M ^ 2 + 5 * M := add_nonneg (sq_nonneg M) (by linarith)
  have hZ : 0 ≤ (M ^ 2 + 5 * M) * W := mul_nonneg hS hW
  have hRT4 : (R + 1) * T ≤ (R + 1) ^ 4 * T ^ 2 := mul_le_mul hR14 hT2 hT0 (by positivity)
  have h4 := mul_le_mul_of_nonneg_left hRT4 hZ
  have h5 : 0 ≤ (M ^ 2 + 5 * M) * ((R + 1) ^ 4 * T ^ 3) :=
    mul_nonneg hS (mul_nonneg (by positivity) (pow_nonneg hT0 3))
  have h6 : 0 ≤ c * ((R + 1) ^ 4 * (W * T ^ 2)) :=
    mul_nonneg hc0 (mul_nonneg (by positivity) (mul_nonneg hW (sq_nonneg T)))
  linarith [h1, h3, h4, h5, h6, hA, hκ']
end Formalism.FourierDecayAlt.P.CutBP
