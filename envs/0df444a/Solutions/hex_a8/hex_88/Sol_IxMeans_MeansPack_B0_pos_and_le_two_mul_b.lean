-- Prove2me | solution 1 for IxMeans.MeansPack.B0_pos_and_le_two_mul_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:31:58.127008+00:00
-- url     : https://prove2.me/submissions/31a3b114-02aa-4531-bd0a-c974e9dbb144

import Definitions.hex_a6.hex_f4.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeafMeansFree
import Definitions.hex_5e.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_PackedMeans_IndexMeans_MeansPf
import Theorems.hex_48.hex_00.Thm_IxMeans_MeansPack_H_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open IxMeans
open IxMeans.MeansPack
variable {Tau ι : Type} [Fintype Tau] [Fintype ι] (P : MeansPack Tau ι)
namespace IxMeans.MeansPack
theorem _root_.solution (h : Rows P) (hd : P.HeightGapBound) : 0 < P.B0 ∧ P.B0 ≤ 2 * P.b := by
  have hH := P.H_nonneg h
  have hf : (1 : ℝ) ≤ P.f := by exact_mod_cast h.hf
  have hN : (1 : ℝ) ≤ P.N := by exact_mod_cast h.hN
  have hN2 : (1 : ℝ) ≤ (P.N : ℝ) ^ 2 := by nlinarith
  have hK : 0 < 4 * (P.f : ℝ) * (P.N : ℝ) ^ 2 := by nlinarith
  have h0 : 0 < P.h0 := by nlinarith [h.hh0]
  have hb := h.hb
  constructor
  · unfold B0; exact mul_pos hK (by linarith)
  · have k1 : 4 * (P.f : ℝ) * (P.N : ℝ) ^ 2 * P.H ≤ 4 * (P.f : ℝ) * (P.N : ℝ) ^ 2 * (8 * P.b / P.h0) :=
      mul_le_mul_of_nonneg_left hd hK.le
    have k2 : 4 * (P.f : ℝ) * (P.N : ℝ) ^ 2 * (8 * P.b / P.h0) ≤ P.b := by
      have e : 4 * (P.f : ℝ) * (P.N : ℝ) ^ 2 * (8 * P.b / P.h0) = (32 * (P.f : ℝ) * (P.N : ℝ) ^ 2 * P.b) / P.h0 := by
        ring
      rw [e, div_le_iff₀ h0]
      nlinarith [h.hh0]
    have hS := h.hSZ2
    unfold B0
    nlinarith
end IxMeans.MeansPack
