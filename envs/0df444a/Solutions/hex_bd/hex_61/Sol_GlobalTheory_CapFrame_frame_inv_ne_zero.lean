-- Prove2me | solution 1 for GlobalTheory.CapFrame.frame_inv_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:47:44.674125+00:00
-- url     : https://prove2.me/submissions/73b539f3-c3b1-4ebf-b496-a8fd600a6bfc

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_a9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameWConjMatrixUnits
import Theorems.hex_b0.hex_ae.Thm_GlobalTheory_CapFrame_frame_inv_col
import Theorems.hex_b5.hex_6a.Thm_GlobalTheory_CapFrame_frame_inv_row

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CapFrame
open Formalism.QuantumDeterminants
variable {k r : ℕ}
variable {z : Fin (2 * r + k + 1) → ℂ} {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
namespace GlobalTheory.CapFrame
theorem _root_.solution (hg : PI.UpqRep.IsFrameW k r z g) {i j : Fin (2 * r + k + 1)} (h : g⁻¹ i j ≠ 0) :
    i.val = j.val ∨ ((r ≤ i.val ∧ i.val ≤ r + k) ∧ (r ≤ j.val ∧ j.val ≤ r + k)) := by
  by_contra hc
  apply h
  have hne : i ≠ j := fun e => hc (Or.inl (by rw [e]))
  by_cases hi : i.val < r ∨ r + k < i.val
  · rw [frame_inv_row hg hi, if_neg hne]
  · rw [frame_inv_col hg i (by omega), if_neg hne]
end GlobalTheory.CapFrame
