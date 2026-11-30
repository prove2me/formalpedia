-- Prove2me | solution 1 for GlobalTheory.CapFrame.frame_inv_mulVec_negativeVector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:08:15.21802+00:00
-- url     : https://prove2.me/submissions/dd8fffb1-32f9-43d6-a41b-70faa51f2fb2

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_a9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameWConjMatrixUnits
import Theorems.hex_32.hex_b1.Thm_GlobalTheory_CapFrame_inv_mul_U
import Theorems.hex_b4.hex_7b.Thm_GlobalTheory_CapFrame_frame_U
import Theorems.hex_53.hex_7e.Thm_GlobalTheory_CapFrame_frame_z_eq_lin_zu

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
theorem _root_.solution (hg : PI.UpqRep.IsFrameW k r z g) :
    g⁻¹ *ᵥ z = ((Real.sqrt (Tz k r z) : ℝ) : ℂ) • Pi.single (⟨r + k, by omega⟩ : Fin (2 * r + k + 1)) 1 := by
  conv_lhs => rw [← frame_z_eq_lin_zu hg]
  rw [Matrix.mulVec_mulVec, inv_mul_U (frame_U hg), Matrix.one_mulVec]
end GlobalTheory.CapFrame
