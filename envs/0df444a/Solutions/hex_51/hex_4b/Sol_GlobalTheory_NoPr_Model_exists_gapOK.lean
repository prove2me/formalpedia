-- Prove2me | solution 1 for GlobalTheory.NoPr.Model.exists_gapOK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:28:15.563821+00:00
-- url     : https://prove2.me/submissions/4a98fde0-0843-4fd9-a341-31395a0511c1

import Mathlib
import Definitions.hex_a8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AmpKFIff
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_38.hex_17.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DecLowAndDecInfAndKFinSmooth
import Definitions.hex_a1.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpOrbClosed
import Definitions.hex_c8.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AmpKF0IffGapIn
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.NoPr GlobalTheory.NoPr.Model
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.FourierDecayAlt.ThreeDimData
namespace GlobalTheory.NoPr.Model
theorem _root_.solution (k r : ℕ) (hk : 1 ≤ k) : ∃ h : ℝ, GapOK k r h := by
  set c : ℝ := 8 * Real.sqrt (2 * ((r : ℝ) + 1)) with hc
  have hc0 : 0 < c := by positivity
  set A : ℝ := 2 * Mexp r * (AS k r + AG k r) + AG k r + 3
  set B : ℝ := 9 * ((r : ℝ) + 1) * ((2 * r + k + 1 : ℕ) : ℝ) ^ 2 + 3 * AG k r + 3
  refine ⟨max (120 * ((2 * r + k + 1 : ℕ) : ℝ) ^ 3) (max (A * c) (B * c)), hk, le_max_left _ _, ?_, ?_⟩
  · show A ≤ _ / c
    rw [le_div_iff₀ hc0]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · show B ≤ _ / c
    rw [le_div_iff₀ hc0]
    exact (le_max_right _ _).trans (le_max_right _ _)
end GlobalTheory.NoPr.Model
