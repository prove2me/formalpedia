-- Prove2me | solution 1 for GlobalTheory.PointFlag.exists_jump_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:10:36.372849+00:00
-- url     : https://prove2.me/submissions/c6abd2a4-a00b-4a37-a22c-9b5f19c08a77

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_e4.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizePropertiesStatement
import Definitions.hex_38.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NearTrivialPointwise
import Definitions.hex_84.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistable
import Theorems.hex_3a.hex_89.Thm_GlobalTheory_PointFlag_stepLe_le
import Theorems.hex_5f.hex_d0.Thm_GlobalTheory_PointFlag_stepLe_mono
import Theorems.hex_ca.hex_d7.Thm_GlobalTheory_PointFlag_stepLe_nonpos
import Theorems.hex_36.hex_1a.Thm_GlobalTheory_PointFlag_isJump_of_large
import Theorems.hex_0e.hex_17.Thm_GlobalTheory_T_canonicalLatticeFiltration_size_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.PointFlag
variable (I : AutInst) (x : I.GA)
namespace GlobalTheory.PointFlag
theorem _root_.solution {t : ℝ} (h0 : stepLe I x t ≠ ⊥) :
    ∃ s, s ≤ t ∧ IsJump I x s ∧ stepLe I x s = stepLe I x t := by
  have ht : 0 < t := not_le.1 fun h => h0 (stepLe_nonpos I x h)
  have hle := (GlobalTheory.T.canonicalLatticeFiltration_size_properties I x t ht).2.2.2.2.1 h0
  have e : stepLe I x (largestSize (bas I) (frm I x) (stepLe I x t)) = stepLe I x t :=
    le_antisymm (stepLe_mono I x hle) (le_sSup ⟨stepLe_le I x t, h0, le_rfl⟩)
  exact ⟨_, hle, isJump_of_large I x (e.symm ▸ h0) (by rw [e]), e⟩
end GlobalTheory.PointFlag
