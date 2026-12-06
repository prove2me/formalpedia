-- Prove2me | solution 2 for P2M_GlobalTheory_LvT_WtSign_w___le_eFirst_bcc3dae28b05
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:10:09.385092+00:00
-- url     : https://prove2.me/submissions/57c5500c-161d-4aa2-ade4-72d0ed553240

import Mathlib
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_a8.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyThickCardLeCyclicOrder
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_d1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EFirstGeOfULastNonpos
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_LvT_WtSign_mem_tops
import Theorems.hex_1d.hex_d5.Thm_P2M_GlobalTheory_LvT_WtSign_w___le_b_edb1af6d8560

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (tops)
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.WtSign
variable {D : D7} {u : D.what₂.Word}
namespace GlobalTheory.LvT.WtSign
theorem _root_.solution (L : SizeData₂ D) (τ : D.what₂.Tau) (hτ : τ ∉ tops D) :
    L.sc.w'' D.R.n ≤ ((eFirst (D.hc τ) : ℚ) : ℝ) := by
  have e : wj D 1 τ = ((eFirst (D.hc τ) : ℚ) : ℝ) := by
    unfold wj eFirst
    rw [dif_pos (show 1 - 1 < D.R.m from m_pos _)]
  rw [← e]
  by_cases h : (D.eTau τ : D.R.GG) ∈ D.host.thickPlaces
  · exact (w''_le_b L.sc _ (by unfold Ranks.n; positivity)).trans (L.win_thick 1 le_rfl (m_pos _) τ h).1
  · exact (L.win_thin 1 le_rfl (m_pos _) τ ⟨(D.eTau τ).2, fun h' => hτ ((mem_tops τ).2 h'), h⟩).1
end GlobalTheory.LvT.WtSign
