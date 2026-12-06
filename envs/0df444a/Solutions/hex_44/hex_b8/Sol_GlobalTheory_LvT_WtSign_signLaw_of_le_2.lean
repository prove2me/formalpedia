-- Prove2me | solution 2 for GlobalTheory.LvT.WtSign.signLaw_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:34:18.120878+00:00
-- url     : https://prove2.me/submissions/820c6608-6992-401f-879d-0ef583f6a52c

import Mathlib
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_a8.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyThickCardLeCyclicOrder
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_d1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EFirstGeOfULastNonpos
import Theorems.hex_d8.hex_c3.Thm_GlobalTheory_LvT_WtSign_eFirst_ge_of_uLast_le
import Theorems.hex_51.hex_1a.Thm_GlobalTheory_LvT_WtSign_uLast_le
import Theorems.hex_a7.hex_42.Thm_P2M_GlobalTheory_LvT_WtSign_w___le_eFirst_bcc3dae28b05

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
theorem _root_.solution (L : SizeData₂ D) (h : (D.R.k : ℝ) ≤ 2 * L.sc.w'' D.R.n) : SignLaw D.hc (· ∈ tops D) := by
  refine ⟨uLast_le L, fun τ => ?_⟩
  by_cases hτ : τ ∈ tops D
  · exact eFirst_ge_of_uLast_le _ (uLast_le L τ hτ)
  · have h1 := w''_le_eFirst L τ hτ
    have h2 : (((D.R.k : ℚ) / 2 : ℚ) : ℝ) ≤ ((eFirst (D.hc τ) : ℚ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h2
end GlobalTheory.LvT.WtSign
