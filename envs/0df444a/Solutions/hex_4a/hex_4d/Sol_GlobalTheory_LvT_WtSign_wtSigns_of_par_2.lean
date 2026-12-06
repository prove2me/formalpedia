-- Prove2me | solution 2 for GlobalTheory.LvT.WtSign.wtSigns_of_par
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:04:07.553235+00:00
-- url     : https://prove2.me/submissions/d4a6e673-bad0-4bbb-8a2a-85d4b209ac19

import Mathlib
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_a8.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyThickCardLeCyclicOrder
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_d1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EFirstGeOfULastNonpos
import Theorems.hex_51.hex_de.Thm_GlobalTheory_LvT_WtSign_wtSigns_of_le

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
theorem _root_.solution : ∀ (D : D7) (L : SizeData₂ D), Formalism.MainNotions.GL3Columns.WTPar D L →
    ∀ (u : D.what₂.Word) (X : Ch D u), TwColumn.WtSigns X := fun D L h _ X =>
  wtSigns_of_le L (by
    have h1 := h.k4
    have h2 : (0 : ℝ) ≤ D.R.k := by positivity
    linarith) X
end GlobalTheory.LvT.WtSign
