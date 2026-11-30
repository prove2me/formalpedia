-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.isCompact_KR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:15:13.004878+00:00
-- url     : https://prove2.me/submissions/55470adb-7c1f-474b-8554-68839b08e733

import Mathlib
import Definitions.hex_f9.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ThSphSt
import Definitions.hex_b1.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_IsEmbeddingEmbK
import Theorems.hex_b3.hex_19.Thm_PositivityTheory_Rg_Sw_AbsSt_isCompact_inK
import Theorems.hex_12.hex_ed.Thm_PositivityTheory_Rg_Sw_AbsSt_isEmbedding_embK
import Theorems.hex_73.hex_3e.Thm_PositivityTheory_Rg_Sw_AbsSt_range_embK
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.AbsSt
theorem _root_.solution : IsCompact (univ : Set (KR n)) := by
  rw [isEmbedding_embK.isCompact_iff, Set.image_univ, range_embK]
  exact isCompact_inK.image (continuous_id.prodMk (MulOpposite.continuous_op.comp continuous_id.matrix_conjTranspose))
end PositivityTheory.Rg.Sw.AbsSt
