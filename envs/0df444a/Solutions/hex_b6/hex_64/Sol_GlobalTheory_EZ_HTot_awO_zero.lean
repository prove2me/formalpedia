-- Prove2me | solution 1 for GlobalTheory.EZ.HTot.awO_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:01:54.145635+00:00
-- url     : https://prove2.me/submissions/b76db754-4557-4626-bb81-a287b34d1972

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_3c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwOCommDStatement
import Definitions.hex_b9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DTCompDTStatement
import Definitions.hex_04.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BisimplicialOperatorChainsAcyclicPositiveDegreeStatement
import Definitions.hex_9c.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalNumberZeroOfHorizontal
import Theorems.hex_1e.hex_f3.Thm_GlobalTheory_EZ_HTot_idc_self
import Theorems.hex_d8.hex_75.Thm_GlobalTheory_EZ_HTot_backc_zero
import Theorems.hex_c4.hex_31.Thm_GlobalTheory_EZ_HTot_bop_id
import Theorems.hex_7a.hex_20.Thm_GlobalTheory_EZ_TotSq_bop_id
import Theorems.hex_54.hex_5d.Thm_GlobalTheory_EZ_TotSq_idc_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ Finset
noncomputable section
open GlobalTheory GlobalTheory.EZ GlobalTheory.EZ.HTot
namespace GlobalTheory.EZ.HTot
theorem _root_.solution : awO 0 0 0 = 𝟙 (bo 0 0) := by
  rw [awO, if_pos rfl, idc_self, backc_zero, bop_id]
end GlobalTheory.EZ.HTot
