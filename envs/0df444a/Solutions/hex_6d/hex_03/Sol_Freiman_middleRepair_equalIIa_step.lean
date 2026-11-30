-- Prove2me | solution 1 for Freiman.middleRepair_equalIIa_step
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-09T15:26:11.899925+00:00
-- url     : https://prove2.me/submissions/b7ecf2b7-3e7d-466c-b788-3fe2c09371dc

import Theorems.hex_4f.hex_9e.Thm_Freiman_middleRepair_equalIIa_contacts
import Theorems.hex_18.hex_f2.Thm_Freiman_middleRepair_equalIIa_goodness
import Theorems.hex_22.hex_0f.Thm_Freiman_middleRepair_row_regular_proper
import Theorems.hex_b3.hex_90.Thm_Freiman_middleRepair_child_regular
import Theorems.hex_81.hex_8b.Thm_Freiman_middleRepair_equalIIa_outer
import Theorems.hex_1b.hex_08.Thm_Freiman_middle_interval_chain
import Definitions.hex_40.hex_4c.Def_Freiman_middleRepair

open Freiman

theorem solution :
    ∀ (c : MiddleCore) (t : ℝ), middleRegular c → middleRepairGood c → middleRowCondition c .equalIIa → t∈middleCover c →
      middleRealized c t ∨ ∃ d : MiddleCore, middleRegular d ∧ middleRepairGood d ∧ middleRepairProper c d ∧ t∈middleCover d := by
  intro c t hc hg hr ht
  have hcontact := middleRepair_equalIIa_contacts c hc hg hr
  have hgood := middleRepair_equalIIa_goodness c hc hg hr
  have hreg := middleRepair_row_regular_proper middleRepair_child_regular c .equalIIa hc
  have hout := middleRepair_equalIIa_outer c hc hg hr
  have hmem := middle_interval_chain _ _ _ hcontact hout.1 hout.2 ht
  rcases hmem with ⟨d, hd, htd⟩
  exact Or.inr ⟨d, (hreg d hd).1, hgood d hd, (hreg d hd).2, htd⟩
