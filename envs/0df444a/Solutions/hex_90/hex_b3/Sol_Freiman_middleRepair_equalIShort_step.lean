-- Prove2me | solution 1 for Freiman.middleRepair_equalIShort_step
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-09T15:20:12.805535+00:00
-- url     : https://prove2.me/submissions/f5ce7586-ec04-462f-9e78-f072b68845d9

import Theorems.hex_b3.hex_83.Thm_Freiman_middleRepair_equalIShort_contacts
import Theorems.hex_e8.hex_18.Thm_Freiman_middleRepair_equalIShort_goodness
import Theorems.hex_22.hex_0f.Thm_Freiman_middleRepair_row_regular_proper
import Theorems.hex_b3.hex_90.Thm_Freiman_middleRepair_child_regular
import Theorems.hex_fc.hex_c8.Thm_Freiman_middleRepair_equalIShort_outer
import Theorems.hex_1b.hex_08.Thm_Freiman_middle_interval_chain
import Definitions.hex_40.hex_4c.Def_Freiman_middleRepair

open Freiman

theorem solution :
    ∀ (c : MiddleCore) (t : ℝ), middleRegular c → middleRepairGood c → middleRowCondition c .equalIShort → t∈middleCover c →
      middleRealized c t ∨ ∃ d : MiddleCore, middleRegular d ∧ middleRepairGood d ∧ middleRepairProper c d ∧ t∈middleCover d := by
  intro c t hc hg hr ht
  have hcontact := middleRepair_equalIShort_contacts c hc hg hr
  have hgood := middleRepair_equalIShort_goodness c hc hg hr
  have hreg := middleRepair_row_regular_proper middleRepair_child_regular c .equalIShort hc
  have hout := middleRepair_equalIShort_outer c hc hg hr
  have hmem := middle_interval_chain _ _ _ hcontact hout.1 hout.2 ht
  rcases hmem with ⟨d, hd, htd⟩
  exact Or.inr ⟨d, (hreg d hd).1, hgood d hd, (hreg d hd).2, htd⟩
