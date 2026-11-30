-- Prove2me | solution 1 for Freiman.middleRepair_mixedC_step
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-09T15:20:12.871164+00:00
-- url     : https://prove2.me/submissions/5da73263-1815-49a5-9118-7ea1671ae51f

import Theorems.hex_5e.hex_a4.Thm_Freiman_middleRepair_mixedC_contacts
import Theorems.hex_58.hex_fc.Thm_Freiman_middleRepair_mixedC_goodness
import Theorems.hex_22.hex_0f.Thm_Freiman_middleRepair_row_regular_proper
import Theorems.hex_b3.hex_90.Thm_Freiman_middleRepair_child_regular
import Theorems.hex_bd.hex_d8.Thm_Freiman_middleRepair_mixedC_outer
import Theorems.hex_1b.hex_08.Thm_Freiman_middle_interval_chain
import Definitions.hex_40.hex_4c.Def_Freiman_middleRepair

open Freiman

theorem solution :
    ∀ (c : MiddleCore) (t : ℝ), middleRegular c → middleRepairGood c → middleRowCondition c .mixedC → t∈middleCover c →
      middleRealized c t ∨ ∃ d : MiddleCore, middleRegular d ∧ middleRepairGood d ∧ middleRepairProper c d ∧ t∈middleCover d := by
  intro c t hc hg hr ht
  have hcontact := middleRepair_mixedC_contacts c hc hg hr
  have hgood := middleRepair_mixedC_goodness c hc hg hr
  have hreg := middleRepair_row_regular_proper middleRepair_child_regular c .mixedC hc
  have hout := middleRepair_mixedC_outer c hc hg hr
  have hmem := middle_interval_chain _ _ _ hcontact hout.1 hout.2 ht
  rcases hmem with ⟨d, hd, htd⟩
  exact Or.inr ⟨d, (hreg d hd).1, hgood d hd, (hreg d hd).2, htd⟩
