-- Prove2me | solution 1 for AirrF39SrgSedentariness.trinomial_no_unit_root_gap2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:32:26.928002+00:00
-- url     : https://prove2.me/submissions/28186561-3cc7-4246-90fd-5f6160280aae

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G
import Theorems.hex_ec.hex_60.Thm_AirrF39SrgSedentariness_trinomial_case_A_neg1
import Theorems.hex_69.hex_91.Thm_AirrF39SrgSedentariness_trinomial_case_A_neg2

open AirrF39SrgSedentariness

theorem solution (f g : Nat) (hf : f ≥ 1) (hg : g ≥ 1)
    (hgap : f ≥ g + 2 ∨ g ≥ f + 2 ∨ (f = g ∧ f ≥ 2)) :
    f * f + g * g ≠ 2 * f * g + 1 ∧ f * f + g * g ≠ f * g + 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hc := (trinomial_case_A_neg2 f g).mp h
    omega
  · have hc := (trinomial_case_A_neg1 f g hf hg).mp h
    omega
