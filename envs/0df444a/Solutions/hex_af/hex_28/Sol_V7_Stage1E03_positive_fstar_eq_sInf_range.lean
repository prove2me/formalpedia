-- Prove2me | solution 1 for V7.Stage1E03.positive_fstar_eq_sInf_range
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:39:36.278935+00:00
-- url     : https://prove2.me/submissions/02ca26bd-ea7d-4f1f-95fb-51b2cafe883a

import Definitions.hex_94.hex_91.Def_V7_Proofs_Stage1E03_Semantics
import Definitions.hex_7c.hex_ef.Def_V7_Proofs_Stage1E03_AnalyticBridge
import Theorems.hex_2c.hex_7f.Thm_V7_Stage1E03_positive_fstar_eq_minimizer

set_option autoImplicit true
open V7
open V7.Stage1E03
namespace V7.Stage1E03
theorem _root_.solution (inst : PositiveInstance p d x0) :
    inst.fstar = sInf (Set.range inst.oracle.value) := by
  obtain ⟨xstar, hxstar⟩ := inst.minimizerNonempty
  rw [positive_fstar_eq_minimizer inst hxstar]
  apply le_antisymm
  · apply le_csInf
    · exact Set.range_nonempty _
    · rintro y ⟨z, rfl⟩
      exact hxstar z
  · apply csInf_le
    · exact ⟨inst.oracle.value xstar, by
        rintro y ⟨z, rfl⟩
        exact hxstar z⟩
    · exact ⟨xstar, rfl⟩
end V7.Stage1E03
