-- Prove2me | solution 1 for LevelStatements.Lv.psCoprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:24:03.094947+00:00
-- url     : https://prove2.me/submissions/ae1871ab-6a94-4bff-8c6c-e143b0eebf8a

import Definitions.hex_ba.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ConstSectionStatement
import Definitions.hex_39.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_PsCoprimeDvdSub
import Theorems.hex_6e.hex_99.Thm_LevelStatements_Lv_psCoprime_cc
import Theorems.hex_b3.hex_40.Thm_LevelStatements_Lv_psCoprime_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelStatements LevelStatements.Lv
open PowerSeries IsLocalRing
namespace LevelStatements.Lv
theorem _root_.solution : PsCoprimeStatement := by
  unfold PsCoprimeStatement
  intro O _ l φ h
  refine ⟨fun s => ?_, fun s s' hss => ?_⟩
  · have hc := psCoprime_cc l φ h s
    obtain ⟨r, hr⟩ : (X : PowerSeries O) ∣ (⇑φ)^[s] (X + C (l : O)) - C (l : O) := by
      rw [PowerSeries.X_dvd_iff, map_sub, hc]
      first
      | simp
      | rw [PowerSeries.constantCoeff_C, sub_self]
    rw [Ideal.mem_span_pair]
    exact ⟨1, -r, by linear_combination hr⟩
  · rcases Nat.lt_or_gt_of_ne hss with hlt | hlt
    · exact psCoprime_lt l φ h s s' hlt
    · rw [Set.pair_comm]
      exact psCoprime_lt l φ h s' s hlt
end LevelStatements.Lv
