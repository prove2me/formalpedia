-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.PhGram.column_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:41:20.800009+00:00
-- url     : https://prove2.me/submissions/35203067-3025-450b-84de-abcc723ff72d

import Mathlib
import Definitions.hex_2f.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_PhGramOf
import Definitions.hex_86.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_HasSubstGood
import Definitions.hex_30.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_Assemble
import Theorems.hex_0b.hex_b3.Thm_PI_UnitaryGroupMassFormula_PhGram_good_X
import Theorems.hex_c1.hex_ed.Thm_PI_UnitaryGroupMassFormula_PhGram_cc_X
import Theorems.hex_d5.hex_e2.Thm_PI_UnitaryGroupMassFormula_PhGram_cc_lg
import Theorems.hex_0f.hex_2c.Thm_PI_UnitaryGroupMassFormula_PhGram_goodMul
import Theorems.hex_86.hex_50.Thm_PI_UnitaryGroupMassFormula_PhGram_lg_pt
import Theorems.hex_31.hex_86.Thm_PI_UnitaryGroupMassFormula_PhGram_moveSub
import Theorems.hex_8b.hex_cf.Thm_PI_UnitaryGroupMassFormula_PhGram_normSub
import Theorems.hex_bc.hex_cd.Thm_PI_UnitaryGroupMassFormula_PhGram_sAdd
import Theorems.hex_5e.hex_f0.Thm_PI_UnitaryGroupMassFormula_PhGram_sSum
import Theorems.hex_dd.hex_e7.Thm_PI_UnitaryGroupMassFormula_PhGram_sTrans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.PhGram
open PI.FglGram
variable {p : ℕ} [Fact p.Prime]
namespace PI.UnitaryGroupMassFormula.PhGram
theorem _root_.solution (hE : Expand) : Column := by
  intro p _ l ex ph S H k c d hcd
  have hg : ∀ j, Good (mulBy l ex (c j) (Xv j : MvPowerSeries (Fin k) ℂ_[p])) := fun j =>
    goodMul p l ex ph S H (Fin k) (c j, d j) (hcd j) _ (good_X j)
  have e : lin l ex c (fun j => (Xv j : MvPowerSeries (Fin k) ℂ_[p])) =
      pt ex (∑ j, lg l (mulBy l ex (c j) (Xv j))) := by
    unfold lin
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold mulBy
    rw [lg_pt H.data (by rw [map_mul, cc_lg H.data (cc_X _), mul_zero])]
  rw [e]
  refine sTrans (hE p l ex ph S H (Fin k) k _ hg) (sAdd ?_ ?_)
  · exact sSum _ fun j _ => normSub p l ex ph S H (Fin k) (c j, d j) (hcd j) _ (good_X j)
  · exact sSum _ fun j _ => sSum _ fun j' _ =>
      moveSub p l ex ph S H (Fin k) (c j, d j) (c j', d j') (hcd j) (hcd j') _ _ (good_X j) (good_X j')
end PI.UnitaryGroupMassFormula.PhGram
