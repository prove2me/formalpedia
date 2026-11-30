-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TwistedDualLemmas.twT_ee
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:50:32.603308+00:00
-- url     : https://prove2.me/submissions/0a515e9d-6a8c-47aa-aca8-ff5b59e36160

import Definitions.hex_d4.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_CompRevRev
import Definitions.hex_ff.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TensVdApply
import Theorems.hex_67.hex_53.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TwistedDualLemmas_eeV_apply__d363d1ec87e4
import Theorems.hex_e3.hex_e0.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TwistedDualLemmas_eeVd_apply__9fe442c1c406
import Theorems.hex_d2.hex_61.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TwistedDualLemmas_twT_apply
import Theorems.hex_f0.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TwistedDualLemmas_sg_sq
import Theorems.hex_15.hex_4c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TwistedDualLemmas_sum_rev
import Theorems.hex_70.hex_bf.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TwistedDualLemmas_twE_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TwistedDualLemmas
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
variable {n : ℕ}
variable {M : Type*} [AddCommGroup M] [Module ℂ M]
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TwistedDualLemmas
theorem _root_.solution (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ M) (f : Fin n → M) :
    eeV (twE ε E) (twT ε f) = twT ε (eeVd E f) := by
  funext d
  rw [eeV_apply', twT_apply, eeVd_apply', smul_neg, Finset.smul_sum,
    ← sum_rev (fun c => sg ε (Fin.rev d) • E (Fin.rev d) c (f c)), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [twT_apply, twE_apply, map_smul, smul_smul, ← neg_smul]
  congr 1
  linear_combination (-sg ε (Fin.rev d)) * sg_sq ε (Fin.rev c)
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TwistedDualLemmas
