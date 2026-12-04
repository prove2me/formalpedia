-- Prove2me | solution 1 for GlobalTheory.PZ.LTModel.endo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:43:13.396155+00:00
-- url     : https://prove2.me/submissions/8595f70c-b04b-4491-8e58-8f634f6c6b4f

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_ca.hex_be.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LubinTateSeriesEqOfCoeffOneEq
import Theorems.hex_35.hex_1a.Thm_GlobalTheory_PZ_LTModel_resCard_Kb
import Theorems.hex_c1.hex_57.Thm_GlobalTheory_PZ_LTModel_coeff_cyc
import Theorems.hex_f1.hex_95.Thm_GlobalTheory_PZ_LTModel_commGroup_mul_eq_mul_mul_div
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Filter Topology
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.LTModel
namespace GlobalTheory.PZ.LTModel
theorem _root_.solution (c : ℤ_[2]) : IsLTEndo Kb 2 (algebraMap ℤ_[2] ↥(OL Kb) c) (GlobalTheory.Cyc.cyc 2 ↥(OL Kb) c) := by
  refine ⟨GlobalTheory.Cyc.cyc_const _ _ _, ?_, ?_⟩
  · rw [coeff_cyc 1 one_ne_zero, Ring.choose_one_right]
  · rw [ltSeries, resCard_Kb]
    exact commGroup_mul_eq_mul_mul_div _ c
end GlobalTheory.PZ.LTModel
