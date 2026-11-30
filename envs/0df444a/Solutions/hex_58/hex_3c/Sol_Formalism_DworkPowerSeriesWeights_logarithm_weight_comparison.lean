-- Prove2me | solution 1 for Formalism.DworkPowerSeriesWeights.logarithm_weight_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T18:05:09.712513+00:00
-- url     : https://prove2.me/submissions/c1a742db-40c2-4292-8627-4dded2b0c45c

import Definitions.hex_ba.hex_d3.Def_Formalism_GaussJetBounds_GaussJetProofs_SubstitutionWeightBound
import Definitions.hex_e5.hex_9b.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_SolveV
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_85.hex_8a.Def_Formalism_IncomingBounds_FlowDegreeBounds_PadicValFactorialRatioProd
import Definitions.hex_78.hex_6d.Def_Formalism_GaussJetBounds_GaussJetProofs_LogarithmWeightComparison
import Theorems.hex_a8.hex_3c.Thm_Formalism_DworkPowerSeriesWeights_iter_letter
import Theorems.hex_4e.hex_02.Thm_Formalism_DworkPowerSeriesWeights_iter_ent
import Theorems.hex_99.hex_89.Thm_Formalism_FG_SolveVAux_low_P
import Theorems.hex_db.hex_c9.Thm_Formalism_FG_SolveVAux_low_add
import Theorems.hex_04.hex_a6.Thm_Formalism_FG_SolveVAux_low_mono
import Theorems.hex_c4.hex_56.Thm_Formalism_FG_SolveVAux_low_mul
import Theorems.hex_14.hex_21.Thm_Formalism_FG_SolveVAux_low_one_iff
import Theorems.hex_e4.hex_18.Thm_Formalism_FG_SolveVAux_low_pow
import Theorems.hex_35.hex_4e.Thm_P2M_UpperTheory_Reformulated_B_Qk29_wtGe_prod__77285e911b46


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
universe u v w
open Formalism Formalism.DworkPowerSeriesWeights
open Formalism.IncomingBounds MvPowerSeries
open Formalism.FG.SolveVAux (Low low_mono low_add low_mul low_pow low_one_iff low_P)
namespace Formalism.DworkPowerSeriesWeights
theorem _root_.solution : LogBridges.{u} := by
  intro K _ l d N0 N1
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · funext n
    simp only [letterLog, genLog, iter_letter]
  · funext n
    simp only [entLog, genLog, iter_ent]
  · funext n
    simp only [oneLog, genLog, Function.iterate_id, id]
end Formalism.DworkPowerSeriesWeights
