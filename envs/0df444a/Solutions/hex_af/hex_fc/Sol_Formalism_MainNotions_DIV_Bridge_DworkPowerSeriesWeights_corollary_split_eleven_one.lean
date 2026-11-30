-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights.corollary_split_eleven_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:54:21.498638+00:00
-- url     : https://prove2.me/submissions/9e64b32c-44f9-4fe3-a870-019118d52d3b

import Definitions.hex_13.hex_b7.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_UniformBoundAllData
import Definitions.hex_4c.hex_91.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LogbAddOneNonneg
import Definitions.hex_de.hex_b1.Def_Formalism_GaussJetBounds_OneLetterGaussJets_GainDominatesOddLevelSum
import Definitions.hex_9e.hex_0b.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LocalBoundElevenComparison
import Theorems.hex_f0.hex_41.Thm_Formalism_MainNotions_DIV_Bridge_DworkPowerSeriesWeights_local_bound_eleven_comparison
import Theorems.hex_bf.hex_4d.Thm_Formalism_MainNotions_DIV_Bridge_DworkPowerSeriesWeights_base_term_le_top_term
import Theorems.hex_45.hex_14.Thm_Formalism_MainNotions_DIV_Bridge_DworkPowerSeriesWeights_kval_mono
import Theorems.hex_56.hex_20.Thm_Formalism_MainNotions_DIV_Bridge_DworkPowerSeriesWeights_thmA_of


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
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.IncomingBounds Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
namespace Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
theorem _root_.solution (hB : TieB) (hB0 : KernelFromExponentialTwist) (hF : TieFrame) (L : product_zeroth_first_parts.Loc) (hL : L.AdmB) : L.Cor2 11 1 := by
  intro a ha k w E hk hw hE hD1 hD2
  have hlp := local_bound_eleven_comparison L k w E hk hw hE hD1 hD2
  refine kval_mono (thmA_of hB hB0 hF L hL a ha) ?_
  have hg := Finset.sum_le_sum (s := L.TT) fun s _ => base_term_le_top_term L s
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith
end Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
