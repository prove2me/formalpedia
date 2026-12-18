-- Prove2me | solution 1 for Formalism.MainNotions.Pk.one_le_Xpp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:28:25.225005+00:00
-- url     : https://prove2.me/submissions/fd83e81c-8f05-40eb-9e62-0bb4cc04d89a

import Definitions.hex_d0.hex_35.Def_Formalism_SharpRestriction_SmoothDesignExistence_ProvedFamilyStatementClosed
import Definitions.hex_f4.hex_91.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers
import Definitions.hex_f6.hex_f0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSab
import Definitions.hex_4a.hex_18.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitAdmissibleOfSplitBound
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_56.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_JointsTw
import Definitions.hex_12.hex_42.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_GenericFramesLetters
import Definitions.hex_13.hex_b7.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_UniformBoundAllData
import Definitions.hex_4c.hex_91.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LogbAddOneNonneg
import Definitions.hex_9e.hex_0b.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LocalBoundElevenComparison
import Definitions.hex_92.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_OrbitEntryBounds
import Definitions.hex_44.hex_d3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SzConstantTerm
import Definitions.hex_01.hex_89.Def_Formalism_PeriodIntegrals_SzCt
import Definitions.hex_45.hex_f2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SzEatI
import Definitions.hex_8a.hex_47.Def_Formalism_PeriodIntegrals_SzEatI
import Definitions.hex_5a.hex_e9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PrimeLogOverP
import Definitions.hex_21.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_SixteenLeMulOfStdOfHypOfHyp0
import Definitions.hex_5d.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLm
import Definitions.hex_e1.hex_0d.Def_Formalism_SharpRestriction_SmoothDesignExistence_SumOverPrimesHypotheses
import Theorems.hex_81.hex_b1.Thm_Formalism_MainNotions_S_Inh_tau_index_set_nonempty
import Theorems.hex_a9.hex_8b.Thm_Formalism_MainNotions_S_wj_ge
import Theorems.hex_64.hex_0c.Thm_P2M_Formalism_MainNotions_S_w___pos_6246db8a0cab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pk
open Formalism.BasicNotions
open Formalism.MainNotions.G
namespace Formalism.MainNotions.Pk
theorem _root_.solution {D : D7} (L : SizeData₂ D) (h : SizesAt L) (hm : 1 ≤ D.R.m) : 1 ≤ L.sc.X'' D.R.n := by
  obtain ⟨τ⟩ := S.Inh.tau_index_set_nonempty D
  have hX : SizeXpp L := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hw : L.sc.w'' D.R.n ≤ wj D 1 τ := S.wj_ge L τ 1 le_rfl hm
  have hpos : 0 < wj D 1 τ := lt_of_lt_of_le (S.w''_pos L) hw
  have hr := hX 1 τ 1 τ le_rfl hm le_rfl hm
  nlinarith
end Formalism.MainNotions.Pk
