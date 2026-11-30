-- Prove2me | solution 1 for Formalism.MainNotions.LevelRaisingOperators.stQ_cap_of_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:00:18.104047+00:00
-- url     : https://prove2.me/submissions/684c754f-7755-42fd-a138-df97bd1124a3

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators
import Theorems.hex_50.hex_0b.Thm_Formalism_QuantumDeterminants_capCentralH
import Theorems.hex_f4.hex_67.Thm_Formalism_QuantumDeterminants_capComatrix
import Theorems.hex_06.hex_03.Thm_Formalism_QuantumDeterminants_capHWH
import Theorems.hex_b6.hex_8c.Thm_Formalism_QuantumDeterminants_capLeftH
import Theorems.hex_12.hex_6e.Thm_Formalism_QuantumDeterminants_eabHGl
import Theorems.hex_76.hex_7a.Thm_Formalism_QuantumDeterminants_eabHTransport
import Theorems.hex_28.hex_ce.Thm_Formalism_QuantumDeterminants_glRelAd
import Theorems.hex_4e.hex_c7.Thm_Formalism_QuantumDeterminants_qMinorLeft


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology
open Filter
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LevelRaisingOperators
open Formalism.REAL Formalism.QuantumDeterminants
namespace Formalism.MainNotions.LevelRaisingOperators
theorem _root_.solution : Formalism.MainNotions.S.UnitaryLevelOperators.stQ_cap :=
  ⟨capCentralH, capLeftH, capHWH, capComatrix, qMinorLeft, glRelAd, eabHGl, eabHTransport⟩
end Formalism.MainNotions.LevelRaisingOperators
