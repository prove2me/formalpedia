-- Prove2me | solution 1 for Formalism.MainNotions.LevelRaisingOperators.Setup.cf_TmatV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:26:31.569129+00:00
-- url     : https://prove2.me/submissions/5077e870-0a85-453e-b60c-7f7bb950409d

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators
import Theorems.hex_4d.hex_4b.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_neg
import Theorems.hex_75.hex_07.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_zero
import Theorems.hex_19.hex_97.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_scal
import Theorems.hex_4d.hex_c9.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_neg
import Theorems.hex_e8.hex_aa.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_neg
import Theorems.hex_fb.hex_a8.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_zero
import Theorems.hex_64.hex_7d.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_scal
import Theorems.hex_8a.hex_8a.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_cf_X
import Theorems.hex_ff.hex_40.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_cf_Pb
import Theorems.hex_30.hex_e5.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sub
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero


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
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WirtingerDerivatives Formalism.MainNotions.S.LevR
open Formalism.MainNotions.LevelRaisingOperators.Setup
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (S : Setup r E)
  {f : (Fin (r + 1) → ℂ) → ℂ}
namespace Formalism.MainNotions.LevelRaisingOperators.Setup
theorem _root_.solution (hf : S.HO f) (l : Fin (r + 1)) (Y : ℂ) (a b : Fin 2) :
    CommF S.U f (TmatV (E := E) l Y a b) := by
  fin_cases a <;> fin_cases b
  · exact (CommF.scal Y).sub (S.cf_Pb hf l)
  · exact (S.cf_X l 4).neg
  · exact S.cf_X l 5
  · exact CommF.zero
end Formalism.MainNotions.LevelRaisingOperators.Setup
