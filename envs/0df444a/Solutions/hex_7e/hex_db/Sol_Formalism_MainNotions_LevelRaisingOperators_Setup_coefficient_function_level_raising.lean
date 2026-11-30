-- Prove2me | solution 1 for Formalism.MainNotions.LevelRaisingOperators.Setup.coefficient_function_level_raising
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:02:34.60967+00:00
-- url     : https://prove2.me/submissions/2712d3d2-a39a-4a44-ad06-f47b04e62ce5

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators
import Theorems.hex_09.hex_11.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_add
import Theorems.hex_4d.hex_4b.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_neg
import Theorems.hex_0f.hex_73.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_mul
import Theorems.hex_4d.hex_c9.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_neg
import Theorems.hex_f5.hex_1e.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_add
import Theorems.hex_e8.hex_aa.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_neg
import Theorems.hex_c1.hex_53.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_mulE
import Theorems.hex_4a.hex_20.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_cf_wirt
import Theorems.hex_ec.hex_84.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_cf_vv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_hDrb
import Theorems.hex_d2.hex_04.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_hdivGG
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_30.hex_e5.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sub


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
theorem _root_.solution (hf : S.AH f) (Y : ℂ) : CommF S.U f (Formalism.MainNotions.S.LevR.R0 r S.T S.T' S.h Y) :=
  (CommF.mulF (S.hDrb.mul S.hGG)).comp
    (((((S.cf_wirt hf (Fin.last r)).add (CommF.mulE S.h_sm)).neg.sub
      (CommF.mulF (S.hdivGG (Y + 1 / 2) 4))).comp
        (S.cf_vv hf Y r le_rfl 0)).add (S.cf_vv hf Y r le_rfl 1))
end Formalism.MainNotions.LevelRaisingOperators.Setup
