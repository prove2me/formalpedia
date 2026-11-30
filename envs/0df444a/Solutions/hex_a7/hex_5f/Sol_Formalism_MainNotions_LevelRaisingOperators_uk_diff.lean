-- Prove2me | solution 1 for Formalism.MainNotions.LevelRaisingOperators.uk_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:00:26.697043+00:00
-- url     : https://prove2.me/submissions/c456ff9f-9fcc-418b-9224-f918b78f2f80

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators
import Theorems.hex_0f.hex_73.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_cc.hex_77.Thm_Formalism_QuantumDeterminants_WirtingerDerivatives_coef_contDiffAt
import Theorems.hex_1b.hex_86.Thm_Formalism_QuantumDeterminants_WirtingerDerivatives_diff_of_reg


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
namespace Formalism.MainNotions.LevelRaisingOperators
theorem _root_.solution {m : ℕ} {x : Fin m → ℂ} (hx : x ∈ OmX m) (k : Fin m) (t : ℂ) : DifferentiableAt ℝ (uk k t) x :=
  ((diff_of_reg (coef_contDiffAt hx 1)).mul (diff_of_reg (coef_contDiffAt hx 4))).sub_const t
end Formalism.MainNotions.LevelRaisingOperators
