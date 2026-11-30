-- Prove2me | solution 1 for Formalism.MainNotions.LevelRaisingOperators.Setup.rep_R0V
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:37:20.292705+00:00
-- url     : https://prove2.me/submissions/a92ac36e-0058-4875-b7b0-af2cb284cf60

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
import Theorems.hex_da.hex_a8.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_rep
import Theorems.hex_dc.hex_39.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_rep_ArV
import Theorems.hex_8d.hex_b1.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_rep_BrV
import Theorems.hex_10.hex_15.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_mul_Dr
import Theorems.hex_ae.hex_e1.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_mul_GG
import Theorems.hex_86.hex_f4.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_level_weight_operator_represented
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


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
open Formalism.FourierDecayAlt.R
namespace Formalism.MainNotions.LevelRaisingOperators.Setup
theorem _root_.solution (Y : ℂ) : Rep S.U (Formalism.MainNotions.S.LevR.weightedMirrorLevelOperator r S.T S.T' S.hs Y) (S.lev.R0v Y) :=
  ((S.mul_Dr.mul S.mul_GG).rep (fun _ _ => rfl)).comp (((S.level_weight_operator_represented Y).comp (S.rep_ArV Y)).add (S.rep_BrV Y))
end Formalism.MainNotions.LevelRaisingOperators.Setup
