-- Prove2me | solution 1 for Formalism.MainNotions.LevelRaisingOperators.Setup.level_raising_represented
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:20:30.374645+00:00
-- url     : https://prove2.me/submissions/ee79914e-cd5a-4306-be71-ec7e5fa44ffc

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
import Theorems.hex_19.hex_8f.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_rep_Ar
import Theorems.hex_c0.hex_f2.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_rep_Br
import Theorems.hex_ab.hex_d0.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_mul_Drb
import Theorems.hex_ae.hex_e1.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_mul_GG
import Theorems.hex_8a.hex_b7.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_lowering_operator_represented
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
theorem _root_.solution (Y : ℂ) : Rep S.U (Formalism.MainNotions.S.LevR.R0 r S.T S.T' S.h Y) (S.lev.R0 Y) :=
  ((S.mul_Drb.mul S.mul_GG).rep (fun _ _ => rfl)).comp (((S.lowering_operator_represented Y).comp (S.rep_Ar Y)).add (S.rep_Br Y))
end Formalism.MainNotions.LevelRaisingOperators.Setup
