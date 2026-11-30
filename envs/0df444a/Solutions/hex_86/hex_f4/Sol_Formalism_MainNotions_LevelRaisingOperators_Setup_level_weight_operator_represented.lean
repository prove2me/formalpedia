-- Prove2me | solution 1 for Formalism.MainNotions.LevelRaisingOperators.Setup.level_weight_operator_represented
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:42:02.532375+00:00
-- url     : https://prove2.me/submissions/84e906b2-87a1-419a-9dc0-3a36d249be12

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators
import Theorems.hex_ca.hex_6b.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_of_good
import Theorems.hex_86.hex_2f.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_cast
import Theorems.hex_55.hex_21.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_const
import Theorems.hex_da.hex_a8.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_rep
import Theorems.hex_fc.hex_9b.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_rep_dWb
import Theorems.hex_55.hex_13.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_mul_GGi
import Theorems.hex_dd.hex_e1.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_multiplier_coordinate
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
open Formalism.FourierDecayAlt.R
namespace Formalism.MainNotions.LevelRaisingOperators.Setup
theorem _root_.solution (Y : ℂ) : Rep S.U (Formalism.MainNotions.S.LevR.m0 r S.T S.T' S.hs Y) (S.lev.m0 Y) := by
  have h1 : Rep S.U (dZb r - mulE S.hs) (-S.lev.nabs) :=
    ((S.rep_dWb _).sub (Rep.of_good (good_mulE S.hs_sm))).cast (by
      show S.dWb _ - fe S.U S.hs = -(-S.dWb _ + fe S.U S.hs); abel)
  exact h1.sub (((IsMul.const (Y - 1 / 2)).mul (S.multiplier_coordinate.mul S.mul_GGi)).rep
    (fun x _ => by rw [div_eq_mul_inv, mul_assoc]))
end Formalism.MainNotions.LevelRaisingOperators.Setup
