-- Prove2me | solution 1 for Formalism.MainNotions.LevelRaisingOperators.Setup.hGfn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:14:08.728652+00:00
-- url     : https://prove2.me/submissions/df2ff09d-2008-47e9-90df-73d1b88409d4

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators
import Theorems.hex_33.hex_83.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_congr
import Theorems.hex_0f.hex_73.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_mul
import Theorems.hex_98.hex_e9.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_Gfn_eq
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
theorem _root_.solution : ContDiffOn ℝ ∞ (Gfn S.T S.T') S.U := by
  have h : ContDiffOn ℝ ∞ (fun x => (∏ a : Fin r, uk a.castSucc 0 x) * uk (Fin.last r) S.tt x) S.U :=
    (contDiffOn_prod (fun a _ => ((S.hc a.castSucc 1).mul (S.hc a.castSucc 4)).sub contDiffOn_const)).mul
      (((S.hc _ 1).mul (S.hc _ 4)).sub contDiffOn_const)
  exact h.congr (fun x _ => S.Gfn_eq x)
end Formalism.MainNotions.LevelRaisingOperators.Setup
