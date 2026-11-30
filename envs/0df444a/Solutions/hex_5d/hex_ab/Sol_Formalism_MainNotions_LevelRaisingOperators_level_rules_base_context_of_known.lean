-- Prove2me | solution 1 for Formalism.MainNotions.LevelRaisingOperators.level_rules_base_context_of_known
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:57:02.187016+00:00
-- url     : https://prove2.me/submissions/8a8a92e3-8c86-4605-b070-894b3efbce43

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators
import Theorems.hex_54.hex_ba.Thm_Formalism_MainNotions_LevelRaisingOperators_stRules_of_core
import Theorems.hex_58.hex_ce.Thm_Formalism_MainNotions_LevelRaisingOperators_RulesOpen_hyp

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
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WirtingerDerivatives Formalism.MainNotions.S.LevR Formalism.MainNotions.S.TopsChoicePartA
namespace Formalism.MainNotions.LevelRaisingOperators
theorem _root_.solution (Lt : Lev) (u u' : Fin (Lt.k0 + 1) → ℝ) (I : Set ℝ) (hr : Lt.r + 0 = Lt.r)
    (R : ℂ → Matrix (Fin 2) (Fin 2) (Lt.down Lt.r 0 hr).POp) (h : (Fin 1 → ℂ) → Lt.Hom →L[ℂ] Lt.Hom)
    (SS : Fin Lt.k0 → (Fin 1 → ℂ) → Lt.Hom →L[ℂ] Lt.Hom) (hS : Lt.Std) (K : RulesOpen Lt h SS) :
    Formalism.MainNotions.S.UnitaryLevelOperators.stRules (ctx0 Lt u u' I hr R) (pullZ h) (fun l => pullZ (SS l)) :=
  stRules_of_core _ _ _ (K.hyp hS u u' I hr R)
end Formalism.MainNotions.LevelRaisingOperators
