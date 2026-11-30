-- Prove2me | solution 1 for Formalism.MainNotions.LevelRaisingOperators.RulesHyp.opEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:13:48.950318+00:00
-- url     : https://prove2.me/submissions/56c83c63-35d8-4441-8129-b20497acdffd

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators
import Theorems.hex_ad.hex_3a.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_eq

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
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Base E} {r : ℕ}
open Formalism.MainNotions.LevelRaisingOperators.RulesHyp
variable {C : Ctx B r} {h : (Fin (r + 1) → ℂ) → E →L[ℂ] E} {SS : Fin B.k0 → (Fin (r + 1) → ℂ) → E →L[ℂ] E}
namespace Formalism.MainNotions.LevelRaisingOperators.RulesHyp
theorem _root_.solution (H : RulesHyp C h SS) {O O' : Op (r + 1) E} {a a' : H.setup.Rg} (h1 : Rep H.setup.U O a)
    (h2 : Rep H.setup.U O' a') (e : a = a') : C.OpEq O O' :=
  fun φ hφ _ hx => Rep.eq h1 h2 e (H.cls_sm φ hφ) hx
end Formalism.MainNotions.LevelRaisingOperators.RulesHyp
