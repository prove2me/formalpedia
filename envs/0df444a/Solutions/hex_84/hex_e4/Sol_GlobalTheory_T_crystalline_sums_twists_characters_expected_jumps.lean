-- Prove2me | solution 1 for GlobalTheory.T.crystalline_sums_twists_characters_expected_jumps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:25:28.954579+00:00
-- url     : https://prove2.me/submissions/e044e48c-c87e-4a1f-9062-c7a660bb3f21

import Mathlib
import Definitions.hex_4d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineSumsTwistsCharactersExpectedJumps
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_44.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineSumsTwistsCharactersExpectedJumpsStatement
import Theorems.hex_a6.hex_e2.Thm_GlobalTheory_TopSteps_CrysRules_crysCalc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P), Nonempty (LocTied l P AI) → ∀ S : TopSit P, S.CrysCalc := by
  first | exact @GlobalTheory.TopSteps.CrysRules.crysCalc | exact GlobalTheory.TopSteps.CrysRules.crysCalc | (intros; apply GlobalTheory.TopSteps.CrysRules.crysCalc <;> assumption)
end _root_.GlobalTheory.T
