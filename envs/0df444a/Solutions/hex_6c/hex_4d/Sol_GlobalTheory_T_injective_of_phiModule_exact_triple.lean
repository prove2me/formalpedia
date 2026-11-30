-- Prove2me | solution 1 for GlobalTheory.T.injective_of_phiModule_exact_triple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:41:32.512653+00:00
-- url     : https://prove2.me/submissions/f3799b68-48f9-483d-a9b9-00a029d07ac8

import Mathlib
import Definitions.hex_72.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveOfPhiModuleExactTriple
import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveOfPhiModuleExactTripleStatement
import Theorems.hex_0f.hex_55.Thm_GlobalTheory_BK_IsExactTriple_injective_app


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) [Fact l.Prime] (ι κ μ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] (P : PhiMod O K l e a ι) (Q : PhiMod O K l e a κ) (T : PhiMod O K l e a μ) (F : Hom P Q) (G : Hom Q T), IsExactTriple F G → Function.Injective F.app := by
  first | exact @GlobalTheory.BK.IsExactTriple.injective_app | exact GlobalTheory.BK.IsExactTriple.injective_app | (intros; apply GlobalTheory.BK.IsExactTriple.injective_app <;> assumption)
end _root_.GlobalTheory.T
