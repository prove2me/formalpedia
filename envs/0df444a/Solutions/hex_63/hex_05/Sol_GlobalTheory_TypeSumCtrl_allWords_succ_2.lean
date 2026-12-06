-- Prove2me | solution 2 for GlobalTheory.TypeSumCtrl.allWords_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:30:32.373189+00:00
-- url     : https://prove2.me/submissions/aa306fc2-8a7d-4e67-a328-72b30e1cf5fb

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_fe.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasis
import Definitions.hex_8e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
noncomputable section
open GlobalTheory GlobalTheory.TypeSumCtrl
namespace GlobalTheory.TypeSumCtrl
theorem _root_.solution {α : Type} {k : ℕ} (E : Fin k → α) (m : ℕ) :
    allWords E (m + 1) = [] :: (allWords E m).flatMap fun l => (List.ofFn E).map fun X => X :: l := rfl
end GlobalTheory.TypeSumCtrl
