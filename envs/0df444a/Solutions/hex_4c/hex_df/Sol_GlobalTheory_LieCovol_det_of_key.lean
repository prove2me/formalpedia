-- Prove2me | solution 1 for GlobalTheory.LieCovol.det_of_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:18:28.52826+00:00
-- url     : https://prove2.me/submissions/8c5c2d6f-9519-4bd2-be1a-2661f0a50d47

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
import Definitions.hex_72.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentLieLatticeDomainVolumeBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV MeasureTheory
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.LieCovol
variable {K : Type} [Field K] {N : ℕ}
namespace GlobalTheory.LieCovol
theorem _root_.solution {n κ : Type} [Fintype n] [DecidableEq n] [LinearOrder κ] (M : Matrix n n K) (k : n → κ)
    (hk : Function.Injective k) (h : ∀ i j, k j < k i → M i j = 0) : M.det = ∏ i, M i i := by
  let _ : LinearOrder n := LinearOrder.lift' k hk
  convert Matrix.det_of_isUpperTriangular (M := M) (fun i j hij => h i j hij)
end GlobalTheory.LieCovol
