-- Prove2me | solution 1 for GlobalTheory.PieceCov.emb_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:20:06.165056+00:00
-- url     : https://prove2.me/submissions/51f78781-730d-4a62-ac8c-76dec2b1c5de

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
import Definitions.hex_0f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsNeZeroForallNormLeOfCovolumeLe
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_1b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HeightFlagPieceTriangularFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
noncomputable section
open GlobalTheory GlobalTheory.PieceCov
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.PieceCov
theorem _root_.solution (j : ℕ) : Function.Injective (GlobalTheory.LatFacts.emb E j) := by
  intro x y h
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  funext a
  exact w.embedding.injective (congrFun (congrFun h w) a)
end GlobalTheory.PieceCov
