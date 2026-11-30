-- Prove2me | solution 1 for GlobalTheory.Amp.OnePiece.continuous_mulPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:21:04.33795+00:00
-- url     : https://prove2.me/submissions/6d5aa001-f134-4eff-8c6a-16c26b07a383

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_a3.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HcTypeWIrreducibleAndSchurAverageStatement
import Definitions.hex_ea.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeOneSideUnfolding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.OnePiece
variable {k r : ℕ}
namespace GlobalTheory.Amp.OnePiece
theorem _root_.solution :
    Continuous fun p : Mt k r × Mt k r => lmulM (Matrix.of p.1) p.2 := by
  unfold lmulM
  exact continuous_fst.matrixOf.matrix_mul continuous_snd.matrixOf
end GlobalTheory.Amp.OnePiece
