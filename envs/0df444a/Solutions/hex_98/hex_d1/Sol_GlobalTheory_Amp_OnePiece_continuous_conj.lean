-- Prove2me | solution 1 for GlobalTheory.Amp.OnePiece.continuous_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:58:07.477623+00:00
-- url     : https://prove2.me/submissions/71708b98-c57a-4a56-bb67-452866503107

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
theorem _root_.solution (a : Mat k r) : Continuous (conjM a : Mt k r → Mt k r) := by
  unfold conjM
  exact (continuous_const.matrix_mul continuous_id.matrixOf).matrix_mul continuous_const
end GlobalTheory.Amp.OnePiece
