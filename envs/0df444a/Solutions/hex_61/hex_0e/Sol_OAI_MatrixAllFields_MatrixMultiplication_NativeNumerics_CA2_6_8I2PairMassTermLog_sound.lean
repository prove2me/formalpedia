-- Prove2me | solution 1 for OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CA2_6_8I2PairMassTermLog_sound
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-11T12:40:07.793969+00:00
-- url     : https://prove2.me/submissions/381c3971-ced7-4b98-a382-ec170ebd68b4

import Mathlib
import Definitions.hex_3d.hex_74.Def_OAIQ254M008
import Theorems.hex_8f.hex_ee.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Replay_checkLog_sound
import Theorems.hex_b5.hex_b3.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldInitialEntropyCertificate_logTwoBall_sound
import Theorems.hex_e6.hex_12.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_6_8I2PairMass_sound

section
-- module Solutions.OAIQ254_MF.MatrixFields_CapacityA_CapA2_6_8I2Pair
attribute [-instance] _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldConstructionData.tagsFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldFinalState.wordsFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldHistoryTick.tagsFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixAllFields

open scoped BigOperators Topology Polynomial

section
noncomputable section
namespace MatrixMultiplication.NativeNumerics
open AllFieldParameters AllFieldHistory AllFieldCertificates AllFieldCertificates.Replay
open AllFieldInitialEntropyCertificate AllFieldNativeCapacity
open scoped BigOperators
lemma CA2_6_8I2PairMassTermLog_sound_oai : CA2_6_8I2PairMassTermLog.Encloses (Real.log ((∑ a, CA2_6_8I2PairValue a))) := by
  exact checkLog_sound logTwoBall_sound (CA2_6_8I2PairMass_sound) (w := CA2_6_8I2PairMassTermLogWitness) (by
    simp only [checkLog, Bool.and_eq_true]
    exact ⟨by decide +kernel, by decide +kernel⟩)

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

end OAI
end

theorem solution : type_of% @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CA2_6_8I2PairMassTermLog_sound_oai := @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CA2_6_8I2PairMassTermLog_sound_oai
