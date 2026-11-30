-- Prove2me | solution 1 for GlobalTheory.MomOne.ThetaDecomp.cmLatticeHermitianForm_natCast_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:03:07.223833+00:00
-- url     : https://prove2.me/submissions/9676a025-efdf-4746-8f6b-66c819d9b760

import Mathlib
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_cf.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OpUConstMul
import Definitions.hex_30.hex_21.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HeisenbergOperatorsOrthogonalFrameCoords
import Definitions.hex_03.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCmThetaEqSumProdTranslates

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne Formalism.L2.Ker.JMB
open scoped ComplexConjugate BigOperators
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ThetaDecomp
namespace GlobalTheory.MomOne.ThetaDecomp
theorem _root_.solution (d n : ℕ) (z w : ℂ) : h1 d z ((n : ℂ) * w) = n * h1 d z w := by
  simp only [h1, map_mul, map_natCast]; ring
end GlobalTheory.MomOne.ThetaDecomp
