-- Prove2me | solution 1 for GlobalTheory.MomOne.FrameChange.zcHom_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:02:43.310187+00:00
-- url     : https://prove2.me/submissions/02caeb6e-7998-4237-9e4b-43cb28c80702

import Mathlib
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Definitions.hex_df.hex_78.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPadicIntFrameChangeEtaleBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.MomOne Formalism.L2.Ker.JMB
open scoped ComplexConjugate BigOperators ComplexOrder
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.FrameChange
variable {g : ℕ}
namespace GlobalTheory.MomOne.FrameChange
theorem _root_.solution (q : ℕ) [Fact q.Prime] : Function.Injective (zcHom q) :=
  (algebraMap ℚ_[q] ℂ_[q]).injective.comp Subtype.val_injective
end GlobalTheory.MomOne.FrameChange
