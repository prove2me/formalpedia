-- Prove2me | solution 2 for GlobalTheory.StdReps.abv_le_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:44:20.13349+00:00
-- url     : https://prove2.me/submissions/221fb3eb-52cf-4c8e-b87f-969d7ec00502

import Mathlib
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StrongApproximationUnitaryCongruence
import Definitions.hex_d6.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardDeterminantUnit
import Definitions.hex_5f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryCarries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.StdReps
open Formalism.L2.Col Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace GlobalTheory.StdReps
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (a : E) : abv P a ≤ 1 ↔ P.valuation E a ≤ 1 := by
  rw [abv, NumberField.HeightOneSpectrum.adicAbv_def]
  rw [← WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal P)]
  exact_mod_cast Iff.rfl
end GlobalTheory.StdReps
