-- Prove2me | solution 1 for P2M_GlobalTheory_MultiMahler_fwdDiff_tendsto_zero__848e45b1c682
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:16:32.347509+00:00
-- url     : https://prove2.me/submissions/a51705b8-7941-49d1-a850-acb2546021ae

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_eb.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMeasureOfBoundedMoments

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter
open scoped BigOperators Topology
open GlobalTheory GlobalTheory.MultiMahler
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MultiMahler
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[q] E]
    [IsUltrametricDist E] (f : C(ℤ_[q], E)) :
    Tendsto (fun n => (fwdDiff (1 : ℤ_[q]))^[n] f 0) atTop (𝓝 0) := by
  letI : Module ℤ_[q] E := Module.compHom E (algebraMap ℤ_[q] ℚ_[q])
  haveI : IsBoundedSMul ℤ_[q] E := IsBoundedSMul.of_norm_smul_le fun r x =>
    norm_smul_le (r : ℚ_[q]) x
  exact PadicInt.fwdDiff_tendsto_zero f
end GlobalTheory.MultiMahler
