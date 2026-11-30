-- Prove2me | solution 1 for GlobalTheory.TorCls.OpenP.natCast_pow_mem_intKQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:27:07.216132+00:00
-- url     : https://prove2.me/submissions/3e69edb8-c907-4537-9113-7373a7829a73

import Mathlib
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_74.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionModuleStructure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.TorCls
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.TorCls GlobalTheory.TorCls.OpenP
variable (p : ℕ) [Fact p.Prime]
namespace GlobalTheory.TorCls.OpenP
theorem _root_.solution (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (r N : ℕ) :
    (p : KQ p K r) ^ N ∈ intKQ p K r :=
  pow_mem (natCast_mem _ p) N
end GlobalTheory.TorCls.OpenP
