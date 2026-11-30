-- Prove2me | solution 1 for GlobalTheory.SBRestrict.ext_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:46:02.775915+00:00
-- url     : https://prove2.me/submissions/eee6644c-5972-4fda-bbe9-a047cb6cbc2a

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_b2.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSubmoduleSupportClosed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix Topology
noncomputable section
open GlobalTheory GlobalTheory.SBRestrict
variable {k : Type} [Field k] {Y Y' : Type}
namespace GlobalTheory.SBRestrict
theorem _root_.solution (I : Set (Y × Y')) (s : Matrix {p : Y × Y' // p ∉ I} Unit k) :
    ∀ r q, (r, q) ∈ I → ext I s r q = 0 := fun r q h => by simp [ext, h]
end GlobalTheory.SBRestrict
