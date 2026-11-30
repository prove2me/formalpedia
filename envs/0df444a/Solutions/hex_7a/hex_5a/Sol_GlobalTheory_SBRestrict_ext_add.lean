-- Prove2me | solution 1 for GlobalTheory.SBRestrict.ext_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:46:00.209243+00:00
-- url     : https://prove2.me/submissions/0dcfde77-3e1b-4038-85b6-f87420577067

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
theorem _root_.solution (I : Set (Y × Y')) (s x : Matrix {p : Y × Y' // p ∉ I} Unit k) :
    ext I (s + x) = ext I s + ext I x := by
  funext r q
  by_cases h : (r, q) ∈ I <;> simp [ext, h]
end GlobalTheory.SBRestrict
