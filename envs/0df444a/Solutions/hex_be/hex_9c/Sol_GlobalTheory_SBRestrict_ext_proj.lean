-- Prove2me | solution 1 for GlobalTheory.SBRestrict.ext_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:46:06.240727+00:00
-- url     : https://prove2.me/submissions/55371b2f-7a44-4c66-84a6-0f65e1892b14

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
theorem _root_.solution (I : Set (Y × Y')) (t : Matrix Y Y' k) (ht : ∀ r q, (r, q) ∈ I → t r q = 0) :
    ext I (proj I t) = t := by
  funext r q
  by_cases h : (r, q) ∈ I
  · simp [ext, h, ht r q h]
  · simp [ext, proj, h]
end GlobalTheory.SBRestrict
