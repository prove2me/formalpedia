-- Prove2me | solution 1 for GlobalTheory.SBRestrict.pair_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:38:49.490699+00:00
-- url     : https://prove2.me/submissions/2b3269f5-35ac-492d-b7d8-152887301530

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
open Classical
namespace GlobalTheory.SBRestrict
theorem _root_.solution [Fintype Y] [Fintype Y'] (I : Set (Y × Y')) (s b : Matrix {p : Y × Y' // p ∉ I} Unit k) :
    ∑ r, ∑ q, ext I s r q * ext I b r q = ∑ r, ∑ q, b r q * s r q := by
  rw [← Fintype.sum_prod_type' (f := fun r q => ext I s r q * ext I b r q),
    ← Fintype.sum_subtype_add_sum_subtype (fun p => p ∈ I)]
  have h1 : ∑ i : {x : Y × Y' // x ∈ I}, ext I s i.1.1 i.1.2 * ext I b i.1.1 i.1.2 = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [ext, i.2]
  rw [h1, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [ext, j.2, mul_comm]
end GlobalTheory.SBRestrict
