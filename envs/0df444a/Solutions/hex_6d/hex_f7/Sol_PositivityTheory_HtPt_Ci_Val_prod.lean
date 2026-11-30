-- Prove2me | solution 1 for PositivityTheory.HtPt.Ci.Val.prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:29:31.672058+00:00
-- url     : https://prove2.me/submissions/695aa407-b6c5-4b6e-ac1c-cfedd873eb7d

import Mathlib
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_75.hex_43.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_OfMem
import Theorems.hex_1a.hex_6c.Thm_PositivityTheory_HtPt_Ci_Val_one
import Theorems.hex_e8.hex_92.Thm_PositivityTheory_HtPt_Ci_Val_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ci PositivityTheory.HtPt.Ci.Val
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {R : Type} [CommRing R]
  [IsLocalRing R] {z : Spec (CommRingCat.of R) ⟶ X}
namespace PositivityTheory.HtPt.Ci.Val
theorem _root_.solution (h : genPt ξ ⤳ centre z) {ι : Type} (T : Finset ι) {a : ι → Ω} {r : ι → R}
    (ha : ∀ k, ValAt ξ z (a k) (r k)) : ValAt ξ z (∏ k ∈ T, a k) (∏ k ∈ T, r k) := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact one h
  | insert k T hk ih => rw [Finset.prod_insert hk, Finset.prod_insert hk]; exact mul (ha k) ih
end PositivityTheory.HtPt.Ci.Val
