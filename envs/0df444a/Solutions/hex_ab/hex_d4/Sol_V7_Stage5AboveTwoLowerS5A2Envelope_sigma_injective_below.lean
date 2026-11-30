-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.sigma_injective_below
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:02:22.571965+00:00
-- url     : https://prove2.me/submissions/63e8dbb5-4654-4c26-a081-cfca48eaae03

import Definitions.hex_74.hex_c0.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ExactPairCompletion
import Definitions.hex_e0.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLowerResume
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution (data : LowerCompletionData p d T)
    (hsteps : ∀ t < T, ∀ s < t, data.sigma s ≠ data.sigma t) :
    Set.InjOn data.sigma {i | i < T} := by
  intro i hi j hj hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hijNat | hjiNat
  · exact (hsteps j hj i hijNat) hij
  · exact (hsteps i hi j hjiNat) hij.symm
end V7.Stage5AboveTwoLowerS5A2Envelope
