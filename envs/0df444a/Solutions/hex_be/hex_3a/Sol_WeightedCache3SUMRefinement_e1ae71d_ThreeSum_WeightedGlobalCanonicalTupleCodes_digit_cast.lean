-- Prove2me | solution 1 for WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalCanonicalTupleCodes.digit_cast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T10:39:39.1822+00:00
-- url     : https://prove2.me/submissions/68cecf64-b067-436f-bb2a-67c942fd7152

import Definitions.hex_5c.hex_72.Def_Submission_ThreeSum_TernaryBankEnumeration
import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_e4.hex_7c.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryTupleWantedLookup
import Definitions.hex_5c.hex_21.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryCanonicalTupleCodes
import Theorems.hex_cd.hex_0f.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalNativeTupleWitness_positional_cast_digits
import Theorems.hex_57.hex_49.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalNativeTupleWitness_positional_map


set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalCanonicalTupleCodes
open TernaryJointType
set_option maxHeartbeats 2000000
namespace WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalCanonicalTupleCodes
theorem _root_.solution (R : ℕ) {A : Type*} (raw : A→ℕ) (xs : List A) :
    Radix.positionalHash (R : ℤ) (fun a => (raw a : ℤ)) xs=
      ((Nat.ofDigits R (xs.map raw) : ℕ) : ℤ) := by
  calc
    _ = Radix.positionalHash (R : ℤ) (fun a : ℕ => (a : ℤ)) (xs.map raw) :=
      WeightedGlobalNativeTupleWitness.positional_map (R : ℤ) raw (fun a : ℕ => (a : ℤ)) xs
    _ = _ := WeightedGlobalNativeTupleWitness.positional_cast_digits R (xs.map raw)
end WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalCanonicalTupleCodes
