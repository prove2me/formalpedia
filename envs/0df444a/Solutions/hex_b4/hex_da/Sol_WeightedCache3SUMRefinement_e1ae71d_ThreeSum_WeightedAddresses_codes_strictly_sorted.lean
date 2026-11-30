-- Prove2me | solution 1 for WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedAddresses.codes_strictly_sorted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T10:13:07.581577+00:00
-- url     : https://prove2.me/submissions/2ddeb0c7-4c2f-40dd-a23a-4fc78163f236

import Definitions.hex_54.hex_dd.Def_Submission_ThreeSum_TernaryAddresses
import Definitions.hex_19.hex_bf.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Enumeration
import Definitions.hex_3f.hex_d8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Addresses
import Theorems.hex_ca.hex_48.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedAddresses_digitCode_strict
import Theorems.hex_94.hex_07.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedAddresses_codes_length
import Theorems.hex_5f.hex_8c.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedAddresses_mem_codes_lt
import Theorems.hex_73.hex_bd.Thm_ThreeSum_TernaryAddresses_codes_length
import Theorems.hex_64.hex_23.Thm_ThreeSum_TernaryAddresses_digitCode_strict
import Theorems.hex_73.hex_be.Thm_ThreeSum_TernaryAddresses_mem_codes_lt
import Theorems.hex_40.hex_b8.Thm_ThreeSum_TernaryEnumeration_mem_digits
import Theorems.hex_25.hex_81.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedEnumeration_digitCost_one
import Theorems.hex_7b.hex_6f.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedEnumeration_digitCost_two
import Theorems.hex_64.hex_fa.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedEnumeration_digitCost_zero
import Theorems.hex_b1.hex_ee.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedEnumeration_mem_digits
attribute [local simp] ThreeSum.TernaryAddresses.codes_length
attribute [local simp] ThreeSum.TernaryEnumeration.mem_digits
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedEnumeration.digitCost_one
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedEnumeration.digitCost_two
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedEnumeration.digitCost_zero
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedEnumeration.mem_digits


attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedAddresses.codes_length

set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedAddresses
open ThreeSum.WeightedEnumeration
namespace WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedAddresses
theorem _root_.solution (n t : ℕ) : (codes n t).Pairwise (· < ·) := by
  induction n generalizing t with
  | zero => simp [codes]
  | succ n ih =>
    rw [codes, List.pairwise_flatMap]
    constructor
    · intro d hd
      rw [List.pairwise_map]
      exact (ih (t - digitCost d)).imp (fun h => Nat.add_lt_add_left h _)
    · have hdigits : (digits t).Pairwise (· < ·) :=
        List.pairwise_lt_range.filter _
      apply hdigits.imp_of_mem
      intro d e hd he hde a ha b hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      have hd3 := (mem_digits.mp hd).1
      have he3 := (mem_digits.mp he).1
      have hdc := digitCode_strict hd3 he3 hde
      have hx4 := mem_codes_lt hx
      have hp : 0 < 4 ^ n := by positivity
      nlinarith
end WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedAddresses
