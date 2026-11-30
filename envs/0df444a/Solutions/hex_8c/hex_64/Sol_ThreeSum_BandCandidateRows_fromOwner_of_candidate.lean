-- Prove2me | solution 1 for ThreeSum.BandCandidateRows.fromOwner_of_candidate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T10:54:39.905315+00:00
-- url     : https://prove2.me/submissions/256fd7d2-c95b-4554-8dc3-6732302a86dd

import Definitions.hex_8a.hex_8e.Def_Submission_ThreeSum_LightBandEnumeration
import Definitions.hex_c9.hex_f3.Def_Submission_ThreeSum_OutputDecodeOrder
import Definitions.hex_da.hex_9d.Def_Submission_ThreeSum_BandCandidateRows
import Theorems.hex_0e.hex_d0.Thm_ThreeSum_BandCandidateRows_lookup_result
import Theorems.hex_12.hex_8f.Thm_Light_getElem_powList
import Theorems.hex_1a.hex_92.Thm_Light_length_powList
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_17.hex_6e.Thm_ThreeSum_HashFamily_hashMap_apply
import Theorems.hex_4d.hex_f7.Thm_ThreeSum_Karatsuba_asPolynomial_coeff
import Theorems.hex_6e.hex_a8.Thm_ThreeSum_Karatsuba_asPolynomial_minus
import Theorems.hex_6f.hex_17.Thm_ThreeSum_Karatsuba_asPolynomial_negate
import Theorems.hex_01.hex_44.Thm_ThreeSum_Karatsuba_asPolynomial_plus
import Theorems.hex_23.hex_78.Thm_ThreeSum_Karatsuba_asPolynomial_shift
import Theorems.hex_40.hex_fc.Thm_ThreeSum_Karatsuba_length_minus
import Theorems.hex_d7.hex_80.Thm_ThreeSum_Karatsuba_length_negate
import Theorems.hex_ef.hex_4f.Thm_ThreeSum_Karatsuba_length_plus
import Theorems.hex_ec.hex_24.Thm_ThreeSum_Karatsuba_length_shift
import Theorems.hex_bc.hex_9d.Thm_ThreeSum_Karatsuba_minus_getD
import Theorems.hex_ee.hex_36.Thm_ThreeSum_Karatsuba_plus_getD
import Theorems.hex_3b.hex_ee.Thm_ThreeSum_LayerCounts_mem_edgeSet
import Theorems.hex_56.hex_53.Thm_ThreeSum_LayerCounts_mem_vertices
import Theorems.hex_ba.hex_e2.Thm_ThreeSum_LightKaratsuba_window_sub
import Theorems.hex_7b.hex_92.Thm_ThreeSum_SubsetAddress_isMask_zero
import Theorems.hex_3b.hex_95.Thm_ThreeSum_SubsetAddress_layerOffset_zero
import Theorems.hex_75.hex_0d.Thm_ThreeSum_SubsetAddress_natPositions_card
import Theorems.hex_28.hex_92.Thm_ThreeSum_SubsetAddress_weight_zero
attribute [local simp] Light.getElem_powList
attribute [local simp] Light.length_powList
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] ThreeSum.HashFamily.hashMap_apply
attribute [local simp] ThreeSum.Karatsuba.asPolynomial_coeff
attribute [local simp] ThreeSum.Karatsuba.asPolynomial_minus
attribute [local simp] ThreeSum.Karatsuba.asPolynomial_negate
attribute [local simp] ThreeSum.Karatsuba.asPolynomial_plus
attribute [local simp] ThreeSum.Karatsuba.asPolynomial_shift
attribute [local simp] ThreeSum.Karatsuba.length_minus
attribute [local simp] ThreeSum.Karatsuba.length_negate
attribute [local simp] ThreeSum.Karatsuba.length_plus
attribute [local simp] ThreeSum.Karatsuba.length_shift
attribute [local simp] ThreeSum.Karatsuba.minus_getD
attribute [local simp] ThreeSum.Karatsuba.plus_getD
attribute [local simp] ThreeSum.LayerCounts.mem_edgeSet
attribute [local simp] ThreeSum.LayerCounts.mem_vertices
attribute [local simp] ThreeSum.LightKaratsuba.window_sub
attribute [local simp] ThreeSum.SubsetAddress.isMask_zero
attribute [local simp] ThreeSum.SubsetAddress.layerOffset_zero
attribute [local simp] ThreeSum.SubsetAddress.natPositions_card
attribute [local simp] ThreeSum.SubsetAddress.weight_zero



set_option autoImplicit false
open ThreeSum ThreeSum.BandCandidateRows
open BandEnumeration
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
namespace ThreeSum.BandCandidateRows
theorem _root_.solution (A B C : Family) (o : Owner A B C) (t : Triple A B C)
    (hc : candidate A B C o=some t) : fromOwner A B C o=fromTriple t := by
  rcases o with ⟨j,k⟩ | ⟨i,j | k⟩
  · simp only [candidate] at hc
    cases he : A.lookup (C.lo k-B.hi j) with
    | none => simp [he] at hc
    | some a =>
      have ht : (a,j,k)=t := by simpa only [he,Option.map_some,Option.some.injEq] using hc
      subst t
      have hr := lookup_result A _ a he
      change LightBandLookup.result A.lower A.upper A.size (C.lower k-B.upper j)=a.val+1 at hr
      simp [fromOwner,bc,make,hr,fromTriple]
  · simp only [candidate] at hc
    cases he : C.lookup (A.lo i+B.lo j) with
    | none => simp [he] at hc
    | some c =>
      have ht : (i,j,c)=t := by simpa only [he,Option.map_some,Option.some.injEq] using hc
      subst t
      have hr := lookup_result C _ c he
      change LightBandLookup.result C.lower C.upper C.size (A.lower i+B.lower j)=c.val+1 at hr
      simp [fromOwner,ab,make,hr,fromTriple]
  · simp only [candidate] at hc
    cases he : B.lookup (C.lo k-A.lo i) with
    | none => simp [he] at hc
    | some b =>
      have ht : (i,b,k)=t := by simpa only [he,Option.map_some,Option.some.injEq] using hc
      subst t
      have hr := lookup_result B _ b he
      change LightBandLookup.result B.lower B.upper B.size (C.lower k-A.lower i)=b.val+1 at hr
      simp [fromOwner,ac,make,hr,fromTriple]
end ThreeSum.BandCandidateRows
