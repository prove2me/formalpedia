-- Prove2me | solution 1 for CollatzEndpointTransport.FixedTotal.cohortEndpoint_mapFiber_eq_numerator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T09:35:49.488018+00:00
-- url     : https://prove2.me/submissions/00a40099-61ce-4d8e-ac72-0ba95b7b9c2b

import Definitions.hex_cc.hex_12.Def_CollatzEndpointTransport_Linear_FixedTotalEndpointBridge
import Definitions.hex_02.hex_e8.Def_CollatzEndpointTransport_Linear_FixedTotalCriticalMoment
import Definitions.hex_c7.hex_04.Def_CollatzEndpointTransport_Linear_FixedTotalEndpointMoment
import Theorems.hex_6a.hex_44.Thm_CollatzEndpointTransport_FixedTotal_cohortEndpoint_eq_iff_numeratorResidue
import Theorems.hex_05.hex_2d.Thm_CollatzEndpointTransport_FixedTotal_encodeBlocks_cons
import Theorems.hex_29.hex_c0.Thm_CollatzEndpointTransport_FixedTotal_encodeBlocks_nil
import Theorems.hex_0e.hex_20.Thm_CollatzEndpointTransport_FixedTotal_increaseFirst_blocks
import Theorems.hex_8d.hex_4f.Thm_CollatzEndpointTransport_FixedTotal_increaseFirst_length
import Theorems.hex_b0.hex_4b.Thm_CollatzEndpointTransport_FixedTotal_prependOne_blocks
import Theorems.hex_97.hex_a5.Thm_CollatzEndpointTransport_FixedTotal_prependOne_length
import Theorems.hex_a4.hex_f3.Thm_CollatzEndpointTransport_FixedTotal_syracuseNumeratorList_cons
import Theorems.hex_e4.hex_d7.Thm_CollatzEndpointTransport_FixedTotal_syracuseNumeratorList_nil
import Theorems.hex_31.hex_71.Thm_CollatzEndpointTransport_FixedTotal_syracuseNumerator_prependOne
import Theorems.hex_2c.hex_a1.Thm_CollatzEndpointTransport_FixedTotal_wordCorrectionFrom_nil
import Theorems.hex_46.hex_8d.Thm_CollatzEndpointTransport_Terras_integerCorrection_zero
attribute [local simp] CollatzEndpointTransport.FixedTotal.encodeBlocks_cons
attribute [local simp] CollatzEndpointTransport.FixedTotal.encodeBlocks_nil
attribute [local simp] CollatzEndpointTransport.FixedTotal.increaseFirst_blocks
attribute [local simp] CollatzEndpointTransport.FixedTotal.increaseFirst_length
attribute [local simp] CollatzEndpointTransport.FixedTotal.prependOne_blocks
attribute [local simp] CollatzEndpointTransport.FixedTotal.prependOne_length
attribute [local simp] CollatzEndpointTransport.FixedTotal.syracuseNumeratorList_cons
attribute [local simp] CollatzEndpointTransport.FixedTotal.syracuseNumeratorList_nil
attribute [local simp] CollatzEndpointTransport.FixedTotal.syracuseNumerator_prependOne
attribute [local simp] CollatzEndpointTransport.FixedTotal.wordCorrectionFrom_nil
attribute [local simp] CollatzEndpointTransport.Terras.integerCorrection_zero



set_option autoImplicit false
open CollatzEndpointTransport
open CollatzEndpointTransport.FixedTotal
open Nat Finset
noncomputable section
attribute [local instance] CollatzEndpointTransport.FixedTotal.endpointCompositionDecidableEq
namespace CollatzEndpointTransport.FixedTotal
theorem _root_.solution
    {M s : ℕ} (u : Fin M)
    {c : Composition (M - (u : ℕ))}
    (hc : c ∈ fixedSet (M - (u : ℕ)) s) :
    mapFiber (fixedSet (M - (u : ℕ)) s)
        (cohortEndpoint u) (cohortEndpoint u c) =
      mapFiber (fixedSet (M - (u : ℕ)) s)
        (cohortNumeratorResidue (s := s))
        (cohortNumeratorResidue (s := s) c) := by
  ext d
  simp only [mapFiber, Finset.mem_filter]
  constructor
  · rintro ⟨hd, hout⟩
    exact ⟨hd, (cohortEndpoint_eq_iff_numeratorResidue u hd hc).1 hout⟩
  · rintro ⟨hd, hres⟩
    exact ⟨hd, (cohortEndpoint_eq_iff_numeratorResidue u hd hc).2 hres⟩
end CollatzEndpointTransport.FixedTotal
