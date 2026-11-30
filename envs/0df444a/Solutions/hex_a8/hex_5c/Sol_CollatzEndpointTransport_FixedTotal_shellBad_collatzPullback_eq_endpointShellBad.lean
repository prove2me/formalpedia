-- Prove2me | solution 1 for CollatzEndpointTransport.FixedTotal.shellBad_collatzPullback_eq_endpointShellBad
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T09:27:46.218147+00:00
-- url     : https://prove2.me/submissions/51449e44-a244-4fe0-9966-9d818d51cae0

import Definitions.hex_d5.hex_5b.Def_CollatzEndpointTransport_Linear_FixedTotalGlobalEndpointMoment
import Definitions.hex_99.hex_51.Def_CollatzEndpointTransport_Common_AffineCorrectionDensity
import Definitions.hex_ce.hex_51.Def_CollatzEndpointTransport_Common_QuantitativePullbackDefs
import Definitions.hex_04.hex_c6.Def_CollatzEndpointTransport_Linear_FixedTotalShellCoding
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
import Theorems.hex_27.hex_d7.Thm_CollatzEndpointTransport_QuantitativeDensity_card_positivePrefix
import Theorems.hex_9a.hex_5b.Thm_CollatzEndpointTransport_QuantitativeDensity_mem_basePullback
import Theorems.hex_6c.hex_37.Thm_CollatzEndpointTransport_QuantitativeDensity_mem_collatzPullback
import Theorems.hex_46.hex_8d.Thm_CollatzEndpointTransport_Terras_integerCorrection_zero
import Theorems.hex_02.hex_aa.Thm_CollatzEndpointTransport_Terras_log_two_eq_of_mem_dyadicShell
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
attribute [local simp] CollatzEndpointTransport.QuantitativeDensity.card_positivePrefix
attribute [local simp] CollatzEndpointTransport.QuantitativeDensity.mem_basePullback
attribute [local simp] CollatzEndpointTransport.QuantitativeDensity.mem_collatzPullback
attribute [local simp] CollatzEndpointTransport.Terras.integerCorrection_zero



set_option autoImplicit false
open CollatzEndpointTransport
open CollatzEndpointTransport.FixedTotal
open Nat Finset
noncomputable section
namespace CollatzEndpointTransport.FixedTotal
theorem _root_.solution
    (S : Set ℕ) (M : ℕ) :
    QuantitativeDensity.shellBad
        (QuantitativeDensity.collatzPullback S) M =
      endpointShellBad S M := by
  classical
  ext n
  constructor
  · intro hn
    rw [QuantitativeDensity.shellBad, Finset.mem_filter] at hn
    simp only [endpointShellBad, Finset.mem_filter]
    have hlog :=
      Terras.log_two_eq_of_mem_dyadicShell hn.1
    exact
      ⟨hn.1, by
        simpa [QuantitativeDensity.collatzPullback, hlog] using hn.2⟩
  · intro hn
    simp only [endpointShellBad, Finset.mem_filter] at hn
    rw [QuantitativeDensity.shellBad, Finset.mem_filter]
    have hlog :=
      Terras.log_two_eq_of_mem_dyadicShell hn.1
    exact
      ⟨hn.1, by
        simpa [QuantitativeDensity.collatzPullback, hlog] using hn.2⟩
end CollatzEndpointTransport.FixedTotal
