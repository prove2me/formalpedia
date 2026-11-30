-- Prove2me | solution 1 for CollatzEndpointTransport.FixedTotal.fixedReverseMajorantAverage_le_fixedSize
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T09:47:42.33796+00:00
-- url     : https://prove2.me/submissions/f551ea26-68a3-4d45-892d-fa0e17161c22

import Definitions.hex_85.hex_79.Def_CollatzEndpointTransport_Linear_FixedSizeSeparatorReverse
import Definitions.hex_67.hex_4d.Def_CollatzEndpointTransport_Linear_FixedSizeCentralRenyiMoment
import Theorems.hex_6f.hex_23.Thm_CollatzEndpointTransport_FixedTotal_card_fixedSet
import Theorems.hex_a3.hex_dd.Thm_CollatzEndpointTransport_FixedTotal_fixedReverseNonterminalSum_div_card_le_fixedSize
import Theorems.hex_0e.hex_20.Thm_CollatzEndpointTransport_FixedTotal_increaseFirst_blocks
import Theorems.hex_8d.hex_4f.Thm_CollatzEndpointTransport_FixedTotal_increaseFirst_length
import Theorems.hex_5c.hex_64.Thm_CollatzEndpointTransport_FixedTotal_normalizedReverseLift_nil
import Theorems.hex_b0.hex_4b.Thm_CollatzEndpointTransport_FixedTotal_prependOne_blocks
import Theorems.hex_97.hex_a5.Thm_CollatzEndpointTransport_FixedTotal_prependOne_length
import Theorems.hex_fc.hex_23.Thm_CollatzEndpointTransport_FixedTotal_realReverseMajorant_le_nonterminal_add_two
import Theorems.hex_b6.hex_ca.Thm_CollatzEndpointTransport_FixedTotal_reverseLiftNumerator_cons
import Theorems.hex_43.hex_e5.Thm_CollatzEndpointTransport_FixedTotal_reverseLiftNumerator_nil
import Theorems.hex_84.hex_d8.Thm_CollatzEndpointTransport_FixedTotal_reverseMomentMajorant_cons
import Theorems.hex_aa.hex_d8.Thm_CollatzEndpointTransport_FixedTotal_reverseMomentMajorant_nil
import Theorems.hex_a4.hex_f3.Thm_CollatzEndpointTransport_FixedTotal_syracuseNumeratorList_cons
import Theorems.hex_e4.hex_d7.Thm_CollatzEndpointTransport_FixedTotal_syracuseNumeratorList_nil
import Theorems.hex_31.hex_71.Thm_CollatzEndpointTransport_FixedTotal_syracuseNumerator_prependOne
attribute [local simp] CollatzEndpointTransport.FixedTotal.increaseFirst_blocks
attribute [local simp] CollatzEndpointTransport.FixedTotal.increaseFirst_length
attribute [local simp] CollatzEndpointTransport.FixedTotal.normalizedReverseLift_nil
attribute [local simp] CollatzEndpointTransport.FixedTotal.prependOne_blocks
attribute [local simp] CollatzEndpointTransport.FixedTotal.prependOne_length
attribute [local simp] CollatzEndpointTransport.FixedTotal.reverseLiftNumerator_cons
attribute [local simp] CollatzEndpointTransport.FixedTotal.reverseLiftNumerator_nil
attribute [local simp] CollatzEndpointTransport.FixedTotal.reverseMomentMajorant_cons
attribute [local simp] CollatzEndpointTransport.FixedTotal.reverseMomentMajorant_nil
attribute [local simp] CollatzEndpointTransport.FixedTotal.syracuseNumeratorList_cons
attribute [local simp] CollatzEndpointTransport.FixedTotal.syracuseNumeratorList_nil
attribute [local simp] CollatzEndpointTransport.FixedTotal.syracuseNumerator_prependOne



set_option autoImplicit false
open CollatzEndpointTransport
open CollatzEndpointTransport.FixedTotal
open Nat Finset
open scoped Real
noncomputable section
namespace CollatzEndpointTransport.FixedTotal
theorem _root_.solution
    {N s : ℕ} {theta : ℝ}
    (htheta : 0 < theta)
    (hN : 2 < N) (hs1 : 1 < s) (hsN : s < N)
    (hpiAlpha :
      centralSeparatorProportion N s < centralRenyiAlpha theta)
    (hcontract : 3 ^ s ≤ 2 ^ N) :
    fixedReverseMajorantAverage N s theta ≤
      centralSeparatorProportion N s /
        ((2 : ℝ) ^ theta - 1 -
          centralSeparatorProportion N s * ((3 : ℝ) ^ theta - 1)) + 2 := by
  have hcard : 0 < ((fixedSet N s).card : ℝ) := by
    rw [card_fixedSet N s (by omega) (by omega)]
    exact_mod_cast Nat.choose_pos (by omega : s - 1 ≤ N - 1)
  have hpoint :
      (∑ c ∈ fixedSet N s, realReverseMajorant theta c) ≤
        fixedReverseNonterminalSum N s theta +
          2 * ((fixedSet N s).card : ℝ) := by
    calc
      (∑ c ∈ fixedSet N s, realReverseMajorant theta c) ≤
          ∑ c ∈ fixedSet N s,
            ((∑ r ∈ Ico 1 s, realReverseMomentTerm theta c r) + 2) := by
        apply sum_le_sum
        intro c hc
        exact realReverseMajorant_le_nonterminal_add_two
          htheta.le (by omega) hcontract c hc
      _ = fixedReverseNonterminalSum N s theta +
          2 * ((fixedSet N s).card : ℝ) := by
        simp only [sum_add_distrib, sum_const, card_attach, nsmul_eq_mul]
        unfold fixedReverseNonterminalSum fixedReverseTermSum
        rw [Finset.sum_comm]
        ring
  unfold fixedReverseMajorantAverage
  calc
    (∑ c ∈ fixedSet N s, realReverseMajorant theta c) /
          ((fixedSet N s).card : ℝ) ≤
        (fixedReverseNonterminalSum N s theta +
          2 * ((fixedSet N s).card : ℝ)) /
            ((fixedSet N s).card : ℝ) :=
      div_le_div_of_nonneg_right hpoint hcard.le
    _ = fixedReverseNonterminalSum N s theta /
          ((fixedSet N s).card : ℝ) + 2 := by
      field_simp
    _ ≤ centralSeparatorProportion N s /
          ((2 : ℝ) ^ theta - 1 -
            centralSeparatorProportion N s * ((3 : ℝ) ^ theta - 1)) + 2 := by
      linarith [fixedReverseNonterminalSum_div_card_le_fixedSize
        htheta hN hs1 hsN hpiAlpha]
end CollatzEndpointTransport.FixedTotal
