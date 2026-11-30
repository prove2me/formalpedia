-- Prove2me | solution 1 for CollatzEndpointTransport.FixedTotal.subsetMomentExpansion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T08:50:13.950853+00:00
-- url     : https://prove2.me/submissions/e085d99b-9797-4acc-91a1-78c341c9d2c2

import Definitions.hex_9e.hex_ba.Def_CollatzEndpointTransport_Linear_CentralRenyiCore
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.BigOperators
import Definitions.hex_84.hex_61.Def_CollatzEndpointTransport_Linear_FixedSizeSeparatorMoment
import Theorems.hex_eb.hex_53.Thm_CollatzEndpointTransport_FixedTotal_sum_powerset_pow_card
import Theorems.hex_0e.hex_20.Thm_CollatzEndpointTransport_FixedTotal_increaseFirst_blocks
import Theorems.hex_8d.hex_4f.Thm_CollatzEndpointTransport_FixedTotal_increaseFirst_length
import Theorems.hex_b0.hex_4b.Thm_CollatzEndpointTransport_FixedTotal_prependOne_blocks
import Theorems.hex_97.hex_a5.Thm_CollatzEndpointTransport_FixedTotal_prependOne_length
import Theorems.hex_a4.hex_f3.Thm_CollatzEndpointTransport_FixedTotal_syracuseNumeratorList_cons
import Theorems.hex_e4.hex_d7.Thm_CollatzEndpointTransport_FixedTotal_syracuseNumeratorList_nil
import Theorems.hex_31.hex_71.Thm_CollatzEndpointTransport_FixedTotal_syracuseNumerator_prependOne
attribute [local simp] CollatzEndpointTransport.FixedTotal.increaseFirst_blocks
attribute [local simp] CollatzEndpointTransport.FixedTotal.increaseFirst_length
attribute [local simp] CollatzEndpointTransport.FixedTotal.prependOne_blocks
attribute [local simp] CollatzEndpointTransport.FixedTotal.prependOne_length
attribute [local simp] CollatzEndpointTransport.FixedTotal.syracuseNumeratorList_cons
attribute [local simp] CollatzEndpointTransport.FixedTotal.syracuseNumeratorList_nil
attribute [local simp] CollatzEndpointTransport.FixedTotal.syracuseNumerator_prependOne



set_option autoImplicit false
open CollatzEndpointTransport
open CollatzEndpointTransport.FixedTotal
open Nat Finset
open scoped Real
noncomputable section
variable {α : Type*} [DecidableEq α]
namespace CollatzEndpointTransport.FixedTotal
theorem _root_.solution
    (U S : Finset α) (t : ℝ) :
    (1 + t) ^ (U ∩ S).card =
      ∑ J ∈ U.powerset, if J ⊆ S then t ^ J.card else 0 := by
  classical
  rw [← sum_powerset_pow_card (U ∩ S) t]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext J
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro h
      exact ⟨fun x hx => (Finset.mem_inter.mp (h hx)).1,
        fun x hx => (Finset.mem_inter.mp (h hx)).2⟩
    · rintro ⟨hJU, hJS⟩
      exact fun x hx => Finset.mem_inter.mpr ⟨hJU hx, hJS hx⟩
  · intro J hJ
    rfl
end CollatzEndpointTransport.FixedTotal
