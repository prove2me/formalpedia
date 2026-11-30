-- Prove2me | solution 1 for CollatzEndpointTransport.FixedTotal.admissible_cohort_sum_div_pow_le_sharp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T09:53:51.854663+00:00
-- url     : https://prove2.me/submissions/15eb32bd-56f9-4314-9ab5-2821a2698b9b

import Definitions.hex_13.hex_89.Def_CollatzEndpointTransport_Linear_CentralRenyiPullback
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Definitions.hex_e1.hex_c8.Def_CollatzEndpointTransport_Linear_SharpCentralRenyiPullback
import Theorems.hex_5b.hex_31.Thm_CollatzEndpointTransport_FixedTotal_shell_admissible_fixed_total_aggregate_le_sharp
import Theorems.hex_ea.hex_c7.Thm_CollatzEndpointTransport_FixedTotal_centralMomentConstant_pos
import Theorems.hex_05.hex_2d.Thm_CollatzEndpointTransport_FixedTotal_encodeBlocks_cons
import Theorems.hex_29.hex_c0.Thm_CollatzEndpointTransport_FixedTotal_encodeBlocks_nil
import Theorems.hex_0e.hex_20.Thm_CollatzEndpointTransport_FixedTotal_increaseFirst_blocks
import Theorems.hex_8d.hex_4f.Thm_CollatzEndpointTransport_FixedTotal_increaseFirst_length
import Theorems.hex_3c.hex_df.Thm_CollatzEndpointTransport_FixedTotal_mem_centralSourceSet_inl
import Theorems.hex_1a.hex_49.Thm_CollatzEndpointTransport_FixedTotal_mem_centralSourceSet_inr
import Theorems.hex_b1.hex_c5.Thm_CollatzEndpointTransport_FixedTotal_mem_sourceLateFirstOdd_inl
import Theorems.hex_16.hex_57.Thm_CollatzEndpointTransport_FixedTotal_mem_sourceLateFirstOdd_inr
import Theorems.hex_5c.hex_64.Thm_CollatzEndpointTransport_FixedTotal_normalizedReverseLift_nil
import Theorems.hex_b0.hex_4b.Thm_CollatzEndpointTransport_FixedTotal_prependOne_blocks
import Theorems.hex_97.hex_a5.Thm_CollatzEndpointTransport_FixedTotal_prependOne_length
import Theorems.hex_b6.hex_ca.Thm_CollatzEndpointTransport_FixedTotal_reverseLiftNumerator_cons
import Theorems.hex_43.hex_e5.Thm_CollatzEndpointTransport_FixedTotal_reverseLiftNumerator_nil
import Theorems.hex_84.hex_d8.Thm_CollatzEndpointTransport_FixedTotal_reverseMomentMajorant_cons
import Theorems.hex_aa.hex_d8.Thm_CollatzEndpointTransport_FixedTotal_reverseMomentMajorant_nil
import Theorems.hex_a4.hex_f3.Thm_CollatzEndpointTransport_FixedTotal_syracuseNumeratorList_cons
import Theorems.hex_e4.hex_d7.Thm_CollatzEndpointTransport_FixedTotal_syracuseNumeratorList_nil
import Theorems.hex_31.hex_71.Thm_CollatzEndpointTransport_FixedTotal_syracuseNumerator_prependOne
import Theorems.hex_2c.hex_a1.Thm_CollatzEndpointTransport_FixedTotal_wordCorrectionFrom_nil
import Theorems.hex_f8.hex_11.Thm_CollatzEndpointTransport_OptimizedLinearPullback_psi_zero
import Theorems.hex_27.hex_d7.Thm_CollatzEndpointTransport_QuantitativeDensity_card_positivePrefix
import Theorems.hex_9a.hex_5b.Thm_CollatzEndpointTransport_QuantitativeDensity_mem_basePullback
import Theorems.hex_6c.hex_37.Thm_CollatzEndpointTransport_QuantitativeDensity_mem_collatzPullback
import Theorems.hex_46.hex_8d.Thm_CollatzEndpointTransport_Terras_integerCorrection_zero
attribute [local simp] CollatzEndpointTransport.FixedTotal.encodeBlocks_cons
attribute [local simp] CollatzEndpointTransport.FixedTotal.encodeBlocks_nil
attribute [local simp] CollatzEndpointTransport.FixedTotal.increaseFirst_blocks
attribute [local simp] CollatzEndpointTransport.FixedTotal.increaseFirst_length
attribute [local simp] CollatzEndpointTransport.FixedTotal.mem_centralSourceSet_inl
attribute [local simp] CollatzEndpointTransport.FixedTotal.mem_centralSourceSet_inr
attribute [local simp] CollatzEndpointTransport.FixedTotal.mem_sourceLateFirstOdd_inl
attribute [local simp] CollatzEndpointTransport.FixedTotal.mem_sourceLateFirstOdd_inr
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
attribute [local simp] CollatzEndpointTransport.FixedTotal.wordCorrectionFrom_nil
attribute [local simp] CollatzEndpointTransport.OptimizedLinearPullback.psi_zero
attribute [local simp] CollatzEndpointTransport.QuantitativeDensity.card_positivePrefix
attribute [local simp] CollatzEndpointTransport.QuantitativeDensity.mem_basePullback
attribute [local simp] CollatzEndpointTransport.QuantitativeDensity.mem_collatzPullback
attribute [local simp] CollatzEndpointTransport.Terras.integerCorrection_zero



set_option autoImplicit false
open CollatzEndpointTransport
open CollatzEndpointTransport.FixedTotal
open Nat Finset
open scoped Real
noncomputable section
namespace CollatzEndpointTransport.FixedTotal
theorem _root_.solution
    {M : ℕ} (u : Fin M) {theta eta : ℝ}
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta)
    (heta1 : eta < centralRenyiAlpha theta - 1 / 2) :
    (∑ s ∈ shellAdmissibleLengthSet M (M - (u : ℕ)) theta eta,
        ((fixedSet (M - (u : ℕ)) s).card : ℝ) *
          fixedRenyiMoment (M - (u : ℕ)) s theta) /
        (2 : ℝ) ^ M ≤
      (((2 : ℝ) ^ (u : ℕ))⁻¹ *
        (centralMomentConstant theta eta *
          (M + 1 : ℝ) ^ (1 + theta))) := by
  let N := M - (u : ℕ)
  let U := shellAdmissibleLengthSet M N theta eta
  let K := centralMomentConstant theta eta
  have huM : (u : ℕ) ≤ M := Nat.le_of_lt u.isLt
  have hNM : N + (u : ℕ) = M := Nat.sub_add_cancel huM
  have hN : 0 < N := by dsimp [N]; omega
  have hpow : (2 : ℝ) ^ M = (2 : ℝ) ^ (u : ℕ) * (2 : ℝ) ^ N := by
    rw [← pow_add, add_comm, hNM]
  have hnormalize :
      (∑ s ∈ U,
          ((fixedSet N s).card : ℝ) * fixedRenyiMoment N s theta) /
          (2 : ℝ) ^ M =
        (((2 : ℝ) ^ (u : ℕ))⁻¹ *
          (∑ s ∈ U,
            fixedSourceWeight N s * fixedRenyiMoment N s theta)) := by
    rw [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    unfold fixedSourceWeight
    rw [hpow]
    field_simp [show (2 : ℝ) ^ (u : ℕ) ≠ 0 by positivity,
      show (2 : ℝ) ^ N ≠ 0 by positivity]
  have hagg := shell_admissible_fixed_total_aggregate_le_sharp
    (M := M) (N := N) htheta0 htheta1 heta0 heta1 hN
  have hNle : (N + 1 : ℝ) ≤ (M + 1 : ℝ) := by
    exact_mod_cast Nat.add_le_add_right (Nat.sub_le M (u : ℕ)) 1
  have hK0 : 0 ≤ K := by
    dsimp [K]
    exact (centralMomentConstant_pos htheta0 htheta1 heta0 heta1).le
  have hagg' :
      ∑ s ∈ U, fixedSourceWeight N s * fixedRenyiMoment N s theta ≤
        K * (M + 1 : ℝ) ^ (1 + theta) := by
    calc
      ∑ s ∈ U, fixedSourceWeight N s * fixedRenyiMoment N s theta ≤
          K * (N + 1 : ℝ) * (M + 1 : ℝ) ^ theta := by
        simpa [U, K] using hagg
      _ ≤ K * (M + 1 : ℝ) * (M + 1 : ℝ) ^ theta := by
        gcongr
      _ = K * (M + 1 : ℝ) ^ (1 + theta) := by
        rw [Real.rpow_add (by positivity : (0 : ℝ) < M + 1), Real.rpow_one]
        ring
  rw [hnormalize]
  exact mul_le_mul_of_nonneg_left hagg' (inv_nonneg.mpr (by positivity))
end CollatzEndpointTransport.FixedTotal
