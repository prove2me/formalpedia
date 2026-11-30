-- Prove2me | solution 1 for V7.Stage7StrictRandomizedExpected.success_impossible_on_bounded_affine_event
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:36:41.929038+00:00
-- url     : https://prove2.me/submissions/361468ac-e3c0-47cc-b279-bf5575bbb039

import Definitions.hex_ae.hex_9d.Def_V7_Proofs_Stage7StrictRandomizedExpected_Displacement
import Definitions.hex_e3.hex_ce.Def_V7_Proofs_Stage7StrictRandomizedExpected_Randomized
import Theorems.hex_c0.hex_a5.Thm_V7_Stage7StrictRandomizedExpected_hard_causalTrace_eq_affine_of_left
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_71.hex_81.Thm_V7_Stage6StrictDeterministic_all_queries_fail_of_left
import Theorems.hex_e6.hex_9b.Thm_V7_Stage6StrictDeterministic_finite_output_fails_of_left
import Theorems.hex_7f.hex_48.Thm_V7_Stage6StrictDeterministic_hardMinimizer_apply
import Theorems.hex_e8.hex_13.Thm_V7_Stage6StrictDeterministic_scalarPairingCLM_apply
import Theorems.hex_c3.hex_b2.Thm_V7_Stage6StrictDeterministic_traceDisplacementBound_cons
import Theorems.hex_60.hex_1b.Thm_V7_Stage6StrictDeterministic_traceDisplacementBound_nil
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage6StrictDeterministic.hardMinimizer_apply
attribute [local simp] V7.Stage6StrictDeterministic.scalarPairingCLM_apply
attribute [local simp] V7.Stage6StrictDeterministic.traceDisplacementBound_cons
attribute [local simp] V7.Stage6StrictDeterministic.traceDisplacementBound_nil



set_option autoImplicit true
open MeasureTheory
open V7 V7.Stage7StrictRandomizedExpected
open Stage6StrictDeterministic
namespace V7.Stage7StrictRandomizedExpected
theorem _root_.solution
    {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint)
    (eps H : ℝ) (heps0 : 0 < eps)
    (heps : ∀ ω, (method ω).eps = eps)
    (hx0 : ∀ ω, (method ω).x0 = x0) (N : ℕ) (ω : Ω)
    (hgood :
      (∀ obs ∈ causalTrace method x0 (strictAffineOracle eps x0) N ω,
        obs.point 0 - x0 0 < H) ∧
      (method ω).output N
        (causalTrace method x0 (strictAffineOracle eps x0) N ω) 0 - x0 0 < H) :
    ¬ StrictSuccessThrough (method ω) (hardOracle eps x0 H)
      (causalTrace method x0 (hardOracle eps x0 H) N ω) N := by
  have hcouple := hard_causalTrace_eq_affine_of_left method eps H x0 ω N hgood.1
  rw [hcouple]
  intro hsuccess
  rcases hsuccess with hquery | houtput
  · obtain ⟨obs, hobs, hsmall⟩ := hquery
    have hmem : obs ∈ causalTrace method x0 (strictAffineOracle eps x0) N ω :=
      List.mem_of_mem_take hobs
    have hfail := all_queries_fail_of_left heps0 x0
      (causalTrace_length method x0 (strictAffineOracle eps x0) N ω) hgood.1
    rw [heps ω] at hsmall
    exact (not_lt_of_ge hsmall) (hfail.2 obs hmem)
  · have hgood' :
        (method ω).output N (causalTrace method x0 (strictAffineOracle eps x0) N ω) 0 -
            (method ω).x0 0 < H := by
      simpa [hx0 ω] using hgood.2
    have hfail := finite_output_fails_of_left heps0 (heps ω)
      (causalTrace method x0 (strictAffineOracle eps x0) N ω) N hgood'
    change (method ω).eps <
      |(hardOracle eps (method ω).x0 H).gradient
        ((method ω).output N
          (causalTrace method x0 (strictAffineOracle eps x0) N ω)) 0| at hfail
    rw [hx0 ω] at hfail
    exact (not_lt_of_ge houtput) hfail
end V7.Stage7StrictRandomizedExpected
