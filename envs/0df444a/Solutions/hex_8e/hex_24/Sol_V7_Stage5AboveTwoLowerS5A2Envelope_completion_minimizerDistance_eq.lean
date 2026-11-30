-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.completion_minimizerDistance_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:46:16.896186+00:00
-- url     : https://prove2.me/submissions/ba7c54a0-da6d-4c62-beb0-42fc36a69000

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
import Theorems.hex_5e.hex_9c.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_completionQ_lpNorm
import Theorems.hex_de.hex_4c.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_completionQ_surjective
import Theorems.hex_b8.hex_6f.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_completedValue_completionQ_eq
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage5AboveTwoLower.S5AGlobalC2.assemblePiCLM_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.kernelHessian_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.pairingCLM_apply



set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution
    (data₁ data₂ : LowerObjectiveData p d T) (hp : 2 < p)
    (hassum₁ : LowerObjectiveAssumptions data₁)
    (hassum₂ : LowerObjectiveAssumptions data₂)
    (hkernelEq : data₁.kernel = data₂.kernel) :
    minimizerDistance p data₁.completedOracle data₁.x0 =
      minimizerDistance p data₂.completedOracle data₂.x0 := by
  let base₁ := data₁.toLowerCompletionData
  let base₂ := data₂.toLowerCompletionData
  have hcomp₁ := hassum₁.1
  have hcomp₂ := hassum₂.1
  rcases hcomp₁ with
    ⟨hp₁, hd₁, hT₁, hTd₁, hx0₁, hkernel₁, hDelta₁, hdelta₁,
      hchi₁, hbeta₁, hqueries₁, hsteps₁, hcompletedValue₁, hcompletedGradient₁⟩
  rcases hcomp₂ with
    ⟨hp₂, hd₂, hT₂, hTd₂, hx0₂, hkernel₂, hDelta₂, hdelta₂,
      hchi₂, hbeta₂, hqueries₂, hsteps₂, hcompletedValue₂, hcompletedGradient₂⟩
  let distinct₁ := fun t ht => (hsteps₁ t ht).1
  let distinct₂ := fun t ht => (hsteps₂ t ht).1
  let Q := completionQ base₁ base₂ distinct₁ distinct₂
  have hQvalue : ∀ x, data₂.completedOracle.value (Q x) =
      data₁.completedOracle.value x := by
    intro x
    simpa [Q, distinct₁, distinct₂, base₁, base₂] using
      completedValue_completionQ_eq data₁ data₂ hp hassum₁ hassum₂ hkernelEq x
  have hQsurj : Function.Surjective Q :=
    completionQ_surjective base₁ base₂ distinct₁ distinct₂
      (fun t ht => (hsteps₁ t ht).2.2.2.1)
      (fun t ht => (hsteps₂ t ht).2.2.2.1)
  have hQnorm : ∀ x, lpNorm p (Q x) = lpNorm p x := fun x =>
    completionQ_lpNorm base₁ base₂ distinct₁ distinct₂
      (fun t ht => (hsteps₁ t ht).2.2.2.1)
      (fun t ht => (hsteps₂ t ht).2.2.2.1) p x
  have hminiff : ∀ x, x ∈ O3.MinimizerSet data₁.completedOracle.value ↔
      Q x ∈ O3.MinimizerSet data₂.completedOracle.value := by
    intro x
    constructor
    · intro hx y
      obtain ⟨z, rfl⟩ := hQsurj y
      rw [hQvalue, hQvalue]
      exact hx z
    · intro hx z
      have hz := hx (Q z)
      rw [hQvalue, hQvalue] at hz
      exact hz
  unfold minimizerDistance O3.minimizerDistance
  rw [hx0₁, hx0₂]
  congr 1
  ext r
  constructor
  · intro hr
    rcases hr with ⟨x, hx, rfl⟩
    refine ⟨Q x, (hminiff x).1 hx, ?_⟩
    have hsubQ : Q x - (0 : Point d) = Q x := by module
    have hsubX : x - (0 : Point d) = x := by module
    change lpNorm p (Q x - (0 : Point d)) = lpNorm p (x - (0 : Point d))
    rw [hsubQ, hsubX, hQnorm]
  · intro hr
    rcases hr with ⟨y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := hQsurj y
    refine ⟨x, (hminiff x).2 hy, ?_⟩
    have hsubQ : Q x - (0 : Point d) = Q x := by module
    have hsubX : x - (0 : Point d) = x := by module
    change lpNorm p (x - (0 : Point d)) = lpNorm p (Q x - (0 : Point d))
    rw [hsubQ, hsubX, hQnorm]
end V7.Stage5AboveTwoLowerS5A2Envelope
