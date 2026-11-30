-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.completedValue_completionQ_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:31:49.463688+00:00
-- url     : https://prove2.me/submissions/2d458653-5f95-474f-823e-058b0c4a5845

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
import Theorems.hex_94.hex_46.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_completionQ_signedLpSymmetry
import Theorems.hex_45.hex_31.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_completion_partialH_eq
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_f5.hex_6f.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_partialH_convex_oneLipschitz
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
    (hkernelEq : data₁.kernel = data₂.kernel) (x : Point d) :
    let base₁ := data₁.toLowerCompletionData
    let base₂ := data₂.toLowerCompletionData
    let Q := completionQ base₁ base₂
      (fun t ht => (hassum₁.1.2.2.2.2.2.2.2.2.2.2.2.1 t ht).1)
      (fun t ht => (hassum₂.1.2.2.2.2.2.2.2.2.2.2.2.1 t ht).1)
    data₂.completedOracle.value (Q x) = data₁.completedOracle.value x := by
  dsimp only
  let base₁ := data₁.toLowerCompletionData
  let base₂ := data₂.toLowerCompletionData
  rcases hassum₁.1 with
    ⟨hp₁, hd₁, hT₁, hTd₁, hx0₁, hkernel₁, hDelta₁, hdelta₁,
      hchi₁, hbeta₁, hqueries₁, hsteps₁, hcompletedValue₁, hcompletedGradient₁⟩
  rcases hassum₂.1 with
    ⟨hp₂, hd₂, hT₂, hTd₂, hx0₂, hkernel₂, hDelta₂, hdelta₂,
      hchi₂, hbeta₂, hqueries₂, hsteps₂, hcompletedValue₂, hcompletedGradient₂⟩
  have hDeltaEq : base₁.Delta = base₂.Delta := hDelta₁.trans hDelta₂.symm
  have hdeltaEq : base₁.delta = base₂.delta := by rw [hdelta₁, hdelta₂, hDeltaEq]
  have hchiEq : base₁.chi = base₂.chi := by rw [hchi₁, hchi₂, hdeltaEq]
  have hbetaEq : base₁.beta = base₂.beta := by
    rw [hbeta₁, hbeta₂, hchiEq, hkernelEq]
  have hlast : T - 1 < T := by omega
  let distinct₁ := fun t ht => (hsteps₁ t ht).1
  let distinct₂ := fun t ht => (hsteps₂ t ht).1
  let Q := completionQ base₁ base₂ distinct₁ distinct₂
  have hshort₁ : ∀ t < T,
      (∀ s < t, base₁.sigma s ≠ base₁.sigma t) ∧
      (base₁.xi t = 1 ∨ base₁.xi t = -1) ∧
      ResistingMaximumAt base₁ t ∧
      (∀ x, base₁.partialH t x =
        max (base₁.partialG t x / 2) (lpNorm p x - 3 / 2)) := by
    intro t ht
    exact ⟨(hsteps₁ t ht).1, (hsteps₁ t ht).2.2.2.1,
      (hsteps₁ t ht).2.2.2.2.2.1, (hsteps₁ t ht).2.2.2.2.2.2.1⟩
  have hshort₂ : ∀ t < T,
      (∀ s < t, base₂.sigma s ≠ base₂.sigma t) ∧
      (base₂.xi t = 1 ∨ base₂.xi t = -1) ∧
      ResistingMaximumAt base₂ t ∧
      (∀ x, base₂.partialH t x =
        max (base₂.partialG t x / 2) (lpNorm p x - 3 / 2)) := by
    intro t ht
    exact ⟨(hsteps₂ t ht).1, (hsteps₂ t ht).2.2.2.1,
      (hsteps₂ t ht).2.2.2.2.2.1, (hsteps₂ t ht).2.2.2.2.2.2.1⟩
  have hHtransform : ∀ z, base₂.partialH (T - 1) (Q z) =
      base₁.partialH (T - 1) z :=
    fun z => completion_partialH_eq base₁ base₂ hT₁ hdeltaEq hshort₁ hshort₂ z
  let shortSteps₂ : ∀ s < T,
      (base₂.xi s = 1 ∨ base₂.xi s = -1) ∧ ResistingMaximumAt base₂ s :=
    fun s hs => ⟨(hsteps₂ s hs).2.2.2.1, (hsteps₂ s hs).2.2.2.2.2.1⟩
  have hpartial₂ := partialH_convex_oneLipschitz base₂ (by linarith) hlast
    shortSteps₂ (hsteps₂ (T - 1) hlast).2.2.2.2.2.2.1
  have hsym : SignedLpSymmetry p Q Q :=
    completionQ_signedLpSymmetry base₁ base₂ distinct₁ distinct₂
      (fun t ht => (hsteps₁ t ht).2.2.2.1)
      (fun t ht => (hsteps₂ t ht).2.2.2.1)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hequiv⟩ := hkernel₂
  have heqv := hequiv base₂.chi (by rw [← hchiEq, hchi₁, hdelta₁, hDelta₁]; positivity)
    (base₂.partialH (T - 1)) Q Q hpartial₂.1 hpartial₂.2 hsym x
  have hfun : (fun z => base₂.partialH (T - 1) (Q z)) =
      base₁.partialH (T - 1) := funext hHtransform
  rw [hfun] at heqv
  rw [hcompletedValue₂, hcompletedValue₁]
  rw [← heqv, ← hkernelEq, ← hchiEq, ← hbetaEq]
end V7.Stage5AboveTwoLowerS5A2Envelope
