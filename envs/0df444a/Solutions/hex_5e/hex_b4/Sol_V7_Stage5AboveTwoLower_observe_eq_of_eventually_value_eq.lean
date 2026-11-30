-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.observe_eq_of_eventually_value_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:37:00.715012+00:00
-- url     : https://prove2.me/submissions/4ea95217-238b-48f5-8030-26dbf17c8b06

import Definitions.hex_8d.hex_89.Def_V7_LowerBoundStatements
import Definitions.hex_11.hex_12.Def_V7_Proofs_Stage5AboveTwoLower_LocalityBridge
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower
namespace V7.Stage5AboveTwoLower
theorem _root_.solution {d : ℕ} (oracle₁ oracle₂ : PairOracle d)
    (x : Point d) (hgrad₁ : O3.IsCoordinateGradient oracle₁.value oracle₁.gradient)
    (hgrad₂ : O3.IsCoordinateGradient oracle₂.value oracle₂.gradient)
    (hlocal : oracle₁.value =ᶠ[nhds x] oracle₂.value) :
    oracle₁.observe x = oracle₂.observe x := by
  classical
  have hx : oracle₁.value x = oracle₂.value x := hlocal.self_of_nhds
  have hfderiv : fderiv ℝ oracle₁.value x = fderiv ℝ oracle₂.value x :=
    hlocal.fderiv_eq
  have hgradient : oracle₁.gradient x = oracle₂.gradient x := by
    funext i
    let ei : Point d := fun j => if j = i then 1 else 0
    have happly := congrArg
      (fun L : Point d →L[ℝ] ℝ => L ei) hfderiv
    rw [(hgrad₁ x).2, (hgrad₂ x).2] at happly
    simpa [O3.pairing, ei] using happly
  simp only [O3.PairOracle.observe]
  rw [hx, hgradient]
end V7.Stage5AboveTwoLower
