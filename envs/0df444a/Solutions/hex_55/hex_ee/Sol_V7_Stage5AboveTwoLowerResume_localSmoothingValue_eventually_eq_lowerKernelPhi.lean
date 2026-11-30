-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerResume.localSmoothingValue_eventually_eq_lowerKernelPhi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:05:05.706554+00:00
-- url     : https://prove2.me/submissions/3849e375-0b0b-4a6d-9fe1-647bd01e1ee1

import Definitions.hex_dd.hex_6d.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalAttainment
import Definitions.hex_c5.hex_e7.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalLocalityClosure
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_82.hex_03.Thm_V7_Stage5AboveTwoLowerResume_exists_infimal_minimizer_lowerKernelPhi_with_margin
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_25.hex_c7.Thm_V7_Stage5AboveTwoLower_S5ARepair_eventually_lpNorm_sub_lt
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_1a.hex_86.Thm_V7_Stage5AboveTwoLower_S5ARepair_localSmoothingValue_eventually_eq_of_stable_minimizers
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
import Theorems.hex_24.hex_5c.Thm_V7_Stage5AboveTwoLower_S5ARepair_stable_minimizers_of_uniform_interior_margin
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
open V7 V7.Stage5AboveTwoLowerResume
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLowerResume
theorem _root_.solution
    (kernel : SmoothingKernelData p d) {r theta chi : ℝ}
    (hr : 2 < r) (hrp : r ≤ p) (htheta : 1 < theta)
    (hthetaUpper : theta < 5 / 4) (htr : 2 * theta < r)
    (hchi : 0 < chi) (hkernelPhi : kernel.phi = lowerKernelPhi r theta)
    (ell₁ ell₂ : Point d → ℝ)
    (hlip₁ : IsOneLipschitz p ell₁) (hlip₂ : IsOneLipschitz p ell₂)
    (x : Point d)
    (heq : ∀ u, lpNorm p u ≤ chi → ell₁ (x + u) = ell₂ (x + u)) :
    localSmoothingValue kernel chi ell₁ =ᶠ[nhds x]
      localSmoothingValue kernel chi ell₂ := by
  let eta : ℝ := chi / 4
  have hp : 1 ≤ p := by linarith
  have heta : 0 < eta := by dsimp [eta]; positivity
  have hnear : ∀ᶠ y in nhds x, lpNorm p (y - x) < eta :=
    eventually_lpNorm_sub_lt hp heta x
  have hmargin : ∀ᶠ y in nhds x, ∃ v₁ v₂ : Point d,
      IsInfimalMinimizer kernel chi ell₁ y v₁ ∧
      IsInfimalMinimizer kernel chi ell₂ y v₂ ∧
      lpNorm p v₁ ≤ chi - eta ∧ lpNorm p v₂ ≤ chi - eta := by
    filter_upwards [] with y
    obtain ⟨v₁, hv₁min, hv₁margin⟩ :=
      exists_infimal_minimizer_lowerKernelPhi_with_margin kernel hr hrp
        htheta hthetaUpper htr hchi hkernelPhi ell₁ hlip₁ y
    obtain ⟨v₂, hv₂min, hv₂margin⟩ :=
      exists_infimal_minimizer_lowerKernelPhi_with_margin kernel hr hrp
        htheta hthetaUpper htr hchi hkernelPhi ell₂ hlip₂ y
    exact ⟨v₁, v₂, hv₁min, hv₂min, hv₁margin, hv₂margin⟩
  exact localSmoothingValue_eventually_eq_of_stable_minimizers kernel heq
    (stable_minimizers_of_uniform_interior_margin kernel hp heta hnear hmargin)
end V7.Stage5AboveTwoLowerResume
