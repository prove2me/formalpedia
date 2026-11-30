-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.exists_unused_max_coordinate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:06:24.457868+00:00
-- url     : https://prove2.me/submissions/c8200144-598d-4ebb-ac66-70b8d086f9bd

import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
import Definitions.hex_d8.hex_70.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_PhysicalLower
import Theorems.hex_38.hex_7d.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_horizonCoordinates_card
import Theorems.hex_f1.hex_8b.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_mem_horizonCoordinates_iff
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
open Stage5AboveTwoLower
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {d T t : ℕ} (hTd : T ≤ d) (ht : t < T)
    (sigma : ℕ → Fin d) (q : Point d) :
    ∃ j : Fin d, j.val < T ∧ (∀ s < t, sigma s ≠ j) ∧
      ∀ k : Fin d, k.val < T → (∀ s < t, sigma s ≠ k) →
        |q k| ≤ |q j| := by
  classical
  let used : Finset (Fin d) := (Finset.range t).image sigma
  let available : Finset (Fin d) := horizonCoordinates d T hTd \ used
  have husedCard : used.card ≤ t := by
    dsimp [used]
    exact (Finset.card_image_le).trans_eq (Finset.card_range t)
  have havailable : available.Nonempty := by
    by_contra hempty
    have hsubset : horizonCoordinates d T hTd ⊆ used := by
      intro j hj
      by_contra hju
      have : j ∈ available := Finset.mem_sdiff.mpr ⟨hj, hju⟩
      exact hempty ⟨j, this⟩
    have hcard := Finset.card_le_card hsubset
    rw [horizonCoordinates_card] at hcard
    omega
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image available (fun k => |q k|) havailable
  refine ⟨j, ?_, ?_, ?_⟩
  · exact (mem_horizonCoordinates_iff hTd j).mp (Finset.mem_sdiff.mp hj).1
  · intro s hs hsEq
    have hused : j ∈ used := Finset.mem_image.mpr
      ⟨s, Finset.mem_range.mpr hs, hsEq⟩
    exact (Finset.mem_sdiff.mp hj).2 hused
  · intro k hkT hkunused
    apply hmax k
    apply Finset.mem_sdiff.mpr
    refine ⟨(mem_horizonCoordinates_iff hTd k).mpr hkT, ?_⟩
    intro hkUsed
    rcases Finset.mem_image.mp hkUsed with ⟨s, hs, hsEq⟩
    exact hkunused s (Finset.mem_range.mp hs) hsEq
end V7.Stage5AboveTwoLowerS5A2Envelope
