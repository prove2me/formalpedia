-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.future_piece_le_at_nearby_query
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:52:51.376003+00:00
-- url     : https://prove2.me/submissions/161f2831-ee56-4bfb-95c8-675fe57a2969

import Definitions.hex_97.hex_41.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_Construction
import Definitions.hex_74.hex_c0.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ExactPairCompletion
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_92.hex_63.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_norm_apply_le_lpNorm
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
open Stage5AboveTwoLower.S5AFinalRepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution (data : LowerCompletionData p d T)
    (hp : 1 ≤ p) (hdelta : 0 < data.delta)
    (hchi : data.delta = 2 * data.chi)
    (hsteps : ∀ s < T, (∀ r < s, data.sigma r ≠ data.sigma s) ∧
      (data.sigma s).val < T ∧
      (∀ j : Fin d, j.val < T → (∀ r < s, data.sigma r ≠ j) →
        |data.queries s j| ≤ |data.queries s (data.sigma s)|) ∧
      (data.xi s = 1 ∨ data.xi s = -1) ∧
      data.xi s * data.queries s (data.sigma s) =
        |data.queries s (data.sigma s)| ∧
      ResistingMaximumAt data s ∧
      (∀ x, data.partialH s x =
        max (data.partialG s x / 2) (lpNorm p x - 3 / 2)) ∧
      (∀ x, (data.partialOracle s).value x =
        data.beta * (data.kernel.smooth data.chi (data.partialH s)).value x) ∧
      (∀ x, (data.partialOracle s).gradient x =
        data.beta • (data.kernel.smooth data.chi (data.partialH s)).gradient x))
    {t i : ℕ} (ht : t < T) (hi : i < T) (hti : t < i)
    (v : Point d) (hv : lpNorm p v ≤ data.chi) :
    data.xi i * (data.queries t + v) (data.sigma i) - (i : ℝ) * data.delta ≤
      data.xi t * (data.queries t + v) (data.sigma t) - (t : ℝ) * data.delta := by
  obtain ⟨hdistT, hvalT, hmaxT, hxiT, hsignT, -⟩ := hsteps t ht
  obtain ⟨hdistI, hvalI, -, hxiI, -, -⟩ := hsteps i hi
  have hunused : ∀ r < t, data.sigma r ≠ data.sigma i := by
    intro r hrt
    exact hdistI r (lt_trans hrt hti)
  have habsI : |data.queries t (data.sigma i)| ≤
      |data.queries t (data.sigma t)| := hmaxT (data.sigma i) hvalI hunused
  have hcoordI := norm_apply_le_lpNorm hp v (data.sigma i)
  have hcoordT := norm_apply_le_lpNorm hp v (data.sigma t)
  have hvI : data.xi i * v (data.sigma i) ≤ data.chi := by
    rcases hxiI with hxiI | hxiI <;> rw [hxiI]
    · norm_num
      exact (le_abs_self _).trans (hcoordI.trans hv)
    · norm_num
      exact (neg_le_abs _).trans (hcoordI.trans hv)
  have hvT : -data.chi ≤ data.xi t * v (data.sigma t) := by
    rcases hxiT with hxiT | hxiT <;> rw [hxiT]
    · norm_num
      linarith [neg_le_abs (v (data.sigma t)), hcoordT.trans hv]
    · norm_num
      linarith [le_abs_self (v (data.sigma t)), hcoordT.trans hv]
  have hqI : data.xi i * data.queries t (data.sigma i) ≤
      |data.queries t (data.sigma i)| := by
    rcases hxiI with hxiI | hxiI <;> rw [hxiI]
    · norm_num; exact le_abs_self _
    · norm_num; exact neg_le_abs _
  have hcast : (t : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (Nat.succ_le_iff.2 hti)
  have hoffset : (t : ℝ) * data.delta + data.delta ≤
      (i : ℝ) * data.delta := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hcast) (le_of_lt hdelta)]
  simp only [Pi.add_apply]
  nlinarith
end V7.Stage5AboveTwoLowerS5A2Envelope
