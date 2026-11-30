-- Prove2me | solution 1 for V7.belowGuardScaling
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:08:06.053269+00:00
-- url     : https://prove2.me/submissions/ff868d20-e782-47e6-8058-850048a66252

import Definitions.hex_03.hex_b3.Def_V7_Proofs_Stage3BelowTwo_Dual
import Definitions.hex_9a.hex_df.Def_V7_Proofs_Stage3BelowTwoResumeS3E_GuardScaling
import Theorems.hex_0f.hex_25.Thm_O3_Stage2RouteC_lpNorm_smul
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_b9.hex_6c.Thm_O3_Stage2RouteD_pairing_smul_left
import Theorems.hex_36.hex_3a.Thm_O3_Stage2RouteD_pairing_smul_right
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_4f.hex_c1.Thm_O3_one_lt_conjugateExponent
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open V7
namespace V7
theorem _root_.solution : BelowGuardScalingStatement := by
  intro p M D hp hM hD d oracle c x y
  dsimp
  have hdisp : c + D • x - (c + D • y) = D • (x - y) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hpairRight :
      pairing (oracle.gradient (c + D • y)) (D • (x - y)) =
        D * pairing (oracle.gradient (c + D • y)) (x - y) :=
    O3.Stage2RouteD.pairing_smul_right _ _ _
  have hpairLeft :
      pairing ((1 / (M * D)) • oracle.gradient (c + D • y)) (x - y) =
        (1 / (M * D)) * pairing (oracle.gradient (c + D • y)) (x - y) :=
    O3.Stage2RouteD.pairing_smul_left _ _ _
  have hBregman :
      FunctionBregman
          (fun z => (oracle.value (c + D • z) - oracle.value c) /
            (M * D ^ (2 : ℕ)))
          (fun z => (1 / (M * D)) • oracle.gradient (c + D • z)) x y =
        BregmanRemainder oracle (c + D • x) (c + D • y) /
          (M * D ^ (2 : ℕ)) := by
    unfold FunctionBregman BregmanRemainder
    rw [hdisp, hpairRight, hpairLeft]
    field_simp [hM.ne', hD.ne']
    ring
  have hgrad :
      (1 / (M * D)) • oracle.gradient (c + D • x) -
          (1 / (M * D)) • oracle.gradient (c + D • y) =
        (1 / (M * D)) •
          (oracle.gradient (c + D • x) - oracle.gradient (c + D • y)) := by
    exact (smul_sub (1 / (M * D)) _ _).symm
  have hq : 1 ≤ conjugateExponent p :=
    (O3.one_lt_conjugateExponent hp).le
  have hscale :
      lpNorm (conjugateExponent p)
          ((1 / (M * D)) •
            (oracle.gradient (c + D • x) - oracle.gradient (c + D • y))) =
        (1 / (M * D)) *
          lpNorm (conjugateExponent p)
            (oracle.gradient (c + D • x) - oracle.gradient (c + D • y)) := by
    change O3.lpNorm (O3.conjugateExponent p)
        ((1 / (M * D)) •
          (oracle.gradient (c + D • x) - oracle.gradient (c + D • y))) = _
    rw [O3.Stage2RouteC.lpNorm_smul hq]
    rw [abs_of_pos (one_div_pos.mpr (mul_pos hM hD))]
  refine ⟨?_, hBregman, ?_⟩
  · intro z
    rfl
  · rw [hBregman, hgrad, hscale]
    unfold CocoercivityGuard
    constructor <;> intro h
    · field_simp [hM.ne', hD.ne'] at h ⊢
      nlinarith
    · field_simp [hM.ne', hD.ne'] at h ⊢
      nlinarith
end V7
