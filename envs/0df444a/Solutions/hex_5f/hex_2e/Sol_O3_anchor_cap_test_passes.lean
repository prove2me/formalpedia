-- Prove2me | solution 1 for O3.anchor_cap_test_passes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:43:56.438542+00:00
-- url     : https://prove2.me/submissions/501261d8-1821-48b1-9fd9-e6c497427245

import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Theorems.hex_0f.hex_25.Thm_O3_Stage2RouteC_lpNorm_smul
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_36.hex_3a.Thm_O3_Stage2RouteD_pairing_smul_right
import Theorems.hex_3f.hex_50.Thm_O3_Stage3Anchor_anchorNormingVector_lpNorm
import Theorems.hex_7e.hex_99.Thm_O3_Stage3Anchor_pairing_anchorNormingVector
import Theorems.hex_f9.hex_5a.Thm_O3_Stage3Anchor_smooth_descent_lp
import Theorems.hex_f8.hex_95.Thm_O3_holderConjugate_conjugateExponent
import Theorems.hex_42.hex_9c.Thm_O3_lpNorm_eq_zero_iff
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
open O3
open Stage3Anchor
namespace O3
theorem _root_.solution {d : ℕ} {p : ℝ}
    (P : AdmissibleInstance d p)
    (hGpos : 0 < lpNorm (conjugateExponent p) (P.grad P.x0))
    {epoch : ℕ} (hscale : P.L ≤ anchorScale P.M0 epoch) :
    let cfg := P.anchorConfig
    let D := anchorRadius cfg.G cfg.M₀ epoch
    let y := anchorProbePoint cfg.q cfg.x₀ cfg.g₀ cfg.G cfg.M₀ epoch
    P.oracle.value y ≤ cfg.f₀ - cfg.G * D / 2 := by
  let q := conjugateExponent p
  let g := P.grad P.x0
  let G := lpNorm q g
  let M := anchorScale P.M0 epoch
  let D := G / M
  let v := anchorNormingVector q g
  let y := P.x0 - D • v
  have hM0 : 0 < P.M0 := P.secant.2.2.2
  have hM : 0 < M := mul_pos (pow_pos (by norm_num) _) hM0
  have hG : 0 < G := hGpos
  have hg : g ≠ 0 := by
    exact (lpNorm_eq_zero_iff (by
      dsimp only [q]
      exact (one_lt_conjugateExponent P.p_gt_one).trans' zero_lt_one)).not.mp hG.ne'
  have hD : 0 < D := div_pos hG hM
  have hvnorm : lpNorm p v = 1 :=
    anchorNormingVector_lpNorm P.p_gt_one g hg
  have hvpair : pairing g v = G :=
    pairing_anchorNormingVector P.p_gt_one g hg
  have hysub : y - P.x0 = (-D) • v := by
    funext i
    simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hynorm : lpNorm p (y - P.x0) = D := by
    rw [hysub, Stage2RouteC.lpNorm_smul P.p_gt_one.le, hvnorm,
      abs_of_neg (neg_neg_of_pos hD)]
    ring
  have hypair : pairing g (y - P.x0) = -G * D := by
    rw [hysub, Stage2RouteD.pairing_smul_right, hvpair]
    ring
  have hMD : M * D = G := by
    dsimp only [D]
    field_simp [hM.ne']
  have hdesc := smooth_descent_lp P.p_gt_one
    (holderConjugate_conjugateExponent P.p_gt_one)
    P.gradient_spec P.smooth P.x0 y
  change P.f y ≤ P.f P.x0 - G * D / 2
  rw [hypair, hynorm] at hdesc
  have hLM : P.L ≤ M := hscale
  nlinarith
end O3
