-- Prove2me | solution 1 for V7.Stage3BelowTwo.fenchel_upper
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:53:11.701503+00:00
-- url     : https://prove2.me/submissions/5ac8ff89-794d-483d-b310-062b795b4d6f

import Definitions.hex_42.hex_c2.Def_V7_Proofs_Shared
import Definitions.hex_e6.hex_1e.Def_O3_Stage2BelowGeometry
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Operator.Asymptotics
import Definitions.hex_32.hex_c5.Def_V7_Proofs_Stage3BelowTwo_Geometry
import Theorems.hex_81.hex_d4.Thm_O3_Stage2RouteB_fenchelYoung_lower
import Theorems.hex_33.hex_cb.Thm_O3_Stage2RouteB_squaredLpEnergy_eq_quadraticRegularizer
import Theorems.hex_f0.hex_45.Thm_O3_Stage2RouteB_squaredLpEnergy_scalar_mul
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_b9.hex_6c.Thm_O3_Stage2RouteD_pairing_smul_left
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


section
set_option autoImplicit true
open scoped BigOperators
namespace V7.Stage3BelowTwo
@[simp] private lemma pairingCLM_apply (g h : Point d) :
    pairingCLM g h = O3.pairing g h := by
  simp [pairingCLM, O3.pairing]
private lemma belowH_eq_scaled_energy {p : ℝ} (hp : 1 < p) (x : Point d) :
    belowH p x = (1 / (p - 1)) * O3.Stage2RouteB.squaredLpEnergy p x := by
  rw [belowH, O3.Stage2RouteB.squaredLpEnergy_eq_quadraticRegularizer
    (by linarith : 0 < p)]
  simp only [O3.quadraticRegularizer, sub_zero]
  have hne : p - 1 ≠ 0 := by linarith
  field_simp [hne]
private lemma belowHstar_eq_scaled_energy {p : ℝ} (hp : 1 < p) (s : Point d) :
    belowHstar p s = (p - 1) *
      O3.Stage2RouteB.squaredLpEnergy (conjugateExponent p) s := by
  rw [belowHstar, O3.Stage2RouteB.squaredLpEnergy_eq_quadraticRegularizer
    (lt_trans zero_lt_one (O3.one_lt_conjugateExponent hp))]
  simp only [O3.quadraticRegularizer, sub_zero]
  ring
end V7.Stage3BelowTwo
namespace V7
end V7
end

set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage3BelowTwo
namespace V7.Stage3BelowTwo
theorem _root_.solution {p : ℝ} (hp : 1 < p) (s x : Point d) :
    pairing s x - belowH p x ≤ belowHstar p s := by
  let q := conjugateExponent p
  let w : Point d := (p - 1) • s
  have hfy := O3.Stage2RouteB.fenchelYoung_lower hp w x
  have hpos : 0 < p - 1 := by linarith
  have hwenergy := O3.Stage2RouteB.squaredLpEnergy_scalar_mul
    (p := q) (a := p - 1) (lt_trans zero_lt_one (O3.one_lt_conjugateExponent hp)) s
  have hpair : O3.pairing w x = (p - 1) * O3.pairing s x := by
    exact O3.Stage2RouteD.pairing_smul_left (p - 1) s x
  change O3.pairing ((p - 1) • s) x -
      O3.Stage2RouteB.squaredLpEnergy q (fun i ↦ (p - 1) * s i) ≤
      O3.Stage2RouteB.squaredLpEnergy p x at hfy
  rw [hpair, hwenergy] at hfy
  rw [belowH_eq_scaled_energy hp, belowHstar_eq_scaled_energy hp]
  have hne : p - 1 ≠ 0 := hpos.ne'
  apply (le_of_mul_le_mul_left (a := p - 1) ?_ hpos)
  field_simp [hne]
  nlinarith
end V7.Stage3BelowTwo
