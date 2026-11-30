-- Prove2me | solution 1 for V7.Stage4AboveTwoDualPhase.phaseOnePowerBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:15:36.846188+00:00
-- url     : https://prove2.me/submissions/35080051-89a1-4a14-a982-511234afcea9

import Definitions.hex_ce.hex_16.Def_V7_Proofs_Stage4AboveTwoDualPhase_DualEnergy
import Definitions.hex_c0.hex_ee.Def_V7_Proofs_Stage4AboveTwoDualPhase_PhaseBounds
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg
import Theorems.hex_da.hex_7b.Thm_V7_Stage4AboveTwo_growthConstant_pos
import Theorems.hex_b4.hex_70.Thm_V7_abovePrimalTerminalGap
import Theorems.hex_14.hex_4c.Thm_V7_aboveWeightErrorBalance

section
set_option autoImplicit true
namespace V7.Stage4AboveTwoDualPhase
private lemma aboveH_unit_le {p : ℝ} (hp : 2 < p) (z : Point d)
    (hz : lpNorm p z ≤ 1) :
    aboveH p z ≤ 1 / p := by
  have hnorm : 0 ≤ lpNorm p z := O3.lpNorm_nonneg _ _
  have hpow := Real.rpow_le_rpow hnorm hz (by linarith : 0 ≤ p)
  rw [Real.one_rpow] at hpow
  unfold aboveH
  exact mul_le_of_le_one_right (by positivity : 0 ≤ 1 / p) hpow
end V7.Stage4AboveTwoDualPhase
namespace V7
end V7
end

set_option autoImplicit true
open V7 V7.Stage4AboveTwoDualPhase
namespace V7.Stage4AboveTwoDualPhase
theorem _root_.solution (p : ℝ) (hp : 2 < p) (n : ℕ) (hn : 1 ≤ n)
    (data : AbovePrimalPhaseData p d n)
    (hass : AbovePrimalPhaseAssumptions data) (z : Point d)
    (hzstar : data.oracle.value z = data.fstar)
    (hznorm : lpNorm p z ≤ 1)
    (hu : data.u = plateauU p (1 / p) n)
    (hdw : data.dw = plateauDw p (1 / p) n) :
    data.oracle.value (data.x n) - data.fstar ≤
      aboveHp p / (n : ℝ) ^ ((p + 2) / p) := by
  have hp0 : 0 < p := by linarith
  have heta : 0 < (1 / p : ℝ) := one_div_pos.mpr hp0
  have hbal := V7.aboveWeightErrorBalance p hp n hn (1 / p) heta
  change
    aboveErrorSum p n (plateauU p (1 / p) n) (plateauDw p (1 / p) n) ≤
        (1 / p) / 2 ∧
      plateauU p (1 / p) n n =
        aboveGrowthConstant p * (1 / p) ^ aboveBudgetExponent p *
          (n : ℝ) ^ ((p + 2) / p) at hbal
  have hgap := V7.abovePrimalTerminalGap p hp d n data hass z hzstar
  rw [hu, hdw] at hgap
  have hh := aboveH_unit_le hp z hznorm
  have hnum : aboveH p z +
      aboveErrorSum p n (plateauU p (1 / p) n) (plateauDw p (1 / p) n) ≤
      3 / (2 * p) := by
    have := add_le_add hh hbal.1
    field_simp [hp0.ne'] at this ⊢
    linarith
  have hc := Stage4AboveTwo.growthConstant_pos hp
  have ha : 0 < (1 / p) ^ aboveBudgetExponent p :=
    Real.rpow_pos_of_pos heta _
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hr : 0 < (p + 2) / p := div_pos (by linarith) hp0
  have hnpow : 0 < (n : ℝ) ^ ((p + 2) / p) :=
    Real.rpow_pos_of_pos hnpos _
  have hden : 0 < plateauU p (1 / p) n n := by
    rw [hbal.2]
    positivity
  have hquot :
      (aboveH p z +
        aboveErrorSum p n (plateauU p (1 / p) n) (plateauDw p (1 / p) n)) /
          plateauU p (1 / p) n n ≤
      (3 / (2 * p)) /
        (aboveGrowthConstant p * (1 / p) ^ aboveBudgetExponent p *
          (n : ℝ) ^ ((p + 2) / p)) := by
    rw [hbal.2]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have honepow : (1 / p) ^ aboveBudgetExponent p =
      1 / p ^ aboveBudgetExponent p := by
    rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) hp0.le, Real.one_rpow]
  have hid :
      (3 / (2 * p)) /
        (aboveGrowthConstant p * (1 / p) ^ aboveBudgetExponent p *
          (n : ℝ) ^ ((p + 2) / p)) =
      aboveHp p / (n : ℝ) ^ ((p + 2) / p) := by
    rw [honepow]
    unfold aboveHp
    field_simp [hp0.ne', hc.ne',
      (Real.rpow_pos_of_pos hp0 _).ne', hnpow.ne']
  rw [hid] at hquot
  exact le_trans hgap hquot
end V7.Stage4AboveTwoDualPhase
