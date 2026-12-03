-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_UnitaryCovolumeLowerBound_neg_log_le_4c1525a078b0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T00:45:38.752895+00:00
-- url     : https://prove2.me/submissions/db58d1ea-9f10-4686-9eff-f538827d2223

import Mathlib
import Definitions.hex_3c.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ImportsBis
import Definitions.hex_e0.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ImportsFurther
import Definitions.hex_bf.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ImportsMore
import Definitions.hex_32.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ImportsTer
import Definitions.hex_47.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ULogBound
import Definitions.hex_81.hex_ce.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_UnitaryCovolumeLowerBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
namespace GroundTheory.Heights₂.Heights.NineStatements
namespace UnitaryCovolumeLowerBound
theorem _root_.solution {f ρ j' : ℕ} {lam rd nz c : ℝ} (hlam : 0 < lam) (hrd : 1 ≤ rd) (hρ : 1 ≤ ρ)
    (hρj : ρ ≤ j') (hc : c = nz * rd ^ (f * ρ)) (hmin : (lam / Real.sqrt (2 * f * ρ)) ^ (2 * f * ρ) ≤ c) :
    -Real.log nz ≤ (f * j' : ℝ) * (2 * Real.posLog (1 / lam) + Real.log (2 * f * j' * rd)) := by
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · simp only [mul_zero, zero_mul, pow_zero, mul_one, Nat.cast_zero] at hmin hc ⊢
    subst hc
    linarith [Real.log_nonneg hmin]
  have hF : (0 : ℝ) < f := by exact_mod_cast hf
  have hR : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hJ : (ρ : ℝ) ≤ j' := by exact_mod_cast hρj
  have hrd0 : 0 < rd := by linarith
  have hm : (0 : ℝ) < 2 * f * ρ := by positivity
  have hA : 0 < (lam / Real.sqrt (2 * f * ρ)) ^ (2 * f * ρ) := by positivity
  have hpow : 0 < rd ^ (f * ρ) := by positivity
  have hnz : 0 < nz := by
    by_contra hn
    push Not at hn
    have := mul_le_mul_of_nonneg_right hn hpow.le
    rw [zero_mul, ← hc] at this
    linarith
  have hlog := Real.log_le_log hA (hmin.trans_eq hc)
  rw [Real.log_pow, Real.log_div hlam.ne' (Real.sqrt_pos.2 hm).ne', Real.log_sqrt hm.le,
    Real.log_mul hnz.ne' hpow.ne', Real.log_pow] at hlog
  push_cast at hlog
  have h1 : -Real.log lam ≤ Real.posLog (1 / lam) := by
    have : Real.posLog (1 / lam) = max 0 (Real.log (1 / lam)) := rfl
    rw [this, one_div, Real.log_inv]
    exact le_max_right _ _
  have h2 : Real.log (2 * f * ρ) + Real.log rd ≤ Real.log (2 * f * j' * rd) := by
    rw [← Real.log_mul hm.ne' hrd0.ne']
    refine Real.log_le_log (by positivity) ?_
    gcongr
  have h3 : 0 ≤ 2 * Real.posLog (1 / lam) + Real.log (2 * f * j' * rd) := by
    have hJ1 : (1 : ℝ) ≤ j' := by linarith [(by exact_mod_cast hρ : (1 : ℝ) ≤ ρ)]
    have hF1 : (1 : ℝ) ≤ f := by exact_mod_cast hf
    have h4 : (1 : ℝ) ≤ 2 * f * j' := by
      have := one_le_mul_of_one_le_of_one_le hF1 hJ1
      linarith
    have : (1 : ℝ) ≤ 2 * f * j' * rd := one_le_mul_of_one_le_of_one_le h4 hrd
    linarith [Real.posLog_nonneg (x := 1 / lam), Real.log_nonneg this]
  have e1 : -Real.log nz ≤ f * ρ * (2 * -Real.log lam + (Real.log (2 * f * ρ) + Real.log rd)) := by
    linear_combination hlog
  have e2 : (f : ℝ) * ρ * (2 * -Real.log lam + (Real.log (2 * f * ρ) + Real.log rd)) ≤
      f * ρ * (2 * Real.posLog (1 / lam) + Real.log (2 * f * j' * rd)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e3 : (f : ℝ) * ρ * (2 * Real.posLog (1 / lam) + Real.log (2 * f * j' * rd)) ≤
      f * j' * (2 * Real.posLog (1 / lam) + Real.log (2 * f * j' * rd)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ hF.le) h3
  linarith
end UnitaryCovolumeLowerBound
end GroundTheory.Heights₂.Heights.NineStatements
