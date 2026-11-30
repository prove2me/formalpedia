-- Prove2me | solution 1 for V7.aboveLowerOutsideGradient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:04:25.484324+00:00
-- url     : https://prove2.me/submissions/26a5ded4-c412-4fe8-bf30-c72caed91b5b

import Definitions.hex_e0.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap
import Definitions.hex_fa.hex_38.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OutsideGradient
import Theorems.hex_23.hex_d4.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_shiftedLpNorm_convex_oneLipschitz
import Theorems.hex_e1.hex_71.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_partialH_eq_shiftedLpNorm_of_three_le
import Theorems.hex_6b.hex_df.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_smooth_shiftedLpNorm_gradient_dual_norm_eq_one
import Theorems.hex_97.hex_9f.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_coordinateGradient_eq_zero_of_global_minimizer
import Theorems.hex_0f.hex_25.Thm_O3_Stage2RouteC_lpNorm_smul
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_4f.hex_c1.Thm_O3_one_lt_conjugateExponent
import Theorems.hex_d7.hex_57.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_lpNorm_add_le
import Theorems.hex_f5.hex_6f.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_partialH_convex_oneLipschitz
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero



set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLowerResume
namespace V7.Stage5AboveTwoLowerS5A2Envelope
namespace _root_.V7
theorem _root_.solution : AboveLowerOutsideGradientStatement := by
  intro p hp d T data hassum
  rcases hassum with ⟨hcompletion, hobjectiveConvex, hobjectiveGradient⟩
  let base := data.toLowerCompletionData
  rcases hcompletion with
    ⟨hp', hd, hT, hTd, hx0, hkernel, hDelta, hdelta, hchi, hbeta,
      hqueries, hsteps, hcompletedValue, hcompletedGradient⟩
  have hpOne : 1 ≤ p := by linarith
  have hTreal : 0 < (T : ℝ) := by exact_mod_cast hT
  have hDeltaPos : 0 < base.Delta := by rw [hDelta]; positivity
  have hDeltaLe : base.Delta ≤ 1 := by
    rw [hDelta]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hT)
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith : 0 ≤ p))
  have hdeltaPos : 0 < base.delta := by rw [hdelta]; positivity
  have hchiPos : 0 < base.chi := by rw [hchi]; positivity
  have hchiLe : base.chi ≤ 1 := by
    rw [hchi, hdelta]
    have hTone : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have hden : 1 ≤ (2 : ℝ) * T := by nlinarith
    have hfrac : base.Delta / ((2 : ℝ) * T) ≤ base.Delta :=
      div_le_self hDeltaPos.le hden
    nlinarith
  have hbetaPos : 0 < base.beta := by
    rw [hbeta]
    exact div_pos hchiPos hkernel.1
  have hlast : T - 1 < T := by omega
  let shortSteps : ∀ s < T,
      (base.xi s = 1 ∨ base.xi s = -1) ∧ ResistingMaximumAt base s :=
    fun s hs => ⟨(hsteps s hs).2.2.2.1, (hsteps s hs).2.2.2.2.2.1⟩
  have hpartialLast := partialH_convex_oneLipschitz base hpOne hlast shortSteps
    (hsteps (T - 1) hlast).2.2.2.2.2.2.1
  have hkernelFull := hkernel
  have houtside : ∀ x, 4 ≤ lpNorm p x →
      lpNorm (conjugateExponent p)
        ((base.kernel.smooth base.chi (base.partialH (T - 1))).gradient x) = 1 ∧
      lpNorm (conjugateExponent p) (data.completedOracle.gradient x) = base.beta := by
    intro x hx
    let ell : Point d → ℝ := fun z => lpNorm p z - 3 / 2
    have hell := shiftedLpNorm_convex_oneLipschitz (d := d) hpOne (c := (3 / 2 : ℝ))
    have hnear : ∀ v, lpNorm p v ≤ base.chi →
        base.partialH (T - 1) (x + v) = ell (x + v) := by
      intro v hv
      have htri := lpNorm_add_le hpOne (x + v) (-v)
      have hsum : x + v + -v = x := by module
      rw [hsum] at htri
      change O3.lpNorm p x ≤ O3.lpNorm p (x + v) + O3.lpNorm p (-v) at htri
      rw [O3.lpNorm_neg] at htri
      have hnorm : 3 ≤ lpNorm p (x + v) := by linarith
      exact partialH_eq_shiftedLpNorm_of_three_le base hpOne hdeltaPos.le
        (fun i hi => (hsteps i (lt_of_le_of_lt hi hlast)).2.2.2.1)
        (hsteps (T - 1) hlast).2.2.2.2.2.1
        (hsteps (T - 1) hlast).2.2.2.2.2.2.1 hnorm
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsmooth, hlocal, -⟩ := hkernel
    have hobs := hlocal base.chi hchiPos (base.partialH (T - 1)) ell
      hpartialLast.1 hpartialLast.2 hell.1 hell.2 x hnear
    have hgradEq := congrArg O3.Observation.gradient hobs
    change (base.kernel.smooth base.chi (base.partialH (T - 1))).gradient x =
      (base.kernel.smooth base.chi ell).gradient x at hgradEq
    have hshiftNorm := smooth_shiftedLpNorm_gradient_dual_norm_eq_one
      base.kernel (by linarith) hchiPos hkernelFull (by linarith : base.chi < lpNorm p x)
    have hsmoothNorm : lpNorm (conjugateExponent p)
        ((base.kernel.smooth base.chi (base.partialH (T - 1))).gradient x) = 1 := by
      rw [hgradEq]
      exact hshiftNorm
    refine ⟨hsmoothNorm, ?_⟩
    rw [hcompletedGradient]
    change O3.lpNorm (conjugateExponent p)
      (base.beta • (base.kernel.smooth base.chi (base.partialH (T - 1))).gradient x) =
      base.beta
    rw [O3.Stage2RouteC.lpNorm_smul
      (O3.one_lt_conjugateExponent (by linarith : 1 < p)).le,
      abs_of_pos hbetaPos]
    change O3.lpNorm (O3.conjugateExponent p)
      ((base.kernel.smooth base.chi (base.partialH (T - 1))).gradient x) = 1 at hsmoothNorm
    rw [hsmoothNorm, mul_one]
  refine ⟨houtside, ?_⟩
  intro x hmin
  have hgradZero := coordinateGradient_eq_zero_of_global_minimizer
    data.completedOracle.value data.completedOracle.gradient x hobjectiveGradient hmin
  by_contra hx
  have hxout : 4 ≤ lpNorm p x := le_of_not_gt hx
  have hnormBeta := (houtside x hxout).2
  rw [hgradZero] at hnormBeta
  change O3.lpNorm (O3.conjugateExponent p) 0 = base.beta at hnormBeta
  rw [O3.lpNorm_zero (by
    exact lt_trans zero_lt_one (O3.one_lt_conjugateExponent (by linarith : 1 < p)))] at hnormBeta
  linarith
end _root_.V7
end V7.Stage5AboveTwoLowerS5A2Envelope
