-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.global_minimizer_norm_ge_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:12:24.286655+00:00
-- url     : https://prove2.me/submissions/b1c53713-ecf3-4ee7-af4a-d1327568bdf2

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
import Theorems.hex_bb.hex_51.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_partialG_final_average_lower
import Theorems.hex_f5.hex_6f.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_partialH_convex_oneLipschitz
import Theorems.hex_13.hex_a8.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_partialH_final_adversarialPoint_le


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution (data : LowerObjectiveData p d T)
    (hp : 2 < p) (hassum : LowerObjectiveAssumptions data)
    {minimizer : Point d}
    (hmin : ∀ x, data.completedOracle.value minimizer ≤
      data.completedOracle.value x) :
    (1 / 2 : ℝ) ≤ lpNorm p minimizer := by
  let base := data.toLowerCompletionData
  rcases hassum with ⟨hcompletion, hobjectiveConvex, hobjectiveGradient⟩
  rcases hcompletion with
    ⟨hp', hd, hT, hTd, hx0, hkernel, hDelta, hdelta, hchi, hbeta,
      hqueries, hsteps, hcompletedValue, hcompletedGradient⟩
  have hTreal : 0 < (T : ℝ) := by exact_mod_cast hT
  have hDeltaPos : 0 < base.Delta := by rw [hDelta]; positivity
  have hdeltaPos : 0 < base.delta := by rw [hdelta]; positivity
  have hchiPos : 0 < base.chi := by rw [hchi]; positivity
  have hbetaPos : 0 < base.beta := by rw [hbeta]; exact div_pos hchiPos hkernel.1
  have hlast : T - 1 < T := by omega
  let shortSteps : ∀ s < T,
      (base.xi s = 1 ∨ base.xi s = -1) ∧ ResistingMaximumAt base s :=
    fun s hs => ⟨(hsteps s hs).2.2.2.1, (hsteps s hs).2.2.2.2.2.1⟩
  have hpartialLast := partialH_convex_oneLipschitz base (by linarith) hlast
    shortSteps (hsteps (T - 1) hlast).2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsmooth, -, -⟩ := hkernel
  have hsmoothLast := hsmooth base.chi hchiPos (base.partialH (T - 1))
    hpartialLast.1 hpartialLast.2
  have hG := partialG_final_average_lower base (by linarith) hT hDelta
    (fun s hs => ⟨(hsteps s hs).1, (hsteps s hs).2.2.2.1,
      (hsteps s hs).2.2.2.2.2.1⟩) minimizer
  have hHmax := le_max_left (base.partialG (T - 1) minimizer / 2)
    (lpNorm p minimizer - 3 / 2)
  have hHformula := (hsteps (T - 1) hlast).2.2.2.2.2.2.1 minimizer
  have hHlower : -base.Delta * lpNorm p minimizer / 2 -
      (T - 1 : ℕ) * base.delta / 4 ≤ base.partialH (T - 1) minimizer := by
    rw [hHformula]
    nlinarith
  have hsmoothLower := (hsmoothLast.2.1 minimizer).1
  have hvalueLower : base.beta *
      (-base.Delta * lpNorm p minimizer / 2 -
        (T - 1 : ℕ) * base.delta / 4 - base.chi) ≤
      data.completedOracle.value minimizer := by
    rw [hcompletedValue]
    nlinarith [mul_le_mul_of_nonneg_left
      ((sub_le_sub_right hHlower base.chi).trans hsmoothLower) hbetaPos.le]
  have hcandidateH := partialH_final_adversarialPoint_le base (by linarith)
    hT hdeltaPos hDelta (fun s hs =>
      ⟨(hsteps s hs).1, (hsteps s hs).2.2.2.1,
        (hsteps s hs).2.2.2.2.2.1, (hsteps s hs).2.2.2.2.2.2.1⟩)
  have hcandidateValue : data.completedOracle.value (adversarialPoint base) ≤
      -base.beta * base.Delta / 2 := by
    have happ := (hsmoothLast.2.1 (adversarialPoint base)).2
    rw [hcompletedValue]
    nlinarith [mul_le_mul_of_nonneg_left
      (happ.trans hcandidateH) hbetaPos.le]
  have hupper := (hmin (adversarialPoint base)).trans hcandidateValue
  have hTm1 : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by
    rw [Nat.cast_sub hT]
    norm_num
  have hoffset : (T - 1 : ℕ) * base.delta / 4 + base.chi ≤
      base.Delta / 4 := by
    rw [hTm1, hchi, hdelta]
    have hTone : (1 : ℝ) ≤ T := by exact_mod_cast hT
    field_simp [hTreal.ne']
    nlinarith [hDeltaPos]
  nlinarith [mul_pos hbetaPos hDeltaPos]
end V7.Stage5AboveTwoLowerS5A2Envelope
