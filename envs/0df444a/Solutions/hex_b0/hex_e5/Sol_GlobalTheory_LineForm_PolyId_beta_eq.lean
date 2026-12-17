-- Prove2me | solution 1 for GlobalTheory.LineForm.PolyId.beta_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:39:50.523973+00:00
-- url     : https://prove2.me/submissions/344e382b-e577-4b56-805e-54d294476a50

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AevalFibPowExplicit
import Definitions.hex_2a.hex_26.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_LogDetSt
import Definitions.hex_8c.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingBinomialSumEqPolynomial
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_ec.hex_85.Thm_ReciprocityTheory_GeometryOfNumbersTheory_bI_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.LineForm
open GlobalTheory GlobalTheory.LineForm GlobalTheory.LineForm.PolyId
namespace GlobalTheory.LineForm.PolyId
theorem _root_.solution (j : ℕ) :
    ∫ t in (0:ℝ)..1, t ^ j * (1 - t) ^ j = (j.factorial * j.factorial : ℝ) / (2 * j + 1).factorial := by
  have h : ((j : ℝ) + j + 1) * ((j + j).choose j : ℝ) * ReciprocityTheory.GeometryOfNumbersTheory.betaNatInt j j = 1 := ReciprocityTheory.GeometryOfNumbersTheory.bI_closed j j
  have hc := Nat.choose_mul_factorial_mul_factorial (show j ≤ j + j by omega)
  rw [show j + j - j = j by omega] at hc
  have hc' : ((j + j).choose j : ℝ) * j.factorial * j.factorial = (j + j).factorial := by exact_mod_cast hc
  have hf : ((2 * j + 1).factorial : ℝ) = (2 * (j : ℝ) + 1) * (j + j).factorial := by
    rw [show 2 * j + 1 = (j + j) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have hpos : ((2 * j + 1).factorial : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hpos, hf]
  change ReciprocityTheory.GeometryOfNumbersTheory.betaNatInt j j * _ = _
  linear_combination (-(ReciprocityTheory.GeometryOfNumbersTheory.betaNatInt j j) * (2 * (j : ℝ) + 1)) * hc' + ((j.factorial : ℝ) * j.factorial) * h
end GlobalTheory.LineForm.PolyId
