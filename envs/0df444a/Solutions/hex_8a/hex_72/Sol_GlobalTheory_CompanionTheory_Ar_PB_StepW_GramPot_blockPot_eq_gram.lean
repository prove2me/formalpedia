-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepW.GramPot.blockPot_eq_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:41:57.441381+00:00
-- url     : https://prove2.me/submissions/9ffe2ca5-981b-4679-a678-a643e025c94b

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_f3.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LinearIndependentMulSelM
import Theorems.hex_19.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GramPot_det_selM
import Theorems.hex_45.hex_94.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GramPot_linearIndependent_selM
import Theorems.hex_04.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GramPot_linearIndependent_mul_selM
import Theorems.hex_4b.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GramPot_minor_pos
import Theorems.hex_21.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GramPot_log_re_mul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GramPot_gram_mul_selM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GlobalTheory.CompanionTheory.Ar.PB.StepW.GramPot
variable {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.StepW.GramPot
theorem _root_.solution (N j : ℕ) (i : Fin N) (G h : Matrix (Fin N) (Fin N) ℂ) :
    (∀ S : Finset (Fin N), LinearIndependent ℂ (selM S)ᵀ) ∧
    (h.det ≠ 0 → ∀ S : Finset (Fin N), LinearIndependent ℂ (h * selM S)ᵀ) ∧
    (G.PosDef → blockPot j i G h = (1 / 2) * ((if j ≤ (i : ℕ) + 1 then Real.log ((selM (wIdx N j))ᴴ * G * selM (wIdx N j)).det.re else 0) + (if (i : ℕ) + 1 = N then Real.log ((selM (omIdx N j))ᴴ * G * selM (omIdx N j)).det.re else 0) + (if IsProperStep N j i then Real.log ((h * selM (stepCols N j i))ᴴ * G * (h * selM (stepCols N j i))).det.re else 0))) := by
  refine ⟨linearIndependent_selM, fun hd S => linearIndependent_mul_selM hd S, fun hG => ?_⟩
  simp only [det_selM, gram_mul_selM, blockPot, detFac]
  have hW := minor_pos hG (wIdx N j)
  have hO := minor_pos hG (omIdx N j)
  split_ifs <;>
    simp only [one_mul, mul_one, Complex.one_re, Real.log_one, log_re_mul hW hO] <;> ring
end GlobalTheory.CompanionTheory.Ar.PB.StepW.GramPot
