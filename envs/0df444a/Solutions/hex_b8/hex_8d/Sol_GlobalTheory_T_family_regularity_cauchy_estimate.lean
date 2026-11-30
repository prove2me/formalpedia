-- Prove2me | solution 1 for GlobalTheory.T.family_regularity_cauchy_estimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:06:18.653716+00:00
-- url     : https://prove2.me/submissions/380f58f8-331a-4a63-980a-2650442469eb

import Mathlib
import Definitions.hex_92.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyRegularityCauchyEstimate
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_09.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyRegularityCauchyEstimateStatement
import Theorems.hex_60.hex_1a.Thm_GlobalTheory_Mean4O_Cauchy_cauchy_rate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (Y : ShimX D.what₂.Tau) (T : Real0 Y), (∀ c, (T.F c).FamR Y.j) → ∀ Λ : ℝ, ∃ C : ℝ, ∀ (B : ℝ) (c : Y.Comp) (u : Wt Y), DomL Y.j u → ‖u‖ ≤ Λ → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ R R' : ℝ, Real.exp 2 ≤ R → R ≤ R' → |T.fR B c u s R - T.fR B c u s R'| ≤ C * Real.log R ^ (dimY Y + 1) / Real.sqrt R := by
  first | exact @GlobalTheory.Mean4O.Cauchy.cauchy_rate | exact GlobalTheory.Mean4O.Cauchy.cauchy_rate | (intros; apply GlobalTheory.Mean4O.Cauchy.cauchy_rate <;> assumption)
end _root_.GlobalTheory.T
