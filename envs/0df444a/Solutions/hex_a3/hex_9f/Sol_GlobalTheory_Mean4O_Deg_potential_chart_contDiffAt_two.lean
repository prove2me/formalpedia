-- Prove2me | solution 1 for GlobalTheory.Mean4O.Deg.potential_chart_contDiffAt_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:40:42.892307+00:00
-- url     : https://prove2.me/submissions/90827127-5a34-4d29-b7eb-035478f6aaca

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Theorems.hex_c0.hex_31.Thm_ReciprocityTheory_AnForm_M_contDiffAt_of_isPotential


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
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.Deg
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.Mean4O.Deg
theorem _root_.solution (A : FinHolAtlas e X) {P : LocPot X} (hP : IsPotential A P) (j : Fin A.n) {y : Fin e → ℂ}
    (hy : y ∈ (A.chart j).target) : ContDiffAt ℝ 2 (P.φ ((A.chart j).symm y) ∘ (A.chart j).symm) y :=
  (contDiffAt_of_isPotential A P hP _ j ⟨hy, P.mem_U _⟩).of_le (by norm_cast)
end GlobalTheory.Mean4O.Deg
