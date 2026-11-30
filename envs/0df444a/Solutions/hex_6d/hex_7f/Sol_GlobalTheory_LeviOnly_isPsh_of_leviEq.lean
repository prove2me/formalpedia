-- Prove2me | solution 1 for GlobalTheory.LeviOnly.isPsh_of_leviEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:41:38.649761+00:00
-- url     : https://prove2.me/submissions/47d56ca3-1808-4305-98e8-612ebdc3fa89

import Mathlib
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Theorems.hex_e6.hex_80.Thm_GlobalTheory_LeviOnly_levi_base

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
open GlobalTheory GlobalTheory.LeviOnly
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
namespace GlobalTheory.LeviOnly
theorem _root_.solution {P Q : LocPot X} (hQ : IsPotential A Q)
    (h : ∀ j, ∀ y ∈ (A.chart j).target, ∀ w, leviAt A P j y w = leviAt A Q j y w) (hp : IsPsh A P) : IsPsh A Q := by
  intro x j y hy w
  rw [levi_base hQ x j hy.1 hy.2, ← h j y hy.1 w]
  exact hp _ j y ⟨hy.1, P.mem_U _⟩ w
end GlobalTheory.LeviOnly
