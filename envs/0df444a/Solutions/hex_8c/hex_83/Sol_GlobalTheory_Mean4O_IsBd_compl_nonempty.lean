-- Prove2me | solution 1 for GlobalTheory.Mean4O.IsBd.compl_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:11:10.175178+00:00
-- url     : https://prove2.me/submissions/5794674d-f91a-4d0e-b690-b83c568a01f3

import Mathlib
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
noncomputable section
open GlobalTheory GlobalTheory.Mean4O
variable {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (Z : Set X) (r : X → ℝ) (Om : LocPot X)
namespace GlobalTheory.Mean4O
namespace IsBd
theorem _root_.solution [Nonempty X] (h : IsBd A Z r Om) : Zᶜ.Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨j, hj⟩ := A.cover x
  by_contra h0
  have h1 := h.2.1 j
  rw [Set.compl_empty_iff.1 (Set.not_nonempty_iff_eq_empty.1 h0), Set.preimage_univ, Set.inter_univ] at h1
  exact ((A.chart j).open_target.measure_pos _ ⟨_, (A.chart j).map_source hj⟩).ne' h1
end IsBd
end GlobalTheory.Mean4O
