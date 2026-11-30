-- Prove2me | solution 1 for GlobalTheory.T.exists_pureWeight_section_ne_zero_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T20:01:10.444019+00:00
-- url     : https://prove2.me/submissions/25818e14-08ab-4c9a-bb45-4611b69b8fad

import Mathlib
import Definitions.hex_cc.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPureWeightSectionNeZeroAt
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_67.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPureWeightSectionNeZeroAtStatement
import Theorems.hex_85.hex_60.Thm_GlobalTheory_ZH_FibPre_exists_pure_ne_zero_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Out.Laws → Out.Laws2 → (∀ (k : Type) [Field k] [IsAlgClosed k] (Φ : FibPre k) (N : ℕ), 4 ≤ N → Φ.Pol N → ∀ (α : Φ.E.X) (x : Φ.Pt), ∃ φ : (Φ.H 1).Sec, Φ.Pure α φ ∧ ⊤ ≤ x.left ⁻¹ᵁ Out.nonzeroLocus φ) := by
  first | exact @GlobalTheory.ZH.FibPre.exists_pure_ne_zero_at | exact GlobalTheory.ZH.FibPre.exists_pure_ne_zero_at | (intros; apply GlobalTheory.ZH.FibPre.exists_pure_ne_zero_at <;> assumption)
end _root_.GlobalTheory.T
