-- Prove2me | solution 1 for GlobalTheory.T.potential_smooth_on_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:37:09.463778+00:00
-- url     : https://prove2.me/submissions/0720f9d0-5daa-4309-b673-74f489f664ab

import Mathlib
import Definitions.hex_5d.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothOnOpen
import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_e1.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothOnOpenStatement
import Theorems.hex_db.hex_aa.Thm_GlobalTheory_isPotentialOn_contDiffAt_two_compatChart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (P : LocPot X) (O : Set X) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (z : Fin e → ℂ), IsOpen O → IsPotentialOn A O P → IsCompatChart A ψ → z ∈ ψ.target → ψ.symm z ∈ O → ContDiffAt ℝ 2 (P.φ (ψ.symm z) ∘ ψ.symm) z := by
  first | exact @GlobalTheory.isPotentialOn_contDiffAt_two_compatChart | exact GlobalTheory.isPotentialOn_contDiffAt_two_compatChart | (intros; apply GlobalTheory.isPotentialOn_contDiffAt_two_compatChart <;> assumption)
end _root_.GlobalTheory.T
