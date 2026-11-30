-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_formEvalFrac_first_4b87ca7945f9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:03:07.030038+00:00
-- url     : https://prove2.me/submissions/5dd030ef-95fc-46e6-af58-048d014c454b

import Mathlib
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
import Definitions.hex_77.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphBihomog
import Theorems.hex_16.hex_68.Thm_P2M_GroundTheory_Heights__Heights_DualStackedExcLeadExample_stackedFormEval_first_605def9e0c1e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.StackedGraphBihomogeneous
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F F' : HermLattice K i} {T : Type}
namespace GroundTheory.Heights₂.Heights.StackedGraphBihomogeneous
theorem _root_.solution (b : Module.Basis T ℤ (dualLattice F)) (b' : Module.Basis T ℤ (dualLattice F'))
    (t : T) : formEvalFrac b b' (X ⟨Sum.inl (), t⟩) = dualLatticeCoord b' ⟨(), t⟩ := by
  have h : (X ⟨Sum.inl (), t⟩ : MRing (stackedBlocks T)) = graphFirst t := rfl
  rw [formEvalFrac, RingHom.comp_apply, h, DualStackedExcLeadExample.stackedFormEval_first, dualLatticeCoord]
end GroundTheory.Heights₂.Heights.StackedGraphBihomogeneous
