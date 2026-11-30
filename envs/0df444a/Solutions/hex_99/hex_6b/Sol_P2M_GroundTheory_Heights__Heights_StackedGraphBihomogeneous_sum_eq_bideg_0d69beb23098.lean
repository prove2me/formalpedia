-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_sum_eq_bideg_0d69beb23098
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:51:59.586036+00:00
-- url     : https://prove2.me/submissions/375ca4b0-dab7-4a57-b80b-f90be3f1fb69

import Mathlib
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
import Definitions.hex_77.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphBihomog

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
variable {T : Type} [Fintype T]
namespace GroundTheory.Heights₂.Heights.StackedGraphBihomogeneous
theorem _root_.solution (m : (Σ κ, stackedBlocks T κ) →₀ ℕ) :
    ∑ s, m s = (bideg m).1 + (bideg m).2 := by
  rw [Fintype.sum_sigma, Fintype.sum_sum_type]
  simp only [Fintype.sum_unique, bideg]
  rfl
end GroundTheory.Heights₂.Heights.StackedGraphBihomogeneous
