-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_isOpen_nonzero_1c81c4e5d500
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:47:02.696837+00:00
-- url     : https://prove2.me/submissions/1fef7538-e4a0-4e96-a12a-90921507b095

import Mathlib
import Definitions.hex_22.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ProjLineChart
import Definitions.hex_2b.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsLaplacianLogGrowth
import Definitions.hex_dd.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ProjLineLaplace
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_01.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_isOpen_nonzeroL_465045062bb8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology InnerProductSpace Laplacian MeasureTheory
open GroundTheory.Heights₂.Heights.LowerBoundFree.LineChart
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.LineChart
theorem _root_.solution : IsOpen {z : (Σ k : Unit, PBlk 2 k) → ℂ | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} := by
  have he : {z : (Σ k : Unit, PBlk 2 k) → ℂ | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} =
      {y : (Σ _ : Unit, Fin 2) → ℂ | ∃ i, y ⟨(), i⟩ ≠ 0} := by
    ext z
    constructor
    · intro h
      exact h ()
    · intro h k
      cases k
      exact h
  rw [he]
  exact Line.isOpen_nonzeroL
end GroundTheory.Heights₂.Heights.LowerBoundFree.LineChart
