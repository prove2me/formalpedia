-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_sum_twoBlockCoeff_3bdd2d071de2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:46:38.842209+00:00
-- url     : https://prove2.me/submissions/95ca6fb7-2951-48fd-8720-12ec91b6e74c

import Mathlib
import Definitions.hex_4a.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNestedLattice
import Definitions.hex_cd.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_DoubleBlock
import Definitions.hex_fd.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_TwoBlockModel
import Theorems.hex_db.hex_99.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_twoBlockList_zero_17683122a379
import Theorems.hex_29.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_twoBlockList_last_9ad74728736c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution (I : AllFam) (x x' : Ix κ → Ω) (m m' : ConeMetric ℂ (Ix κ)) (D : ℕ) :
    ∑ i ∈ Finset.range (D + 1), twoBlockCoeff I x x' m m' D i =
      I (Fin 2) (FinTwoTypeFamily κ) (twoBlockIdeal x x') (D + 1) (fun _ => blockLine m' 1) -
        I (Fin 2) (FinTwoTypeFamily κ) (twoBlockIdeal x x') (D + 1) (fun _ => blockLine m 0) := by
  unfold twoBlockCoeff
  rw [Finset.sum_range_sub', twoBlockList_zero, twoBlockList_last]
end GroundTheory.Heights₂.Heights.HilbertSamuel
