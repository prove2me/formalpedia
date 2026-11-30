-- Prove2me | solution 1 for PositivityTheory.KB.HeightDistance.le_lm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:16:03.747794+00:00
-- url     : https://prove2.me/submissions/1473b75f-f9f0-4f38-9fa3-fc3cfd972d8d

import Definitions.hex_85.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ActLPos
import Definitions.hex_2a.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionBoundOne
import Definitions.hex_ab.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Detlow
import Definitions.hex_f0.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionPos
import Theorems.hex_b7.hex_ce.Thm_PositivityTheory_KB_HeightDistance_nonempty_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix UpperTheory.V.KT Filter Topology
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.HeightDistance
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.HeightDistance
theorem _root_.solution (hN : 1 ≤ N) {B : InfinitePlace L → Matrix (Fin N) (Fin N) ℂ} {t : ℝ}
    (h : ∀ y : Lat L N, y ≠ 0 → t ≤ tv B y) : t ≤ lm B := by
  haveI := nonempty_ne (L := L) hN
  exact le_ciInf fun y => h y.1 y.2
end PositivityTheory.KB.HeightDistance
