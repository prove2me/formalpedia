-- Prove2me | solution 1 for PositivityTheory.KB.HeightDistance.ht_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:30:59.916839+00:00
-- url     : https://prove2.me/submissions/8198a629-5971-4a98-ad22-fc9bdc0eddc0

import Definitions.hex_85.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ActLPos
import Definitions.hex_2a.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionBoundOne
import Definitions.hex_ab.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Detlow
import Definitions.hex_f0.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionPos
import Theorems.hex_4f.hex_89.Thm_PositivityTheory_KB_HeightDistance_lam_hB
import Theorems.hex_51.hex_5f.Thm_PositivityTheory_KB_HeightDistance_actL_one_eq
import Theorems.hex_eb.hex_09.Thm_PositivityTheory_KB_HeightDistance_dual_eq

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
theorem _root_.solution (x : Gp L N) : ht x = (lm (iv x) * lm (tp x))⁻¹ := by
  show (lam (actL x (one L N).1) * lam (dualH (actL x (one L N).1)))⁻¹ = _
  rw [dual_eq, actL_one_eq, lam_hB, lam_hB]
end PositivityTheory.KB.HeightDistance
