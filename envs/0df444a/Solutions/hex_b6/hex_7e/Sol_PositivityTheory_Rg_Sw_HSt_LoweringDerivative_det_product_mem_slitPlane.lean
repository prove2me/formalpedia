-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.LoweringDerivative.det_product_mem_slitPlane
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:18:28.751293+00:00
-- url     : https://prove2.me/submissions/6d85b82b-ddf8-4f23-9bb8-602687a15601

import Definitions.hex_a4.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ContDiffOnInverseFirstBlock
import Definitions.hex_cd.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_LoweringDerivativeVacuum
import Theorems.hex_98.hex_e5.Thm_PositivityTheory_Rg_Sw_HSt_LoweringDerivative_D0_eq_numSeg_mul_add
import Theorems.hex_01.hex_15.Thm_PositivityTheory_Rg_Sw_HSt_LoweringDerivative_normSq_det_first_block_pos
import Theorems.hex_09.hex_c0.Thm_Formalism_MainNotions_PrimeDegreeVariant_normSq_det_first_block_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology Polynomial
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.LoweringDerivative
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.HSt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.HSt.LoweringDerivative
theorem _root_.solution {x : M2 n} (hx : InG x) : (u1 x).det * (ub1 x).det ∈ Complex.slitPlane := by
  rw [D0_eq_numSeg_mul_add hx]; exact Complex.ofReal_mem_slitPlane.mpr (normSq_det_first_block_pos hx)
end PositivityTheory.Rg.Sw.HSt.LoweringDerivative
