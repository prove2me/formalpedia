-- Prove2me | solution 1 for PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure.lg_cT_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:19:32.856232+00:00
-- url     : https://prove2.me/submissions/e1b3114c-77c6-41fb-87c3-0d229cca0c77

import Definitions.hex_2a.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_FrameDer
import Definitions.hex_27.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeStructure
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Definitions.hex_8a.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_UnitaryMemGLs
import Theorems.hex_db.hex_6e.Thm_PositivityTheory_RgBcC_LfSt_GLSubgroupConjTransposeClosure_cT_mem_GLs
import Theorems.hex_c9.hex_22.Thm_PositivityTheory_RgBcC_LfSt_GLSubgroupConjTransposeClosure_lg_cT
import Theorems.hex_73.hex_11.Thm_GlobalTheory_CompanionTheory_LengthGL_lg_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate NNReal ComplexOrder
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure
open PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt
open PositivityTheory.RgTw (Mat G th tw hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
attribute [local instance] PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure._p2m_local_instance_4470342760_19
attribute [local instance] PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure._p2m_local_instance_4470342760_21
attribute [local instance] PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure._p2m_local_instance_4470342760_23
attribute [local instance] PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure._p2m_local_instance_4470342760_26
namespace PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure
theorem _root_.solution {y : Mat n} (hy : y ∈ GLs n) : lg yᴴ⁻¹ = lg y := by
  rw [GlobalTheory.CompanionTheory.LengthGL.lg_inv (cT_mem_GLs hy), lg_cT hy]
end PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure
