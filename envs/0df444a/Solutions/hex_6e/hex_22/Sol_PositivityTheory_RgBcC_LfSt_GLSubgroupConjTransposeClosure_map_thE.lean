-- Prove2me | solution 1 for PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure.map_thE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:29:25.998494+00:00
-- url     : https://prove2.me/submissions/77894fde-8ab6-4bdb-9750-aea6f6ff80b5

import Definitions.hex_2a.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_FrameDer
import Definitions.hex_27.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeStructure
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Definitions.hex_8a.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_UnitaryMemGLs
import Theorems.hex_3f.hex_6d.Thm_PositivityTheory_RgBcC_LfSt_GLSubgroupConjTransposeClosure_thE_thE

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
theorem _root_.solution [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure] [μ.Regular] :
    μ.map thE = μ := by
  have h1 : mulEquivHaarChar (thE (n := n)) = 1 := by
    have h := mulEquivHaarChar_trans (φ := (thE (n := n))) (ψ := thE)
    rw [thE_thE, mulEquivHaarChar_refl] at h
    have hpos := mulEquivHaarChar_pos (thE (n := n))
    have h' : ((mulEquivHaarChar (thE (n := n)) : ℝ)) * (mulEquivHaarChar (thE (n := n)) : ℝ) = 1 := by
      exact_mod_cast h.symm
    have hp : (0 : ℝ) < mulEquivHaarChar (thE (n := n)) := by exact_mod_cast hpos
    have : (mulEquivHaarChar (thE (n := n)) : ℝ) = 1 := by nlinarith
    exact_mod_cast this
  have := mulEquivHaarChar_smul_map μ (thE (n := n))
  rwa [h1, one_smul] at this
end PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure
