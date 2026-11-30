-- Prove2me | solution 1 for GlobalTheory.VertChart.up_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:04:57.694489+00:00
-- url     : https://prove2.me/submissions/159c8a50-d9a2-4586-9ef0-b5568c361b5a

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_6e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagChartWeightCurvature

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram Filter Topology
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.VertChart
variable {n : ℕ}
namespace GlobalTheory.VertChart
theorem _root_.solution {T : Matrix (Fin n) (Fin n) ℂ} (hT : Up T) (hu : IsUnit T.det) : Up T⁻¹ := by
  letI := invertibleOfIsUnitDet T hu
  exact blockTriangular_inv_of_blockTriangular hT
end GlobalTheory.VertChart
