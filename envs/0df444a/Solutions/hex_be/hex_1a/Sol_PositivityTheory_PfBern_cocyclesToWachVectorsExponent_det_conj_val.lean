-- Prove2me | solution 1 for PositivityTheory.PfBern.cocyclesToWachVectorsExponent.det_conj_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:48:13.580106+00:00
-- url     : https://prove2.me/submissions/447bfa87-8df8-4c11-b2b4-5ce6be4a3a9f

import Mathlib
import Definitions.hex_0c.hex_20.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_TheoremAFromLeviTranspose_TheoremAOfLeviTranspose
import Definitions.hex_86.hex_82.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_LeviTransposeDistributions_BoundOneTwo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology Filter ValuativeRel GlobalTheory.SplitWeil GlobalTheory.BZMir GlobalTheory.GelfandKazhdan PositivityTheory.PfBern.ThmA
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.cocyclesToWachVectorsExponent
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.PfBern.cocyclesToWachVectorsExponent
theorem _root_.solution {m : ℕ} (h x : GL (Fin m) k) :
    ((h : Matrix (Fin m) (Fin m) k) * (x : Matrix (Fin m) (Fin m) k) *
      ((h⁻¹ : GL (Fin m) k) : Matrix (Fin m) (Fin m) k)).det = (x : Matrix (Fin m) (Fin m) k).det := by
  rw [Matrix.coe_units_inv, Matrix.det_conj h.isUnit]
end PositivityTheory.PfBern.cocyclesToWachVectorsExponent
