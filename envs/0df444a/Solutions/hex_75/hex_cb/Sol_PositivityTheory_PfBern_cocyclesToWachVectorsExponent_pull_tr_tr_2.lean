-- Prove2me | solution 2 for PositivityTheory.PfBern.cocyclesToWachVectorsExponent.pull_tr_tr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:17:29.039236+00:00
-- url     : https://prove2.me/submissions/f38780d3-ffeb-4a83-bf6d-9ef57497d356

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
theorem solution {m : ℕ} (φ : SB (GL (Fin m) k)) : pull trHomeo (pull trHomeo φ) = φ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
