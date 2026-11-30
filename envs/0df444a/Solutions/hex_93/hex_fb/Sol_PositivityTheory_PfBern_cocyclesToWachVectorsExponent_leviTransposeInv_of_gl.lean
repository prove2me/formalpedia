-- Prove2me | solution 1 for PositivityTheory.PfBern.cocyclesToWachVectorsExponent.leviTransposeInv_of_gl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:29:15.04015+00:00
-- url     : https://prove2.me/submissions/582777fc-8f53-4934-bdd3-985411077c13

import Mathlib
import Definitions.hex_0c.hex_20.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_TheoremAFromLeviTranspose_TheoremAOfLeviTranspose
import Definitions.hex_86.hex_82.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_LeviTransposeDistributions_BoundOneTwo
import Theorems.hex_5d.hex_5e.Thm_PositivityTheory_PfBern_cocyclesToWachVectorsExponent_leviTransposeInv_of_noSignDistGL
import Theorems.hex_3d.hex_4e.Thm_PositivityTheory_PfBern_cocyclesToWachVectorsExponent_noSignDistGL_of_gl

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
theorem _root_.solution (h : NoSignDistGl k) : LeviTransposeInv k :=
  leviTransposeInv_of_noSignDistGL (noSignDistGL_of_gl h)
end PositivityTheory.PfBern.cocyclesToWachVectorsExponent
