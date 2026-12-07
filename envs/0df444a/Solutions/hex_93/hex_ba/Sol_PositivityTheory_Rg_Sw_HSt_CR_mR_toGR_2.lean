-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.HSt.CR.mR_toGR
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:19:45.602476+00:00
-- url     : https://prove2.me/submissions/fb5e8395-827f-4257-b828-8390322b723c

import Definitions.hex_b7.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolomorphicScalarSection
import Definitions.hex_f9.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_RowsBlocks
import Definitions.hex_b4.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_NormDetFirstBlockCompact
import Definitions.hex_10.hex_3c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_DetNeZeroOfInG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.CR
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.HSt
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
theorem solution (x : M2 n) (hx : InG x) : mR (toGR x hx) = x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | (ext; simp) | simp | simp_all | ring | omega | tauto
