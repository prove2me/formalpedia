-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.InfiniteConvergence.cq_natDegree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:39:23.548027+00:00
-- url     : https://prove2.me/submissions/c82a5bb1-ffac-442d-be97-de30fda2779a

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_19.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_NatDegreeDefectGelf
import Definitions.hex_23.hex_95.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PInfConv
import Theorems.hex_05.hex_42.Thm_PositivityTheory_RgBcC_Bridge_natDegree_capQ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Finset Filter Topology
open PositivityTheory.RgBcC.Bridge
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.InfiniteConvergence
namespace PositivityTheory.Rg.BcB.CG.InfiniteConvergence
theorem _root_.solution (m : ℕ) (χ : Fin (m + 1) → ℂ) : (cq m χ).natDegree = m + 1 := natDegree_capQ m χ
end PositivityTheory.Rg.BcB.CG.InfiniteConvergence
