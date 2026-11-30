-- Prove2me | solution 1 for PositivityTheory.Gud.Pf.isCentred_of_unitCC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:48:36.857503+00:00
-- url     : https://prove2.me/submissions/2727cb38-b0f2-4e45-bd49-4eefbb6ce443

import Mathlib
import Definitions.hex_89.hex_b2.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_NormEqOneOfIsUnitarisableU
import Definitions.hex_04.hex_e7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_TemperedEigenvalueNorms_Centred
import Definitions.hex_39.hex_6a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_PCentred
import Theorems.hex_12.hex_79.Thm_PositivityTheory_RgUd_UOrder_log_norm_centralChar_u


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
open PositivityTheory PositivityTheory.Gud PositivityTheory.Gud.Pf
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Gud.Pf
theorem _root_.solution {Δ : Segment k} {δ : IrrGL k} (hL : IsLSeg Δ δ.rep)
    (hU : PositivityTheory.RgUd.UOrder.UnitCC δ.rep) : PositivityTheory.UdReth2.IsCentred Δ :=
  fun _ hω z => PositivityTheory.RgUd.UOrder.log_norm_centralChar_u hL hU hω z
end PositivityTheory.Gud.Pf
