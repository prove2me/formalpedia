-- Prove2me | solution 1 for UnitaryFrameBall.Iso.TT_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:40:30.33535+00:00
-- url     : https://prove2.me/submissions/f0a30a98-89fa-4fbc-b577-3ed7123cad6d

import Definitions.hex_6c.hex_80.Def_Development_WeilBound_CoreStatements_ArcCellEmbeddings_Imports
import Definitions.hex_2f.hex_72.Def_Development_WeilBound_CoreStatements_ArcCellEmbeddings_TraceVolumeDimensionStandard

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Matrix Metric Set GlobalTheory.SUVol GlobalTheory.CompanionTheory.Ar.abelian₂
open scoped ENNReal NNReal Pointwise
noncomputable section
open UnitaryFrameBall UnitaryFrameBall.Iso
variable {ι : Type} {r : ℕ}
variable {e : ι → Fin r → ℂ}
namespace UnitaryFrameBall.Iso
theorem _root_.solution (he : ∀ i a, e i a = 1 ∨ e i a = -1) (X : suLie (fun i => Matrix.diagonal (e i))) (i : ι)
    (a c : Fin r) : (TT he X).1 i a c = ww (e i a) (e i c) * X.1 i a c := rfl
end UnitaryFrameBall.Iso
