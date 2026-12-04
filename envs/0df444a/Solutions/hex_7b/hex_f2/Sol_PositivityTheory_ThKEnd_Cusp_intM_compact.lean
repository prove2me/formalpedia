-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.intM_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:40:33.680298+00:00
-- url     : https://prove2.me/submissions/207b1ee0-15e8-4998-bccc-0faa607e1284

import Definitions.hex_f0.hex_b5.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ZariskiLocallyAffineLine
import Definitions.hex_89.hex_fb.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LocalFieldT2Space

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp
open Filter Topology GlobalTheory.WeilM Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ}
namespace PositivityTheory.ThKEnd.Cusp
theorem _root_.solution : IsCompact (intM k n d : Set (Matrix (Fin n) (Fin d) k)) := by
  have h := isCompact_univ_pi fun _ : Fin n => isCompact_univ_pi fun _ : Fin d => IsNonarchimedeanLocalField.isCompact_closedBall k 1
  have e : (intM k n d : Set (Matrix (Fin n) (Fin d) k)) =
      Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin d => {x : k | ValuativeRel.valuation k x ≤ 1} :=
    Set.ext fun Y => ⟨fun h a _ b _ => h a b, fun h a b => h a trivial b trivial⟩
  rw [e]
  exact h
end PositivityTheory.ThKEnd.Cusp
