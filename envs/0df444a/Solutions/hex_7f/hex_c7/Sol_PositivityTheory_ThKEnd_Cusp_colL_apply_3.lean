-- Prove2me | solution 3 for PositivityTheory.ThKEnd.Cusp.colL_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:39:28.583486+00:00
-- url     : https://prove2.me/submissions/4c72d68e-1146-4a6a-909f-7d39b33e99e2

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
theorem solution (i : Fin d) (ρ : Fin d → k) (Y : Matrix (Fin n) (Fin d) k) (a b) : colL i ρ Y a b = Y a i * ρ b := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold colL; first | rfl | simp_all | ring | omega | grind | aesop)
