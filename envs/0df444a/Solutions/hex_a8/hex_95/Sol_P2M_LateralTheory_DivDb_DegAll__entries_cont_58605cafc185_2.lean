-- Prove2me | solution 2 for P2M_LateralTheory_DivDb_DegAll__entries_cont_58605cafc185
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:47:07.095147+00:00
-- url     : https://prove2.me/submissions/90de4616-52b0-4ceb-9bd4-34c8a25c3bfa

import Mathlib
import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_e7.hex_9f.Def_Development_EtaleCohomology_DivisorCycles_EntriesCont
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.DegAll₂
open LateralTheory.DivDb
theorem solution {Γ K : Type} [TopologicalSpace Γ] [TopologicalSpace K] {N : ℕ}
    {φ : Γ → Mat K N} (hφ : Continuous φ) :
    Continuous (fun g => fun p : Fin N × Fin N => φ g p.1 p.2) := by
  try intros
  first | fun_prop | continuity | measurability | simp | simp_all
