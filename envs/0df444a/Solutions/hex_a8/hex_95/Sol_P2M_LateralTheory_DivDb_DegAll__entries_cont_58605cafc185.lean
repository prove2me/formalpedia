-- Prove2me | solution 1 for P2M_LateralTheory_DivDb_DegAll__entries_cont_58605cafc185
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:50:37.121159+00:00
-- url     : https://prove2.me/submissions/5090ac8e-52f5-4350-a498-9aefa15d34ce

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_e7.hex_9f.Def_Development_EtaleCohomology_DivisorCycles_EntriesCont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.DegAll₂
open LateralTheory.DivDb
namespace LateralTheory.DivDb.DegAll₂
theorem _root_.solution {Γ K : Type} [TopologicalSpace Γ] [TopologicalSpace K] {N : ℕ}
    {φ : Γ → Mat K N} (hφ : Continuous φ) :
    Continuous (fun g => fun p : Fin N × Fin N => φ g p.1 p.2) :=
  continuous_pi fun p => (hφ.matrix_elem p.1 p.2)
end LateralTheory.DivDb.DegAll₂
