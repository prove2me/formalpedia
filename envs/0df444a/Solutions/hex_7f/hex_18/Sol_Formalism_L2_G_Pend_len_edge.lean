-- Prove2me | solution 1 for Formalism.L2.G.Pend.len_edge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:00:09.153523+00:00
-- url     : https://prove2.me/submissions/92f70f26-234d-4d7a-a571-c8012e14d040

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Definitions.hex_d1.hex_03.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetOfColSpanEq
import Theorems.hex_6a.hex_40.Thm_Formalism_L2_G_Pend_lenLat_edge
import Theorems.hex_2b.hex_dd.Thm_Formalism_L2_G_Pend_vJ_vB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.L2.G.Pend
theorem _root_.solution : ∀ j (v' : Fin (X.Pj j).nV) (i : ℕ) (L : (X.Pj j).Tup)
    (L'' : Submodule ((X.Pj j).W v') (Fin ((X.Pj j).m + 1) → (X.Pj j).Qq v')),
    IsEdge p ((X.Pj j).n' v') i ⟨L'', L v'⟩ →
      len X (X.vB j v') j (Function.update L v' L'') = len X (X.vB j v') j L - i := by
  intro j v' i L L'' he
  have hS := (X.Pj j).setting v'
  haveI := hS.frac_alt
  unfold len
  rw [vJ_vB]
  have hu : Function.update L v' L'' v' = L'' := by
    first
    | exact Function.update_self _ _ _
    | exact Function.update_same _ _ _
    | exact dif_pos rfl
  rw [hu]
  exact lenLat_edge hS.p_unif hS.res_card (by have := hS.five_le; omega) (by have := hS.two_le; omega) _ he
end Formalism.L2.G.Pend
