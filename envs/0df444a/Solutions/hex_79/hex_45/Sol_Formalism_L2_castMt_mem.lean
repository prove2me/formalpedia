-- Prove2me | solution 1 for Formalism.L2.castMt_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:32:29.618074+00:00
-- url     : https://prove2.me/submissions/343499e6-172b-4e6d-840b-e69b8d4c7005

import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
import Definitions.hex_f4.hex_0d.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverLen
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
import Theorems.hex_08.hex_3a.Thm_Formalism_L2_jMt_cast_mem
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Module Module.End
open Formalism Formalism.L2
variable {D : D7} {M : MtFam D}
namespace Formalism.L2
theorem _root_.solution {j : ℕ} {w : D.what₂.places.Pl} {i : D.nd.Loc} (h : i ∈ D.nd.locs j w)
    (x : D.what₂.MtL (D.nd.mu i) (D.nd.j i)) :
    D.what₂.jMt (D.what₂.muTw w) j (castMt D h x) ∈ (D.what₂.MtLat (D.what₂.muTw w) j).gen ↔
      D.what₂.jMt (D.nd.mu i) (D.nd.j i) x ∈ (D.what₂.MtLat (D.nd.mu i) (D.nd.j i)).gen :=
  jMt_cast_mem (by rw [D.nd.mu_w i, ((D.nd.locs_mem j w i).1 h).2]) ((D.nd.locs_mem j w i).1 h).1 _ x
end Formalism.L2
