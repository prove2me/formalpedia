-- Prove2me | solution 1 for Formalism.L2.castMtInv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:47:58.205322+00:00
-- url     : https://prove2.me/submissions/6d727806-0517-4e4e-855a-22daae196613

import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
import Definitions.hex_f4.hex_0d.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverLen
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
import Theorems.hex_79.hex_45.Thm_Formalism_L2_castMt_mem
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_20.hex_ae.Thm_Formalism_L2_castMt_castMtInv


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
    (y : D.what₂.MtL (D.what₂.muTw w) j) :
    D.what₂.jMt (D.nd.mu i) (D.nd.j i) (castMtInv D h y) ∈ (D.what₂.MtLat (D.nd.mu i) (D.nd.j i)).gen ↔
      D.what₂.jMt (D.what₂.muTw w) j y ∈ (D.what₂.MtLat (D.what₂.muTw w) j).gen := by
  rw [← castMt_mem h, castMt_castMtInv]
end Formalism.L2
