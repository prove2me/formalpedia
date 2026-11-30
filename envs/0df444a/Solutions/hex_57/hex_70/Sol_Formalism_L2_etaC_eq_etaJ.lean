-- Prove2me | solution 1 for Formalism.L2.etaC_eq_etaJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:43:29.201576+00:00
-- url     : https://prove2.me/submissions/d70856df-a7f9-4c1c-b82c-d81abe6eff45

import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
import Definitions.hex_f4.hex_0d.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverLen
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
import Theorems.hex_4e.hex_2d.Thm_Formalism_L2_etaC_eq_sum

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
theorem _root_.solution (T : NormalizedLocalCompatibility D M) (hstd : HeckeStdTw T.B) (hact : PsiAct T)
    {j : ℕ} {w : D.what₂.places.Pl} (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (hw : D.what₂.muAt w ≠ D.what₂.mu0)
    (G : Set (heckeAlg T.B j w →ₐ[T.B.Oc j w] T.B.Oc j w))
    (hG : ∀ i (h : i ∈ D.nd.locs j w) x, x ∈ D.nd.Zgood i ↔ (T.ptX j w i h x).1 ∈ G) :
    etaC T.B j w G = D.what₂.etaJ j w := by
  rw [etaC_eq_sum T hstd hact h1 h2 hw G hG]
  exact (D.etaJ_tie j w h1 h2).symm
end Formalism.L2
