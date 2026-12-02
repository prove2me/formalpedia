-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.je_HLe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T09:41:38.789432+00:00
-- url     : https://prove2.me/submissions/a504aab7-fd24-43f0-b02d-ca0cd3462f3a

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_30.hex_92.Thm_Formalism_MainNotions_G_LatticeSystems_je_H_Le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial Formalism.G0
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) (A : GL (Fin (G.P.m + 1)) (G.P.Qq v)) (S T : Lat G v)
    (he : IsEdge p (G.P.n' v) G.P.r (⟨S, T⟩ : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1)))
    (x : Vsp G.Kf (G.P.lam0 v))
    (hx : x ∈ HLe (O := G.O) p (G.P.ι v) (G.P.σ v) G.P.w (G.P.lam0 v)
      (⟨S, T⟩ : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1))) :
    je_locV G v A x ∈ HLe (O := G.O) p (G.P.ι v) (G.P.σ v) G.P.w (G.P.lam0 v)
      (⟨S.map (nt_phi (G.P.W v) A), T.map (nt_phi (G.P.W v) A)⟩ : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1)) :=
  je_H_Le G v A S T he x hx
end Formalism.MainNotions.G.LatticeSystems
