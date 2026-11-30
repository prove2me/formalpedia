-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.lb_H_le_Re
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:05:35.803307+00:00
-- url     : https://prove2.me/submissions/b2f32024-1a5a-4828-9ead-834fa2a64db3

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_8d.hex_69.Thm_Formalism_MainNotions_G_LatticeSystems_ch_w_ne_zero
import Theorems.hex_e6.hex_f3.Thm_Formalism_MainNotions_G_LatticeSystems_lb_steps
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) (hE : RestEdgeLat G v)
    (e : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1)) (he : IsEdge p (G.P.n' v) G.P.r e) :
    HL (O := G.O) (G.P.ι v) (G.P.σ v) (G.P.lam0 v) e.src ≤
      Re p (G.P.ι v) (G.P.σ v) G.P.w G.P.r (G.P.lam0 v) e := by
  intro x hx
  have hw := ch_w_ne_zero G v
  refine ⟨(algebraMap G.O G.Kf G.P.w ^ Ar G.P.r (G.P.lam0 v)) • x, (lb_steps G v hE e he).1 _ hx, ?_⟩
  show (algebraMap G.O G.Kf G.P.w ^ (-Ar G.P.r (G.P.lam0 v))) •
    (algebraMap G.O G.Kf G.P.w ^ Ar G.P.r (G.P.lam0 v)) • x = x
  rw [smul_smul, ← zpow_add₀ hw, neg_add_cancel, zpow_zero, one_smul]
end Formalism.MainNotions.G.LatticeSystems
