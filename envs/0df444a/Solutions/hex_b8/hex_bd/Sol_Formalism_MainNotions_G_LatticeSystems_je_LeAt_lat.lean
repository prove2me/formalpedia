-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.je_LeAt_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:42:42.631462+00:00
-- url     : https://prove2.me/submissions/6f26d694-bc39-4238-870b-d273d11b89a5

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_8d.hex_69.Thm_Formalism_MainNotions_G_LatticeSystems_ch_w_ne_zero
import Theorems.hex_db.hex_3b.Thm_Formalism_MainNotions_G_LatticeSystems_lb_D_det
import Theorems.hex_d8.hex_db.Thm_Formalism_MainNotions_G_LatticeSystems_lb_edgeLat_of_basis
import Theorems.hex_22.hex_89.Thm_Formalism_MainNotions_G_LatticeSystems_restEdgeBasis
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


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
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) (s : ℕ) (e : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1))
    (he : IsEdge p (G.P.n' v) G.P.r e) : IsLattice G.O (LeAt p (G.P.ι v) (G.P.σ v) G.P.w s e) := by
  obtain ⟨gs, h1, -, h3, -⟩ := lb_edgeLat_of_basis G v (restEdgeBasis G v) e he
  refine ⟨_, ?_, h3 s⟩
  rw [Matrix.det_mul]
  exact (h1 s).mul (lb_D_det _ _ _ (ch_w_ne_zero G v))
end Formalism.MainNotions.G.LatticeSystems
