-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.la_reflexive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:05:29.611228+00:00
-- url     : https://prove2.me/submissions/66e35b59-8363-4b18-851f-84cf96426e21

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_f9.hex_ad.Thm_Formalism_MainNotions_G_LatticeSystems_la_reflexive_of
import Theorems.hex_2c.hex_fe.Thm_Formalism_MainNotions_G_LatticeSystems_la_indep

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
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV)
    (Lv : Submodule (G.P.W v) (Fin (G.P.m + 1) → G.P.Qq v)) (hLv : IsLattice (G.P.W v) Lv) :
    predual (dualLat G.O G.Kf (HL (O := G.O) (G.P.ι v) (G.P.σ v) (G.P.lam0 v) Lv)) ≤
      HL (O := G.O) (G.P.ι v) (G.P.σ v) (G.P.lam0 v) Lv := by
  have := (G.P.setting v).frac_O
  exact la_reflexive_of G (la_indep (IsFractionRing.injective G.O G.Kf)) v Lv hLv
end Formalism.MainNotions.G.LatticeSystems
