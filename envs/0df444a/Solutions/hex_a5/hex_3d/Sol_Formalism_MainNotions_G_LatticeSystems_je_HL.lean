-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.je_HL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:12:35.280389+00:00
-- url     : https://prove2.me/submissions/08eb31be-aadf-458b-a27c-f6f81602e605

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_9a.hex_aa.Thm_Formalism_MainNotions_G_LatticeSystems_je_H_ext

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
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) (A : GL (Fin (G.P.m + 1)) (G.P.Qq v)) (Lv : Lat G v)
    (hLv : IsLattice (G.P.W v) Lv) (x : Vsp G.Kf (G.P.lam0 v))
    (hx : x ∈ HL (O := G.O) (G.P.ι v) (G.P.σ v) (G.P.lam0 v) Lv) :
    je_locV G v A x ∈ HL (O := G.O) (G.P.ι v) (G.P.σ v) (G.P.lam0 v) (Lv.map (nt_phi (G.P.W v) A)) :=
  je_H_ext G v A Lv hLv x hx
end Formalism.MainNotions.G.LatticeSystems
