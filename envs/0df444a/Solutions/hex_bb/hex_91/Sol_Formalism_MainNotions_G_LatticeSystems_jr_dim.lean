-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.jr_dim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:51:55.014768+00:00
-- url     : https://prove2.me/submissions/b30fb20f-492b-4c18-992d-e10b4128b708

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_06.hex_f9.Thm_Formalism_MainNotions_G_LatticeSystems_jr_KK
import Theorems.hex_76.hex_ff.Thm_Formalism_MainNotions_G_LatticeSystems_jr_Vsp
import Theorems.hex_34.hex_a8.Thm_Formalism_GradedWeylDivisibility_sSBasis
import Theorems.hex_97.hex_b0.Thm_Formalism_GradedWeylDivisibility_tensorBasis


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
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) :
    Nat.card (∀ s, jr_I G v s) = dimV G.Kf (G.P.lam0 v) := by
  classical
  have hb := fun s : Fin (G.P.n' v) => sSBasis G.Kf (G.P.m + 1) (G.P.m + 1) (nuOf (lamAt (G.P.lam0 v) s))
  choose b hb1 _ using hb
  have := jr_KK G.Kf
  obtain ⟨hli, hsp⟩ := tensorBasis G.Kf G.Kf (Fin (G.P.n' v)) (G.P.m + 1) (G.P.m + 1)
    (fun s => jr_I G v s)
    (fun s => dualWeyl G.Kf (G.P.m + 1) (G.P.m + 1) (nuOf (lamAt (G.P.lam0 v) s))) b
    (fun s => (hb1 s).1) (fun s => (hb1 s).2.1)
  have : Fintype (∀ s, jr_I G v s) := Fintype.ofFinite _
  unfold dimV
  rw [jr_Vsp, ← hsp, finrank_span_eq_card hli, Nat.card_eq_fintype_card]
end Formalism.MainNotions.G.LatticeSystems
