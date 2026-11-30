-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.fn_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:34:28.29362+00:00
-- url     : https://prove2.me/submissions/e9ddc2ff-6302-44b5-94a3-ed7d0285e057

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_4a.hex_8e.Thm_Formalism_MainNotions_G_LatticeSystems_fn_inj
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
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) (c : G.O) (hc : c ≠ 0) (F : G.Fn) (h : c • F = 0) : F = 0 := by
  have ha : algebraMap G.O G.Kf c ≠ 0 := fun h0 => hc (fn_inj G v (by rw [h0, map_zero]))
  funext i L
  have h1 : c • F i L = 0 := congrFun (congrFun h i) L
  rw [← algebraMap_smul G.Kf c (F i L)] at h1
  have h2 := inv_smul_smul₀ ha (F i L)
  rw [h1, smul_zero] at h2
  exact h2.symm
end Formalism.MainNotions.G.LatticeSystems
