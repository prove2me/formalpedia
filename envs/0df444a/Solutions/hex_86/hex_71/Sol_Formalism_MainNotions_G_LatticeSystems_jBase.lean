-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.jBase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:03:41.635373+00:00
-- url     : https://prove2.me/submissions/6a15006f-dd70-446a-9fb8-fa815cb4c00b

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_5b.hex_4c.Thm_Formalism_MainNotions_G_LatticeSystems_jr_loc
import Theorems.hex_bb.hex_91.Thm_Formalism_MainNotions_G_LatticeSystems_jr_dim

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
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) : JBase G v := by
  intro tv Lv hLv
  obtain ⟨B, -, -, hB⟩ := jr_loc G v Lv hLv
  let e := Finite.equivFinOfCardEq (jr_dim G v)
  refine ⟨fun a => ∏ s, blockEmb G.Kf s (B s (e.symm a s)), ?_⟩
  have hr : (Set.range fun a => ∏ s, blockEmb G.Kf s (B s (e.symm a s))) =
      Set.range fun i : (∀ s, jr_I G v s) => ∏ s, blockEmb G.Kf s (B s (i s)) :=
    e.symm.surjective.range_comp (fun i : (∀ s, jr_I G v s) => ∏ s, blockEmb G.Kf s (B s (i s)))
  rw [hr, hB]
  rfl
end Formalism.MainNotions.G.LatticeSystems
