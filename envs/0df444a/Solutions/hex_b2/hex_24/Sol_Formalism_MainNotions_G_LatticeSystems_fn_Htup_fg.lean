-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.fn_Htup_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:55:54.663474+00:00
-- url     : https://prove2.me/submissions/34e73d53-633c-4dd0-9ac3-d18ab8945157

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_8c.hex_59.Thm_Formalism_MainNotions_G_LatticeSystems_fn_prod_fg
import Theorems.hex_ab.hex_80.Thm_Formalism_MainNotions_G_LatticeSystems_fn_prod_mem
import Theorems.hex_49.hex_31.Thm_Formalism_MainNotions_G_LatticeSystems_fn_Hten_fg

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
theorem _root_.solution (G : GAtP p) (L : G.P.Tup) (hL : G.P.IsLatTup L) :
    ∃ N : Submodule G.O G.P.Xsp, N.FG ∧ G.P.Htup L ≤ N := by
  choose N hN1 hN2 using fun v => fn_Hten_fg G v (L v) (hL v)
  refine ⟨∏ v, (N v).map ((G.P.vEmb v).toLinearMap.restrictScalars G.O),
    fn_prod_fg _ _ (fun v _ => (hN1 v).map _), ?_⟩
  unfold Places.Htup Places.tenV
  rw [Submodule.span_le]
  rintro _ ⟨F, hF, rfl⟩
  exact fn_prod_mem _ _ _ (fun v _ => ⟨F v, hN2 v (hF v), rfl⟩)
end Formalism.MainNotions.G.LatticeSystems
