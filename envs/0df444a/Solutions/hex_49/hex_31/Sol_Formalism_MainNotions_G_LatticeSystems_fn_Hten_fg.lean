-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.fn_Hten_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:45:05.699347+00:00
-- url     : https://prove2.me/submissions/c082aff3-0541-42c0-b24b-25988d7633d4

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_8c.hex_59.Thm_Formalism_MainNotions_G_LatticeSystems_fn_prod_fg
import Theorems.hex_ab.hex_80.Thm_Formalism_MainNotions_G_LatticeSystems_fn_prod_mem
import Theorems.hex_27.hex_75.Thm_Formalism_MainNotions_G_LatticeSystems_H0_le_finitely_generated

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
    ∃ N : Submodule G.O (MvPolynomial (Fin (G.P.n' v) × (Fin (G.P.m + 1) × Fin (G.P.m + 1))) G.Kf), N.FG ∧
      Hten G.O (G.P.lam0 v) (fun s => extO G.O (G.P.ι v) (G.P.σ v) s.val Lv) ≤ N := by
  choose N hN1 hN2 using fun s => H0_le_finitely_generated G v s Lv hLv
  refine ⟨∏ s, (N s).map ((blockEmb G.Kf s).toLinearMap.restrictScalars G.O),
    fn_prod_fg _ _ (fun s _ => (hN1 s).map _), ?_⟩
  unfold Hten tensorLat
  rw [Submodule.span_le]
  rintro _ ⟨F, hF, rfl⟩
  exact fn_prod_mem _ _ _ (fun s _ => ⟨F s, hN2 s (hF s), rfl⟩)
end Formalism.MainNotions.G.LatticeSystems
