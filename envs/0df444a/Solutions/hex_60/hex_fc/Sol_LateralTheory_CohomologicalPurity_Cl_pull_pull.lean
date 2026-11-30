-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.pull_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:41:17.198137+00:00
-- url     : https://prove2.me/submissions/7a4bcdd0-0c8f-4ed5-8953-49ee84531e02

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Theorems.hex_48.hex_4e.Thm_LateralTheory_CohomologicalPurity_Cl_dbl_comp
import Theorems.hex_96.hex_a5.Thm_LateralTheory_CohomologicalPurity_Cl_opnMap_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl
attribute [instance] Frame.cr
namespace LateralTheory.CohomologicalPurity.Cl
theorem _root_.solution {q : ℕ} {X'' X' X : Scheme.{0}} (f : X'' ⟶ X') (g : X' ⟶ X) {k : X'' ⟶ X} (e : f ≫ g = k) (U'' U' U)
    (h h' h'') (n i : ℤ) (c : Hs q (opn U) n i) :
    Hs.pull q (opnMap f U'' U' h) n i (Hs.pull q (opnMap g U' U h') n i c) = Hs.pull q (opnMap k U'' U h'') n i c := by
  subst e
  apply Subtype.ext
  rw [← opnMap_comp f g U'' U' U h h' h'']
  change pull _ (dbl.map _) _ n (pull _ (dbl.map _) _ n c.1) = pull _ (dbl.map _) _ n c.1
  rw [dbl_comp, pull_comp]
end LateralTheory.CohomologicalPurity.Cl
