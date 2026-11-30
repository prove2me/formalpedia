-- Prove2me | solution 1 for LateralTheory.KummerTheory.shinv_eqv_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:29:06.967228+00:00
-- url     : https://prove2.me/submissions/b207ebe3-e3aa-47e9-8520-22524579e6ad

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_e0.hex_e1.Def_Development_EtaleCohomology_KummerTheory_SHInvPf
import Theorems.hex_47.hex_07.Thm_LateralTheory_KummerTheory_shinv_pull_comp_fun

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory
namespace LateralTheory.KummerTheory
theorem _root_.solution {R : Type} [CommRing R] {E E' E'' : Spc} {f : E ⟶ E'} {g : E' ⟶ E''} {F : Shv R}
    (hf : Eqv R f F) (hg : Eqv R g F) : Eqv R (f ≫ g) F := by
  intro n; rw [shinv_pull_comp_fun]; exact (hf n).comp (hg n)
end LateralTheory.KummerTheory
