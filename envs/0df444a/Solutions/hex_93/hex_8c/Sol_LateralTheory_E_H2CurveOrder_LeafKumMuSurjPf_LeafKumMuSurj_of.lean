-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf.LeafKumMuSurj_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:36:41.801294+00:00
-- url     : https://prove2.me/submissions/bafe6f8c-8681-4703-9af4-69f8aace3f57

import Definitions.hex_ca.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuUnitsPf
import Definitions.hex_3c.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPf
import Theorems.hex_1d.hex_46.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPf_sec_res_comp
import Theorems.hex_21.hex_3e.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPf_sec_map_res
import Theorems.hex_98.hex_d7.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPf_sec_ext
import Theorems.hex_d5.hex_67.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPf_sec_glue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumMuUnitsPf
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf
namespace LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf
theorem _root_.solution (hL : LeafKumMuSurjLoc) (hI : LeafKumMuSurjInj) : LeafKumMuSurj := by
  intro q _ B _ hq κ hg U hU s hs
  obtain ⟨S, hS, hloc⟩ := hL q B hq κ hg U hU s hs
  choose t ht using hloc
  have hsub : ∀ ⦃V : Scheme.{0}⦄ (f : V ⟶ U), Nonempty (Sx (sp B) 0 V) := fun V f =>
    ⟨((sp B).obj (op (SimplexCategory.mk 0))).map f.op hU.some⟩
  obtain ⟨a, ha⟩ := sec_glue _ S hS (fun V f hf => t f hf) (by
    intro W V g f hf
    apply hI q B hq κ hg W (hsub (g ≫ f))
    rw [ht, sec_map_res, ht, sec_res_comp])
  refine ⟨a, sec_ext Gm S hS _ _ (fun V f hf => ?_)⟩
  rw [← sec_map_res, ha f hf, ht f hf]
end LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf
