-- Prove2me | solution 1 for LateralTheory.EWeil.Gys.LV.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:42:39.911315+00:00
-- url     : https://prove2.me/submissions/83ce3a15-ed69-4b3d-a88c-ccb14a7b291b

import Definitions.hex_9b.hex_ab.Def_Development_EtaleCohomology_WeilConjectures_GysinSeqCut
import Definitions.hex_b5.hex_44.Def_Development_EtaleCohomology_WeilConjectures_LocalVanCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.Et
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp)
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.Gys LateralTheory.EWeil.Gys.LV
open LateralTheory.EWeil LateralTheory.EWeil.Gys
namespace LateralTheory.EWeil.Gys.LV
theorem _root_.solution (hL : LowVan) (hP : PointVan) (hG : Glue) : Gys.LocalVan := by
  intro hB l _ r P c i n hn x
  rcases lt_or_gt_of_ne hn with h | h
  · refine ⟨P, SPair.idHom P, show Surjective (𝟙 P.X) from inferInstance, ?_⟩
    rw [hL hB l r P c i n h x, map_zero]
  · exact hG l r P c i n x (fun t => hP hB l r P c i n h x t)
end LateralTheory.EWeil.Gys.LV
