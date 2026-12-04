-- Prove2me | solution 1 for GlobalTheory.TwistTop.Const.tens_refines
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:06:00.656131+00:00
-- url     : https://prove2.me/submissions/c240032a-f358-4bec-b7c9-10febd4b3bb2

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_85.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqGenericPoint
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ChartGlue GlobalTheory.ArInt
open GlobalTheory GlobalTheory.TwistTop
variable {k : Type} [CommRing k] {X Y : Scheme.{0}} {p : X ⟶ Sp k}
variable {N L T T' : HermLB p} {π : N.B.ι → L.B.ι} {s s' : (k →+* ℂ) → ℝ}
namespace GlobalTheory.TwistTop
namespace Const
theorem _root_.solution (h' : Const T s') (h : Refines N L π s) :
    Refines (T.tens N) L (fun c => π c.2) (s' + s) where
  le _ := inf_le_right.trans (h.le _)
  g Z r z c c' hc hc' := (gm_tens _ _ r z c c' hc hc').trans (by
    rw [h.g Z r z _ _ hc.2 hc'.2, h'.g Z r z _ _ hc.1 hc'.1, one_mul])
  φ σ c y hy := (congrArg₂ (· + ·) (h'.φ σ _ y (mem_ptsIn_inf.1 hy).1)
    (h.φ σ _ y (mem_ptsIn_inf.1 hy).2)).trans (add_left_comm _ _ _)
end Const
end GlobalTheory.TwistTop
