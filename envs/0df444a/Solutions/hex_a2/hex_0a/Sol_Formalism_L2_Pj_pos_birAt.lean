-- Prove2me | solution 1 for Formalism.L2.Pj.pos_birAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:10:18.111251+00:00
-- url     : https://prove2.me/submissions/6d3921e9-1da3-4ec2-af60-2c53638a91f4

import Definitions.hex_72.hex_eb.Def_Formalism_LocalToGlobal_ProjectiveLattices_PtOfSInst
import Definitions.hex_6a.hex_23.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLoc
import Definitions.hex_f9.hex_b0.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveInj
import Definitions.hex_f3.hex_dc.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveUnit
import Definitions.hex_d2.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_PtOfSPfBC
import Definitions.hex_1e.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_PtOfSPf
import Theorems.hex_1e.hex_d1.Thm_Formalism_L2_Pj_curveUnit_gF_inc
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TensorProduct
variable {D : D7} {T : Top D} (h : LawsP T) (j : ℕ) (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c)
namespace Formalism.L2.Pj
theorem _root_.solution (hFT : GenFromTest (T.Q.Xo j) T.Q.c hG) {ka wL wF : WeightFamilies.Wt D j} (G : GlobalFamilyData (recPlus h j hj) ka wL wF)
    (hB : BIRSt h j hj hG G) (Z : Comp (T.Q.Xo j) T.Q.c) :
    CurveLoc.BirAt (recPlus h j hj) G.N G.w (formsEvR j hG hFT Z) := by
  intro a
  obtain ⟨k, g, p, hp, hne, he⟩ := hB Z a
  have hw : (fun i => formsEvR j hG hFT Z ((recPlus h j hj).inc wL (G.w i))) =
      fun i => evC hG Z ((G.w i : (recB h.toLawsCore).Cusp j wL) : T.R j) :=
    funext fun i => curveUnit_gF_inc h j hj hG hFT Z wL (G.w i)
  have e := congrArg (fun v => MvPolynomial.aeval v p) hw
  refine ⟨k, g, p, hp, fun h0 => hne (e.symm.trans h0), ?_⟩
  exact (congrArg (a * ·) e).trans (he.trans (curveUnit_gF_inc h j hj hG hFT Z _ g).symm)
end Formalism.L2.Pj
