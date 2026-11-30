-- Prove2me | solution 1 for GlobalTheory.TorusExt.qkAct_of_qkExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:58:28.031855+00:00
-- url     : https://prove2.me/submissions/6977e685-4314-4217-bdf7-b2eb771d1f2f

import Mathlib
import Definitions.hex_8b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GtActIffEqGtSmul
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Theorems.hex_25.hex_d9.Thm_GlobalTheory_TorusExt_qkAct_iff
import Theorems.hex_24.hex_94.Thm_GlobalTheory_TorusExt_qkExt_iff
import Theorems.hex_8b.hex_74.Thm_GlobalTheory_TorusExt_qkExt_congr
import Theorems.hex_a5.hex_dd.Thm_GlobalTheory_TorusExt_qkExt_qkSmul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusExt
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup
variable (hB : D.TauBimult) {k : ℕ}
variable {F' : Type} [Field F'] [Algebra (FractionRing R) F'] (f : F →+* F')
  (hf : f.comp (algebraMap (FractionRing R) F) = algebraMap (FractionRing R) F')
variable {O : Type} [CommRing O] [StarRing O] [Module O D.X] (hG : GlobalFnsSt) (oa : D.OAct O)
include hB hf hG
namespace GlobalTheory.TorusExt
theorem _root_.solution {a : O} {p r : QkPt D F k} {p' r' : QkPt D F' k} (hp : QkExt f p p') (hr : QkExt f r r')
    (h : QkAct oa a p r) : QkAct oa a p' r' := by
  rw [(qkExt_iff hB f hf _ _).1 hp, (qkExt_iff hB f hf _ _).1 hr, qkAct_iff hB hG, ← qkExt_qkSmul]
  exact qkExt_congr hB f hf ((qkAct_iff hB hG oa _ _ _).1 h)
end GlobalTheory.TorusExt
