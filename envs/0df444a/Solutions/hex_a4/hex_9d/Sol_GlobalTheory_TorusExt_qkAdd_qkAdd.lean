-- Prove2me | solution 1 for GlobalTheory.TorusExt.qkAdd_qkAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:05:16.127292+00:00
-- url     : https://prove2.me/submissions/3a711d70-01a2-4e72-8fd3-f09f520388b0

import Mathlib
import Definitions.hex_8b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GtActIffEqGtSmul
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Theorems.hex_c3.hex_e5.Thm_GlobalTheory_TorusExt_qkAdd_iff
import Theorems.hex_e1.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_qk_equiv_refl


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
namespace GlobalTheory.TorusExt
theorem _root_.solution (p p' : QkPt D F k) : QkAdd p p' (qkAdd hB p p') := (qkAdd_iff hB _ _ _).2 (qk_equiv_refl hB _)
end GlobalTheory.TorusExt
