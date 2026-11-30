-- Prove2me | solution 1 for GlobalTheory.TorusExt.qkAdd_of_qkExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:54:48.747804+00:00
-- url     : https://prove2.me/submissions/8e0d38df-6397-4bd7-adec-d80bdacf6aa7

import Mathlib
import Definitions.hex_8b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GtActIffEqGtSmul
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Theorems.hex_c3.hex_e5.Thm_GlobalTheory_TorusExt_qkAdd_iff
import Theorems.hex_24.hex_94.Thm_GlobalTheory_TorusExt_qkExt_iff
import Theorems.hex_8b.hex_74.Thm_GlobalTheory_TorusExt_qkExt_congr
import Theorems.hex_12.hex_ab.Thm_GlobalTheory_TorusExt_qkExt_qkAdd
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
include hB hf
namespace GlobalTheory.TorusExt
theorem _root_.solution {p q r : QkPt D F k} {p' q' r' : QkPt D F' k} (hp : QkExt f p p') (hq : QkExt f q q')
    (hr : QkExt f r r') (h : QkAdd p q r) : QkAdd p' q' r' := by
  rw [(qkExt_iff hB f hf _ _).1 hp, (qkExt_iff hB f hf _ _).1 hq, (qkExt_iff hB f hf _ _).1 hr, qkAdd_iff hB,
    ← qkExt_qkAdd]
  exact qkExt_congr hB f hf ((qkAdd_iff hB _ _ _).1 h)
end GlobalTheory.TorusExt
