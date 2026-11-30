-- Prove2me | solution 1 for GlobalTheory.TorusExt.qkAct_iff_of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:22:37.268325+00:00
-- url     : https://prove2.me/submissions/88fc0880-1d41-4f9f-a635-adfcfdcaeaf6

import Mathlib
import Definitions.hex_8b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GtActIffEqGtSmul
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Theorems.hex_25.hex_d9.Thm_GlobalTheory_TorusExt_qkAct_iff
import Theorems.hex_03.hex_b4.Thm_GlobalTheory_TorusExt_qkSmul_congr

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
variable {O : Type} [CommRing O] [StarRing O] [Module O D.X] (hG : GlobalFnsSt) (oa : D.OAct O)
include hB hG
namespace GlobalTheory.TorusExt
theorem _root_.solution {a : O} {p q r r' : QkPt D F k} (h : QkPt.Equiv D F p q) (e : QkAct oa a p r) :
    QkAct oa a q r' ↔ QkPt.Equiv D F r r' := by
  have a₁ := (qkAct_iff hB hG oa _ _ _).1 e
  have c := qkSmul_congr hB hG oa a h
  rw [qkAct_iff hB hG]
  exact ⟨fun b => equiv_trans hB (equiv_symm hB a₁) (equiv_trans hB c b),
    fun b => equiv_trans hB (equiv_symm hB c) (equiv_trans hB a₁ b)⟩
end GlobalTheory.TorusExt
