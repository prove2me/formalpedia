-- Prove2me | solution 1 for GlobalTheory.T.grpObj_tangentVector_add_at_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T22:46:45.568968+00:00
-- url     : https://prove2.me/submissions/3e896d64-29da-41c2-a318-ba5dc8036cc2

import Mathlib
import Definitions.hex_7f.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpObjTangentVectorAddAtPoint
import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_c0.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpObjTangentVectorAddAtPointStatement
import Theorems.hex_52.hex_60.Thm_GlobalTheory_GrpTangentPt_tanadd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {S : Scheme.{0}} (G : Over S) [GrpObj G] {R' : Type} [CommRing R'] (x : Sp R' ⟶ S) (w : epsPtR x ⟶ G), spMap (TrivSqZeroExt.fstHom R' R' R').toRingHom ≫ w.left = (1 : Over.mk x ⟶ G).left → ∀ (a b : R') (wa wb : epsPtR x ⟶ G), wa.left = spMap (epsScaleR a) ≫ w.left → wb.left = spMap (epsScaleR b) ≫ w.left → (wa * wb).left = spMap (epsScaleR (a + b)) ≫ w.left := by
  first | (exact @GlobalTheory.GrpTangentPt.tanadd) | (exact GlobalTheory.GrpTangentPt.tanadd) | (intros; apply GlobalTheory.GrpTangentPt.tanadd  <;> assumption)
end _root_.GlobalTheory.T
