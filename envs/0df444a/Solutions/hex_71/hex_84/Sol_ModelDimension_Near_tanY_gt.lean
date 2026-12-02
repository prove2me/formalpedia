-- Prove2me | solution 1 for ModelDimension.Near.tanY_gt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T13:04:38.458936+00:00
-- url     : https://prove2.me/submissions/3b8ea1f6-6f89-4434-a4c3-e530c18941b8

import Mathlib
import Definitions.hex_ec.hex_46.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_CombComb
import Definitions.hex_e4.hex_f2.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsLeftInv
import Definitions.hex_6b.hex_5c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjEmbRtOfNe
import Definitions.hex_e0.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CompleteDvrPullbackSemiabelianStatement
import Definitions.hex_d0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAffineLieBasisBaseChange
import Definitions.hex_fb.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsChartFiniteType
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_41.hex_7a.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_IsTanIff
import Theorems.hex_c2.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Small_tanF_hom
import Theorems.hex_a3.hex_59.Thm_ModelDimension_Near_gt_pull
import Theorems.hex_4f.hex_54.Thm_ModelDimension_Near_gt_push
import Theorems.hex_41.hex_4e.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Small_tanF___629e1519c217


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Near
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} (Y : Model Xo c β)
  {R R' : Type} [CommRing R] [CommRing R']
namespace ModelDimension.Near
theorem _root_.solution [Algebra c.F R] (y : FrPt Xo c R) (τ : E →+* ℂ) (i : Fin (Dw.mult τ)) :
    GT Y.t.G (Small.ptY Y y) (Small.tanY Y y τ i) :=
  gt_push Y.m.cart (gt_pull Y.m0.cart (Small.tanF_hom Y y τ i) (by
    have e : Small.tanF Y y τ i ≫ Y.m0.cm.F = y.u τ i := Small.tanF_φ Y y τ i
    rw [e, Small.ptF_fst]
    exact y.tan τ i))
end ModelDimension.Near
