-- Prove2me | solution 1 for ModelDimension.Near.IsChart.isBas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T13:04:28.310163+00:00
-- url     : https://prove2.me/submissions/2f11cc4e-a27e-4b4e-b42f-0290c575bad1

import Mathlib
import Definitions.hex_ec.hex_46.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_CombComb
import Definitions.hex_e4.hex_f2.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsLeftInv
import Definitions.hex_6b.hex_5c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjEmbRtOfNe
import Definitions.hex_e0.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CompleteDvrPullbackSemiabelianStatement
import Definitions.hex_d0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAffineLieBasisBaseChange
import Definitions.hex_fb.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsChartFiniteType
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_41.hex_7a.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_IsTanIff
import Theorems.hex_f6.hex_fe.Thm_GlobalTheory_ModelPoints_model_points_charts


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
variable {U : Y.X.Opens} (hU : IsAffineOpen U) {n : ℕ} (v₀ : Fin n → (Sp (DualNumber Γ(Y.X, U)) ⟶ Y.t.G.left))
variable {Y hU v₀}
namespace ModelDimension.Near
namespace IsChart
theorem _root_.solution (hC : IsChart Y hU v₀) (f : Γ(Y.X, U) →+* R) :
    IsBas Y.t.G (spMap f ≫ hU.fromSpec) (fun j => spMap (dualMapR f) ≫ v₀ j) := by
  obtain ⟨t, ⟨m⟩⟩ := (GlobalTheory.ModelPoints.model_points_charts E H Dw l Xo c O β Y).2.1 (Sp R) (spMap f ≫ hU.fromSpec)
  obtain ⟨v, hv, hb⟩ := hC R f t.G m.φ m.cart
  exact ⟨t.G, inferInstance, inferInstance, m.φ, m.cart, v, hv, hb⟩
end IsChart
end ModelDimension.Near
