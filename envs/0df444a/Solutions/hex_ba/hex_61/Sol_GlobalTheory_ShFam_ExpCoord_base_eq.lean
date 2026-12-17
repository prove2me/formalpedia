-- Prove2me | solution 1 for GlobalTheory.ShFam.ExpCoord.base_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:44:00.574803+00:00
-- url     : https://prove2.me/submissions/9b96d6a0-521a-45cd-bcc6-069068740aab

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_35.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformizedFamilyChartIndex
import Definitions.hex_43.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramSmoothOfHolomorphicFrames
import Definitions.hex_39.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsExponentialModelFiberOfUniformisationExp
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramedComplexPointOfEigenFrameOffBoundaryStatement
import Definitions.hex_06.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpCoordinatesTangentFieldHolomorphicPeriodMapStatement
import Definitions.hex_65.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodFamilyChartHolomorphic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_34.hex_39.Thm_GlobalTheory_TrueCx_TorFrHolo_isDerivAt0_of_cart
import Theorems.hex_7a.hex_a4.Thm_GlobalTheory_TrueCx_TorFrHolo_isHolTo_lift
import Theorems.hex_e7.hex_49.Thm_GlobalTheory_VerticalDeriv_isDerivAt0_unique
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_76.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_ExpRows_isDerivAt0_comp_hom
import Theorems.hex_05.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_ExpRows_isDerivAt0_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory.ArcQ
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.ExpCoord
open ReciprocityTheory.ChartRestriction.G.PullbackSections.ExpRows (isDerivAt0_comp_hom isDerivAt0_unique)
open GlobalTheory.TrueCx.TorFrHolo (isDerivAt0_of_cart isHolTo_lift)
open GlobalTheory.ShFam.Hor.LogCh
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} (Z : Model Xo c β) {σ : c.F →+* ℂ}
namespace GlobalTheory.ShFam.ExpCoord
theorem _root_.solution [Mono (genι Z)] (q : FrPt Xo c (CAt σ)) {w : Sp (DualNumber ℂ) ⟶ Z.oF.t.G.left}
    {v : Sp (DualNumber ℂ) ⟶ Z.t.G.left} (hv : IsTanAtG Z.t ((cxPt Z q).1 ≫ genι Z) v) (hw : w ≫ Z.m.φ = v) :
    w ≫ Z.oF.t.G.hom = spMap (algebraMap ℂ (DualNumber ℂ)) ≫ GlobalTheory.AllWt.ptF (S := CAt σ) q := by
  have := Z.jQ_open
  refine (cancel_mono (Z.jQ ≫ genι Z)).1 ?_
  have h1 : w ≫ Z.oF.t.G.hom ≫ Z.jQ ≫ genι Z = v ≫ Z.t.G.hom := by
    rw [← hw, Category.assoc, Z.m.cart.1.w]
  rw [Category.assoc, h1, hv.1]
  rfl
end GlobalTheory.ShFam.ExpCoord
