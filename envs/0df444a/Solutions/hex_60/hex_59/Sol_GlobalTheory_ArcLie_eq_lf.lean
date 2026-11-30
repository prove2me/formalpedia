-- Prove2me | solution 1 for GlobalTheory.ArcLie.eq_lf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:47:32.723675+00:00
-- url     : https://prove2.me/submissions/e07fe569-1469-4323-b853-fc06e202fce4

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_9a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DerivativeAlongTangentCombinationModuli
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_90.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameMatrixHasSum
import Theorems.hex_7e.hex_69.Thm_GlobalTheory_ArcLie_ptF_snd
import Theorems.hex_13.hex_38.Thm_GlobalTheory_ArcLie_lf_fst
import Theorems.hex_55.hex_95.Thm_GlobalTheory_ArcLie_lf_snd
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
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
noncomputable section
open GlobalTheory GlobalTheory.ArcLie
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.HolHom GlobalTheory.TanMod GlobalTheory.ArcQ
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} (Y : Model Xo c β)
variable {S : Type} [CommRing S] [Algebra c.F S]
namespace GlobalTheory.ArcLie
theorem _root_.solution (y : FrPt Xo c S) (w) (hw : IsTanAt y.x w) (v : Sp (DualNumber S) ⟶ Y.oF.t.G.left)
    (h1 : v ≫ Y.m0.toSABMap.φ = w)
    (h2 : v ≫ Y.oF.t.G.hom ≫ pullback.snd _ _ = spMap (algebraMap S (DualNumber S)) ≫ spMap (algebraMap c.F S)) :
    v = lf Y y w hw := by
  refine Y.m0.toSABMap.cart.1.hom_ext (h1.trans (lf_fst Y y w hw).symm) ?_
  rw [lf_snd]
  refine pullback.hom_ext ?_ (by rw [Category.assoc, h2, Category.assoc, ptF_snd])
  rw [Category.assoc, ← Y.m0.toSABMap.cart.1.w, ← Category.assoc]
  erw [h1]
  rw [hw.1, Category.assoc, ptF_fst]
end GlobalTheory.ArcLie
