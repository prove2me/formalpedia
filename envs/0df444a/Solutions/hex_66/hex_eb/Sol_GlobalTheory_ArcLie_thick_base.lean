-- Prove2me | solution 1 for GlobalTheory.ArcLie.thick_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:45:41.504121+00:00
-- url     : https://prove2.me/submissions/eec81094-a76e-43b3-8fc3-9792043950a5

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_9a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DerivativeAlongTangentCombinationModuli
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_90.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameMatrixHasSum
import Theorems.hex_60.hex_7b.Thm_GlobalTheory_ArcLie_Cv_congr
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_0f.hex_ab.Thm_P2M_GlobalTheory_TanMod_spMap_comp__ec2060aa7fa9
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
open AlgebraicGeometry CategoryTheory Limits NumberField Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.HolHom GlobalTheory.TanMod GlobalTheory.ArcQ
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
namespace GlobalTheory.ArcLie
theorem _root_.solution {R : Type} [CommRing R] (I : Ideal R) (n : ℕ) {G : Over (Sp R)} (v : epsR R ⟶ G)
    (ρ : DualNumber R →+* DualNumber (R ⧸ I ^ (n + 1)))
    (vn : Sp (DualNumber (R ⧸ I ^ (n + 1))) ⟶ (Out.thickObj R I n G).left)
    (hρ : ∀ r, ρ (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (Ideal.Quotient.mk _ r))
    (h : vn ≫ (Out.fstG I n G).left = spMap ρ ≫ v.left) :
    vn ≫ (Out.thickObj R I n G).hom = spMap (algebraMap (R ⧸ I ^ (n + 1)) (DualNumber (R ⧸ I ^ (n + 1)))) := by
  have : IsClosedImmersion (Out.thick R I n) := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  rw [← cancel_mono (Out.thick R I n)]
  have h1 : (Out.thickObj R I n G).hom ≫ Out.thick R I n = (Out.fstG I n G).left ≫ G.hom := pullback.condition.symm
  have h2 : v.left ≫ G.hom = spMap (algebraMap R (DualNumber R)) := Over.w v
  rw [Category.assoc, h1, ← Category.assoc, h, Category.assoc, h2, spMap_comp']
  refine Eq.trans ?_ (spMap_comp' _ _).symm
  congr 1
  exact RingHom.ext hρ
end GlobalTheory.ArcLie
