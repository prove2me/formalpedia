-- Prove2me | solution 1 for GlobalTheory.ArcLie.arc_lf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:45:18.433422+00:00
-- url     : https://prove2.me/submissions/a463ffa3-7114-4013-ad67-ac3ff4a8dce0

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
import Theorems.hex_60.hex_59.Thm_GlobalTheory_ArcLie_eq_lf
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_ab.Thm_P2M_GlobalTheory_TanMod_spMap_comp__ec2060aa7fa9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcLie
open AlgebraicGeometry CategoryTheory Limits NumberField Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.HolHom GlobalTheory.TanMod GlobalTheory.ArcQ
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
namespace GlobalTheory.ArcLie
theorem _root_.solution {A : Type} [CommRing A] [IsDomain A] (s : c.F →+* A) {a : ArcIn Dw l β A (s.comp β)}
    {χ : Sp (PowerSeries A) ⟶ Y.X} {W : Wit Y a χ} {e : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt a.D₀ (epsR A)}
    {th : a.D₀.P.L.Sec} {S : Type} [CommRing S] [Algebra c.F S] {ι : PowerSeries A →+* S} {y : FrPt Xo c S}
    (hι : ∀ x : c.F, algebraMap c.F S x = ι (PowerSeries.C (R := A) (s x)))
    (hχ : χ ≫ Y.s = spMap (PowerSeries.C (R := A)) ≫ spMap (s.comp β)) [Mono (spMap β)]
    (h : IsArcFr W e th ι y) (τ : E →+* ℂ) (k : Fin (Dw.mult τ)) :
    ∃ v : epsR (PowerSeries A) ⟶ W.t.G, LieImg W (e τ k) v ∧
      lf Y y _ (y.tan τ k) ≫ Y.m.φ = spMap (dualMap ι) ≫ (show Sp _ ⟶ _ from v.left) ≫ W.m.φ := by
  obtain ⟨z, t', m1, m2, φ, -, -, -, h1, h2, h3, -⟩ := h
  obtain ⟨v, u', hv, hu1, hu2, -⟩ := h3 τ k
  have e1 : (u' ≫ φ) ≫ Y.m.φ = spMap (dualMap ι) ≫ (show Sp _ ⟶ _ from v.left) ≫ W.m.φ := by
    rw [Category.assoc, h2, ← Category.assoc, hu2, Category.assoc]
  refine ⟨v, hv, ?_⟩
  rw [← e1]
  congr 1
  refine (eq_lf Y y _ _ _ (by rw [Category.assoc, h1, hu1]) ?_).symm
  rw [← cancel_mono (spMap β)]
  have e2 : Y.m.φ ≫ Y.t.G.hom ≫ Y.s = Y.oF.t.G.hom ≫ pullback.snd _ _ ≫ spMap β := by
    rw [← Category.assoc]
    erw [Y.m.cart.1.w]
    rw [Category.assoc, Category.assoc, pullback.condition (f := Y.s), ← Category.assoc Y.jQ, Y.jQ_over]
  have e3 : W.m.φ ≫ Y.t.G.hom = W.t.G.hom ≫ χ := W.m.cart.1.w
  have e4 : (show Sp _ ⟶ _ from v.left) ≫ W.t.G.hom = spMap (algebraMap _ (DualNumber (PowerSeries A))) := Over.w v
  rw [Category.assoc, Category.assoc Y.oF.t.G.hom, ← e2, ← Category.assoc, e1]
  simp only [Category.assoc]
  rw [← Category.assoc W.m.φ, e3, Category.assoc, hχ, ← Category.assoc (show Sp _ ⟶ _ from v.left), e4]
  simp only [spMap_comp']
  congr 1
  refine RingHom.ext fun x => ?_
  ext <;> simp [dualMap, hι, TrivSqZeroExt.algebraMap_eq_inl]
end GlobalTheory.ArcLie
