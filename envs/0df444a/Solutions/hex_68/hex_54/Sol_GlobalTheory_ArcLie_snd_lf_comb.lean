-- Prove2me | solution 1 for GlobalTheory.ArcLie.snd_lf_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:57:34.601134+00:00
-- url     : https://prove2.me/submissions/1a909505-1cea-4a70-b539-551abe3c7a3c

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_9a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DerivativeAlongTangentCombinationModuli
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_90.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameMatrixHasSum
import Theorems.hex_56.hex_7f.Thm_GlobalTheory_ArcLie_snd_comb_lift
import Theorems.hex_13.hex_38.Thm_GlobalTheory_ArcLie_lf_fst
import Theorems.hex_55.hex_95.Thm_GlobalTheory_ArcLie_lf_snd
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ae.hex_62.Thm_GlobalTheory_HolHom_valR_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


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
theorem _root_.solution (y : FrPt Xo c S) (τ : E →+* ℂ) (a : Fin (Dw.mult τ) → S) (w) (hw : IsTanAt y.x w)
    (hc : IsCombAt y.x (y.u τ) a w) (V : Y.t.G.left.Opens) (hV : ⊤ ≤ unitAt Y (ptF y) ⁻¹ᵁ V) (f : Γ(Y.t.G.left, V)) :
    (valR (lf Y y w hw ≫ Y.m.φ) V f).snd = ∑ k, a k * (valR (lf Y y _ (y.tan τ k) ≫ Y.m.φ) V f).snd := by
  obtain ⟨u, hu, hp⟩ := hc
  have e1 : ∀ k, lf Y y _ (y.tan τ k) ≫ Y.m0.toSABMap.φ = y.u τ k := fun k => lf_fst Y y _ _
  have h1 : ∀ k, spMap (TrivSqZeroExt.fstHom S S S).toRingHom ≫ lf Y y _ (y.tan τ k) ≫ Y.m0.toSABMap.φ =
      (1 : Over.mk y.x ⟶ Xo.univ.t.G).left := fun k => by rw [e1]; exact (y.tan τ k).2
  have h2 : ∀ k, (u k).left = spMap (epsMul (a k)) ≫ lf Y y _ (y.tan τ k) ≫ Y.m0.toSABMap.φ :=
    fun k => by rw [e1]; exact hu k
  have h3 : (List.ofFn u).prod.left = lf Y y w hw ≫ Y.m0.toSABMap.φ := hp.trans (lf_fst Y y w hw).symm
  have key := snd_comb_lift (φ := Y.m0.toSABMap.φ) Y.m0.toSABMap.cart (ptF_fst y) (fun k => lf Y y _ (y.tan τ k))
    (fun k => lf_snd Y y _ _) h1 a (lf Y y w hw) (lf_snd Y y w hw) u h2 h3 (Y.m.φ ⁻¹ᵁ V) hV ((Y.m.φ.app V).hom f)
  rw [valR_comp _ Y.m.φ, key]
  exact Finset.sum_congr rfl fun k _ => by rw [valR_comp _ Y.m.φ]
end GlobalTheory.ArcLie
