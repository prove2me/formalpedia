-- Prove2me | solution 1 for GlobalTheory.Amb.isOpenImmersion_prodChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:59:07.189824+00:00
-- url     : https://prove2.me/submissions/bded71e8-73a2-443f-936a-0af3801661a8

import Mathlib
import Definitions.hex_9b.hex_10.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyDef
import Definitions.hex_50.hex_3d.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyPb
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct
open GlobalTheory GlobalTheory.Amb
variable {k : Type} [CommRing k]
variable {X Y : Scheme.{0}} (f : X ⟶ Sp k) (g : Y ⟶ Sp k) {σ τ : Type}
variable {f g} {e : Sp (MvPolynomial σ k) ⟶ X} {e' : Sp (MvPolynomial τ k) ⟶ Y}
  {he : e ≫ f = spMap (MvPolynomial.C : k →+* MvPolynomial σ k)}
  {he' : e' ≫ g = spMap (MvPolynomial.C : k →+* MvPolynomial τ k)}
namespace GlobalTheory.Amb
theorem _root_.solution [IsOpenImmersion e] [IsOpenImmersion e'] :
    IsOpenImmersion (prodChart f g e e' he he') := by
  unfold prodChart
  have : IsIso (CommRingCat.ofHom (sumTensEquiv (k := k) σ τ).symm.toRingHom) :=
    (sumTensEquiv (k := k) σ τ).symm.toCommRingCatIso.isIso_hom
  have : IsIso (spMap (sumTensEquiv (k := k) σ τ).symm.toRingHom) := inferInstanceAs (IsIso (Spec.map _))
  have : IsOpenImmersion (pullback.map (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial σ k))))
      (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial τ k)))) f g e e' (𝟙 _)
      (by rw [Category.comp_id, he]; rfl) (by rw [Category.comp_id, he']; rfl)) :=
    Scheme.pullback_map_isOpenImmersion _ _ _ _ _ _ _ _ _
  infer_instance
end GlobalTheory.Amb
