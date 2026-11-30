-- Prove2me | solution 1 for GlobalTheory.CommonField.HomOf.up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:22:06.464553+00:00
-- url     : https://prove2.me/submissions/0e7f6ee4-a264-4d57-8c77-370ac69c57d6

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_8a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolFibreIdCompCancel
import Definitions.hex_0e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomDerivativeClosure
import Definitions.hex_b8.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomDerivBaseChange
import Definitions.hex_81.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EllipticCurveLatticeBaseChangeStable
import Definitions.hex_2e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MultiplierIffExistsHom
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomDerivDescendsToNumberField
import Definitions.hex_95.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNumberFieldDefiningCmCurveHoms
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_8e.hex_36.Thm_GlobalTheory_existsUnique_isVecOver
import Theorems.hex_d1.hex_81.Thm_GlobalTheory_exists_isPolFibre
import Theorems.hex_dd.hex_48.Thm_GlobalTheory_hom_deriv_baseChange
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open scoped CategoryTheory.Obj UpperHalfPlane
open GlobalTheory GlobalTheory.CommonField
namespace GlobalTheory.CommonField
namespace HomOf
theorem _root_.solution (hB : Out.PolBaseChangeSt) {R R₀ R₁ : Type} [CommRing R] [CommRing R₀] [CommRing R₁]
    {ρ : R →+* R₀} {P : Out.PolAV (Sp R)} {v : epsR R ⟶ P.A} {Q : Out.PolAV (Sp R)} {t : epsR R ⟶ Q.A} {a : R₀}
    (h : HomOf ρ P v Q t a) (g : R₀ →+* R₁) : HomOf (g.comp ρ) P v Q t (g a) := by
  obtain ⟨P₀, φ, hφ⟩ := exists_isPolFibre hB ρ P
  obtain ⟨Q₀, ψ, hψ⟩ := exists_isPolFibre hB ρ Q
  obtain ⟨v₀, hv, -⟩ := existsUnique_isVecOver hφ.2.1.1 v
  obtain ⟨t₀, ht, -⟩ := existsUnique_isVecOver hψ.2.1.1 t
  obtain ⟨f, hf, hfa⟩ := h P₀ Q₀ φ ψ v₀ t₀ hφ hψ hv ht
  exact hom_deriv_baseChange R P Q v t R₀ ρ P₀ Q₀ φ ψ v₀ t₀ f a hφ hψ hv ht hf hfa R₁ g
end HomOf
end GlobalTheory.CommonField
