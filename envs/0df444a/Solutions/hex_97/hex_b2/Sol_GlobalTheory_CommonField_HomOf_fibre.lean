-- Prove2me | solution 1 for GlobalTheory.CommonField.HomOf.fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:36:30.561898+00:00
-- url     : https://prove2.me/submissions/d3836297-9f55-4c71-8c3d-5d380ce8277c

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_8a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolFibreIdCompCancel
import Definitions.hex_0e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomDerivativeClosure
import Definitions.hex_b8.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomDerivBaseChange
import Definitions.hex_81.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EllipticCurveLatticeBaseChangeStable
import Definitions.hex_2e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MultiplierIffExistsHom
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomDerivDescendsToNumberField
import Definitions.hex_95.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNumberFieldDefiningCmCurveHoms
import Theorems.hex_f3.hex_a6.Thm_GlobalTheory_PolFibre_vec_iff
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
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
theorem _root_.solution {R R₀ R₁ : Type} [CommRing R] [CommRing R₀] [CommRing R₁]
    {f : R →+* R₀} {g : R₀ →+* R₁} {P : Out.PolAV (Sp R)} {v : epsR R ⟶ P.A} {Q : Out.PolAV (Sp R)}
    {t : epsR R ⟶ Q.A} {a : R₁} (h : HomOf (g.comp f) P v Q t a)
    {P₀ Q₀ : Out.PolAV (Sp R₀)} {φ : P₀.A.left ⟶ P.A.left} {ψ : Q₀.A.left ⟶ Q.A.left} {v₀ : epsR R₀ ⟶ P₀.A}
    {t₀ : epsR R₀ ⟶ Q₀.A} (hφ : IsPolFibre f P P₀ φ) (hψ : IsPolFibre f Q Q₀ ψ) (hv : IsVecOver f φ v v₀)
    (ht : IsVecOver f ψ t t₀) : HomOf g P₀ v₀ Q₀ t₀ a := by
  intro P₁ Q₁ φ₁ ψ₁ v₁ t₁ h₁ h₂ h₃ h₄
  have w₁ : φ₁ ≫ P₀.A.hom = P₁.A.hom ≫ spMap g := h₁.2.1.1.w
  have w₂ : ψ₁ ≫ Q₀.A.hom = Q₁.A.hom ≫ spMap g := h₂.2.1.1.w
  exact h P₁ Q₁ (φ₁ ≫ φ) (ψ₁ ≫ ψ) v₁ t₁ (PolFibre.comp hφ h₁) (PolFibre.comp hψ h₂)
    ((PolFibre.vec_iff hφ.2.1.1 w₁ hv).1 h₃) ((PolFibre.vec_iff hψ.2.1.1 w₂ ht).1 h₄)
end HomOf
end GlobalTheory.CommonField
