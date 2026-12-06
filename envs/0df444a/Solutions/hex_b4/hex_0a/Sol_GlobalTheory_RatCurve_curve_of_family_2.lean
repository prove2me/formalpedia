-- Prove2me | solution 2 for GlobalTheory.RatCurve.curve_of_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T19:44:40.904+00:00
-- url     : https://prove2.me/submissions/af96e5a1-ca2b-40e5-b5be-c687168d1c38

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_ad.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_InfiniteTorsionOrCocharacterOfArcAtInfinity
import Definitions.hex_20.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsProperOfPowerSeriesArcsOverAlgClosed
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_57.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonconstantRationalCurveNonproperGroup
import Theorems.hex_62.hex_63.Thm_GlobalTheory_RatCurve_exists_algHom_of_family
import Theorems.hex_e9.hex_f8.Thm_GlobalTheory_SS_ArcInf_algOverHom_comp
import Theorems.hex_27.hex_9d.Thm_GlobalTheory_SS_ArcInf_algOverHom_left
import Theorems.hex_dd.hex_4d.Thm_GlobalTheory_SS_ArcInf_eq_of_comp_eq
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.RatCurve
open GlobalTheory.SS GlobalTheory.SS.ArcInf
variable {k : Type} [Field k]
variable [Infinite k] {G : Over (Sp k)} [GrpObj G] {A : Type} [CommRing A] [Algebra k A]
  {j : algOver k A ⟶ G} {ε : A →ₐ[k] k} {r : ℕ} {f : Fin r → A}
namespace GlobalTheory.RatCurve
theorem _root_.solution (hc : IsChart G j ε f) {Pd : Polynomial k} (hPd : Pd ≠ 0)
    (P : Fin r → Polynomial k) (ψ : k → (A →ₐ[k] k))
    (hψ : ∀ t, Pd.eval t ≠ 0 → ∀ i, ψ t (f i) * Pd.eval t = (P i).eval t) {t₁ t₂ : k}
    (h₁ : Pd.eval t₁ ≠ 0) (h₂ : Pd.eval t₂ ≠ 0) (hne : ψ t₁ ≠ ψ t₂) :
    ∃ (P : Polynomial k) (_ : P ≠ 0) (u : Sp (Localization.Away P) ⟶ G.left)
      (a b : Localization.Away P →ₐ[k] k), u ≫ G.hom = spMap (algebraMap k (Localization.Away P)) ∧
      spMap a.toRingHom ≫ u ≠ spMap b.toRingHom ≫ u := by
  obtain ⟨Ψ, hΨ⟩ := exists_algHom_of_family hc hPd P ψ hψ
  refine ⟨Pd, hPd, (algOverHom Ψ ≫ j).left, evAway Pd t₁ h₁, evAway Pd t₂ h₂, Over.w _, fun e => hne ?_⟩
  have key : ∀ t (ht : Pd.eval t ≠ 0), spMap (evAway Pd t ht).toRingHom ≫ (algOverHom Ψ ≫ j).left =
      (algOverHom (ψ t) ≫ j).left := fun t ht => by
    rw [← hΨ t ht, algOverHom_comp, Over.comp_left, Over.comp_left, Over.comp_left, algOverHom_left]
    rfl
  rw [key, key] at e
  exact eq_of_comp_eq hc.1 (Over.OverMorphism.ext e)
end GlobalTheory.RatCurve
