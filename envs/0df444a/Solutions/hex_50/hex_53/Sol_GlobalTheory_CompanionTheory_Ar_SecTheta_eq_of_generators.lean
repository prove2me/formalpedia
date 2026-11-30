-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SecTheta.eq_of_generators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:30:19.797811+00:00
-- url     : https://prove2.me/submissions/22fa3e66-dfe5-4bc0-ac26-f51b13a10695

import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_e6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_SectionsPowThetaFunctions
import Definitions.hex_5a.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsThetaBasisOfFactor
import Theorems.hex_13.hex_cd.Thm_GlobalTheory_TangentOrigin_ext_evalPt
import Theorems.hex_51.hex_a2.Thm_P2M_GlobalTheory_valAt__appLE_1af07a5a9e22
import Theorems.hex_24.hex_a4.Thm_P2M_GlobalTheory_valAt__eq_valAtHom_eb5802171cfc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SecTheta
variable {X Y : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.Ar.SecTheta
theorem _root_.solution {B : Scheme.{0}} (h : Y ⟶ B) {W : Y.Opens} (hW : IsAffineOpen W) {n : ℕ}
    (r : Fin n → Γ(Y, W))
    (hs : Function.Surjective (MvPolynomial.eval₂Hom (h.appLE ⊤ W le_top).hom r))
    {y₁ y₂ : Sp ℂ ⟶ Y} (h₁ : ⊤ ≤ y₁ ⁻¹ᵁ W) (h₂ : ⊤ ≤ y₂ ⁻¹ᵁ W) (hb : y₁ ≫ h = y₂ ≫ h)
    (hr : ∀ j, valAt' y₁ W (r j) = valAt' y₂ W (r j)) : y₁ = y₂ := by
  refine GlobalTheory.TangentOrigin.ext_evalPt hW h₁ h₂ (RingHom.ext fun f => ?_)
  obtain ⟨p, rfl⟩ := hs f
  have key : (GlobalTheory.valAtHom y₁ W h₁).comp (MvPolynomial.eval₂Hom (h.appLE ⊤ W le_top).hom r) =
      (GlobalTheory.valAtHom y₂ W h₂).comp (MvPolynomial.eval₂Hom (h.appLE ⊤ W le_top).hom r) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      rw [← GlobalTheory.valAt'_eq_valAtHom y₁ h₁, ← GlobalTheory.valAt'_eq_valAtHom y₂ h₂,
        GlobalTheory.valAt'_appLE y₁ h ⊤ W le_top a h₁, GlobalTheory.valAt'_appLE y₂ h ⊤ W le_top a h₂, hb]
    · intro j
      simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
      rw [← GlobalTheory.valAt'_eq_valAtHom y₁ h₁, ← GlobalTheory.valAt'_eq_valAtHom y₂ h₂, hr]
  exact RingHom.congr_fun key p
end GlobalTheory.CompanionTheory.Ar.SecTheta
