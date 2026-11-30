-- Prove2me | solution 1 for CrystallineSemistableComparison.P.cup_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:46:10.136196+00:00
-- url     : https://prove2.me/submissions/1d3ed43c-9a3f-422b-a136-ff2b00b662eb

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_f8.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TotalComplexPairingSign
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Theorems.hex_67.hex_e6.Thm_CrystallineSemistableComparison_Auxff_cup_eq
import Theorems.hex_d1.hex_1f.Thm_CrystallineSemistableComparison_Auxff_cxmap
import Theorems.hex_5e.hex_de.Thm_CrystallineSemistableComparison_Auxff_term_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
namespace CrystallineSemistableComparison.P
theorem _root_.solution : ∀ {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C'] {F₁ : C ⥤ ModuleCat.{w} R} {F₂ : C ⥤ ModuleCat.{w'} R} {F₃ : C ⥤ ModuleCat.{w''} R} {E₁ : C' ⥤ ModuleCat.{t} R'} {E₂ : C' ⥤ ModuleCat.{t'} R'} {E₃ : C' ⥤ ModuleCat.{u''} R'} (P : Pairing F₁ F₂ F₃) (Q : Pairing E₁ E₂ E₃) (G : C' ⥤ C) (τ₁ : ∀ T, F₁.obj (G.obj T) →ₛₗ[σ] E₁.obj T) (τ₂ : ∀ T, F₂.obj (G.obj T) →ₛₗ[σ] E₂.obj T) (τ₃ : ∀ T, F₃.obj (G.obj T) →ₛₗ[σ] E₃.obj T) h₁ h₂ h₃, (∀ T x y, τ₃ T (P.μ _ x y) = Q.μ T (τ₁ T x) (τ₂ T y)) → ∀ {p q n : ℕ} (h : p + q = n) x y, (Mor.mk G τ₃ h₃ : Mor F₃ E₃ σ).pull n (P.cup h x y) = Q.cup h ((Mor.mk G τ₁ h₁ : Mor F₁ E₁ σ).pull p x) ((Mor.mk G τ₂ h₂ : Mor F₂ E₂ σ).pull q y) := by
  intro R R' _ _ σ C _ C' _ F₁ F₂ F₃ E₁ E₂ E₃ P Q G τ₁ τ₂ τ₃ h₁ h₂ h₃ hμ p q n h x y
  rw [CrystallineSemistableComparison.Auxff.cup_eq, CrystallineSemistableComparison.Auxff.cup_eq]
  refine CrystallineSemistableComparison.Auxff.cxmap (CrystallineSemistableComparison.Auxff.toCx P) (CrystallineSemistableComparison.Auxff.toCx Q) (Mor.mk G τ₁ h₁ : Mor F₁ E₁ σ).hom
    (Mor.mk G τ₂ h₂ : Mor F₂ E₂ σ).hom (Mor.mk G τ₃ h₃ : Mor F₃ E₃ σ).hom ?_ h x y
  intro p q n h f g
  funext s
  exact (hμ _ _ _).trans (congrArg₂ (fun a b => Q.μ _ a b)
    (CrystallineSemistableComparison.Auxff.term_pull (Mor.mk G τ₁ h₁ : Mor F₁ E₁ σ) s f _ _)
    (CrystallineSemistableComparison.Auxff.term_pull (Mor.mk G τ₂ h₂ : Mor F₂ E₂ σ) s g _ _))
end CrystallineSemistableComparison.P
