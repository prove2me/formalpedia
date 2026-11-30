-- Prove2me | solution 1 for PositivityTheory.Xgn.hodge_character_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:48:09.566661+00:00
-- url     : https://prove2.me/submissions/cfdaf94a-8745-4fba-9f1b-92ddf4971ff6

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e5.hex_24.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_HodgeCharacterGeneric
import Theorems.hex_fd.hex_3d.Thm_PositivityTheory_Xgn_HodgeCharacterGeneric_charpoly_eq
import Theorems.hex_92.hex_dd.Thm_PositivityTheory_Xgn_HodgeCharacterGeneric_charpoly_lmul
import Theorems.hex_43.hex_a6.Thm_PositivityTheory_Xgn_HodgeCharacterGeneric_charpoly_rhoH
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [StarRing (𝓞 E)] (K : Type) [Field K] [CharZero K] (d r : ℕ) (B : Germ.FB K d (𝓞 E)) (ρ : 𝓞 E →+* Module.End K (Fin d → K)), (∀ a v, ρ a v = (rho B a).mulVec v) → Nat.card (E →+* K) = Module.finrank ℚ E → (∀ s s' : E →+* K, (∀ a : 𝓞 E, s' (a : E) = s ((star a : 𝓞 E) : E)) → Module.finrank K (HT.eigSp ρ s) + Module.finrank K (HT.eigSp ρ s') = r) → HChar B r := by
  classical
  intro E _ _ _ K _ _ d r B ρ hρ h hdim
  have hinj : ∀ s : E →+* K,
      Function.Injective (s.comp ((algebraMap (𝓞 E) E).comp (starRingEnd (𝓞 E)))) :=
    fun s x y hxy => star_injective (IsFractionRing.injective (𝓞 E) E (s.injective hxy))
  let φ : (E →+* K) → (E →+* K) := fun s => IsFractionRing.lift (hinj s)
  have hφ : ∀ s (x : 𝓞 E), φ s (algebraMap (𝓞 E) E x) = s (algebraMap (𝓞 E) E (star x)) :=
    fun s x => IsFractionRing.lift_algebraMap (hinj s) x
  have hφφ : ∀ s, φ (φ s) = s := fun s =>
    IsFractionRing.ringHom_ext (A := 𝓞 E) fun x => by rw [hφ, hφ, star_star]
  have hbij : Function.Bijective φ := Function.Involutive.bijective hφφ
  have hsum : ∀ s, Module.finrank K (HT.eigSp ρ s) + Module.finrank K (HT.eigSp ρ (φ s)) = r :=
    fun s => hdim s (φ s) fun a => hφ s a
  have hrho : ∀ a, (rho B a).charpoly = (ρ a).charpoly := by
    intro a
    rw [← Matrix.charpoly_toLin']
    congr 1
    exact LinearMap.ext fun v => by rw [Matrix.toLin'_apply, hρ]
  obtain ⟨hc, -⟩ := PositivityTheory.Xgn.HodgeCharacterGeneric.charpoly_eq h ρ
  intro a
  rw [PositivityTheory.Xgn.HodgeCharacterGeneric.charpoly_rhoH, hrho, hrho, hc, hc,
    PositivityTheory.Xgn.HodgeCharacterGeneric.charpoly_lmul h, ← Finset.prod_pow]
  have h2 : ∏ s : E →+* K, (Polynomial.X - Polynomial.C (s ((star a : 𝓞 E) : E))) ^
        Module.finrank K (HT.eigSp ρ s) =
      ∏ s : E →+* K, (Polynomial.X - Polynomial.C (s (a : E))) ^
        Module.finrank K (HT.eigSp ρ (φ s)) := by
    symm
    refine Fintype.prod_bijective φ hbij _ _ fun s => ?_
    have := hφ s (star a)
    rw [star_star] at this
    simp only [this]
  rw [h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [← pow_add, hsum s]
end PositivityTheory.Xgn
