-- Prove2me | solution 1 for GlobalTheory.TorsionModel.exists_integral_points
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:25:44.700649+00:00
-- url     : https://prove2.me/submissions/db361b3b-7ede-47de-9823-5dd8c2be63ac

import Mathlib
import Definitions.hex_d2.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPureBCId
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoeffCurveOver
import Definitions.hex_02.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmEllipticCurveIntegersWithPeriod
import Definitions.hex_c0.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EllPullExistsOAct
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomExtDvrOfCardTorsion
import Definitions.hex_83.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsUnconditional
import Definitions.hex_6e.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCmEllipticCurveGaloisTorsionSections
import Theorems.hex_d2.hex_a6.Thm_GlobalTheory_Ex_UnifModel_spMap_comp
import Theorems.hex_7e.hex_6f.Thm_GlobalTheory_TorsionModel_exists_finite_ring
import Theorems.hex_3b.hex_ed.Thm_GlobalTheory_TorsionModel_exists_galois
import Theorems.hex_c1.hex_98.Thm_GlobalTheory_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PureLift
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.TorsionModel
theorem solution (hM : Out.MulNSt) {R : Type} [CommRing R] [Module.Finite ℤ R] (P : Out.PolAV (Sp R))
    (σ : R →+* ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (N : IntermediateField ℚ ℂ) (_ : NumberField N) (_ : IsGalois ℚ N) (f : R →+* 𝓞 N),
      ((algebraMap N ℂ).comp (algebraMap (𝓞 N) N)).comp f = σ ∧ ∀ x : Over.mk (spMap σ) ⟶ P.A, x ^ n = 1 →
        ∃ y : Over.mk (spMap f) ⟶ P.A, y ^ n = 1 ∧
          spMap ((algebraMap N ℂ).comp (algebraMap (𝓞 N) N)) ≫ y.left = x.left := by
  have : IsNoetherianRing R := IsNoetherianRing.of_finite ℤ R
  have := (hM _ P n hn).1
  let η₀ : Sp R ⟶ P.A.left := (η[P.A]).left
  have hη : η₀ ≫ P.A.hom = 𝟙 _ := Over.w η[P.A]
  have hw : (Out.mulA P.A n).left ≫ P.A.hom = P.A.hom := Over.w _
  have key : ∀ {T : Over (Sp R)} (x : T ⟶ P.A), x ^ n = 1 ↔ x.left ≫ (Out.mulA P.A n).left = T.hom ≫ η₀ := by
    intro T x
    have e₁ : x ≫ Out.mulA P.A n = x ^ n := by rw [Out.mulA, MonObj.comp_pow, Category.comp_id]
    have e₂ : (1 : T ⟶ P.A).left = T.hom ≫ η₀ := by rw [Hom.one_def]; simp [η₀]
    rw [← Over.comp_left, e₁, ← e₂]
    exact ⟨fun h => by rw [h], Over.OverMorphism.ext⟩
  obtain ⟨B, _, g, e, hg, he⟩ := exists_finite_ring (pullback.snd (Out.mulA P.A n).left η₀)
  have : Module.Finite ℤ B := by
    have h := RingHom.Finite.comp hg (RingHom.finite_algebraMap.2 (inferInstance : Module.Finite ℤ R))
    rw [RingHom.ext_int (g.comp _) (algebraMap ℤ B)] at h
    exact RingHom.finite_algebraMap.1 h
  obtain ⟨N, _, _, hN⟩ := exists_galois B
  have main : ∀ x : Over.mk (spMap σ) ⟶ P.A, x ^ n = 1 → ∃ χ' : B →+* 𝓞 N,
      (∀ r, ((algebraMap N ℂ).comp (algebraMap (𝓞 N) N)) (χ' (g r)) = σ r) ∧
      spMap ((algebraMap N ℂ).comp (algebraMap (𝓞 N) N)) ≫ spMap χ' ≫ e.hom ≫ pullback.fst _ _ = x.left := by
    intro x hx
    obtain ⟨χ, hχ⟩ := Spec.map_surjective (pullback.lift x.left (spMap σ) ((key x).1 hx) ≫ e.inv)
    obtain ⟨χ', h⟩ := hN χ.hom
    have e₁ : spMap ((algebraMap N ℂ).comp (algebraMap (𝓞 N) N)) ≫ spMap χ' = Spec.map χ :=
      Ex.UnifModel.spMap_comp fun r => congr($h r)
    refine ⟨χ', fun r => ?_, by rw [reassoc_of% e₁, hχ, Category.assoc, e.inv_hom_id_assoc, pullback.lift_fst]⟩
    have e₂ : Spec.map χ ≫ spMap g = spMap σ := by
      rw [← he, hχ, Category.assoc, e.inv_hom_id_assoc, pullback.lift_snd]
    rw [← Spec.map_comp] at e₂
    exact (congr($h (g r))).trans (congrArg (fun f => f.hom r) (Spec.map_injective e₂))
  obtain ⟨χ₀, h₀, -⟩ := main 1 (one_pow n)
  refine ⟨N, inferInstance, inferInstance, χ₀.comp g, RingHom.ext h₀, fun x hx => ?_⟩
  obtain ⟨χ', h₁, h₂⟩ := main x hx
  have e₁ : spMap χ' ≫ spMap g = spMap (χ₀.comp g) := Ex.UnifModel.spMap_comp fun r =>
    RingOfIntegers.coe_injective ((algebraMap N ℂ).injective ((h₁ r).trans (h₀ r).symm))
  have e₂ : (spMap χ' ≫ e.hom ≫ pullback.fst _ _) ≫ (Out.mulA P.A n).left = spMap (χ₀.comp g) ≫ η₀ := by
    rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% he, reassoc_of% e₁]
  exact ⟨Over.homMk (spMap χ' ≫ e.hom ≫ pullback.fst _ _) (by
    rw [← hw, ← Category.assoc, e₂, Category.assoc, hη]; exact Category.comp_id _), (key _).2 e₂, h₂⟩
