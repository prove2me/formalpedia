-- Prove2me | solution 1 for GlobalTheory.isIso_restrict_of_bijective_geomPts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:15:23.145092+00:00
-- url     : https://prove2.me/submissions/27f231bc-4b01-4b28-9427-fe8da382f5a1

import Mathlib
import Definitions.hex_ce.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegrallyClosedInFractionFieldPowerSeries
import Definitions.hex_d7.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenIsoOfBijectiveGeom
import Theorems.hex_e9.hex_36.Thm_GlobalTheory_GeomBijIso_exists_point_over
import Theorems.hex_6e.hex_f7.Thm_GlobalTheory_GeomBijIso_injective_of_geomPts
import Theorems.hex_c5.hex_f0.Thm_GlobalTheory_GeomBijIso_isIso_SpecMap_residue_genericPoint
import Theorems.hex_f7.hex_07.Thm_GlobalTheory_GeomBijIso_surjective_of_geomPts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open GlobalTheory
open GeomBijIso
namespace GlobalTheory
theorem _root_.solution : ∀ (K : Type) [Field K] [CharZero K] (X T : Scheme.{0})
    [IsIntegral X] [IsIntegral T] (f : X ⟶ T) (q : T ⟶ Spec (.of K)), LocallyOfFiniteType f →
    LocallyQuasiFinite f → IsSeparated f → QuasiCompact f →
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ T),
      ∃! x : Spec (.of Ω) ⟶ X, x ≫ f = t) → ∃ U : T.Opens, Nonempty U ∧ IsIso (f ∣_ U) := by
  intro K _ _ X T _ _ f q hl _ hs _ hb
  have hinj : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω],
      Function.Injective fun a : Spec (.of Ω) ⟶ X ↦ a ≫ f :=
    fun Ω _ _ a b h ↦ (hb Ω (a ≫ f)).unique rfl h.symm
  have hfi : Function.Injective f := injective_of_geomPts f q hinj
  obtain ⟨x, hx⟩ := surjective_of_geomPts f hb (genericPoint T)
  obtain ⟨x₀, hx₀, -⟩ := exists_point_over f q hinj _ x hx
  have := isIso_SpecMap_residue_genericPoint T
  let φ : Spec (T.presheaf.stalk (genericPoint T)) ⟶ X :=
    inv (Spec.map (T.residue (genericPoint T))) ≫ x₀
  have hφ : φ ≫ f = T.fromSpecStalk (genericPoint T) ≫ 𝟙 T := by
    simp only [φ, Category.assoc, hx₀, Scheme.fromSpecResidueField, IsIso.inv_hom_id_assoc,
      Category.comp_id]
  obtain ⟨U, hηU, g, -, hg⟩ := spread_out_of_isGermInjective' (sX := 𝟙 T) (sY := f) φ hφ
  refine ⟨U, ⟨⟨_, hηU⟩⟩, ?_⟩
  have hrange : Set.range g ⊆ Set.range (f ⁻¹ᵁ U).ι := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    show f (g p) ∈ U
    rw [← Scheme.Hom.comp_apply, hg, Category.comp_id]
    exact p.2
  let g' : U.toScheme ⟶ (f ⁻¹ᵁ U).toScheme := IsOpenImmersion.lift (f ⁻¹ᵁ U).ι g hrange
  have hg' : g' ≫ (f ∣_ U) = 𝟙 _ := by
    rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, IsOpenImmersion.lift_fac_assoc, hg,
      Category.comp_id, Category.id_comp]
  have : IsClosedImmersion (g' ≫ (f ∣_ U)) := by rw [hg']; infer_instance
  have : IsClosedImmersion g' := IsClosedImmersion.of_comp g' (f ∣_ U)
  have : Surjective g' := by
    refine ⟨fun y ↦ ⟨(f ∣_ U) y, ?_⟩⟩
    apply (f ⁻¹ᵁ U).ι.isOpenEmbedding.injective
    apply hfi
    have key : ∀ z, f ((f ⁻¹ᵁ U).ι z) = U.ι ((f ∣_ U) z) := fun z ↦ by
      rw [← Scheme.Hom.comp_apply, ← morphismRestrict_ι, Scheme.Hom.comp_apply]
    rw [key, key, ← Scheme.Hom.comp_apply g', hg']
    rfl
  have : IsIso g' := isIso_of_isClosedImmersion_of_surjective g'
  have : IsIso (g' ≫ (f ∣_ U)) := by rw [hg']; infer_instance
  exact IsIso.of_isIso_comp_left g' (f ∣_ U)
end GlobalTheory
