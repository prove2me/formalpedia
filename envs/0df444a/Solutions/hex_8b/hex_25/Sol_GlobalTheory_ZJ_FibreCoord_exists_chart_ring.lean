-- Prove2me | solution 1 for GlobalTheory.ZJ.FibreCoord.exists_chart_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:44:12.625154+00:00
-- url     : https://prove2.me/submissions/a7bc7337-e97d-420e-9907-7d559984c190

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_8d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FinrankOfIsStandardSmoothOfRelativeDimension
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_b7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemPadicAlgClValuationSubringIffNormLeOne
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_JacobsonClosedPointsToolsInt
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_1f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLocalCoordinates
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_a8.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCoordReducedFibreClosedPoint
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_6b.hex_63.Thm_GlobalTheory_AugCot_locally_iff_smoothOfRelativeDimension
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.FibreCoord
open TensorProduct
namespace GlobalTheory.ZJ.FibreCoord
theorem _root_.solution {G Z H : Scheme.{0}} (f : G ⟶ Z) {R S K : Type} [CommRing R] [CommRing S] [Field K]
    {g : ℕ} (α : R →+* S) (ρ : R →+* K) (iW : Sp S ⟶ G) (iV : Sp R ⟶ Z) [IsOpenImmersion iW] [IsOpenImmersion iV]
    (hsq : iW ≫ f = spMap α ≫ iV) (ζ : Sp K ⟶ Z) (hζ : ζ = spMap ρ ≫ iV) (h : H ⟶ pullback f ζ)
    [IsClosedImmersion h] [SmoothOfRelativeDimension g (h ≫ pullback.snd f ζ)]
    (hpt : ∀ x : Sp K ⟶ pullback f ζ, x ≫ pullback.snd f ζ = 𝟙 _ → ∃ c : Sp K ⟶ H, c ≫ h = x) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B) (β : S →+* B),
      RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension g) (algebraMap K B) ∧
      β.comp α = (algebraMap K B).comp ρ ∧ Algebra.adjoin K (Set.range β) = ⊤ ∧
      ∀ ψ' : S →+* K, ψ'.comp α = ρ → ∃ χ : B →ₐ[K] K, (χ : B →+* K).comp β = ψ' := by
  letI := α.toAlgebra
  letI := ρ.toAlgebra
  let T := K ⊗[R] S
  let j : Sp T ⟶ pullback f ζ := (pullbackSpecIso R K S).inv ≫ (pullbackSymmetry _ _).hom ≫
    pullback.map (spMap α) (spMap ρ) f ζ iW (𝟙 _) iV hsq.symm (by rw [hζ, Category.id_comp])
  haveI : IsOpenImmersion j := by
    dsimp only [j]
    infer_instance
  let iL : K →+* T := Algebra.TensorProduct.includeLeftRingHom
  let iR : S →+* T := (Algebra.TensorProduct.includeRight (R := R) (A := K) (B := S) : S →+* T)
  have hj1 : j ≫ pullback.fst f ζ = spMap iR ≫ iW := by
    simp only [j, Category.assoc, pullback.lift_fst]
    rw [pullbackSymmetry_hom_comp_fst_assoc, pullbackSpecIso_inv_snd_assoc]
  have hj2 : j ≫ pullback.snd f ζ = spMap iL := by
    simp only [j, Category.assoc, pullback.lift_snd, Category.comp_id]
    rw [pullbackSymmetry_hom_comp_snd, pullbackSpecIso_inv_fst]
  obtain ⟨I, e, he⟩ := IsClosedImmersion.Spec_iff.mp (inferInstance : IsClosedImmersion (pullback.snd h j))
  let I' : Ideal T := I
  have hmk : e.inv ≫ pullback.snd h j = spMap (Ideal.Quotient.mk I') := by
    rw [he, Iso.inv_hom_id_assoc]
  refine ⟨T ⧸ I', inferInstance, inferInstance, (Ideal.Quotient.mk I').comp iR, ?_, ?_, ?_, ?_⟩
  · rw [AugCot.locally_iff_smoothOfRelativeDimension]
    have : Spec.map (CommRingCat.ofHom (algebraMap K (T ⧸ I'))) =
        (e.inv ≫ pullback.fst h j) ≫ h ≫ pullback.snd f ζ := by
      rw [Category.assoc, pullback.condition_assoc, hj2, ← Category.assoc, hmk, ← Spec.map_comp]
      rfl
    rw [this]
    have := smoothOfRelativeDimension_comp 0 g (e.inv ≫ pullback.fst h j) (h ≫ pullback.snd f ζ)
    rwa [zero_add] at this
  · ext r
    change Ideal.Quotient.mk I' (1 ⊗ₜ algebraMap R S r) = Ideal.Quotient.mk I' (algebraMap R K r ⊗ₜ 1)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  · rw [eq_top_iff]
    rintro b -
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    induction b using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | tmul a s =>
      have : Ideal.Quotient.mk I' (a ⊗ₜ s) = a • Ideal.Quotient.mk I' (1 ⊗ₜ s) := by
        rw [← Ideal.Quotient.mkₐ_eq_mk K, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, _root_.mul_one]
      rw [this]
      exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self (f := (Ideal.Quotient.mk I').comp iR) s)) _
  · intro ψ' hψ'
    let ψa : S →ₐ[R] K := { ψ' with commutes' := fun r => congr($hψ' r) }
    let θ : T →ₐ[K] K := Algebra.TensorProduct.lift (AlgHom.id K K) ψa fun _ _ => Commute.all _ _
    have hθ : spMap (θ : T →+* K) ≫ spMap iL = 𝟙 _ := by
      rw [← Spec.map_comp, ← Spec.map_id]
      congr 1
      ext a
      exact θ.commutes a
    obtain ⟨c, hc⟩ := hpt (spMap (θ : T →+* K) ≫ j) (by rw [Category.assoc, hj2, hθ])
    let χ₀ : T ⧸ I' →+* K := (Spec.preimage (pullback.lift c _ hc ≫ e.hom)).hom
    have hχ : χ₀.comp (Ideal.Quotient.mk I') = θ := by
      have : spMap (χ₀.comp (Ideal.Quotient.mk I')) = spMap (θ : T →+* K) := by
        have h1 : spMap χ₀ = pullback.lift c _ hc ≫ e.hom := Spec.map_preimage _
        change Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I') ≫ CommRingCat.ofHom χ₀) = _
        rw [Spec.map_comp]
        change spMap χ₀ ≫ spMap (Ideal.Quotient.mk I') = _
        rw [h1, ← hmk, Category.assoc, Iso.hom_inv_id_assoc, pullback.lift_snd]
      exact congr($(Spec.map_injective this).hom)
    refine ⟨{ χ₀ with commutes' := fun a => ?_ }, ?_⟩
    · exact (congr($hχ (algebraMap K T a)) :).trans (θ.commutes a)
    · ext s
      have h3 : θ (1 ⊗ₜ s) = ψ' s := by
        simp only [θ, T, Algebra.TensorProduct.lift_tmul, map_one, _root_.one_mul]
        rfl
      exact (congr($hχ (1 ⊗ₜ s)) :).trans h3
end GlobalTheory.ZJ.FibreCoord
