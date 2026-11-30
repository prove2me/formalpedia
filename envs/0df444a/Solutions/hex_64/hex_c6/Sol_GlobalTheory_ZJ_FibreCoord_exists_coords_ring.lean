-- Prove2me | solution 1 for GlobalTheory.ZJ.FibreCoord.exists_coords_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:54:58.903296+00:00
-- url     : https://prove2.me/submissions/63491010-5da0-448f-b8f6-bec63d4b95d7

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
import Theorems.hex_cb.hex_b9.Thm_GlobalTheory_ZJ_FibreCoord_exists_local_generators
import Theorems.hex_f6.hex_5c.Thm_GlobalTheory_ZJ_FibreCoord_mem_nilradical_of_forall_algHom
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_72.hex_16.Thm_GlobalTheory_AugCot_smooth_of_locally
import Theorems.hex_b3.hex_37.Thm_GlobalTheory_LocalCoord_exists_local_coordinates
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_a0.hex_f0.Thm_GlobalTheory_isReduced_of_smooth_of_isIntegrallyClosed
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
theorem _root_.solution {R S K B : Type} [CommRing R] [CommRing S] [Field K] [IsAlgClosed K] [CommRing B]
    [Algebra K B] {g : ℕ} (α : R →+* S) (hα : α.FiniteType) (ψ : S →+* K) [Finite (S ⧸ RingHom.ker ψ)]
    (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension g) (algebraMap K B))
    (β : S →+* B) (hβ : β.comp α = (algebraMap K B).comp (ψ.comp α))
    (hgen : Algebra.adjoin K (Set.range β) = ⊤)
    (hpt : ∀ ψ' : S →+* K, ψ'.comp α = ψ.comp α → ∃ χ : B →ₐ[K] K, (χ : B →+* K).comp β = ψ') :
    ∃ (u : Fin g → S) (s : S), s ∉ RingHom.ker ψ ∧ (∀ i, u i ∈ RingHom.ker ψ) ∧
      ∀ a ∈ RingHom.ker ψ, s * a ∈ Ideal.span (Set.range u) ⊔ ((RingHom.ker (ψ.comp α)).map α).radical := by
  letI := α.toAlgebra
  haveI : Algebra.FiniteType R S := hα
  set P : Ideal R := RingHom.ker (ψ.comp α) with hP
  haveI : P.IsPrime := RingHom.ker_isPrime _
  haveI : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime _
  haveI : Finite (R ⧸ P) := Finite.of_injective _ (Ideal.quotientMap_injective (I := RingHom.ker ψ) (f := α))
  haveI hPm : P.IsMaximal := Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)
  have hmm : (RingHom.ker ψ).IsMaximal := Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)
  letI := Ideal.Quotient.field P
  let Q : Ideal S := P.map (algebraMap R S)
  letI : Algebra (R ⧸ P) K := (RingHom.kerLift (ψ.comp α)).toAlgebra
  haveI : Algebra.FiniteType (R ⧸ P) (S ⧸ Q) := Algebra.FiniteType.of_restrictScalars_finiteType R _ _
  letI : Algebra (R ⧸ P) B := ((algebraMap K B).comp (algebraMap (R ⧸ P) K)).toAlgebra
  haveI : IsScalarTower (R ⧸ P) K B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hβ' : ∀ r, β (α r) = algebraMap K B (ψ (α r)) := fun r => congr($hβ r)
  have hQβ : ∀ a ∈ Q, β a = 0 := by
    intro a ha
    refine (show Q ≤ RingHom.ker β from Ideal.map_le_iff_le_comap.mpr fun r hr => ?_) ha
    have hr' : ψ (α r) = 0 := hr
    change β (α r) = 0
    rw [hβ', hr', map_zero]
  have hQψ : Q ≤ RingHom.ker ψ := Ideal.map_le_iff_le_comap.mpr fun r hr => hr
  let β' : S ⧸ Q →ₐ[R ⧸ P] B :=
    { Ideal.Quotient.lift Q β hQβ with
      commutes' := fun r => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
        exact hβ' r }
  let φ : K ⊗[R ⧸ P] (S ⧸ Q) →ₐ[K] B := Algebra.TensorProduct.lift (Algebra.ofId K B) β' fun _ _ => Commute.all _ _
  have hφ : ∀ a : S, φ (1 ⊗ₜ Ideal.Quotient.mk Q a) = β a := fun a => by
    simp [φ, β']
  have hsurj : Function.Surjective φ := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← hgen]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨_, hφ a⟩
  have hker : RingHom.ker φ ≤ nilradical _ := by
    intro a ha
    refine mem_nilradical_of_forall_algHom (K := K) a fun χ' => ?_
    let ψ' : S →+* K := χ'.toRingHom.comp
      ((Algebra.TensorProduct.includeRight (R := R ⧸ P) (A := K) (B := S ⧸ Q)).toRingHom.comp (Ideal.Quotient.mk Q))
    obtain ⟨χ, hχ⟩ := hpt ψ' (by
      ext r
      have : (1 : K) ⊗ₜ[R ⧸ P] (Ideal.Quotient.mk Q (α r)) = algebraMap K _ (ψ (α r)) := by
        change (1 : K) ⊗ₜ[R ⧸ P] (algebraMap (R ⧸ P) (S ⧸ Q) (Ideal.Quotient.mk P r)) =
          (algebraMap (R ⧸ P) K (Ideal.Quotient.mk P r)) ⊗ₜ 1
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      change χ' ((1 : K) ⊗ₜ[R ⧸ P] (Ideal.Quotient.mk Q (α r))) = ψ (α r)
      rw [this, AlgHom.commutes]
      rfl)
    have e : χ.comp φ = χ' := by
      ext b
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      change χ (φ (1 ⊗ₜ Ideal.Quotient.mk Q b)) = χ' (1 ⊗ₜ Ideal.Quotient.mk Q b)
      rw [hφ]
      exact congr($hχ b)
    have ha' : φ a = 0 := ha
    rw [← e, AlgHom.comp_apply, ha', map_zero]
  obtain ⟨χ, hχ⟩ := hpt ψ rfl
  have hχ' : ∀ a, χ (β a) = ψ a := fun a => congr($hχ a)
  haveI := AugCot.smooth_of_locally h
  have hmem : ∀ a : S, Ideal.Quotient.mk Q a ∈ (RingHom.ker ψ).map (Ideal.Quotient.mk Q) ↔ a ∈ RingHom.ker ψ :=
    fun a => by
      rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hQψ]
  obtain ⟨u, s, hs, hu, hus⟩ := GlobalTheory.LocalCoord.exists_local_coordinates (R ⧸ P) (S ⧸ Q) K B φ χ g ((RingHom.ker ψ).map (Ideal.Quotient.mk Q))
    hsurj hker (fun a => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [hmem, hφ, hχ', RingHom.mem_ker])
    ((Ideal.map_eq_top_or_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective hmm).resolve_left fun ht =>
      hmm.ne_top (Ideal.eq_top_iff_one _ |>.mpr ((hmem 1).mp (ht ▸ trivial))))
    (exists_local_generators h χ) (isReduced_of_smooth_of_isIntegrallyClosed K B)
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  choose v hv using fun i => Ideal.Quotient.mk_surjective (u i)
  refine ⟨v, s, fun h => hs ((hmem s).mpr h), fun i => (hmem _).mp (hv i ▸ hu i), fun a ha => ?_⟩
  have h1 := hus _ ((hmem a).mpr ha)
  have h2 : Ideal.span (Set.range u) ⊔ nilradical (S ⧸ Q) =
      (Ideal.span (Set.range v) ⊔ Q.radical).map (Ideal.Quotient.mk Q) := by
    rw [Ideal.map_sup, Ideal.map_span, ← Set.range_comp, Ideal.map_radical_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]), Ideal.map_quotient_self]
    congr 3
    exact funext fun i => (hv i).symm
  rw [h2, ← map_mul, ← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_assoc, sup_eq_left.mpr (Ideal.le_radical (I := Q))] at h1
  exact h1
end GlobalTheory.ZJ.FibreCoord
