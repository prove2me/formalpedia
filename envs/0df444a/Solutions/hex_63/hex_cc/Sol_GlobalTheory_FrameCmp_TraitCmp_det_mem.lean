-- Prove2me | solution 1 for GlobalTheory.FrameCmp.TraitCmp.det_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:44:26.590408+00:00
-- url     : https://prove2.me/submissions/395ef832-7424-4fdf-bd91-013bbc97ba1e

import Mathlib
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_4d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoOfAmpleDeterminantFrames
import Theorems.hex_0d.hex_0e.Thm_GlobalTheory_FrameCmp_Ind_unique
import Theorems.hex_f2.hex_7c.Thm_GlobalTheory_FrameCmp_spMap_comp
import Theorems.hex_05.hex_95.Thm_GlobalTheory_FrameCmp_TraitCmp_field
import Theorems.hex_15.hex_98.Thm_GlobalTheory_FrameCmp_mem_of_completion
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_c4.hex_00.Thm_GlobalTheory_mem_range_algebraMap_iff_forall_height_eq_one
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.FrameCmp
variable {Z : Scheme.{0}} (P : Probes Z)
variable {P} {R R' : Type} [CommRing R] [CommRing R'] {l m n : ℕ}
variable {x : Sp R ⟶ Z} {b : Fin n → P.F} {b' : Fin m → P.F} {b'' : Fin l → P.F}
namespace GlobalTheory.FrameCmp
namespace TraitCmp
theorem _root_.solution [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] [CharZero R] {b' : Fin n → P.F}
    (h : TraitCmp x b b') {M} (hM : Rel (spMap (algebraMap R (FractionRing R)) ≫ x) b' M b) :
    ∃ a, algebraMap R (FractionRing R) a = M.det := by
  refine (mem_range_algebraMap_iff_forall_height_eq_one (A := R) (K := FractionRing R) M.det).2 fun p _ hp => ?_
  set V := primeLocalSubalgebra (FractionRing R) p
  have : IsDiscreteValuationRing V := isDiscreteValuationRing_of_height_eq_one p hp V
  let W := AdicCompletion (IsLocalRing.maximalIdeal V) V
  have hVW : Function.Injective (algebraMap V W) := algebraMap_adicCompletion_injective_of_dvr V
  have hRV : Function.Injective (algebraMap R V) := fun a c e =>
    IsFractionRing.injective R (FractionRing R) (congrArg Subtype.val e)
  let φ : R →+* W := (algebraMap V W).comp (algebraMap R V)
  have hφ : Function.Injective φ := hVW.comp hRV
  have hW : GlobalTheory.LN.CDvr W := ⟨inferInstance, inferInstance, charZero_of_injective_ringHom hφ⟩
  have hi : Function.Injective ((algebraMap W (FractionRing W)).comp (algebraMap V W)) :=
    (IsFractionRing.injective W (FractionRing W)).comp hVW
  let γ : FractionRing R →+* FractionRing W := IsFractionRing.lift (A := V) hi
  have hγ : ∀ v : V, γ (algebraMap V _ v) = algebraMap W _ (algebraMap V W v) := fun v =>
    IsFractionRing.lift_algebraMap hi v
  have e : γ.comp (algebraMap R (FractionRing R)) = (algebraMap W (FractionRing W)).comp φ :=
    RingHom.ext fun r => hγ (algebraMap R V r)
  obtain ⟨-, -, ⟨N, hN⟩, -⟩ := h W hW φ hφ
  have h₁ := hM.map γ
  have h₂ := hN.map (algebraMap W (FractionRing W))
  rw [← Category.assoc, spMap_comp] at h₁ h₂
  rw [e] at h₁
  have hMN := (h.field _ ((IsFractionRing.injective W (FractionRing W)).comp hφ)).1.unique h₁ h₂
  obtain ⟨v, hv⟩ := mem_of_completion (K := FractionRing R) (algebraMap V W) (fun v hv => by
      by_contra hn
      have : algebraMap V W v ∈ IsLocalRing.maximalIdeal W := by
        rw [AdicCompletion.maximalIdeal_eq_map]; exact Ideal.mem_map_of_mem _ hn
      exact this hv) γ hγ M.det N.det (by
    rw [RingHom.map_det, RingHom.map_det]; exact congrArg Matrix.det hMN)
  rw [← hv]; exact v.2
end TraitCmp
end GlobalTheory.FrameCmp
