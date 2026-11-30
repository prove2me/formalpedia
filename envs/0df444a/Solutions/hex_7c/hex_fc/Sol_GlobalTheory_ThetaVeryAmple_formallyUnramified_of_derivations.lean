-- Prove2me | solution 1 for GlobalTheory.ThetaVeryAmple.formallyUnramified_of_derivations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:27:04.750609+00:00
-- url     : https://prove2.me/submissions/16c98b8a-3f65-400d-ad30-2ff0679c858f

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_e7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EqZeroOfSemicharacterMultiplier
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_99.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_MemThetaDomainIffIsSiegelAddTranspose
import Definitions.hex_98.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsMulDotProductLeOfIsCompactThetaDomain
import Definitions.hex_33.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_DifferentiableOnThetaProdOfNormal
import Definitions.hex_89.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ClassicalThetaLevelAndLinearIndependent
import Definitions.hex_14.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_RiemannThetaLevelOneNeZero
import Definitions.hex_39.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsApplySubSmulNeZeroAndApplyAddNeZero
import Definitions.hex_b6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_MulVecOfRealVecAddMemSpanPeriodLattice
import Definitions.hex_fd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_MemPeriodLatticeOfThetaTranslateEqUnitMul
import Definitions.hex_6b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_LevelThreeSeparatesPoints
import Definitions.hex_36.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_LevelThreeSeparatesTangentVectors
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_c7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsTestFunctionsSubsetOfMemNhds
import Definitions.hex_ea.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEtaleCoordsVanishing
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_8f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FderivEqMulOfMemSpan
import Definitions.hex_19.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_RelAmpleThetaBundleProjectiveModel
import Definitions.hex_77.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_MemPeriodLatticeOfExpThetaLinForm
import Definitions.hex_bd.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FormallyUnramifiedOfDerivations
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Complex Matrix Filter Topology
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open scoped BigOperators Real
open GlobalTheory GlobalTheory.ThetaVeryAmple
open ProjModelDim TangentOrigin
namespace GlobalTheory.ThetaVeryAmple
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] (c : ℂ →+* B) (hc : c.FiniteType)
    (β : A →+* B) (hβ : β.FiniteType)
    (H : ∀ e : B →+* ℂ, (∀ a, e (c a) = a) → ∀ D : B →+ ℂ, (∀ f f', D (f * f') = e f * D f' + e f' * D f) →
      (∀ a, D (β a) = 0) → D = 0) : β.FormallyUnramified := by
  algebraize [β, c]
  refine ⟨?_⟩
  by_contra hne
  have : Nontrivial Ω[B⁄A] := not_subsingleton_iff_nontrivial.1 hne
  obtain ⟨N, hN, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule B Ω[B⁄A])).resolve_left bot_ne_top
  obtain ⟨I, hI, ⟨ψ⟩⟩ := isSimpleModule_iff_quot_maximal.1 (isSimpleModule_iff_isCoatom.2 hN)
  let := Ideal.Quotient.field I
  have : Module.Finite ℂ (B ⧸ I) := finite_of_finite_type_of_isJacobsonRing _ _
  let ε : ℂ ≃+* B ⧸ I := RingEquiv.ofBijective (algebraMap ℂ (B ⧸ I)) IsAlgClosed.algebraMap_bijective_of_isIntegral
  let χ : Ω[B⁄A] →ₗ[B] B ⧸ I := ψ.toLinearMap ∘ₗ N.mkQ
  let D : B →+ ℂ := ε.symm.toAddMonoidHom.comp
    (χ.toAddMonoidHom.comp (KaehlerDifferential.D A B).toLinearMap.toAddMonoidHom)
  have hD : ∀ f, D f = ε.symm (χ (KaehlerDifferential.D A B f)) := fun _ => rfl
  have h0 := H (ε.symm.toRingHom.comp (Ideal.Quotient.mk I)) (fun a => ε.symm_apply_apply a) D
    (fun f f' => by
      rw [hD, hD, hD, Derivation.leibniz, map_add, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def, map_add,
        map_mul, map_mul]
      rfl)
    (fun a => by
      rw [hD, show β a = algebraMap A B a from rfl, Derivation.map_algebraMap, map_zero, map_zero])
  have h1 : χ = 0 := LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation A B) fun f =>
    ε.symm.map_eq_zero_iff.1 ((hD f).symm.trans (DFunLike.congr_fun h0 f))
  refine hN.1 (top_le_iff.1 fun x _ => ?_)
  exact (Submodule.Quotient.mk_eq_zero N).1 (ψ.map_eq_zero_iff.1 (DFunLike.congr_fun h1 x))
end GlobalTheory.ThetaVeryAmple
