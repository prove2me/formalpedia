-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.SaGen.pair_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:03:49.65877+00:00
-- url     : https://prove2.me/submissions/cdf17259-cb0d-45e9-8e04-3dd5f409b8d3

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_a1.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlacesIdempotentMulAbsorbStatement
import Definitions.hex_e9.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpecialUnitarySupportProductStatement
import Definitions.hex_f7.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactSpecialUnitarySupportStatement
import Definitions.hex_a4.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenseDiagonalTwoPlacesStatement
import Definitions.hex_12.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenseVectorPairTwoPlacesStatement
import Definitions.hex_cd.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryProductReflectionsStatement
import Definitions.hex_36.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReflectionsGenerateSubgroupStatement
import Definitions.hex_f2.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrthogonalBasisBaseChangeStatement
import Definitions.hex_5c.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsContinuousLocalLiftStatement
import Definitions.hex_8e.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLiftSpecialSupportStatement
import Definitions.hex_5b.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpecialSupportOfLocalLiftStatement
import Definitions.hex_7b.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsotropicPlaneOpenNearStatement
import Definitions.hex_e1.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLiftDetOneAdelicApproxStatement
import Definitions.hex_a2.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryQuadraticPairPerturbNearbyStatement
import Definitions.hex_2c.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLiftDetOneApproxPairStatement
import Definitions.hex_1e.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorInvolutionInvolutiveStatement
import Definitions.hex_69.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorFieldOrSplitIdempotentStatement
import Definitions.hex_cf.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormOneGeneratedOfFieldStatement
import Definitions.hex_a0.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormOneGeneratedOfSplitIdempotentStatement
import Definitions.hex_54.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsotropicOfSplitIdempotentStatement
import Definitions.hex_9c.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnisotropicUnitaryGroupCompactStatement
import Definitions.hex_ba.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOneUnitaryClosedStatement
import Definitions.hex_47.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxGenerator
import Theorems.hex_e5.hex_fd.Thm_GlobalTheory_CompanionTheory_SaGen_dense_rat
import Theorems.hex_6a.hex_89.Thm_GlobalTheory_CompanionTheory_SaGen_exists_lift
import Theorems.hex_74.hex_45.Thm_GlobalTheory_CompanionTheory_SaGen_lift_mem_supp
import Theorems.hex_51.hex_02.Thm_GlobalTheory_CompanionTheory_SaGen_iso_plane
import Theorems.hex_00.hex_ef.Thm_GlobalTheory_CompanionTheory_SaGen_not_compact
import Theorems.hex_b8.hex_31.Thm_GlobalTheory_CompanionTheory_SaGen_near_pair
import Theorems.hex_bb.hex_89.Thm_GlobalTheory_CompanionTheory_SaGen_lift_plane
import Theorems.hex_d8.hex_06.Thm_GlobalTheory_CompanionTheory_SaGen_hR_incV
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_52.hex_e7.Thm_GlobalTheory_CompanionTheory_SaGen_IsoSplit_hR_incV
import Theorems.hex_a1.hex_bd.Thm_GlobalTheory_CompanionTheory_SaGen_LiftPlane_lift_plane


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen
namespace GlobalTheory.CompanionTheory.SaGen
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (hCM : IsCMExt F E σ) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) (hJ : IsHermND σ J)
    (ε : AF F) (N : Subgroup (HA (AF F) σ J)) (hN : IsClosed (N : Set (HA (AF F) σ J)))
    {K₁ K₂ : Type} [NontriviallyNormedField K₁] [Algebra F K₁] [NontriviallyNormedField K₂] [ProperSpace K₂]
    [Algebra F K₂] (P₁ : PlaceMap F K₁) (P₂ : PlaceMap F K₂)
    {T₁ : Finset (InfinitePlace F)} {T₂ : Finset (HeightOneSpectrum (𝓞 F))} (hT : IsPlacesIdem T₁ T₂ (P₁.inj 1))
    (hP : ∀ u₀ u₁ : Fin M → E, PlaneND σ J u₀ u₁ → ¬ IsCompact (PlaneSupp σ J ε u₀ u₁) →
      PlaneSupp σ J (P₁.inj 1) u₀ u₁ ⊆ N)
    (hd : DenseRange (fun f : F => (algebraMap F K₁ f, algebraMap F K₂ f)))
    (hε : ε * P₂.inj 1 = P₂.inj 1) (hiso : IsoAt K₂ σ J)
    (L : HA K₁ σ J →* HA (AF F) σ J) (hLc : Continuous L) (hL : IsLift P₁ σ J L)
    (x : HA K₁ σ J) (a₀ b₀ : Fin M → K₁ ⊗[F] E)
    (hx : IsQPairOf (sigR K₁ σ) (JR K₁ J) a₀ b₀ ((HA.mat K₁ σ J x).1 : Matrix (Fin M) (Fin M) (K₁ ⊗[F] E))) :
    L x ∈ N := by
  rw [← SetLike.mem_coe, ← hN.closure_eq, mem_closure_iff_nhds]
  intro U hU
  obtain ⟨a₂, b₂, h2⟩ := iso_plane σ hCM J hJ hiso
  obtain ⟨L₂, -, hL₂⟩ := exists_lift σ hCM J hJ P₂
  have h1 := near_pair σ hCM J hJ a₀ b₀ x hx (L ⁻¹' U) (hLc.continuousAt hU)
  have hprod := Filter.Eventually.prod_nhds h1 h2
  obtain ⟨p, ⟨x', hx'U, hx'⟩, hp2⟩ := (dense_rat σ hCM hd M).mem_nhds hprod
  have hND : PlaneND σ J p.1 p.2 := by
    intro h0
    apply hp2.1
    rw [hR_incV, hR_incV, hR_incV, hR_incV, ← map_mul, ← map_mul, ← map_sub, h0, map_zero]
  exact ⟨L x', hx'U, hP _ _ hND (not_compact σ hCM J hJ P₂ L₂ hL₂ (lift_mem_supp σ hCM J P₂ L₂ hL₂) ε hε _ _ hp2)
    (lift_plane σ hCM J hJ P₁ L hL (lift_mem_supp σ hCM J P₁ L hL) _ _ _ hx')⟩
end GlobalTheory.CompanionTheory.SaGen
