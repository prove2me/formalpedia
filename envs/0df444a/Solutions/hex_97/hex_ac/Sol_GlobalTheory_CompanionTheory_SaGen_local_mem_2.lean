-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.SaGen.local_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:07:31.475489+00:00
-- url     : https://prove2.me/submissions/f0686054-089a-41f6-9239-b86b74a6f428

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
import Theorems.hex_6a.hex_89.Thm_GlobalTheory_CompanionTheory_SaGen_exists_lift
import Theorems.hex_d9.hex_11.Thm_GlobalTheory_CompanionTheory_SaGen_exists_of_mem_supp
import Theorems.hex_68.hex_05.Thm_GlobalTheory_CompanionTheory_SaGen_local_gen
import Theorems.hex_7b.hex_35.Thm_GlobalTheory_CompanionTheory_SaGen_pair_mem
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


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
    (hCM : IsCMExt F E σ) {M : ℕ} (hM : 2 ≤ M) (J : Matrix (Fin M) (Fin M) E) (hJ : IsHermND σ J)
    (ε : AF F) (N : Subgroup (HA (AF F) σ J)) (hN : IsClosed (N : Set (HA (AF F) σ J)))
    {K₁ K₂ : Type} [NontriviallyNormedField K₁] [Algebra F K₁] [NontriviallyNormedField K₂] [ProperSpace K₂]
    [Algebra F K₂] (P₁ : PlaceMap F K₁) (P₂ : PlaceMap F K₂)
    {T₁ : Finset (InfinitePlace F)} {T₂ : Finset (HeightOneSpectrum (𝓞 F))} (hT : IsPlacesIdem T₁ T₂ (P₁.inj 1))
    (hP : ∀ u₀ u₁ : Fin M → E, PlaneND σ J u₀ u₁ → ¬ IsCompact (PlaneSupp σ J ε u₀ u₁) →
      PlaneSupp σ J (P₁.inj 1) u₀ u₁ ⊆ N)
    (hd : DenseRange (fun f : F => (algebraMap F K₁ f, algebraMap F K₂ f)))
    (hε : ε * P₂.inj 1 = P₂.inj 1) (hiso : IsoAt K₂ σ J) :
    SUSupp σ J (P₁.inj 1) ⊆ N := by
  obtain ⟨L, hLc, hL⟩ := exists_lift σ hCM J hJ P₁
  intro g hg
  obtain ⟨x, hxd, rfl⟩ := exists_of_mem_supp σ hCM J P₁ L hL g hg
  let Hs : Subgroup (GL (Fin M) (K₁ ⊗[F] E)) := (N.comap L).map (HR K₁ σ J).subtype
  have hmem : (x : HR K₁ σ J).1 ∈ Hs := by
    refine local_gen σ hCM hM J hJ K₁ Hs ?_ _ x.2 hxd
    rintro y hy ⟨a, b, hab⟩
    exact ⟨⟨y, hy⟩, pair_mem σ hCM J hJ ε N hN P₁ P₂ hT hP hd hε hiso L hLc hL ⟨y, hy⟩ a b hab, rfl⟩
  obtain ⟨y, hy, hyx⟩ := hmem
  have : y = x := Subtype.ext hyx
  exact this ▸ hy
end GlobalTheory.CompanionTheory.SaGen
