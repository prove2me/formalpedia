-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.SaGen.exists_iso_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:06:18.385999+00:00
-- url     : https://prove2.me/submissions/a8a8de37-3d48-48c9-b2c1-5a70455aa847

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
import Theorems.hex_db.hex_f4.Thm_GlobalTheory_CompanionTheory_SaGen_compact_of_singles
import Theorems.hex_6a.hex_89.Thm_GlobalTheory_CompanionTheory_SaGen_exists_lift
import Theorems.hex_be.hex_4c.Thm_GlobalTheory_CompanionTheory_SaGen_compact_of_not_iso
import Theorems.hex_2c.hex_50.Thm_GlobalTheory_CompanionTheory_SaGen_compact_supp
import Theorems.hex_53.hex_be.Thm_GlobalTheory_CompanionTheory_SaGen_idem_unique
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_0d.hex_5f.Thm_GlobalTheory_CompanionTheory_SaGen_CompactSingles_compact_of_singles
import Theorems.hex_d0.hex_2d.Thm_GlobalTheory_CompanionTheory_SaGen_exists_placeMap_fin
import Theorems.hex_c1.hex_50.Thm_GlobalTheory_CompanionTheory_SaGen_exists_placeMap_inf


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
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (hCM : IsCMExt F E σ) {M : ℕ} (hM : 2 ≤ M) (J : Matrix (Fin M) (Fin M) E) (hJ : IsHermND σ J)
    {S₁ : Finset (InfinitePlace F)} {S₂ : Finset (HeightOneSpectrum (𝓞 F))} {ε : AF F} (hε : IsPlacesIdem S₁ S₂ ε)
    (hnc : ¬ IsCompact (SUSupp σ J ε)) :
    ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : ProperSpace K) (_ : Algebra F K) (P : PlaceMap F K)
      (B₁ : Finset (InfinitePlace F)) (B₂ : Finset (HeightOneSpectrum (𝓞 F))),
      B₁ ⊆ S₁ ∧ B₂ ⊆ S₂ ∧ IsPlacesIdem B₁ B₂ (P.inj 1) ∧ IsoAt K σ J := by
  by_contra hno
  apply hnc
  have key : ∀ (B₁ : Finset (InfinitePlace F)) (B₂ : Finset (HeightOneSpectrum (𝓞 F))) (e : AF F),
      B₁ ⊆ S₁ → B₂ ⊆ S₂ → IsPlacesIdem B₁ B₂ e →
      ∀ (K : Type) (_ : NontriviallyNormedField K) (_ : ProperSpace K) (_ : Algebra F K) (P : PlaceMap F K),
        IsPlacesIdem B₁ B₂ (P.inj 1) → IsCompact (SUSupp σ J e) := by
    intro B₁ B₂ e h1 h2 he K n1 n2 n3 P hP
    have hni : ¬ IsoAt K σ J := fun hi => hno ⟨K, n1, n2, n3, P, B₁, B₂, h1, h2, hP, hi⟩
    obtain ⟨L, hLc, hL⟩ := exists_lift σ hCM J hJ P
    have := compact_supp σ hCM J P L hLc hL (compact_of_not_iso σ hCM J hM hJ hni)
    rwa [idem_unique hP he] at this
  refine compact_of_singles σ hCM J hε (fun w hw e he => ?_) (fun v hv e he => ?_)
  · obtain ⟨K, i1, i2, i3, P, hP⟩ := exists_placeMap_inf w
    exact key {w} ∅ e (Finset.singleton_subset_iff.2 hw) (Finset.empty_subset _) he K i1 i2 i3 P hP
  · obtain ⟨K, i1, i2, i3, P, hP⟩ := exists_placeMap_fin v
    exact key ∅ {v} e (Finset.empty_subset _) (Finset.singleton_subset_iff.2 hv) he K i1 i2 i3 P hP
end GlobalTheory.CompanionTheory.SaGen
