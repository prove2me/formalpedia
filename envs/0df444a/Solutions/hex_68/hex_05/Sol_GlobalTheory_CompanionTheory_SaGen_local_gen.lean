-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.local_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:05:21.012491+00:00
-- url     : https://prove2.me/submissions/8df92c6f-0dc2-4290-aa8b-aecf2418d6d1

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
import Theorems.hex_93.hex_c5.Thm_GlobalTheory_CompanionTheory_SaGen_refl_list
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_CompanionTheory_SaGen_pair_of_list
import Theorems.hex_e7.hex_7e.Thm_GlobalTheory_CompanionTheory_SaGen_exists_orth
import Theorems.hex_2a.hex_4f.Thm_GlobalTheory_CompanionTheory_SaGen_sigR_invol
import Theorems.hex_ee.hex_73.Thm_GlobalTheory_CompanionTheory_SaGen_normOneGen_sigR
import Theorems.hex_7b.hex_44.Thm_GlobalTheory_CompanionTheory_SaGen_PairList_pair_of_list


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
    (K : Type) [Field K] [Algebra F K] (H : Subgroup (GL (Fin M) (K ⊗[F] E)))
    (hH : ∀ y ∈ Formalism.UG.UJ (sigR K σ) (JR K J), IsQPair (sigR K σ) (JR K J) (y : Matrix (Fin M) (Fin M) (K ⊗[F] E)) → y ∈ H)
    (x : GL (Fin M) (K ⊗[F] E)) (hx : x ∈ Formalism.UG.UJ (sigR K σ) (JR K J))
    (hd : (x : Matrix (Fin M) (Fin M) (K ⊗[F] E)).det = 1) : x ∈ H := by
  have hc : ∀ t, sigR K σ (sigR K σ t) = t := sigR_invol σ hCM K
  have hJR : ∀ i j, sigR K σ (JR K J j i) = JR K J i j := fun i j => map_mem_HermR K σ J hJ.1 i j
  obtain ⟨e, h1, h2, h3⟩ := exists_orth σ hCM J hJ K
  obtain ⟨l, hl, rfl⟩ := refl_list (sigR K σ) hc (normOneGen_sigR σ hCM K) (JR K J) hJR e h1 h2 h3 x hx
  exact pair_of_list (sigR K σ) hc (JR K J) hJR (e ⟨0, by omega⟩) (h2 _) H hH l hl hd
end GlobalTheory.CompanionTheory.SaGen
