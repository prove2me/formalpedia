-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.HypStage.ChartTest.test_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:54:56.328134+00:00
-- url     : https://prove2.me/submissions/a582aec6-a5b7-4466-bf69-d2020188abc4

import Mathlib
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
import Definitions.hex_50.hex_92.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitsOpenEmbeddingLocalTensor
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_13.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartCompactSupportContinuous
import Theorems.hex_17.hex_98.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStage_ChartTest_thetaS_chartS
import Theorems.hex_21.hex_7a.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStage_ChartTest_continuousOn_chartS
import Theorems.hex_8e.hex_09.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStage_ChartTest_continuousOn_thetaS
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_6b.hex_5f.Thm_GlobalTheory_CompanionTheory_SW_KUnits_continuousOn_ringInverse
import Theorems.hex_4c.hex_04.Thm_GlobalTheory_CompanionTheory_SW_KUnits_units_val_isOpenEmbedding
import Theorems.hex_4a.hex_68.Thm_GlobalTheory_Cont_IsMerExt_mono
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_db.hex_91.Thm_GlobalTheory_T_tensor_locally_compact_ring
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStage GlobalTheory.CompanionTheory.WeilSiegel.HypStage.ChartTest
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStage
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStage.ChartTest
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [MeasurableSpace R] [BorelSpace R], IsLocR R → ∀ (n : ℕ) (φ : (Fin (n + 1) → Fin (M + 2) → R ⊗[F] E) → ℝ), Continuous φ → HasCompactSupport φ → tsupport φ ⊆ freeCell (R ⊗[F] E) M n → Continuous (fun p : (Fin 1 → Fin (M + 2) → R ⊗[F] E) × (Fin 1 → Fin n → R ⊗[F] E) × (Fin 1 → Fin n → R ⊗[F] E) × (Fin n → Fin M → R ⊗[F] E) => φ (chartS R σ J p.1 p.2.1 p.2.2.1 p.2.2.2)) ∧ HasCompactSupport (fun p : (Fin 1 → Fin (M + 2) → R ⊗[F] E) × (Fin 1 → Fin n → R ⊗[F] E) × (Fin 1 → Fin n → R ⊗[F] E) × (Fin n → Fin M → R ⊗[F] E) => φ (chartS R σ J p.1 p.2.1 p.2.2.1 p.2.2.2)) ∧ ∀ p ∈ tsupport (fun p : (Fin 1 → Fin (M + 2) → R ⊗[F] E) × (Fin 1 → Fin n → R ⊗[F] E) × (Fin 1 → Fin n → R ⊗[F] E) × (Fin n → Fin M → R ⊗[F] E) => φ (chartS R σ J p.1 p.2.1 p.2.2.1 p.2.2.2)), IsUnit (p.1 0 0) ∧ LinearIndependent (R ⊗[F] E) p.2.2.2 := by
  intro F E _ _ _ _ _ σ hCM M J _ R _ _ _ _ _ hLoc n φ hφ hφc hφs
  have hKu := GlobalTheory.CompanionTheory.SW.KUnits.units_val_isOpenEmbedding F E σ hCM R hLoc
  obtain ⟨hTR, hLC, hSC, hT2, -⟩ := id hLoc
  haveI := hTR
  haveI := hLC
  haveI := hSC
  haveI := hT2
  obtain ⟨i1, -, -, i4, hsig, -⟩ := GlobalTheory.T.tensor_locally_compact_ring F E σ hCM R
  haveI := i1
  haveI := i4
  have hinv := GlobalTheory.CompanionTheory.SW.KUnits.continuousOn_ringInverse hKu
  set ψ := fun p : (Fin 1 → Fin (M + 2) → R ⊗[F] E) × (Fin 1 → Fin n → R ⊗[F] E) ×
    (Fin 1 → Fin n → R ⊗[F] E) × (Fin n → Fin M → R ⊗[F] E) => φ (chartS R σ J p.1 p.2.1 p.2.2.1 p.2.2.2) with hψ
  have hCu : tsupport φ ⊆ {X | IsUnit (X 0 0)} := fun X hX => (hφs hX).1
  let T := thetaS R σ J '' tsupport φ
  have hTc : IsCompact T := hφc.isCompact.image_of_continuousOn ((continuousOn_thetaS hsig hinv).mono hCu)
  have hTcl : IsClosed T := hTc.isClosed
  have hsupp : Function.support ψ ⊆ T := by
    rintro ⟨x, a, s, Y⟩ hp
    have hC : chartS R σ J x a s Y ∈ tsupport φ := subset_tsupport φ hp
    have hx : IsUnit (x 0 0) := hCu hC
    exact ⟨_, hC, thetaS_chartS hx⟩
  have hts : tsupport ψ ⊆ T := closure_minimal hsupp hTcl
  refine ⟨?_, hTc.of_isClosed_subset (isClosed_tsupport ψ) hts, ?_⟩
  · refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : p ∈ T
    · obtain ⟨X, hX, rfl⟩ := hp
      have hU : IsOpen {q : (Fin 1 → Fin (M + 2) → R ⊗[F] E) × (Fin 1 → Fin n → R ⊗[F] E) ×
          (Fin 1 → Fin n → R ⊗[F] E) × (Fin n → Fin M → R ⊗[F] E) | IsUnit (q.1 0 0)} := by
        have h1 : IsOpen {r : R ⊗[F] E | IsUnit r} := by
          have h2 : {r : R ⊗[F] E | IsUnit r} = Set.range (Units.val : (R ⊗[F] E)ˣ → R ⊗[F] E) :=
            Set.ext fun r => Iff.rfl
          rw [h2]
          exact hKu.isOpen_range
        exact h1.preimage (by fun_prop)
      have hmem : thetaS R σ J X ∈ {q : (Fin 1 → Fin (M + 2) → R ⊗[F] E) × (Fin 1 → Fin n → R ⊗[F] E) ×
          (Fin 1 → Fin n → R ⊗[F] E) × (Fin n → Fin M → R ⊗[F] E) | IsUnit (q.1 0 0)} := hCu hX
      exact hφ.continuousAt.comp ((continuousOn_chartS hsig hinv).continuousAt (hU.mem_nhds hmem))
    · have : ψ =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [hTcl.isOpen_compl.mem_nhds hp] with q hq
        by_contra h
        exact hq (hsupp h)
      exact continuousAt_const.congr this.symm
  · intro p hp
    obtain ⟨X, hX, rfl⟩ := hts hp
    exact hφs hX
end GlobalTheory.CompanionTheory.WeilSiegel.HypStage.ChartTest
