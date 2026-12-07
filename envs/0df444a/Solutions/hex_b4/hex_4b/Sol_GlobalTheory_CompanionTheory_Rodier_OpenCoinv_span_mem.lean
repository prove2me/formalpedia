-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Rodier.OpenCoinv.span_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:22:04.872729+00:00
-- url     : https://prove2.me/submissions/68cd7316-6c2f-40e1-ae51-449f626d2ae3

import Mathlib
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_65.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenFns
import Definitions.hex_2a.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentRadicalDecompositionNormalStatement
import Definitions.hex_79.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellLeviUnipotentConjugationStatement
import Definitions.hex_38.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjectionToTwistedEigenfunctionSupportStatement
import Definitions.hex_5c.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothVectorCompactUnipotentFixerStatement
import Definitions.hex_22.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactUnipotentSubgroupFiniteGenerationStatement
import Definitions.hex_03.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellFunctionCompactSupportUnipotentStatement
import Definitions.hex_93.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellJacquetIntegralVolumeStatement
import Definitions.hex_9c.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellUnipotentUniquenessClosedStatement
import Definitions.hex_79.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactSubgroupOfFinset
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Definitions.hex_de.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellJacquetMapSurjectiveWhittaker
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Leib GlobalTheory.CompanionTheory.Rodier
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.Rodier.OpenCoinv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {h N : ℕ} (d : Fin h → ℕ) (hd : ∑ a, d a = N) {W : Type} [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ (Levi k fun a => Fin (d a)) W)
namespace GlobalTheory.CompanionTheory.Rodier.OpenCoinv
theorem _root_.solution (J : openFns d hd ρ →ₗ[ℂ] W) (S : Submodule ℂ W) (X : Set (IndSp (stdBlocks d hd) ρ))
    (hX : ∀ x ∈ X, ∃ hx : x ∈ openFns d hd ρ, J ⟨x, hx⟩ ∈ S) {f : IndSp (stdBlocks d hd) ρ}
    (hf : f ∈ Submodule.span ℂ X) : ∃ hx : f ∈ openFns d hd ρ, J ⟨f, hx⟩ ∈ S := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact hX x hx
  | zero =>
    refine ⟨zero_mem _, ?_⟩
    have e : J ⟨0, zero_mem _⟩ = 0 := map_zero J
    rw [e]
    exact S.zero_mem
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨add_mem a b, ?_⟩
    have e : J ⟨x + y, add_mem a b⟩ = J ⟨x, a⟩ + J ⟨y, b⟩ := (map_add J ⟨x, a⟩ ⟨y, b⟩)
    rw [e]
    exact add_mem ha hb
  | smul c x _ hx =>
    obtain ⟨a, ha⟩ := hx
    refine ⟨Submodule.smul_mem _ c a, ?_⟩
    have e : J ⟨c • x, Submodule.smul_mem _ c a⟩ = c • J ⟨x, a⟩ := (map_smul J c ⟨x, a⟩)
    rw [e]
    exact S.smul_mem c ha
end GlobalTheory.CompanionTheory.Rodier.OpenCoinv
