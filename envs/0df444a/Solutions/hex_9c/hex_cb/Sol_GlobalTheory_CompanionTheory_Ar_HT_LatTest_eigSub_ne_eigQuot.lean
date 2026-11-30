-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.LatTest.eigSub_ne_eigQuot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:26:23.523401+00:00
-- url     : https://prove2.me/submissions/b69b1db2-1e9c-4630-aaa7-a0910120a992

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_1e.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsDiffGenerator
import Definitions.hex_79.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigSubEqDifferentSmulEigQuot
import Definitions.hex_ac.hex_71.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_EigProjRegNeZero
import Theorems.hex_9d.hex_16.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatTest_latNorm_span
import Theorems.hex_20.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_diffAbs_pos
import Theorems.hex_97.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_latNorm_le
import Theorems.hex_9d.hex_5d.Thm_GlobalTheory_CompanionTheory_Ar_HT_SubDiffQuot_eigSub_eq_different_smul_eigQuot
import Theorems.hex_00.hex_f1.Thm_GlobalTheory_CompanionTheory_Ar_HT_exists_diff_generator


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.LatTest
open Module NumberField TensorProduct
variable {A : Type} [CommRing A] {K : Type} [Field K] [Algebra A K]
  {V : Type} [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower A K V]
  {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CompanionTheory.Ar.HT.LatTest
theorem _root_.solution [CharZero K] {v : Valuation K NNReal} (hv : v.Integers A)
    {ρ : 𝓞 E →+* Module.End K V} {X : Submodule A V} {t : Fin 1 → V} (h : IsFreeOn ρ X t)
    (σ : E →+* K) (hd : diffAbs v σ < 1) : eigSub ρ σ X ≠ eigQuot ρ σ X := by
  intro he
  obtain ⟨hσ, d, hd0, hdv, hsp⟩ := exists_diff_generator K v A hv E σ
  obtain ⟨h1, h2, h3, -⟩ := SubDiffQuot.eigSub_eq_different_smul_eigQuot A K V E ρ X 1 t σ d
    hv.hom_inj hσ hsp h
  have hg : eigProj ρ σ (t 0) ≠ 0 := h3.ne_zero 0
  have h4 : eigQuot ρ σ X = Submodule.span A {eigProj ρ σ (t 0)} := by
    rw [h2, Set.range_unique]; rfl
  have h5 : (algebraMap A K d)⁻¹ • eigProj ρ σ (t 0) ∈ eigQuot ρ σ X := by
    rw [h1, he, ← IsScalarTower.algebraMap_smul K d, smul_smul, mul_inv_cancel₀ hd0, one_smul, h4]
    exact Submodule.mem_span_singleton_self _
  rw [h4] at h5
  have h6 := LatBasic.latNorm_le v (1 : K) h5
  rw [one_smul, latNorm_span hv hg, map_inv₀, map_one, hdv] at h6
  exact absurd ((inv_le_one₀ (LatBasic.diffAbs_pos v σ)).1 h6) (not_le.2 hd)
end GlobalTheory.CompanionTheory.Ar.HT.LatTest
