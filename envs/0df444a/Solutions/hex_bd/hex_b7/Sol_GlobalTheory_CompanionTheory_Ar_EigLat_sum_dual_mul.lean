-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.EigLat.sum_dual_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:18:49.350422+00:00
-- url     : https://prove2.me/submissions/2c5b2e34-f61c-424d-9b2e-8b7649fe7555

import Mathlib
import Definitions.hex_51.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_EigenLatDifferent
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_fa.hex_96.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_GeneralBFactThird
import Definitions.hex_be.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenLatticesDifferentStatementHolds
import Theorems.hex_fe.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_of_mem
import Theorems.hex_92.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_of_ne
import Theorems.hex_29.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_mem_eigSp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.EigLat
open NumberField GroundTheory.Heights₂.Heights.NineStatements GlobalTheory.CompanionTheory.Ar
open scoped nonZeroDivisors
variable {E : Type} [Field E] [NumberField E] {K : Type} [Field K] [NumberField K] {N : ℕ}
open Classical
namespace GlobalTheory.CompanionTheory.Ar.EigLat
theorem _root_.solution (σ τ : E →+* K) :
    ∑ k, σ (HT.dualInt E k) * τ ((RingOfIntegers.basis E k : 𝓞 E) : E) = if τ = σ then 1 else 0 := by
  let ρ : 𝓞 E →+* Module.End K K :=
    (Algebra.lmul K K).toRingHom.comp (τ.comp (algebraMap (𝓞 E) E))
  have hρ : ∀ (a : 𝓞 E) (z : K), ρ a z = τ (a : E) * z := fun a z => rfl
  have hmem : (1 : K) ∈ HT.eigSp ρ τ := HT.LatBasic.mem_eigSp.2 fun a => by
    rw [hρ, smul_eq_mul]
  have hP : HT.eigProj ρ σ 1 =
      ∑ k, σ (HT.dualInt E k) * τ ((RingOfIntegers.basis E k : 𝓞 E) : E) := by
    simp [HT.eigProj, LinearMap.sum_apply, hρ]
  rw [← hP]
  split_ifs with h
  · subst h
    exact HT.LatBasic.eigProj_of_mem hmem
  · exact HT.LatBasic.eigProj_of_ne (Ne.symm h) hmem
end GlobalTheory.CompanionTheory.Ar.EigLat
