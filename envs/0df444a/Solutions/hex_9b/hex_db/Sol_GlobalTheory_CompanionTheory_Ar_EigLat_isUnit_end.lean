-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.EigLat.isUnit_end
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:18:47.33499+00:00
-- url     : https://prove2.me/submissions/8cb3507a-67c7-4dc1-882a-50d3dadc49d2

import Mathlib
import Definitions.hex_51.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_EigenLatDifferent
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_fa.hex_96.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_GeneralBFactThird
import Definitions.hex_be.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenLatticesDifferentStatementHolds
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
namespace GlobalTheory.CompanionTheory.Ar.EigLat
theorem _root_.solution {M : Type} [AddCommGroup M] [Module E M] [Module (𝓞 E) M]
    [IsScalarTower (𝓞 E) E M] (a : (𝓞 E)⁰) :
    IsUnit (algebraMap (𝓞 E) (Module.End (𝓞 E) M) a) := by
  have ha : algebraMap (𝓞 E) E (a : 𝓞 E) ≠ 0 := by
    simpa using nonZeroDivisors.ne_zero a.2
  rw [Module.End.isUnit_iff]
  refine ⟨fun u v h => ?_, fun u => ⟨(algebraMap (𝓞 E) E (a : 𝓞 E))⁻¹ • u, ?_⟩⟩
  · rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply, ← algebraMap_smul E (a : 𝓞 E) u,
      ← algebraMap_smul E (a : 𝓞 E) v] at h
    exact smul_right_injective M ha h
  · rw [Module.algebraMap_end_apply, ← algebraMap_smul E (a : 𝓞 E), smul_smul,
      mul_inv_cancel₀ ha, one_smul]
end GlobalTheory.CompanionTheory.Ar.EigLat
