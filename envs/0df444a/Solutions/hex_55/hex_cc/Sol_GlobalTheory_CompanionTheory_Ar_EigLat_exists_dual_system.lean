-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.EigLat.exists_dual_system
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:19:00.874534+00:00
-- url     : https://prove2.me/submissions/ba7dd8a9-80b0-428b-9531-dc8e485392a1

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
theorem _root_.solution (I : Submodule (𝓞 E) (Fin N → E)) (hI : I.FG) :
    ∃ (m : ℕ) (x : Fin m → I) (f : Fin m → I →ₗ[𝓞 E] 𝓞 E), ∀ y : I, ∑ i, f i y • x i = y := by
  haveI : Module.Finite (𝓞 E) I := Module.Finite.iff_fg.2 hI
  have htors : Submodule.torsion (𝓞 E) I = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨a, ha⟩
    have ha' : (a : 𝓞 E) • (y : I) = 0 := ha
    have h1 : (a : 𝓞 E) • ((y : I) : Fin N → E) = 0 := congrArg Subtype.val ha'
    have h2 : algebraMap (𝓞 E) E (a : 𝓞 E) • ((y : I) : Fin N → E) = 0 := by
      rw [algebraMap_smul]; exact h1
    rcases smul_eq_zero.1 h2 with h | h
    · exact absurd ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).1 h)
        (nonZeroDivisors.ne_zero a.2)
    · exact (Submodule.mem_bot _).2 (Subtype.ext h)
  haveI : Module.Flat (𝓞 E) I := IsDedekindDomain.flat_iff_torsion_eq_bot.2 htors
  haveI := Module.finitePresentation_of_finite (𝓞 E) I
  haveI : Module.Projective (𝓞 E) I := Module.Flat.projective_of_finitePresentation
  obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin' (𝓞 E) I
  obtain ⟨h, hh⟩ := Module.projective_lifting_property p LinearMap.id hp
  refine ⟨m, fun i => p (Pi.single i 1), fun i => LinearMap.proj i ∘ₗ h, fun y => ?_⟩
  have e : p (h y) = y := LinearMap.congr_fun hh y
  conv_rhs => rw [← e, LinearMap.pi_apply_eq_sum_univ p (h y)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e2 : (fun j => if i = j then (1 : 𝓞 E) else 0) = Pi.single i 1 := by
    funext j
    simp [Pi.single_apply, eq_comm]
  rw [e2]
  rfl
end GlobalTheory.CompanionTheory.Ar.EigLat
