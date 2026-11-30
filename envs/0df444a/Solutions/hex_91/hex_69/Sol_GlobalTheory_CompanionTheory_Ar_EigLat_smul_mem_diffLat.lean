-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.EigLat.smul_mem_diffLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:18:49.385919+00:00
-- url     : https://prove2.me/submissions/267ffda0-764f-4056-b998-b52b1d08a44c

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
theorem _root_.solution {s : E →+* K} {I : Submodule (𝓞 E) (Fin N → E)} {d : K} (hd : d ∈ diffIm s)
    {x : Fin N → E} (hx : x ∈ I) : d • (fun a => s (x a)) ∈ diffLat s I := by
  induction hd using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨e, he, rfl⟩ := hz
    refine Submodule.subset_span ⟨(e : E) • x, ⟨e, he, x, hx, rfl⟩, ?_⟩
    funext a
    simp
  | zero => simp
  | add a b _ _ ha hb => rw [add_smul]; exact add_mem ha hb
  | smul c a _ ha =>
    rw [smul_assoc]
    exact Submodule.smul_mem _ c ha
end GlobalTheory.CompanionTheory.Ar.EigLat
