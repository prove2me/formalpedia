-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.EigLat.pair_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:18:48.368138+00:00
-- url     : https://prove2.me/submissions/bba44432-aa82-4b02-af6c-604bd9f73999

import Mathlib
import Definitions.hex_51.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_EigenLatDifferent
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_fa.hex_96.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_GeneralBFactThird
import Definitions.hex_be.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenLatticesDifferentStatementHolds
import Theorems.hex_8f.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_HT_projSum_sum_embeddings_eq_trace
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
theorem _root_.solution [Fintype (E →+* K)] (hc : Fintype.card (E →+* K) = Module.finrank ℚ E) {y : E}
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E)) {v : (E →+* K) → K}
    (hv : v ∈ intLat E K) : pair y v ∈ LinearMap.range (Algebra.linearMap (𝓞 K) K) := by
  have hle : (intLat E K).map (pair y) ≤ LinearMap.range (Algebra.linearMap (𝓞 K) K) := by
    rw [intLat, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    have h1 := (FractionalIdeal.mem_dual (one_ne_zero (α := FractionalIdeal (𝓞 E)⁰ E))).1 hy (b : E)
      ((FractionalIdeal.mem_one_iff _).2 ⟨b, rfl⟩)
    obtain ⟨n, hn⟩ := h1
    refine ⟨(n : 𝓞 K), ?_⟩
    have h2 : pair (K := K) y (fun σ : E →+* K => σ (b : E)) = ∑ σ : E →+* K, σ (y * b) := by
      simp [pair]
    rw [h2, HT.projSum_sum_embeddings_eq_trace K E hc]
    have h3 : Algebra.trace ℚ E (y * b) = (n : ℚ) := by
      rw [← Algebra.traceForm_apply, ← hn]; simp
    rw [h3]
    simp
  exact hle (Submodule.mem_map_of_mem hv)
end GlobalTheory.CompanionTheory.Ar.EigLat
