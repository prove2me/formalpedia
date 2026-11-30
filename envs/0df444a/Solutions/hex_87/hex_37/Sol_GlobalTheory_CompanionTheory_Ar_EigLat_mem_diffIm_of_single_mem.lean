-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.EigLat.mem_diffIm_of_single_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:27:31.121075+00:00
-- url     : https://prove2.me/submissions/bb31d053-21cd-4403-ad78-1c520909b7f8

import Mathlib
import Definitions.hex_51.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_EigenLatDifferent
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_fa.hex_96.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_GeneralBFactThird
import Definitions.hex_be.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenLatticesDifferentStatementHolds
import Theorems.hex_aa.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_EigLat_pair_mem
import Theorems.hex_e9.hex_b1.Thm_GlobalTheory_CompanionTheory_Ar_HT_different_mul_dual_one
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
theorem _root_.solution [Fintype (E →+* K)] [DecidableEq (E →+* K)]
    (hc : Fintype.card (E →+* K) = Module.finrank ℚ E) (s : E →+* K) {w : K}
    (hw : Pi.single s w ∈ intLat E K) : w ∈ diffIm s := by
  have h0 : ∀ y ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E),
      s y * w ∈ LinearMap.range (Algebra.linearMap (𝓞 K) K) := by
    intro y hy
    have := pair_mem hc hy hw
    have e : pair y (Pi.single s w : (E →+* K) → K) = s y * w := by
      simp [pair, Pi.single_apply]
    rwa [e] at this
  have h1 : (1 : E) ∈ ((differentIdeal ℤ (𝓞 E) : Ideal (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E) *
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E) := by
    rw [HT.different_mul_dual_one]
    exact FractionalIdeal.one_mem_one _
  have h2 : s 1 * w ∈ diffIm s := by
    refine FractionalIdeal.mul_induction_on (C := fun z => s z * w ∈ diffIm s) h1 ?_ ?_
    · intro x hx y hy
      obtain ⟨x, hx0, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hx
      obtain ⟨a, ha⟩ := h0 y hy
      have e : s ((algebraMap (𝓞 E) E x) * y) * w = a • s (x : E) := by
        have ha' : algebraMap (𝓞 K) K a = s y * w := ha
        rw [Algebra.smul_def, ha', map_mul]
        change s (x : E) * s y * w = _
        ring
      change s ((algebraMap (𝓞 E) E x) * y) * w ∈ diffIm s
      rw [e]
      exact Submodule.smul_mem _ a (Submodule.subset_span ⟨x, hx0, rfl⟩)
    · intro x y hx hy
      rw [map_add, add_mul]
      exact add_mem hx hy
  simpa using h2
end GlobalTheory.CompanionTheory.Ar.EigLat
