-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.b_Z2N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:20:39.160136+00:00
-- url     : https://prove2.me/submissions/ffdc48f4-719a-4f9a-9dd0-b2a3487e3837

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_41.hex_72.Thm_Formalism_HermitianLattices_TraceIntegrality_second_zeta_mean_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField Finset
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution : ∀ C₀ : ℝ, 0 ≤ C₀ → ∃ C : ℝ, ∀ (ι σ : Type) [Fintype ι] [DecidableEq ι] [Fintype σ] [Nonempty σ]
    (TT T2 : Finset ι) (N' N m : ℕ) (hN' : 0 < N') (nu : ι → Fin N' → ℕ) (A w : ι → ℕ)
    (a b' L logT logg logOm : ℝ) (logOms : ι → σ → ℝ) (logTh logK : σ → ℝ),
    Disjoint TT T2 → N' ≤ N → 1 ≤ L → Real.log a ≤ L → 1 ≤ b' → b' ≤ a → (N : ℝ) * L ≤ b' →
    0 ≤ logT → 0 ≤ logg → (m : ℝ) ^ 2 * (N : ℝ) ^ 2 * (L + logT + logg) ≤ N * b' * L →
    (∀ τ, Antitone (nu τ)) →
    (∀ τ ∈ TT, a ≤ A τ ∧ (A τ : ℝ) ≤ 2 * a ∧ nu τ ⟨0, hN'⟩ = A τ + w τ ∧ (w τ : ℝ) ≤ 2 * b' ∧
      ∀ i, i ≠ ⟨0, hN'⟩ → (nu τ i : ℝ) ≤ (2 + C₀) * b') →
    (∀ τ, τ ∉ TT → τ ∉ T2 → ∀ i, (nu τ i : ℝ) ≤ (2 + C₀) * b') →
    (∀ τ, Formalism.HermitianLattices.TraceIntegrality.mean (logOms τ) = logOm) → |logOm| ≤ C₀ * L →
    Formalism.HermitianLattices.TraceIntegrality.mean logTh ≤ C₀ * Fintype.card ι * (N : ℝ) ^ 2 * L →
    (∀ s, logK s ≤ ∑ τ, Formalism.HermitianLattices.TraceIntegrality.placeTerm (nu τ) (logOms τ s) + logTh s
        + C₀ * Fintype.card ι * (m : ℝ) ^ 2 * (N : ℝ) ^ 2 * (L + logT + logg)) →
    Formalism.HermitianLattices.TraceIntegrality.mean logK ≤ ∑ τ ∈ TT, Formalism.HermitianLattices.TraceIntegrality.topTerm (A τ) logOm +
              ∑ τ ∈ T2, Formalism.HermitianLattices.TraceIntegrality.placeTerm (nu τ) logOm + C * Fintype.card ι * N * b' * L := by
  intro C₀ hC₀
  obtain ⟨C, hC⟩ := Formalism.HermitianLattices.TraceIntegrality.second_zeta_mean_bound C₀ hC₀
  refine ⟨C, ?_⟩
  intro ι σ _ _ _ _ TT T2 N' N m hN'
  obtain ⟨R, rfl⟩ : ∃ R, N' = R + 1 := ⟨N' - 1, by omega⟩
  intro nu A w a b' L logT logg logOm logOms logTh logK
  exact hC ι σ TT T2 R N m nu A w a b' L logT logg logOm logOms logTh logK
end Formalism.MainNotions.flipTwoThree
