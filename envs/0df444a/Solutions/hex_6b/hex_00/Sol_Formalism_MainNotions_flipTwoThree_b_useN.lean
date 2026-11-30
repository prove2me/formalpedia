-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.b_useN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:56:51.330803+00:00
-- url     : https://prove2.me/submissions/df44d70e-7e02-410b-9e4b-d92dbd1ba961

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_05.hex_81.Thm_Formalism_MainNotions_flipTwoThree_b_use
import Theorems.hex_76.hex_4c.Thm_Formalism_MainNotions_flipTwoThree_b_dimV_eq
import Theorems.hex_ba.hex_a8.Thm_Formalism_MainNotions_flipTwoThree_b_spread_eq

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
theorem _root_.solution : ∀ C₀ c : ℝ, 0 ≤ C₀ → ∃ C : ℝ, 0 ≤ C ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (TT : Finset ι) (N : ℕ)
    (lam : ι → DomWeight N) (sg : ι → DomWeight (N - 1)) (A bt : ι → ℝ)
    (b' L logT eta S mt logP : ℝ), 0 < N →
    1 ≤ L → 0 ≤ logT → 0 ≤ b' → 0 ≤ eta → 0 ≤ S → 0 ≤ mt →
    (∀ ρ (i : Fin (N - 1)), (sg ρ).w i ≤ (lam ρ).w ⟨i.1, by omega⟩ ∧ (lam ρ).w ⟨i.1 + 1, by omega⟩ ≤ (sg ρ).w i) →
    (∀ ρ, Real.log ((lam ρ).spread : ℝ) ≤ C₀ * L) →
    (∀ ρ ∈ TT, bt ρ ≤ 2 * b') →
    (∀ ρ ∈ TT, (interlacingGapSum (lam ρ) (sg ρ) : ℝ) ≤ bt ρ + eta + S) →
    (∀ ρ, ρ ∉ TT → (interlacingGapSum (lam ρ) (sg ρ) : ℝ) ≤ eta + S) →
    (∀ ρ, ∃ X : Finset (Fin (N - 1)), X.card ≤ 3 ∧ ((∑ i ∈ Xᶜ, leng (lam ρ) i : ℤ) : ℝ) ≤ eta + S) →
    (∀ ρ ∈ TT, A ρ - bt ρ - C₀ * (S + eta + mt) ≤ ((∑ i, (lam ρ).w i - ∑ i, (sg ρ).w i : ℤ) : ℝ)) →
    (∀ ρ, ρ ∉ TT → -(S + eta) - C₀ * mt ≤ ((∑ i, (lam ρ).w i - ∑ i, (sg ρ).w i : ℤ) : ℝ)) →
    logP ≤ ∑ ρ, (-((∑ i, (lam ρ).w i - ∑ i, (sg ρ).w i : ℤ) : ℝ) * logT +
      c * N * Real.log ((lam ρ).spread : ℝ) * (∑ i, ((min (leng (lam ρ) i) (interlacingGapSum (lam ρ) (sg ρ)) : ℤ) : ℝ)) +
      Real.log (dimV (lam ρ).w)) →
    logP ≤ -(∑ ρ ∈ TT, A ρ) * logT + C * TT.card * b' * (logT + (N : ℝ) * L)
        + C * Fintype.card ι * (eta + 3 * S + mt) * (logT + (N : ℝ) * L)
        + C * Fintype.card ι * (N : ℝ) ^ 2 * L := by
  intro C₀ c hC₀
  obtain ⟨C, hC0, hC⟩ := b_use C₀ c hC₀
  refine ⟨C, hC0, ?_⟩
  intro ι _ _ TT N lam sg A bt b' L logT eta S mt logP hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  intro hL hT hb he hS hmt hI hW hbt hB1 hB2 hX hd1 hd2 hP
  have := hC ι TT n (fun ρ => (lam ρ).w) (fun ρ => (sg ρ).w) A bt b' L logT eta S mt logP hL hT hb he hS hmt
    (fun ρ => ⟨(lam ρ).anti, fun i => ⟨(hI ρ i).2, (hI ρ i).1⟩⟩)
    (fun ρ => by rw [← b_spread_eq]; exact hW ρ) hbt hB1 hB2 hX hd1 hd2
    (by
      refine le_trans hP (le_of_eq (Finset.sum_congr rfl fun ρ _ => ?_))
      unfold Z3bd
      rw [← b_spread_eq, ← b_dimV_eq, Nat.cast_succ]
      rfl)
  push_cast
  exact this
end Formalism.MainNotions.flipTwoThree
