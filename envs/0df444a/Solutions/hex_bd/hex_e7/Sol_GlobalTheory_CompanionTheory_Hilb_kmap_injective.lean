-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Hilb.kmap_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:45:42.462583+00:00
-- url     : https://prove2.me/submissions/e30eb0f5-8c65-45f0-9a23-b09cb1594fb4

import Mathlib
import Definitions.hex_78.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_DiscreteSeriesHilbert_StepSqInt
import Definitions.hex_25.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterFormulaOfDiscreteSeriesDatum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hilb
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.RgDs.Hilb
variable {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}
namespace GlobalTheory.CompanionTheory.Hilb
theorem _root_.solution (B : T.V →ₗ[ℂ] L2 ε)
    (hB : ∀ (k : S7.KG ε) (v : T.V), B (T.op k v) = rreg ε (S7.toMK k) (B v)) (hB0 : B ≠ 0) :
    Function.Injective B := by
  have hker : ∀ k : S7.KG ε, ∀ v ∈ LinearMap.ker B,
      (T.τ k : T.V →L[ℂ] T.V) v ∈ LinearMap.ker B := by
    intro k v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [show (T.τ k : T.V →L[ℂ] T.V) v = T.op k v from rfl, hB k v, hv, map_zero]
  rcases T.irred (LinearMap.ker B) hker with h | h
  · exact LinearMap.ker_eq_bot.1 h
  · exact absurd (LinearMap.ker_eq_top.1 h) hB0
end GlobalTheory.CompanionTheory.Hilb
