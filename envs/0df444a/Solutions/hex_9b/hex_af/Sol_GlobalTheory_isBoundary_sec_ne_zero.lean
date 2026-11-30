-- Prove2me | solution 1 for GlobalTheory.isBoundary_sec_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:18:36.833585+00:00
-- url     : https://prove2.me/submissions/d6668710-5462-43e9-887d-9afc45ea53d1

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_10.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothInChartStatement
import Definitions.hex_29.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSmoothOffDivisor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    {m : ℕ} (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (D : Fin m → Set X)
    (hB : IsBoundary A L s D) (i : Fin m) (y0 : X) (hy0 : y0 ∉ D i) : s i y0 y0 ≠ 0 := by
  obtain ⟨-, -, hsnc, -⟩ := hB i
  obtain ⟨ψ', -, hx, -, σ, -, hW, u, -, hu0, hs⟩ := hsnc y0
  rw [hs y0 hx]
  refine mul_ne_zero (hu0 y0 hx) ?_
  refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
  rcases hk : σ k with _ | j
  · simp
  · simp only
    by_cases hki : k = i
    · subst hki
      simp only [Pi.single_eq_same, pow_one]
      intro h0
      have : y0 ∈ D k ∩ ψ'.source := by
        rw [hW k]; exact ⟨hx, j, hk, h0⟩
      exact hy0 this.1
    · simp [Pi.single_eq_of_ne hki]
end GlobalTheory
