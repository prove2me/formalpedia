-- Prove2me | solution 1 for GlobalTheory.SepCusp.exists_threshold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:52:45.739133+00:00
-- url     : https://prove2.me/submissions/29de0f2a-ffc8-49ed-9ec7-e2250ee9f824

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_ff.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_CuspStatementPf
import Definitions.hex_8e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedSectionInSpanOfGap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.GramDeterminantReal ReciprocityTheory.ChartRestriction.G.FD.PositiveMinorUnits
  ReciprocityTheory.ChartRestriction.G.FD.MajorantFamilyNorms ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.FactorialDivisibilityBounds
noncomputable section
open GlobalTheory GlobalTheory.SepCusp
namespace GlobalTheory.SepCusp
theorem _root_.solution {r : ℕ} (p : ℕ) (w : Fin r → ℤ)
    (h : ∀ a b : Fin r, (a : ℕ) < p → p ≤ (b : ℕ) → w a < w b) :
    ∃ M : ℤ, (∀ a : Fin r, (a : ℕ) < p → w a ≤ M) ∧ ∀ b : Fin r, p ≤ (b : ℕ) → M + 1 ≤ w b := by
  classical
  by_cases hne : (Finset.univ.filter fun b : Fin r => p ≤ (b : ℕ)).Nonempty
  · obtain ⟨b0, hb0, hmin⟩ := Finset.exists_min_image _ w hne
    refine ⟨w b0 - 1, fun a ha => ?_, fun b hb => ?_⟩
    · have := h a b0 ha (Finset.mem_filter.mp hb0).2
      omega
    · have := hmin b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      omega
  · obtain ⟨M, hM⟩ := (Set.finite_range w).bddAbove
    exact ⟨M, fun a _ => hM ⟨a, rfl⟩,
      fun b hb => absurd ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩ hne⟩
end GlobalTheory.SepCusp
