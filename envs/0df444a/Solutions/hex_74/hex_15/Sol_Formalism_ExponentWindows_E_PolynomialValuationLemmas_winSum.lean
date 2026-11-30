-- Prove2me | solution 1 for Formalism.ExponentWindows.E.PolynomialValuationLemmas.winSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:43:32.090322+00:00
-- url     : https://prove2.me/submissions/1b228e46-dc94-4932-b4c0-5d3b7d3c25bb

import Mathlib
import Definitions.hex_1e.hex_fe.Def_Formalism_DistinguishedUnitIdeals_PhiFreeOfBasis
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_6e.hex_68.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_PolynomialEvaluationValuation
import Theorems.hex_6f.hex_a0.Thm_Formalism_ExponentWindows_E_PolynomialValuationLemmas_sum_le_sum_cover
import Theorems.hex_4d.hex_6b.Thm_Formalism_ExponentWindows_E_PolynomialValuationLemmas_cover
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_45.hex_fd.Thm_Formalism_WindowSums_arc_WindowSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply



set_option autoImplicit false
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.PolynomialValuationLemmas
namespace Formalism.ExponentWindows.E.PolynomialValuationLemmas
theorem _root_.solution (ℓ : ℕ) (JS : Finset ℤ) (K : ℕ) (a : Fin K → ℤ) (y : Fin K → ℕ) (R : ℕ)
    (hp : ℓ.Prime) (h : InWindows JS K a y R) :
    ((∑ i ∈ JS.erase 0, padicValInt ℓ i : ℕ) : ℝ) ≤
      (∑ m, (y m : ℝ)) / ((ℓ : ℝ) - 1) + (K : ℝ) * Real.logb ℓ R := by
  have : Fact ℓ.Prime := ⟨hp⟩
  set S := JS.erase 0 with hSdef
  set W : Fin K → Finset ℤ := fun k => Finset.Ico (a k) (a k + (y k : ℤ)) with hWdef
  calc ((∑ i ∈ S, padicValInt ℓ i : ℕ) : ℝ)
      ≤ ((∑ k, ∑ i ∈ S.filter (fun i => i ∈ W k), padicValInt ℓ i : ℕ) : ℝ) := by
        exact_mod_cast sum_le_sum_cover W S (cover h) (fun i => padicValInt ℓ i)
    _ = ∑ k, ((∑ i ∈ S.filter (fun i => i ∈ W k), padicValInt ℓ i : ℕ) : ℝ) := by
        push_cast; rfl
    _ ≤ ∑ k, ((y k : ℝ) / ((ℓ : ℝ) - 1) + Real.logb ℓ R) := by
        refine Finset.sum_le_sum fun k _ => ?_
        refine Formalism.WindowSums.arc_WindowSum ℓ (a k) (y k) R _ ?_ ?_ ?_
        · intro i hi
          exact (Finset.mem_filter.mp hi).2
        · intro h0
          have := (Finset.mem_filter.mp h0).1
          simp [hSdef] at this
        · intro i hi
          exact h.2 i (Finset.mem_of_mem_erase (Finset.mem_filter.mp hi).1)
    _ = (∑ m, (y m : ℝ)) / ((ℓ : ℝ) - 1) + (K : ℝ) * Real.logb ℓ R := by
        rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
end Formalism.ExponentWindows.E.PolynomialValuationLemmas
