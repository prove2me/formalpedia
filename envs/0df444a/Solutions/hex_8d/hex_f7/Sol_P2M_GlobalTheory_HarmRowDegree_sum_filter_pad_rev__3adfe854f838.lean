-- Prove2me | solution 1 for P2M_GlobalTheory_HarmRowDegree_sum_filter_pad_rev__3adfe854f838
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:47:32.661135+00:00
-- url     : https://prove2.me/submissions/b56fb98c-2315-4e17-8231-1d59f169bd68

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_f5.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumRowDegreeEqOfHarmonicHighestCasimir
import Theorems.hex_ac.hex_40.Thm_GlobalTheory_Harm_sum_filter_lt_eq_sum_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.JointHarm
namespace GlobalTheory.HarmRowDegree
open GlobalTheory.Harm GlobalTheory.Harm.HighestUnique
private theorem sum_filter_not_lt_eq_sum_range_sub (n i : ℕ) (G : ℕ → ℤ) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ (k : ℕ) < i), G (n - 1 - k) =
      ∑ j ∈ Finset.range (n - i), G j := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun j => if ¬ j < i then G (n - 1 - j) else 0) n]
  rw [← Finset.sum_range_reflect (fun j => if ¬ j < i then G (n - 1 - j) else 0) n]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.sub_le n i)) ?_]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have e1 : ¬ (n - 1 - j < i) := by omega
    have e2 : n - 1 - (n - 1 - j) = j := by omega
    rw [if_pos e1, e2]
  · intro j hj hj'
    have h1 := Finset.mem_range.mp hj
    have h2 : ¬ j < n - i := fun h => hj' (Finset.mem_range.mpr h)
    have e1 : n - 1 - j < i := by omega
    rw [if_neg (not_not.mpr e1)]
end GlobalTheory.HarmRowDegree
end

set_option autoImplicit false
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.HarmRowDegree
open GlobalTheory.Harm GlobalTheory.Harm.HighestUnique
namespace GlobalTheory.HarmRowDegree
theorem _root_.solution {n q : ℕ} (b : Fin q → ℕ) (hb : ∀ i : Fin q, n ≤ i → b i = 0)
    (i : ℕ) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ (k : ℕ) < i),
      (if h : n - 1 - (k : ℕ) < q then (b ⟨n - 1 - k, h⟩ : ℤ) else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin q => (j : ℕ) < n - i), (b j : ℤ) := by
  rw [sum_filter_lt_eq_sum_range (fun j : Fin q => (b j : ℤ)) (n - i)]
  exact sum_filter_not_lt_eq_sum_range_sub n i (fun j => if h : j < q then (b ⟨j, h⟩ : ℤ) else 0)
end GlobalTheory.HarmRowDegree
