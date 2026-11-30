-- Prove2me | solution 1 for HypergraphUnreliability.FPRAS.Discrete.output_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:59:56.641858+00:00
-- url     : https://prove2.me/submissions/3bc5a574-f410-46fd-bdc8-b3b0e8b6ceef

import Mathlib
import Definitions.hex_91.hex_d9.Def_HypergraphUnreliability_FPRAS_DiscreteSampler

noncomputable section

open scoped BigOperators Classical

namespace HypergraphUnreliability.FPRAS.Discrete.NonnegAux

open HypergraphUnreliability.FPRAS HypergraphUnreliability.FPRAS.Discrete

lemma y_nonneg (x : RawInstance) (e : Fin x.edges.length) : 0 ≤ y x e := by
  unfold y; positivity

lemma stepState_nonneg (x : RawInstance) (w : VertexPair x.n) (st : MarkedState x.n × ℚ)
    (e : Fin x.edges.length) (c : Bool) (J : ℕ) (h : 0 ≤ st.2) : 0 ≤ (stepState x w st e c J).2 := by
  unfold stepState
  split_ifs
  · exact mul_nonneg h (y_nonneg x e)
  · exact h
  · exact h

lemma foldl_nonneg {n : ℕ} {α : Type} (l : List α) (f : MarkedState n × ℚ → α → MarkedState n × ℚ)
    (hf : ∀ st a, 0 ≤ st.2 → 0 ≤ (f st a).2) (st : MarkedState n × ℚ) (h : 0 ≤ st.2) :
    0 ≤ (l.foldl f st).2 := by
  induction l generalizing st with
  | nil => exact h
  | cons a l ih => exact ih _ (hf st a h)

lemma round_nonneg (x : RawInstance) (w : VertexPair x.n) (ω : ℕ → Bool) (off s : ℕ)
    (st : MarkedState x.n × ℚ) (h : 0 ≤ st.2) : 0 ≤ (round x w ω off s st).2 := by
  unfold round
  apply foldl_nonneg
  · intro st e hst
    apply foldl_nonneg
    · intro st c hst
      exact stepState_nonneg x w st e c _ hst
    · exact hst
  · exact h

lemma runChain_nonneg (x : RawInstance) (w : VertexPair x.n) (ω : ℕ → Bool) (off : ℕ) :
    0 ≤ (runChain x w ω off).2 := by
  unfold runChain
  apply foldl_nonneg
  · intro st s hst; exact round_nonneg x w ω off s st hst
  · norm_num

lemma pairValue_nonneg (x : RawInstance) (w : VertexPair x.n) (ω : ℕ → Bool) (off : ℕ) :
    0 ≤ pairValue x w ω off := by
  unfold pairValue
  exact div_nonneg (runChain_nonneg x w ω off) (Nat.cast_nonneg _)

lemma sampleValue_nonneg (x : RawInstance) (ω : ℕ → Bool) (off : ℕ) : 0 ≤ sampleValue x ω off := by
  unfold sampleValue
  apply Finset.sum_nonneg; intro a _
  apply Finset.sum_nonneg; intro b _
  split_ifs
  · exact pairValue_nonneg _ _ _ _
  · exact le_rfl

lemma batchAverage_nonneg (x : RawInstance) (ω : ℕ → Bool) (j : ℕ) : 0 ≤ batchAverage x ω j := by
  unfold batchAverage
  apply div_nonneg
  · exact Finset.sum_nonneg (fun i _ => sampleValue_nonneg x ω _)
  · exact Nat.cast_nonneg _

lemma median_nonneg (x : RawInstance) (ω : ℕ → Bool) : 0 ≤ median x ω := by
  unfold median
  set l := ((List.range (r x)).map (batchAverage x ω)).insertionSort (· ≤ ·)
  have hall : ∀ q ∈ l, 0 ≤ q := by
    intro q hq
    have hq' : q ∈ (List.range (r x)).map (batchAverage x ω) :=
      (List.perm_insertionSort _ _).subset hq
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq'
    exact batchAverage_nonneg x ω j
  rw [List.getD_eq_getElem?_getD]
  cases h : l[r x / 2]? with
  | none => simp
  | some q => simpa using hall q (List.mem_of_getElem? h)

end HypergraphUnreliability.FPRAS.Discrete.NonnegAux

open HypergraphUnreliability.FPRAS HypergraphUnreliability.FPRAS.Discrete.NonnegAux in
theorem solution (x : RawInstance) (ω : ℕ → Bool) : 0 ≤ Discrete.output x ω := by
  unfold Discrete.output
  exact le_min zero_le_one (median_nonneg x ω)
