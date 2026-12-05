-- Prove2me | solution 1 for ErdosHajnal.weak_viral_viral
-- status  : ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-05T11:45:38.294377+00:00
-- url     : https://prove2.me/submissions/d92ed18e-22d4-4f82-bd7a-2ca037a2b765

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_93.hex_6d.Def_ErdosHajnal_Viral
import Definitions.hex_36.hex_9c.Def_ErdosHajnal_WeakViral

set_option autoImplicit false

open SimpleGraph
open Finset

namespace ErdosHajnal

/-- The complement of an induced subgraph is the induced subgraph of the
complement. -/
lemma induce_compl_eq {V : Type} (G : SimpleGraph V) (S : Set V) :
    (G.induce S)ᶜ = Gᶜ.induce S := by
  ext u v
  simp [SimpleGraph.induce, Subtype.ext_iff]

/-- If an induced subgraph on `S` has at most `δ * C(|S|,2)` edges, then it has
a subset `T` of at least half the vertices on which the maximum degree is at
most `ε |T|`, provided `2δ ≤ ε/2`. -/
lemma low_degree_subset {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (δ ε : ℝ) (hδ : 0 < δ) (hε : 2 * δ ≤ ε / 2)
    (hedges : (edgeCard (G.induce (S : Set V)) : ℝ) ≤ δ * (S.card.choose 2 : ℝ)) :
    ∃ T : Finset V, T ⊆ S ∧ (S.card : ℝ) / 2 ≤ (T.card : ℝ) ∧
      ∀ v : ↥(T : Set V), (Nat.card ((G.induce (T : Set V)).neighborSet v) : ℝ) ≤
        ε * (T.card : ℝ) := by
  classical
  have hεpos : 0 < ε := by nlinarith
  by_cases hS : S.card = 0
  · refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
    · simp [hS]
    · intro v
      exact absurd v.2 (by simp)
  · have ht : 0 < S.card := Nat.pos_of_ne_zero hS
    have htpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast ht
    let G' : SimpleGraph ↥(S : Set V) := G.induce (S : Set V)
    let t : ℕ := S.card
    have ht_eq : (t : ℝ) = (S.card : ℝ) := rfl
    let high : Finset ↥(S : Set V) :=
      Finset.univ.filter (fun v => 2 * δ * (t : ℝ) < (G'.degree v : ℝ))
    have hcard : edgeCard G' = G'.edgeFinset.card := by
      unfold edgeCard
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
      rfl
    have hsum_nat : ∑ v : ↥(S : Set V), G'.degree v = 2 * edgeCard G' := by
      rw [hcard]
      exact G'.sum_degrees_eq_twice_card_edges
    have hsum : (∑ v : ↥(S : Set V), (G'.degree v : ℝ)) = 2 * (edgeCard G' : ℝ) := by
      exact_mod_cast hsum_nat
    have hhigh_lt : (high.card : ℝ) < (t : ℝ) / 2 := by
      by_cases hhigh : high = ∅
      · simp only [hhigh, card_empty, Nat.cast_zero]
        positivity
      · have hhigh_nonempty : high.Nonempty := Finset.nonempty_iff_ne_empty.mpr hhigh
        have hhigh_sum : (high.card : ℝ) * (2 * δ * (t : ℝ)) <
            ∑ v ∈ high, (G'.degree v : ℝ) := by
          calc
            (high.card : ℝ) * (2 * δ * (t : ℝ)) = ∑ v ∈ high, (2 * δ * (t : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
            _ < ∑ v ∈ high, (G'.degree v : ℝ) := by
              apply Finset.sum_lt_sum
              · intro v hv
                exact le_of_lt (Finset.mem_filter.mp hv).2
              · obtain ⟨v0, hv0⟩ := hhigh_nonempty
                exact ⟨v0, hv0, (Finset.mem_filter.mp hv0).2⟩
        have hhigh_le : (∑ v ∈ high, (G'.degree v : ℝ)) ≤
            ∑ v : ↥(S : Set V), (G'.degree v : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ high)
          intro x _ _
          positivity
        have hbound : (high.card : ℝ) * (2 * δ * (t : ℝ)) < 2 * (edgeCard G' : ℝ) := by
          calc
            (high.card : ℝ) * (2 * δ * (t : ℝ)) < ∑ v ∈ high, (G'.degree v : ℝ) := hhigh_sum
            _ ≤ ∑ v : ↥(S : Set V), (G'.degree v : ℝ) := hhigh_le
            _ = 2 * (edgeCard G' : ℝ) := hsum
        have hbound2 : 2 * (edgeCard G' : ℝ) ≤ 2 * δ * (t.choose 2 : ℝ) := by
          nlinarith [hedges]
        have hchoose : (t.choose 2 : ℝ) = (t : ℝ) * ((t : ℝ) - 1) / 2 := by
          rw [Nat.cast_choose_two]
        have hmain : (high.card : ℝ) * (2 * δ * (t : ℝ)) <
            2 * δ * ((t : ℝ) * ((t : ℝ) - 1) / 2) := by
          calc
            (high.card : ℝ) * (2 * δ * (t : ℝ)) < 2 * (edgeCard G' : ℝ) := hbound
            _ ≤ 2 * δ * (t.choose 2 : ℝ) := hbound2
            _ = 2 * δ * ((t : ℝ) * ((t : ℝ) - 1) / 2) := by rw [hchoose]
        have hδt : (0 : ℝ) < δ * (t : ℝ) := mul_pos hδ htpos
        have hhalf : (high.card : ℝ) < ((t : ℝ) - 1) / 2 := by
          rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
          nlinarith [hmain, hδt]
        nlinarith
    let low : Finset ↥(S : Set V) :=
      Finset.univ.filter (fun v => ¬ (2 * δ * (t : ℝ) < (G'.degree v : ℝ)))
    have hlow_high : low.card + high.card = t := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset ↥(S : Set V)))
        (p := fun v => 2 * δ * (t : ℝ) < (G'.degree v : ℝ))
      dsimp only [low, high]
      rw [add_comm]
      simpa [t] using h
    have hlow_card : (low.card : ℝ) = (t : ℝ) - (high.card : ℝ) := by
      have : (low.card : ℝ) + (high.card : ℝ) = (t : ℝ) := by exact_mod_cast hlow_high
      linarith
    let T : Finset V := low.image Subtype.val
    have hTcard : T.card = low.card := by
      apply Finset.card_image_of_injective
      intro a b hab
      exact Subtype.ext hab
    have hTsub : T ⊆ S := by
      intro v hv
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hv
      exact u.2
    have hTcard_ge : (S.card : ℝ) / 2 ≤ (T.card : ℝ) := by
      rw [hTcard, hlow_card]
      have := hhigh_lt
      linarith
    refine ⟨T, hTsub, hTcard_ge, ?_⟩
    intro v
    have hvT : (v : V) ∈ T := v.2
    obtain ⟨u, hu_low, hu_eq⟩ := Finset.mem_image.mp hvT
    have hu_deg : (G'.degree u : ℝ) ≤ 2 * δ * (t : ℝ) := by
      have := Finset.mem_filter.mp hu_low
      simpa using this.2
    have hneigh : Nat.card ((G.induce (T : Set V)).neighborSet v) ≤
        Nat.card (G'.neighborSet u) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      let f : ↥((G.induce (T : Set V)).neighborSet v) → ↥(G'.neighborSet u) :=
        fun w => ⟨⟨w.val.val, hTsub w.val.2⟩, by
          have hw := w.2
          simp only [SimpleGraph.mem_neighborSet] at hw ⊢
          have hw' : G.Adj v.val w.val.val := hw
          show G.Adj (u : V) (w.val.val)
          rw [hu_eq]
          exact hw'⟩
      apply Fintype.card_le_of_injective f
      intro w1 w2 h
      have h1 : (w1.val : ↥(T : Set V)) = w2.val := by
        apply Subtype.ext
        exact congrArg (fun z : ↥(G'.neighborSet u) => (z.val.val : V)) h
      exact Subtype.ext h1
    have hdeg_eq : (Nat.card (G'.neighborSet u) : ℝ) = (G'.degree u : ℝ) := by
      rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
    have hTge : (t : ℝ) / 2 ≤ (T.card : ℝ) := by
      have := hTcard_ge
      rwa [ht_eq] at this
    calc
      (Nat.card ((G.induce (T : Set V)).neighborSet v) : ℝ) ≤
          (Nat.card (G'.neighborSet u) : ℝ) := by exact_mod_cast hneigh
      _ = (G'.degree u : ℝ) := hdeg_eq
      _ ≤ 2 * δ * (t : ℝ) := hu_deg
      _ ≤ ε * (T.card : ℝ) := by nlinarith [hε, hTge, hδ, htpos, hεpos]

end ErdosHajnal

open ErdosHajnal

/-- Weak virality implies virality (Nguyen--Scott--Seymour, *Induced subgraph
density IV*, Lemma 4.1): the average-degree form of the viral property implies
the maximum-degree form, with exponent `3d + 1` if weak virality has exponent
`d`. -/
theorem solution {W : Type} [Finite W] (H : SimpleGraph W) :
    WeakViral H → Viral H := by
  rintro ⟨d, hd, hweak⟩
  refine ⟨3 * d + 1, by omega, ?_⟩
  intro ε hε0 hεhalf V _ G hcopies
  have hε3pos : 0 < ε ^ 3 := by positivity
  have hε3half : ε ^ 3 < 1 / 2 := by nlinarith [hε0, hεhalf, sq_nonneg ε]
  have hεle1 : ε ≤ 1 := by nlinarith [hεhalf]
  have hcopies' : (indCopies H G : ℝ) ≤ ((ε ^ 3) ^ d * (Fintype.card V : ℝ)) ^ (Nat.card W) := by
    apply le_trans hcopies
    apply pow_le_pow_left₀
    · positivity
    · rw [← pow_mul]
      have hpow : ε ^ (3 * d + 1) ≤ ε ^ (3 * d) := by
        rw [pow_succ]
        have h0 : 0 ≤ ε ^ (3 * d) := by positivity
        nlinarith [hεle1, h0, hε0]
      have hV : (0 : ℝ) ≤ (Fintype.card V : ℝ) := by positivity
      nlinarith [hpow, hV]
  have hεineq : 2 * ε ^ 3 ≤ ε / 2 := by nlinarith [hε0, hεhalf, sq_nonneg ε]
  obtain ⟨S, hScard, hSedges | hSedges⟩ := hweak (ε ^ 3) hε3pos hε3half G hcopies'
  · obtain ⟨T, hTsub, hTcard, hTdeg⟩ :=
      low_degree_subset G S (ε ^ 3) ε (by positivity) hεineq hSedges
    refine ⟨T, Or.inl hTdeg, ?_⟩
    have hsize : ε ^ (3 * d + 1) * (Fintype.card V : ℝ) ≤ (T.card : ℝ) := by
      have hScard' : ε ^ (3 * d) * (Fintype.card V : ℝ) ≤ (S.card : ℝ) := by
        simpa [pow_mul] using hScard
      have hSnonneg : (0 : ℝ) ≤ (S.card : ℝ) := by positivity
      have hVnonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) := by positivity
      have hεpow : ε ^ (3 * d + 1) = ε ^ (3 * d) * ε := by rw [pow_succ]
      rw [hεpow]
      nlinarith [hScard', hTcard, hε0, hεle1, hVnonneg, hSnonneg]
    exact hsize
  · have hSedges' : (edgeCard ((Gᶜ).induce (S : Set V)) : ℝ) ≤
        ε ^ 3 * (S.card.choose 2 : ℝ) := by
      simpa only [induce_compl_eq] using hSedges
    obtain ⟨T, hTsub, hTcard, hTdeg⟩ :=
      low_degree_subset (Gᶜ) S (ε ^ 3) ε (by positivity) hεineq hSedges'
    refine ⟨T, Or.inr ?_, ?_⟩
    · intro v
      simpa only [induce_compl_eq] using hTdeg v
    · have hsize : ε ^ (3 * d + 1) * (Fintype.card V : ℝ) ≤ (T.card : ℝ) := by
        have hScard' : ε ^ (3 * d) * (Fintype.card V : ℝ) ≤ (S.card : ℝ) := by
          simpa [pow_mul] using hScard
        have hSnonneg : (0 : ℝ) ≤ (S.card : ℝ) := by positivity
        have hVnonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) := by positivity
        have hεpow : ε ^ (3 * d + 1) = ε ^ (3 * d) * ε := by rw [pow_succ]
        rw [hεpow]
        nlinarith [hScard', hTcard, hε0, hεle1, hVnonneg, hSnonneg]
      exact hsize
