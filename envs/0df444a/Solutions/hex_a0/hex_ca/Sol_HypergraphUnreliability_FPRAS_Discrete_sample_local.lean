-- Prove2me | solution 1 for HypergraphUnreliability.FPRAS.Discrete.sample_local
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:07:08.632398+00:00
-- url     : https://prove2.me/submissions/d0bb7456-5318-4a6b-a353-39e416e91abb

import Mathlib
import Definitions.hex_91.hex_d9.Def_HypergraphUnreliability_FPRAS_DiscreteSampler

noncomputable section

open scoped BigOperators Classical

namespace HypergraphUnreliability.FPRAS.Discrete.LocalAux

open HypergraphUnreliability.FPRAS HypergraphUnreliability.FPRAS.Discrete

lemma bitsValue_congr (ω ω' : ℕ → Bool) (o q : ℕ) (h : ∀ k < q, ω (o + k) = ω' (o + k)) :
    bitsValue ω o q = bitsValue ω' o q := by
  unfold bitsValue
  apply Finset.sum_congr rfl
  intro k hk
  rw [h k (Finset.mem_range.mp hk)]

lemma draw_congr (x : RawInstance) (ω ω' : ℕ → Bool) (off i : ℕ) (hi : i < events x)
    (h : ∀ j < chainBits x, ω (off + j) = ω' (off + j)) : draw x ω off i = draw x ω' off i := by
  unfold draw
  apply bitsValue_congr
  intro k hk
  have : i * Q x + k < chainBits x := by
    unfold chainBits
    have : (i + 1) * Q x ≤ events x * Q x := Nat.mul_le_mul_right _ hi
    nlinarith
  have := h (i * Q x + k) this
  simpa [Nat.add_assoc] using this

lemma round_congr (x : RawInstance) (w : VertexPair x.n) (ω ω' : ℕ → Bool) (off s : ℕ)
    (hs : s < L x) (h : ∀ j < chainBits x, ω (off + j) = ω' (off + j))
    (st : MarkedState x.n × ℚ) : round x w ω off s st = round x w ω' off s st := by
  unfold round
  apply List.foldl_ext
  intro st e _
  apply List.foldl_ext
  intro st c hc
  rw [draw_congr x ω ω' off _ ?_ h]
  unfold events m
  have he := e.isLt
  have hc' : c.toNat ≤ 1 := by cases c <;> simp
  have : (s + 1) * (2 * x.edges.length) ≤ L x * (2 * x.edges.length) :=
    Nat.mul_le_mul_right _ hs
  nlinarith

lemma runChain_congr (x : RawInstance) (w : VertexPair x.n) (ω ω' : ℕ → Bool) (off : ℕ)
    (h : ∀ j < chainBits x, ω (off + j) = ω' (off + j)) :
    runChain x w ω off = runChain x w ω' off := by
  unfold runChain
  apply List.foldl_ext
  intro st s hs
  exact round_congr x w ω ω' off s (List.mem_range.mp hs) h st

lemma pairValue_congr (x : RawInstance) (w : VertexPair x.n) (ω ω' : ℕ → Bool) (off : ℕ)
    (h : ∀ j < chainBits x, ω (off + j) = ω' (off + j)) :
    pairValue x w ω off = pairValue x w ω' off := by
  unfold pairValue
  rw [runChain_congr x w ω ω' off h]

end HypergraphUnreliability.FPRAS.Discrete.LocalAux

open HypergraphUnreliability.FPRAS HypergraphUnreliability.FPRAS.Discrete.LocalAux in
theorem solution (x : RawInstance) (ω ω' : ℕ → Bool) (off : ℕ)
    (h : ∀ i < Discrete.sampleBits x, ω (off + i) = ω' (off + i)) :
    Discrete.sampleValue x ω off = Discrete.sampleValue x ω' off := by
  unfold Discrete.sampleValue
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  split_ifs with hab
  · apply pairValue_congr
    intro j hj
    have ha := a.isLt
    have hb := b.isLt
    have hab' : a.val * x.n + b.val + 1 ≤ x.n * x.n := by nlinarith
    have : (a.val * x.n + b.val) * Discrete.chainBits x + j < Discrete.sampleBits x := by
      unfold Discrete.sampleBits
      have := Nat.mul_le_mul_right (Discrete.chainBits x) hab'
      nlinarith
    have := h _ this
    simpa [Nat.add_assoc] using this
  · rfl
