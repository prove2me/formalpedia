-- Prove2me | solution 1 for KeySchedules.Iterative.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T23:17:58.11418+00:00
-- url     : https://prove2.me/submissions/4677a66d-45d3-4f89-9c2a-d0526dc3e5b6

import Mathlib
import Definitions.hex_a1.hex_74.Def_KeySchedules_Iterative_Oracles

namespace KeySchedules.Iterative

open Classical

theorem l21_count_append {I : Interface} (τ : Transcript I) (e : I.Q × I.R) (o : I.ι) :
    queryCount (τ ++ [e]) o = queryCount τ o + if I.oracleOf e.1 = o then 1 else 0 := by
  simp [queryCount, List.countP_append]

theorem l21_sum_count {I : Interface} (τ : Transcript I) :
    ∑ o, queryCount τ o = τ.length := by
  induction τ with
  | nil => simp [queryCount]
  | cons e τ ih =>
    have : ∀ o, queryCount (e :: τ) o = queryCount τ o + if I.oracleOf e.1 = o then 1 else 0 := by
      intro o; simp [queryCount, List.countP_cons]
    simp only [this, Finset.sum_add_distrib, ih, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      List.length_cons]

theorem l21_consistent_append {I : Interface} (A : DetAdversary I) (σ : Transcript I)
    (e : I.Q × I.R) : A.Consistent (σ ++ [e]) ↔ A.Consistent σ ∧ A.next σ = some e.1 := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have := h ⟨i, by simp⟩
      have hi := i.isLt
      simpa [List.take_append_of_le_length hi.le, List.getElem_append_left hi] using this
    · have := h ⟨σ.length, by simp⟩
      simpa using this
  · rintro ⟨h1, h2⟩ ⟨i, hi⟩
    simp only [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · have := h1 ⟨i, hi⟩
      simpa [List.take_append_of_le_length hi.le, List.getElem_append_left hi] using this
    · simpa using h2

theorem l21_consistent_take {I : Interface} (A : DetAdversary I) (τ : Transcript I) (k : ℕ)
    (h : A.Consistent τ) : A.Consistent (τ.take k) := by
  rintro ⟨i, hi⟩
  simp only [List.length_take] at hi
  have := h ⟨i, by omega⟩
  simpa [List.take_take, List.getElem_take, show min i k = i by omega] using this

theorem l21_count_le {I : Interface} (A : DetAdversary I) (q : ℕ) (hA : A.WithinBudget q)
    (σ : Transcript I) (h : A.Consistent σ) (o : I.ι) : queryCount σ o ≤ q := by
  induction σ using List.reverseRecOn generalizing o with
  | nil => simp [queryCount]
  | append_singleton σ e ih =>
    rw [l21_consistent_append] at h
    have hb := hA σ e.1 h.1 h.2
    rw [l21_count_append]
    split_ifs with he
    · subst he; omega
    · simpa using ih h.1 o

theorem l21_length_le {I : Interface} (A : DetAdversary I) (q : ℕ) (hA : A.WithinBudget q)
    (σ : Transcript I) (h : A.Consistent σ) : σ.length ≤ q * Fintype.card I.ι := by
  rw [← l21_sum_count]
  calc ∑ o, queryCount σ o ≤ ∑ _o : I.ι, q :=
        Finset.sum_le_sum (fun o _ => l21_count_le A q hA σ h o)
    _ = q * Fintype.card I.ι := by simp [mul_comm]

/-- The finite set of transcripts of length at most `q * |ι|`. -/
noncomputable def l21L (I : Interface) (q : ℕ) : Finset (Transcript I) :=
  (List.finite_length_le (I.Q × I.R) (q * Fintype.card I.ι)).toFinset

theorem l21_mem_L {I : Interface} (A : DetAdversary I) (q : ℕ) (hA : A.WithinBudget q)
    (τ : Transcript I) (h : A.Complete τ) : τ ∈ l21L I q := by
  simp only [l21L, Set.Finite.mem_toFinset]
  exact l21_length_le A q hA τ h.1

theorem l21_sumComplete {I : Interface} (A : DetAdversary I) (q : ℕ) (hA : A.WithinBudget q)
    (f : Transcript I → ℝ) :
    A.sumComplete f = ∑ τ ∈ l21L I q, if A.Complete τ then f τ else 0 := by
  unfold DetAdversary.sumComplete
  apply tsum_eq_sum
  intro τ hτ
  rw [if_neg]
  exact fun h => hτ (l21_mem_L A q hA τ h)

theorem l21_step {I : Interface} (p : System I) (A : DetAdversary I) (q : ℕ)
    (hA : A.WithinBudget q) (σ : Transcript I) (hσ : A.Consistent σ)
    (IH : ∀ x, A.next σ = some x → ∀ y, ∑ τ ∈ l21L I q,
      (if A.Complete τ ∧ σ ++ [(x, y)] <+: τ then p.prob τ else 0) = p.prob (σ ++ [(x, y)])) :
    ∑ τ ∈ l21L I q, (if A.Complete τ ∧ σ <+: τ then p.prob τ else 0) = p.prob σ := by
  have htake : ∀ (e : I.Q × I.R) (rest : Transcript I),
      (σ ++ e :: rest).take (σ.length + 1) = σ ++ [e] := by
    intro e rest; simp [List.take_append]
  cases hnx : A.next σ with
  | none =>
    have hc : A.Complete σ := ⟨hσ, hnx⟩
    have key : ∀ τ, (A.Complete τ ∧ σ <+: τ) ↔ τ = σ := by
      intro τ; constructor
      · rintro ⟨hτ, rest, rfl⟩
        cases rest with
        | nil => simp
        | cons e rest =>
          exfalso
          have h1 := l21_consistent_take A _ (σ.length + 1) hτ.1
          rw [htake, l21_consistent_append, hnx] at h1
          exact absurd h1.2 (by simp)
      · rintro rfl; exact ⟨hc, List.prefix_refl _⟩
    simp_rw [key]
    rw [Finset.sum_ite_eq', if_pos (l21_mem_L A q hA σ hc)]
  | some x =>
    have hpt : ∀ τ, (if A.Complete τ ∧ σ <+: τ then p.prob τ else 0) =
        ∑ y, if A.Complete τ ∧ σ ++ [(x, y)] <+: τ then p.prob τ else 0 := by
      intro τ
      by_cases h : A.Complete τ ∧ σ <+: τ
      · rw [if_pos h]
        obtain ⟨hτ, rest, rfl⟩ := h
        cases rest with
        | nil =>
          exfalso
          have := hτ.2
          rw [List.append_nil, hnx] at this
          exact absurd this (by simp)
        | cons e rest =>
          have h1 := l21_consistent_take A _ (σ.length + 1) hτ.1
          rw [htake, l21_consistent_append, hnx] at h1
          have hx : x = e.1 := Option.some.inj h1.2
          have key : ∀ y, (A.Complete (σ ++ e :: rest) ∧ σ ++ [(x, y)] <+: σ ++ e :: rest) ↔
              y = e.2 := by
            intro y
            rw [List.prefix_append_right_inj, List.cons_prefix_cons]
            obtain ⟨e1, e2⟩ := e
            simp only at hx
            subst hx
            simp [hτ]
          simp_rw [key]
          simp
      · rw [if_neg h]; symm
        apply Finset.sum_eq_zero
        intro y _
        rw [if_neg]
        rintro ⟨h1, h2⟩
        exact h ⟨h1, (List.prefix_append σ _).trans h2⟩
    rw [Finset.sum_congr rfl (fun τ _ => hpt τ), Finset.sum_comm,
      Finset.sum_congr rfl (fun y _ => IH x hnx y)]
    exact p.prob_extend σ x

theorem l21_prefix_sum {I : Interface} (p : System I) (A : DetAdversary I) (q : ℕ)
    (hA : A.WithinBudget q) : ∀ n : ℕ, ∀ σ : Transcript I, A.Consistent σ →
    q * Fintype.card I.ι - σ.length ≤ n →
    ∑ τ ∈ l21L I q, (if A.Complete τ ∧ σ <+: τ then p.prob τ else 0) = p.prob σ := by
  intro n
  induction n with
  | zero =>
    intro σ hσ hn
    apply l21_step p A q hA σ hσ
    intro x hx y
    exfalso
    have hc : A.Consistent (σ ++ [(x, y)]) := (l21_consistent_append A σ _).2 ⟨hσ, hx⟩
    have := l21_length_le A q hA _ hc
    simp at this
    omega
  | succ n ih =>
    intro σ hσ hn
    apply l21_step p A q hA σ hσ
    intro x hx y
    have hc : A.Consistent (σ ++ [(x, y)]) := (l21_consistent_append A σ _).2 ⟨hσ, hx⟩
    have := l21_length_le A q hA _ hc
    simp at this
    exact ih _ hc (by simp; omega)

theorem l21_total {I : Interface} (p : System I) (A : DetAdversary I) (q : ℕ)
    (hA : A.WithinBudget q) :
    ∑ τ ∈ l21L I q, (if A.Complete τ then p.prob τ else 0) = 1 := by
  have := l21_prefix_sum p A q hA _ [] (fun i => absurd i.isLt (by simp)) le_rfl
  simpa [p.prob_nil] using this

end KeySchedules.Iterative

open KeySchedules.Iterative

theorem solution {I : Interface} {Aux : Type} [Fintype Aux] (S0 S1 : System I)
    (P0 P1 : Transcript I → Aux → ℝ) (hP0 : ∀ τ a, 0 ≤ P0 τ a) (hP1 : ∀ τ a, 0 ≤ P1 τ a)
    (hS0 : ∀ τ, ∑ a, P0 τ a = S0.prob τ) (hS1 : ∀ τ, ∑ a, P1 τ a = S1.prob τ)
    (allowed : Set (Transcript I)) (bad : Set (Transcript I × Aux))
    (g : Transcript I × Aux → ℝ)
    (hg : ∀ τ ∈ allowed, ∀ a, 0 < P0 τ a → 0 ≤ g (τ, a))
    (hratio : ∀ τ ∈ allowed, ∀ a, 0 < P0 τ a → (τ, a) ∉ bad →
      (1 - g (τ, a)) * P0 τ a ≤ P1 τ a)
    (q : ℕ) (A : Adversary I) (hA : A.WithinBudget q)
    (hAllowed : ∀ i τ, (A.strat i).Complete τ → τ ∈ allowed) :
    advantage S0.prob S1.prob A
        ≤ A.sumComplete (fun τ => ∑ a, P0 τ a * gStar bad g (τ, a)) ∧
    A.sumComplete (fun τ => ∑ a, P0 τ a * gStar bad g (τ, a))
        ≤ A.sumComplete (fun τ => ∑ a, P0 τ a * g (τ, a))
          + A.sumComplete (fun τ => ∑ a, bad.indicator (fun x => P0 x.1 x.2) (τ, a)) := by
  classical
  have pa : ∀ τ ∈ allowed, ∀ a, P0 τ a - P1 τ a ≤ P0 τ a * gStar bad g (τ, a) ∧
      0 ≤ P0 τ a * gStar bad g (τ, a) ∧
      P0 τ a * gStar bad g (τ, a) ≤
        P0 τ a * g (τ, a) + bad.indicator (fun x => P0 x.1 x.2) (τ, a) := by
    intro τ hτ a
    have h0 := hP0 τ a
    have h1 := hP1 τ a
    rcases h0.lt_or_eq with hpos | hz
    · have hgn := hg τ hτ a hpos
      unfold gStar
      by_cases hb : (τ, a) ∈ bad
      · simp only [if_pos hb, Set.indicator_of_mem hb, mul_one]
        exact ⟨by linarith, h0, by nlinarith⟩
      · simp only [if_neg hb, Set.indicator_of_notMem hb, add_zero]
        have hr := hratio τ hτ a hpos hb
        refine ⟨?_, mul_nonneg h0 (le_min zero_le_one hgn),
          mul_le_mul_of_nonneg_left (min_le_right _ _) h0⟩
        rcases le_total 1 (g (τ, a)) with hh | hh
        · rw [min_eq_left hh]; linarith
        · rw [min_eq_right hh]; nlinarith
    · refine ⟨by rw [← hz]; linarith, by rw [← hz]; simp, ?_⟩
      have hi : 0 ≤ bad.indicator (fun x => P0 x.1 x.2) (τ, a) :=
        Set.indicator_nonneg (fun x _ => hP0 x.1 x.2) _
      rw [← hz]
      linarith
  have pt : ∀ τ ∈ allowed, S0.prob τ - S1.prob τ ≤ ∑ a, P0 τ a * gStar bad g (τ, a) ∧
      0 ≤ ∑ a, P0 τ a * gStar bad g (τ, a) := by
    intro τ hτ
    refine ⟨?_, Finset.sum_nonneg fun a _ => (pa τ hτ a).2.1⟩
    rw [← hS0, ← hS1, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun a _ => (pa τ hτ a).1
  refine ⟨?_, ?_⟩
  · unfold advantage Adversary.accept Adversary.sumComplete
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (A.weight_nonneg i)]
    apply mul_le_mul_of_nonneg_left _ (A.weight_nonneg i)
    have hD := hA i
    have t0 := l21_total S0 (A.strat i) q hD
    have t1 := l21_total S1 (A.strat i) q hD
    unfold DetAdversary.accept
    rw [l21_sumComplete _ q hD, l21_sumComplete _ q hD, l21_sumComplete _ q hD]
    rw [abs_sub_le_iff]
    constructor
    · calc _ = ∑ τ ∈ l21L I q,
            ((if (A.strat i).Complete τ then (if (A.strat i).out τ = true then S1.prob τ else 0)
                else 0)
              - (if (A.strat i).Complete τ then (if (A.strat i).out τ = true then S0.prob τ else 0)
                else 0)
              + ((if (A.strat i).Complete τ then S0.prob τ else 0)
                - (if (A.strat i).Complete τ then S1.prob τ else 0))) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, t0, t1]
            ring
        _ ≤ _ := by
            apply Finset.sum_le_sum
            intro τ _
            by_cases hc : (A.strat i).Complete τ
            · have := pt τ (hAllowed i τ hc)
              simp only [if_pos hc]
              split_ifs <;> linarith
            · simp [hc]
    · rw [← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro τ _
      by_cases hc : (A.strat i).Complete τ
      · have := pt τ (hAllowed i τ hc)
        simp only [if_pos hc]
        split_ifs <;> linarith
      · simp [hc]
  · unfold Adversary.sumComplete
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (A.weight_nonneg i)
    have hD := hA i
    rw [l21_sumComplete _ q hD, l21_sumComplete _ q hD, l21_sumComplete _ q hD,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro τ _
    by_cases hc : (A.strat i).Complete τ
    · simp only [if_pos hc]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun a _ => (pa τ (hAllowed i τ hc) a).2.2
    · simp [hc]

