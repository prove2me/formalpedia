-- Prove2me | solution 1 for MulticastPoS.corollary_2_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T00:34:42.619985+00:00
-- url     : https://prove2.me/submissions/63b3b970-f2d9-4f71-abf0-f6168076260a

import Mathlib
import Definitions.hex_27.hex_4f.Def_MulticastPoS_game
import Definitions.hex_df.hex_c0.Def_MulticastPoS_IsGlobalMin

open CongestionPoA.AsymSum PriceOfStability.Harmonic

namespace MulticastPoS.Cor21

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

/-- Load of `e`, split into the other players and player `i`. -/
lemma load_split (A : ι → Finset E) (i : ι) (e : E) :
    load A e = (Finset.univ.filter (fun j => j ≠ i ∧ e ∈ A j)).card +
      if e ∈ A i then 1 else 0 := by
  unfold load
  have h : Finset.univ.filter (fun j => e ∈ A j) =
      Finset.univ.filter (fun j => j ≠ i ∧ e ∈ A j) ∪
        Finset.univ.filter (fun j => j = i ∧ e ∈ A j) := by
    ext j; by_cases hj : j = i <;> simp [hj]
  rw [h, Finset.card_union_of_disjoint]
  · congr 1
    by_cases hi : e ∈ A i
    · simp only [hi, if_true]
      rw [Finset.card_eq_one]; exact ⟨i, by ext j; by_cases hj : j = i <;> simp [hj, hi]⟩
    · simp only [hi, if_false, Finset.card_eq_zero]
      ext j; by_cases hj : j = i <;> simp [hj, hi]
  · rw [Finset.disjoint_filter]; intro j _ h1 h2; exact h1.1 h2.1

lemma others_update (A : ι → Finset E) (i : ι) (T : Finset E) (e : E) :
    Finset.univ.filter (fun j => j ≠ i ∧ e ∈ Function.update A i T j) =
      Finset.univ.filter (fun j => j ≠ i ∧ e ∈ A j) := by
  ext j; by_cases hj : j = i <;> simp [hj]

lemma sum_Icc_ite (f : ℕ → ℝ) (n : ℕ) (p : Prop) [Decidable p] :
    ∑ x ∈ Finset.Icc 1 (n + if p then 1 else 0), f x =
      ∑ x ∈ Finset.Icc 1 n, f x + if p then f (n + 1) else 0 := by
  by_cases hp : p
  · simp only [hp, if_true]
    rw [Finset.sum_Icc_succ_top (by omega)]
  · simp [hp]

lemma cost_eq (G : CongestionGame ι E) (A : ι → Finset E) (i : ι) :
    cost G A i = ∑ e, if e ∈ A i then
      G.latency e ((Finset.univ.filter (fun j => j ≠ i ∧ e ∈ A j)).card + 1) else 0 := by
  unfold cost
  rw [← Finset.sum_filter]
  have : Finset.univ.filter (fun e => e ∈ A i) = A i := by ext; simp
  rw [this]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [load_split A i e, if_pos he]

lemma potential_change (G : CongestionGame ι E) (S : ι → Finset E) (i : ι) (T : Finset E) :
    potential G (Function.update S i T) - potential G S =
      cost G (Function.update S i T) i - cost G S i := by
  have key : ∀ A : ι → Finset E, potential G A =
      ∑ e, ∑ x ∈ Finset.Icc 1 (Finset.univ.filter (fun j => j ≠ i ∧ e ∈ A j)).card,
        G.latency e x + cost G A i := by
    intro A
    rw [cost_eq, ← Finset.sum_add_distrib]
    unfold potential
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [load_split A i e, sum_Icc_ite]
  rw [key, key S]
  simp only [others_update]
  ring

end MulticastPoS.Cor21

open MulticastPoS

theorem solution :
    (∀ {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]
      (Γ : CongestionGame ι E) (P : ι → Finset E), IsGlobalMin Γ P → IsPureNash Γ P) ∧
    (∀ {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
      (G : SimpleGraph V) (c : Sym2 V → ℝ) (t : V) (s : ι → V),
      (∀ i, G.Reachable (s i) t) → ∃ P, IsGlobalMin (game G c t s) P) := by
  refine ⟨?_, ?_⟩
  · intro ι E _ _ _ _ Γ P hP
    refine ⟨hP.1, fun i S hS => ?_⟩
    have hprof : IsProfile Γ (Function.update P i S) := by
      intro j
      by_cases hj : j = i
      · subst hj; simpa using hS
      · simpa [hj] using hP.1 j
    have h1 := hP.2 _ hprof
    have h2 := MulticastPoS.Cor21.potential_change Γ P i S
    linarith
  · intro V ι _ _ _ _ G c t s hreach
    classical
    have hne : ∀ i, ((game G c t s).strategies i).Nonempty := by
      intro i
      obtain ⟨w⟩ := hreach i
      refine ⟨w.toPath.1.edges.toFinset, ?_⟩
      show _ ∈ pathStrategies G t s i
      simp only [pathStrategies, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨w.toPath.1, w.toPath.2, rfl⟩
    have hF : (Fintype.piFinset (game G c t s).strategies).Nonempty :=
      Fintype.piFinset_nonempty.mpr hne
    obtain ⟨P, hPmem, hPmin⟩ :=
      Finset.exists_min_image _ (potential (game G c t s)) hF
    refine ⟨P, fun i => Fintype.mem_piFinset.mp hPmem i, fun R hR => ?_⟩
    exact hPmin R (Fintype.mem_piFinset.mpr hR)
