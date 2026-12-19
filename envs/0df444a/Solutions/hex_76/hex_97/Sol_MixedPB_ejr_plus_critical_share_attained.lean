-- Prove2me | solution 1 for MixedPB.ejr_plus_critical_share_attained
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:34:55.431173+00:00
-- url     : https://prove2.me/submissions/d1629f1d-56fb-42ec-b6f8-d50da498380a

import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus

set_option autoImplicit false

namespace MixedPB.EJRThrLemma
open MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- The admissible (group, project) pairs. -/
noncomputable def pairs (I : Instance n P) (Pstar : Finset P) : Finset (Finset (Fin n) × P) :=
  Finset.univ.filter fun x => x.1.Nonempty ∧ x.2 ∈ commonApproved I x.1 \ Pstar

/-- The critical share of voter `i` for the pair `x`. -/
noncomputable def crit (I : Instance n P) (Pstar : Finset P) (x : Finset (Fin n) × P)
    (i : Fin n) : ℝ :=
  (costSatisfaction I i Pstar + I.cost x.2) * n / (x.1.card * I.budget)

noncomputable def gval (I : Instance n P) (Pstar : Finset P) (x : Finset (Fin n) × P) : ℝ :=
  if h : x.1.Nonempty then x.1.sup' h (crit I Pstar x) else 1

lemma key (I : Instance n P) (Pstar : Finset P) (α : ℝ) (x : Finset (Fin n) × P)
    (hx : x.1.Nonempty) (i : Fin n) :
    α * (x.1.card : ℝ) * I.budget / (n : ℝ) < costSatisfaction I i Pstar + I.cost x.2 ↔
      α < crit I Pstar x i := by
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hk : (0 : ℝ) < x.1.card := by exact_mod_cast hx.card_pos
  have hB := I.budget_pos
  unfold crit
  rw [div_lt_iff₀ hn, lt_div_iff₀ (mul_pos hk hB)]
  constructor <;> intro h <;> linarith

lemma crit_pos (I : Instance n P) (Pstar : Finset P) (x : Finset (Fin n) × P)
    (hx : x.1.Nonempty) (i : Fin n) : 0 < crit I Pstar x i := by
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hk : (0 : ℝ) < x.1.card := by exact_mod_cast hx.card_pos
  have hs : 0 ≤ costSatisfaction I i Pstar :=
    Finset.sum_nonneg fun p _ => (I.cost_pos p).le
  have := I.cost_pos x.2; have := I.budget_pos
  unfold crit; positivity

end MixedPB.EJRThrLemma

open MixedPB MixedPB.EJRThrLemma in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (Pstar : Finset P) (hP : ∃ p, p ∉ Pstar) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, EJRPlus I α Pstar ↔ α < α₀ := by
  obtain ⟨p, hp⟩ := hP
  obtain ⟨i, hi⟩ := I.support_nonempty p
  have hne : (pairs I Pstar).Nonempty := by
    refine ⟨({i}, p), ?_⟩
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨Finset.singleton_nonempty i, Finset.mem_sdiff.2 ⟨?_, hp⟩⟩
    simp only [commonApproved, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, forall_eq]
    exact (Finset.mem_filter.1 hi).2
  have hmem : ∀ x ∈ pairs I Pstar, x.1.Nonempty ∧ x.2 ∈ commonApproved I x.1 \ Pstar :=
    fun x hx => (Finset.mem_filter.1 hx).2
  refine ⟨(pairs I Pstar).inf' hne (gval I Pstar), ?_, fun α => ?_⟩
  · rw [Finset.lt_inf'_iff]
    intro x hx
    obtain ⟨hx1, -⟩ := hmem x hx
    unfold gval; rw [dif_pos hx1, Finset.lt_sup'_iff]
    obtain ⟨j, hj⟩ := hx1
    exact ⟨j, hj, crit_pos I Pstar x ⟨j, hj⟩ j⟩
  · rw [Finset.lt_inf'_iff]
    constructor
    · intro h x hx
      obtain ⟨hx1, hx2⟩ := hmem x hx
      obtain ⟨j, hj, hlt⟩ := h x.1 hx1 x.2 hx2
      unfold gval; rw [dif_pos hx1, Finset.lt_sup'_iff]
      exact ⟨j, hj, (key I Pstar α x hx1 j).1 hlt⟩
    · intro h N' hN q hq
      have hx : (N', q) ∈ pairs I Pstar := by
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hN, hq⟩
      have := h (N', q) hx
      unfold gval at this; rw [dif_pos hN, Finset.lt_sup'_iff] at this
      obtain ⟨j, hj, hlt⟩ := this
      exact ⟨j, hj, (key I Pstar α (N', q) hN j).2 hlt⟩
