-- Prove2me | solution 1 for MixedPB.greedy_cc_fails_alpha_pjr_plus_for_every_alpha
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:44:50.11948+00:00
-- url     : https://prove2.me/submissions/dc00930d-a395-4b68-8a79-665db2f74152

import Theorems.hex_48.hex_c2.Thm_MixedPB_exists_greedy_cc_outcome
set_option autoImplicit false
open MixedPB

namespace GreedyCCPJRAux

/-- Two voters with private unit-cost projects `0`, `1` and a common project `2` of cost 3;
budget `B ≥ 5`. -/
noncomputable def inst (B : ℝ) (hB : 5 ≤ B) : Instance 2 (Fin 3) where
  budget := B
  approvals := ![{0, 2}, {1, 2}]
  cost := ![1, 1, 3]
  n_pos := by norm_num
  budget_pos := by linarith
  cost_pos := fun p => by fin_cases p <;> simp
  support_nonempty := fun p => by
    fin_cases p
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩

variable {B : ℝ} {hB : 5 ≤ B}

lemma supp0 : supporters (inst B hB) 0 = {0} := by
  ext i; unfold supporters; rw [Finset.mem_filter]; fin_cases i <;> simp [inst]
lemma supp1 : supporters (inst B hB) 1 = {1} := by
  ext i; unfold supporters; rw [Finset.mem_filter]; fin_cases i <;> simp [inst]
lemma supp2 : supporters (inst B hB) 2 = {0, 1} := by
  ext i; unfold supporters; rw [Finset.mem_filter]; fin_cases i <;> simp [inst]
lemma c0 : (inst B hB).cost 0 = 1 := rfl
lemma c1 : (inst B hB).cost 1 = 1 := rfl
lemma c2 : (inst B hB).cost 2 = 3 := rfl
lemma hBd : (inst B hB).budget = B := rfl

lemma cost_le (S : Finset (Fin 3)) : costSet (inst B hB) S ≤ 5 := by
  have : costSet (inst B hB) S ≤ costSet (inst B hB) Finset.univ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => ((inst B hB).cost_pos p).le
  have hu : costSet (inst B hB) Finset.univ = 5 := by
    unfold costSet; rw [Fin.sum_univ_three, c0, c1, c2]; norm_num
  linarith

/-- With budget `≥ 5` every unselected project is affordable. -/
lemma aff (S : Finset (Fin 3)) (q : Fin 3) (hq : q ∉ S) : AffordableAt (inst B hB) B S q := by
  refine ⟨hq, ?_⟩
  have h1 := cost_le (B := B) (hB := hB) (insert q S)
  unfold costSet at h1 ⊢
  rw [Finset.sum_insert hq] at h1
  linarith

lemma unrep_count (S : Finset (Fin 3)) (q : Fin 3) (i : Fin 2) (hi : supporters (inst B hB) q = {i})
    (hS : (inst B hB).approvals i ∩ S = ∅) :
    greedyCCScore (inst B hB) S q = 1 / (inst B hB).cost q := by
  unfold greedyCCScore
  rw [hi]
  have : (({i} : Finset (Fin 2)).filter fun j => (inst B hB).approvals j ∩ S = ∅) = {i} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl; exact ⟨rfl, hS⟩
  rw [this]; simp

lemma score2_le (S : Finset (Fin 3)) : greedyCCScore (inst B hB) S 2 ≤ 2 / 3 := by
  unfold greedyCCScore
  rw [supp2, c2]
  have : ((({0, 1} : Finset (Fin 2)).filter fun j => (inst B hB).approvals j ∩ S = ∅).card : ℝ) ≤ 2 := by
    have := Finset.card_filter_le ({0, 1} : Finset (Fin 2)) (fun j => (inst B hB).approvals j ∩ S = ∅)
    have h2 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
    exact_mod_cast h2 ▸ this
  linarith [show (0 : ℝ) ≤ 3 from by norm_num, div_le_div_of_nonneg_right this (by norm_num : (0 : ℝ) ≤ 3)]

lemma inter0 (S : Finset (Fin 3)) (h0 : (0 : Fin 3) ∉ S) (h2 : (2 : Fin 3) ∉ S) :
    (inst B hB).approvals 0 ∩ S = ∅ := by
  ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
  intro hx; fin_cases x <;> simp_all [inst]
lemma inter1 (S : Finset (Fin 3)) (h1 : (1 : Fin 3) ∉ S) (h2 : (2 : Fin 3) ∉ S) :
    (inst B hB).approvals 1 ∩ S = ∅ := by
  ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
  intro hx; fin_cases x <;> simp_all [inst]

/-- From any `S ⊆ {0,1}`, the run never buys `2` and ends at `{0,1}`. -/
lemma run_unique (S T : Finset (Fin 3)) (h : GreedyCCRun (inst B hB) B S T) (hS : (2 : Fin 3) ∉ S) :
    T = {0, 1} := by
  induction h with
  | stop S hstop =>
    rcases hstop with hex | hall
    · exfalso
      have := hex 2 hS
      have h1 := cost_le (B := B) (hB := hB) (insert 2 S)
      unfold costSet at h1 this
      rw [Finset.sum_insert hS] at h1
      linarith
    · obtain ⟨x, hx⟩ := hall 0
      obtain ⟨y, hy⟩ := hall 1
      rw [Finset.mem_inter] at hx hy
      have hx' : x = 0 := by
        fin_cases x <;> simp_all [inst]
      have hy' : y = 1 := by
        fin_cases y <;> simp_all [inst]
      subst hx' hy'
      ext z; fin_cases z <;> simp_all
  | step S T p hunrep haffp hmax hrest ih =>
    apply ih
    have hp2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨i, hi⟩ := hunrep
      have hs := score2_le (B := B) (hB := hB) S
      fin_cases i
      · have h0 : (0 : Fin 3) ∉ S := fun h => by
          have : (0 : Fin 3) ∈ (inst B hB).approvals 0 ∩ S := Finset.mem_inter.mpr ⟨by simp [inst], h⟩
          simp only [Fin.zero_eta] at hi; rw [hi] at this; simp at this
        have := hmax 0 (aff S 0 h0)
        rw [unrep_count S 0 0 supp0 (by simpa using hi), c0] at this
        linarith
      · have h1 : (1 : Fin 3) ∉ S := fun h => by
          have : (1 : Fin 3) ∈ (inst B hB).approvals 1 ∩ S := Finset.mem_inter.mpr ⟨by simp [inst], h⟩
          simp only [Fin.mk_one] at hi; rw [hi] at this; simp at this
        have := hmax 1 (aff S 1 h1)
        rw [unrep_count S 1 1 supp1 (by simpa using hi), c1] at this
        linarith
    rw [Finset.mem_insert, not_or]
    exact ⟨fun h => hp2 h.symm, hS⟩

end GreedyCCPJRAux

open GreedyCCPJRAux in
theorem solution (α : ℝ) (hα : 0 < α) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsGreedyCCOutcome I I.budget ∅ Q) ∧
      ∀ Q, IsGreedyCCOutcome I I.budget ∅ Q →
        ∃ N' : Finset (Fin n), N'.Nonempty ∧ ∃ p ∈ commonApproved I N' \ Q,
          costSet I (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i) + I.cost p
            ≤ α * (N'.card : ℝ) * I.budget / (n : ℝ) := by
  set a := min α 1 with ha
  have ha0 : 0 < a := lt_min hα one_pos
  have ha1 : a ≤ 1 := min_le_right _ _
  have haα : a ≤ α := min_le_left _ _
  have hB : (5 : ℝ) ≤ 5 / a := by rw [le_div_iff₀ ha0]; nlinarith
  refine ⟨2, 3, inst (5 / a) hB, exists_greedy_cc_outcome _ _ _, ?_⟩
  intro Q hQ
  have hQ' := run_unique _ Q hQ (by simp)
  subst hQ'
  refine ⟨Finset.univ, Finset.univ_nonempty, 2, ?_, ?_⟩
  · rw [Finset.mem_sdiff]
    refine ⟨?_, by decide⟩
    unfold commonApproved; rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro i _; fin_cases i <;> simp [inst]
  · have hf : (({0, 1} : Finset (Fin 3)).filter fun q => ∃ i ∈ (Finset.univ : Finset (Fin 2)),
        q ∈ (inst (5 / a) hB).approvals i) = {0, 1} := by
      ext q; fin_cases q <;> simp [inst]
    rw [hf, c2, hBd]
    unfold costSet
    rw [Finset.sum_pair (by decide), c0, c1, Finset.card_univ, Fintype.card_fin]
    have : α * 5 / a ≥ 5 := by rw [ge_iff_le, le_div_iff₀ ha0]; nlinarith
    have e : α * ((2 : ℕ) : ℝ) * (5 / a) / ((2 : ℕ) : ℝ) = α * 5 / a := by push_cast; field_simp
    rw [e]; linarith
