-- Prove2me | solution 1 for MixedPB.greedy_rules_neutral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:07:34.687696+00:00
-- url     : https://prove2.me/submissions/a7c22ce0-3582-4e14-9fbb-7e1922359e7d

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy

set_option autoImplicit false

open MixedPB

namespace Neutral

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma mem_map (σ : P ≃ P) (S : Finset P) (p : P) : σ p ∈ S.map σ.toEmbedding ↔ p ∈ S := by
  simp

lemma map_insert (σ : P ≃ P) (S : Finset P) (p : P) :
    (insert p S).map σ.toEmbedding = insert (σ p) (S.map σ.toEmbedding) := by
  simp [Finset.map_insert]

section
variable (I I' : Instance n P) (σ : P ≃ P)
  (happ : ∀ i, I'.approvals i = (I.approvals i).map σ.toEmbedding)
  (hcost : ∀ p, I'.cost (σ p) = I.cost p)
include happ hcost

lemma mem_app (i : Fin n) (p : P) : σ p ∈ I'.approvals i ↔ p ∈ I.approvals i := by
  rw [happ]; simp

lemma supp (p : P) : supporters I' (σ p) = supporters I p := by
  unfold supporters; simp only [mem_app I I' σ happ hcost]

lemma cs (S : Finset P) : costSet I' (S.map σ.toEmbedding) = costSet I S := by
  unfold costSet; rw [Finset.sum_map]; exact Finset.sum_congr rfl fun p _ => hcost p

lemma aff (B : ℝ) (S : Finset P) (p : P) :
    AffordableAt I' B (S.map σ.toEmbedding) (σ p) ↔ AffordableAt I B S p := by
  unfold AffordableAt
  rw [mem_map σ, cs I I' σ happ hcost, hcost]

lemma exh (B : ℝ) (S : Finset P) :
    ExhaustiveAt I' B (S.map σ.toEmbedding) ↔ ExhaustiveAt I B S := by
  unfold ExhaustiveAt
  constructor
  · intro h p hp
    have := h (σ p) (by rwa [mem_map σ])
    rwa [cs I I' σ happ hcost, hcost] at this
  · intro h q hq
    have hq' : σ.symm q ∉ S := by
      rw [← mem_map σ S]; simpa using hq
    have := h _ hq'
    rw [← cs I I' σ happ hcost, ← hcost] at this
    simpa using this

lemma maxu (S : Finset P) (p : P) :
    MaxSupportUnselected I' (S.map σ.toEmbedding) (σ p) ↔ MaxSupportUnselected I S p := by
  unfold MaxSupportUnselected
  rw [mem_map σ, supp I I' σ happ hcost]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨h0, fun q hq => ?_⟩
    have := h1 (σ q) (by rwa [mem_map σ])
    rwa [supp I I' σ happ hcost] at this
  · rintro ⟨h0, h1⟩
    refine ⟨h0, fun q hq => ?_⟩
    have hq' : σ.symm q ∉ S := by rw [← mem_map σ S]; simpa using hq
    have := h1 _ hq'
    rw [← supp I I' σ happ hcost] at this
    simpa using this

lemma greedy_fwd (B : ℝ) (v : GreedyVariant) (S T : Finset P) (h : GreedyRun I B v S T) :
    GreedyRun I' B v (S.map σ.toEmbedding) (T.map σ.toEmbedding) := by
  induction h with
  | stop S hstop => exact GreedyRun.stop _ ((exh I I' σ happ hcost B S).2 hstop)
  | stop_early S p hv hmax hun =>
      refine GreedyRun.stop_early _ (σ p) hv ((maxu I I' σ happ hcost S p).2 hmax) ?_
      rw [cs I I' σ happ hcost, hcost]; exact hun
  | step_standard S T p hv hmax _ ih =>
      refine GreedyRun.step_standard _ _ (σ p) hv ⟨(aff I I' σ happ hcost B S p).2 hmax.1,
        fun q hq => ?_⟩ (by rw [← map_insert σ]; exact ih)
      have hq' : AffordableAt I B S (σ.symm q) := by
        rw [← aff I I' σ happ hcost]; simpa using hq
      have := hmax.2 _ hq'
      rw [← supp I I' σ happ hcost, ← supp I I' σ happ hcost] at this
      simpa using this
  | step_early S T p hv hmax hle _ ih =>
      refine GreedyRun.step_early _ _ (σ p) hv ((maxu I I' σ happ hcost S p).2 hmax) ?_
        (by rw [← map_insert σ]; exact ih)
      rw [cs I I' σ happ hcost, hcost]; exact hle

lemma unrep (S : Finset P) (i : Fin n) :
    I'.approvals i ∩ S.map σ.toEmbedding = ∅ ↔ I.approvals i ∩ S = ∅ := by
  rw [happ, ← Finset.map_inter, Finset.map_eq_empty]

lemma score (S : Finset P) (p : P) :
    greedyCCScore I' (S.map σ.toEmbedding) (σ p) = greedyCCScore I S p := by
  unfold greedyCCScore
  rw [supp I I' σ happ hcost, hcost]
  simp only [unrep I I' σ happ hcost]

lemma cc_fwd (B : ℝ) (S T : Finset P) (h : GreedyCCRun I B S T) :
    GreedyCCRun I' B (S.map σ.toEmbedding) (T.map σ.toEmbedding) := by
  induction h with
  | stop S hstop =>
      refine GreedyCCRun.stop _ ?_
      rcases hstop with h | h
      · exact Or.inl ((exh I I' σ happ hcost B S).2 h)
      · right; intro i
        rw [Finset.nonempty_iff_ne_empty, Ne, unrep I I' σ happ hcost, ← Ne,
          ← Finset.nonempty_iff_ne_empty]
        exact h i
  | step S T p hunrep haff hmax _ ih =>
      refine GreedyCCRun.step _ _ (σ p) ?_ ((aff I I' σ happ hcost B S p).2 haff)
        (fun q hq => ?_) (by rw [← map_insert σ]; exact ih)
      · obtain ⟨i, hi⟩ := hunrep
        exact ⟨i, (unrep I I' σ happ hcost S i).2 hi⟩
      · have hq' : AffordableAt I B S (σ.symm q) := by
          rw [← aff I I' σ happ hcost]; simpa using hq
        have := hmax _ hq'
        rw [← score I I' σ happ hcost, ← score I I' σ happ hcost] at this
        simpa using this

lemma pv (μ μ' : P → ℝ) (hμ : ∀ p, μ' (σ p) = μ p) (p : P) :
    projectValue I' μ' (σ p) = projectValue I μ p := by
  unfold projectValue; rw [supp I I' σ happ hcost, hcost, hμ]

lemma vg_fwd (μ μ' : P → ℝ) (hμ : ∀ p, μ' (σ p) = μ p) (B : ℝ) (S T : Finset P)
    (h : ValueGreedyRun I μ B S T) :
    ValueGreedyRun I' μ' B (S.map σ.toEmbedding) (T.map σ.toEmbedding) := by
  induction h with
  | stop S hstop => exact ValueGreedyRun.stop _ ((exh I I' σ happ hcost B S).2 hstop)
  | step S T p haff hmax _ ih =>
      refine ValueGreedyRun.step _ _ (σ p) ((aff I I' σ happ hcost B S p).2 haff)
        (fun q hq => ?_) (by rw [← map_insert σ]; exact ih)
      have hq' : AffordableAt I B S (σ.symm q) := by
        rw [← aff I I' σ happ hcost]; simpa using hq
      have := hmax _ hq'
      rw [← pv I I' σ happ hcost μ μ' hμ, ← pv I I' σ happ hcost μ μ' hμ] at this
      simpa using this

end

end Neutral

open Neutral in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (σ : P ≃ P)
    (happ : ∀ i, I'.approvals i = (I.approvals i).map σ.toEmbedding)
    (hcost : ∀ p, I'.cost (σ p) = I.cost p) (B : ℝ) (P₀ T : Finset P) :
    (∀ v : GreedyVariant, IsGreedyOutcome I v B P₀ T →
      IsGreedyOutcome I' v B (P₀.map σ.toEmbedding) (T.map σ.toEmbedding)) ∧
    (IsGreedyCCOutcome I B P₀ T →
      IsGreedyCCOutcome I' B (P₀.map σ.toEmbedding) (T.map σ.toEmbedding)) ∧
    (∀ μ μ' : P → ℝ, (∀ p, μ' (σ p) = μ p) → IsValueGreedyOutcome I μ B P₀ T →
      IsValueGreedyOutcome I' μ' B (P₀.map σ.toEmbedding) (T.map σ.toEmbedding)) :=
  ⟨fun v => greedy_fwd I I' σ happ hcost B v P₀ T, cc_fwd I I' σ happ hcost B P₀ T,
    fun μ μ' hμ => vg_fwd I I' σ happ hcost μ μ' hμ B P₀ T⟩
