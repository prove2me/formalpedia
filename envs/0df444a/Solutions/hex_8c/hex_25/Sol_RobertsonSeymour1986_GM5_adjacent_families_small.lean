-- Prove2me | solution 1 for RobertsonSeymour1986.GM5.adjacent_families_small
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:22:20.554688+00:00
-- url     : https://prove2.me/submissions/05dbd0b2-7204-4567-a227-69d9805fa841

import Mathlib
import Definitions.hex_7f.hex_53.Def_RobertsonSeymour1986_GM5_NoGridMinor

open RobertsonSeymour1986.GM5

namespace GM5_AFS_aux

/-- index of a grid vertex inside its colour class -/
def idx (θ : ℕ) (p : Fin θ × Fin θ) : ℕ := (p.1 : ℕ) * (θ / 2) + (p.2 : ℕ) / 2

lemma idx_lt (θ : ℕ) (he : Even θ) (p : Fin θ × Fin θ) : idx θ p < θ ^ 2 / 2 := by
  obtain ⟨t, rfl⟩ := he
  have h1 : (t + t) / 2 = t := by omega
  have h2 : (t + t) ^ 2 / 2 = (t + t) * t := by
    have : (t + t) ^ 2 = 2 * ((t + t) * t) := by ring
    rw [this]; omega
  unfold idx; rw [h1, h2]
  have ha := p.1.isLt; have hb := p.2.isLt
  have : (p.2 : ℕ) / 2 < t := by omega
  calc (p.1 : ℕ) * t + (p.2 : ℕ) / 2 < (p.1 : ℕ) * t + t := by omega
    _ = ((p.1 : ℕ) + 1) * t := by ring
    _ ≤ (t + t) * t := Nat.mul_le_mul_right _ (by omega)

lemma idx_inj (θ : ℕ) (he : Even θ) (hθ : 0 < θ) (p q : Fin θ × Fin θ)
    (hpar : ((p.1 : ℕ) + p.2) % 2 = ((q.1 : ℕ) + q.2) % 2) (h : idx θ p = idx θ q) : p = q := by
  obtain ⟨t, rfl⟩ := he
  have ht : 0 < t := by omega
  have h1 : (t + t) / 2 = t := by omega
  unfold idx at h; rw [h1] at h
  have ha := p.1.isLt; have hb := p.2.isLt; have hc := q.1.isLt; have hd := q.2.isLt
  have hp2 : (p.2 : ℕ) / 2 < t := by omega
  have hq2 : (q.2 : ℕ) / 2 < t := by omega
  have e1 : (p.1 : ℕ) = q.1 := by
    have A : ((p.1 : ℕ) * t + (p.2 : ℕ) / 2) / t = p.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt hp2, add_zero]
    have B : ((q.1 : ℕ) * t + (q.2 : ℕ) / 2) / t = q.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt hq2, add_zero]
    rw [← A, ← B, h]
  have e2 : (p.2 : ℕ) / 2 = (q.2 : ℕ) / 2 := by rw [e1] at h; omega
  have e3 : (p.2 : ℕ) = q.2 := by rw [e1] at hpar; omega
  exact Prod.ext (Fin.ext e1) (Fin.ext e3)

end GM5_AFS_aux

open GM5_AFS_aux in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (θ : ℕ) (hθe : Even θ) (hθ6 : 6 ≤ θ) (hG : NoGridMinor θ G)
    (m n : ℕ) (A : Fin m → G.Subgraph) (B : Fin n → G.Subgraph)
    (hAc : ∀ i, (A i).Connected) (hBc : ∀ j, (B j).Connected)
    (hAd : Pairwise (fun i i' => Disjoint (A i).verts (A i').verts))
    (hBd : Pairwise (fun j j' => Disjoint (B j).verts (B j').verts))
    (hABd : ∀ i j, Disjoint (A i).verts (B j).verts)
    (hadj : ∀ i j, ∃ x ∈ (A i).verts, ∃ y ∈ (B j).verts, G.Adj x y) :
    m < θ ^ 2 / 2 ∨ n < θ ^ 2 / 2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hm, hn⟩ := hcon
  apply hG
  have hθ : 0 < θ := by omega
  let ev : Fin θ × Fin θ → Prop := fun p => ((p.1 : ℕ) + p.2) % 2 = 0
  let ia : Fin θ × Fin θ → Fin m := fun p => ⟨idx θ p, lt_of_lt_of_le (idx_lt θ hθe p) hm⟩
  let ib : Fin θ × Fin θ → Fin n := fun p => ⟨idx θ p, lt_of_lt_of_le (idx_lt θ hθe p) hn⟩
  classical
  refine ⟨fun p => if ev p then (A (ia p)).verts else (B (ib p)).verts, ?_, ?_, ?_⟩
  · intro p
    by_cases hp : ev p
    · beta_reduce
      rw [if_pos hp]
      exact ⟨(hAc _).nonempty, (hAc _).induce_verts⟩
    · beta_reduce
      rw [if_neg hp]
      exact ⟨(hBc _).nonempty, (hBc _).induce_verts⟩
  · intro p q hpq
    by_cases hp : ev p <;> by_cases hq : ev q <;> simp only [hp, hq, if_true, if_false]
    · apply hAd
      intro h
      apply hpq
      apply idx_inj θ hθe hθ p q (by simp only [ev] at hp hq; omega)
      exact congrArg Fin.val h
    · exact hABd _ _
    · exact (hABd _ _).symm
    · apply hBd
      intro h
      apply hpq
      apply idx_inj θ hθe hθ p q (by simp only [ev] at hp hq; omega)
      exact congrArg Fin.val h
  · intro p q hpq
    simp only [grid] at hpq
    have hpar : (ev p ∧ ¬ ev q) ∨ (¬ ev p ∧ ev q) := by
      simp only [ev]
      have h1 := p.1.isLt; have h2 := q.1.isLt
      rcases abs_cases (((p.1 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ)) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
      rcases abs_cases (((p.2 : ℕ) : ℤ) - ((q.2 : ℕ) : ℤ)) with ⟨h4, _⟩ | ⟨h4, _⟩ <;> omega
    rcases hpar with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · simp only [hp, hq, if_true, if_false]
      exact hadj _ _
    · simp only [hp, hq, if_true, if_false]
      obtain ⟨x, hx, y, hy, hxy⟩ := hadj (ia q) (ib p)
      exact ⟨y, hy, x, hx, hxy.symm⟩
