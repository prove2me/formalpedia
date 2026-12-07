-- Prove2me | solution 1 for ReplicableDecisions.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T16:34:17.241703+00:00
-- url     : https://prove2.me/submissions/8db63cd3-ac79-4a51-90fd-2b7b960d3e01

import Mathlib
import Definitions.hex_c7.hex_a4.Def_ReplicableDecisions_hopSeparation
import Definitions.hex_d4.hex_4a.Def_ReplicableDecisions_weakGraph

namespace ReplicableDecisions.L22

open SimpleGraph

variable {ι : Type*} {Z : Type} [Fintype Z]

theorem edist_chain_le (G : SimpleGraph ι) {ℓ : ℕ} (Q : Fin (ℓ + 1) → ι)
    (hQ : ∀ j : Fin ℓ, G.Adj (Q j.castSucc) (Q j.succ) ∨ Q j.castSucc = Q j.succ) :
    G.edist (Q 0) (Q (Fin.last ℓ)) ≤ ℓ := by
  have key : ∀ k (hk : k < ℓ + 1), G.edist (Q 0) (Q ⟨k, hk⟩) ≤ k := by
    intro k
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : G.edist (Q ⟨k, by omega⟩) (Q ⟨k + 1, hk⟩) ≤ 1 :=
        (edist_le_one_iff_adj_or_eq).2 (hQ ⟨k, by omega⟩)
      calc G.edist (Q 0) (Q ⟨k + 1, hk⟩)
          ≤ G.edist (Q 0) (Q ⟨k, by omega⟩) + G.edist (Q ⟨k, by omega⟩) (Q ⟨k + 1, hk⟩) :=
            SimpleGraph.edist_triangle
        _ ≤ k + 1 := add_le_add h1 h2
        _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  exact key ℓ (by omega)

theorem chain_of_edist_le (G : SimpleGraph ι) {a b : ι} {L : ℕ} (hab : a ≠ b)
    (h : G.edist a b ≤ L) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ L ∧ ∃ Q : Fin (ℓ + 1) → ι, Q 0 = a ∧ Q (Fin.last ℓ) = b ∧
      ∀ j : Fin ℓ, G.Adj (Q j.castSucc) (Q j.succ) := by
  have hne : G.edist a b ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top L) h
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne
  refine ⟨p.length, ?_, ?_, fun j => p.getVert j, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos p.length with h0 | h0
    · exact absurd (p.eq_of_length_eq_zero h0) hab
    · exact h0
  · rw [← hp] at h; exact_mod_cast h
  · simp
  · simp
  · intro j
    simpa using p.adj_getVert_succ j.isLt

theorem forcedDist_le_iff (G : SimpleGraph ι) (Γ : ι → Set Bool) (L : ℕ) :
    forcedDist G Γ false true ≤ L ↔
      ∃ a ∈ forcedClass Γ false, ∃ b ∈ forcedClass Γ true, G.edist a b ≤ L := by
  constructor
  · intro h
    have hlt : forcedDist G Γ false true < (L : ℕ∞) + 1 :=
      lt_of_le_of_lt h (ENat.lt_add_one_iff (ENat.natCast_ne_top L) |>.2 le_rfl)
    simp only [forcedDist, iInf_lt_iff] at hlt
    obtain ⟨a, ha, b, hb, hlt⟩ := hlt
    exact ⟨a, ha, b, hb, (ENat.lt_add_one_iff (ENat.natCast_ne_top L)).1 hlt⟩
  · rintro ⟨a, ha, b, hb, h⟩
    exact le_trans (iInf₂_le_of_le a ha (iInf₂_le b hb)) h

theorem ne_of_forced {Γ : ι → Set Bool} {a b : ι} (ha : a ∈ forcedClass Γ false)
    (hb : b ∈ forcedClass Γ true) : a ≠ b := by
  rintro rfl
  have : ({false} : Set Bool) = {true} := ha.symm.trans hb
  simp at this

theorem chainMaxStep_nonneg (E : Experiment ι Z) {ℓ : ℕ} (Q : Fin (ℓ + 1) → ι) :
    0 ≤ chainMaxStep E Q :=
  Real.iSup_nonneg fun _ => Real.sqrt_nonneg _

theorem chainValues_finite [Fintype ι] (E : Experiment ι Z) (Γ : ι → Set Bool) (L : ℕ) :
    (chainValues E Γ L).Finite := by
  apply (Set.finite_range (fun x : Σ ℓ : Fin (L + 1), (Fin (ℓ.1 + 1) → ι) =>
    chainMaxStep E x.2)).subset
  rintro v ⟨ℓ, -, hℓL, Q, -, -, rfl⟩
  exact ⟨⟨⟨ℓ, by omega⟩, Q⟩, rfl⟩

theorem chainValues_nonempty (E : Experiment ι Z) (Γ : ι → Set Bool) {L : ℕ} (hL : 1 ≤ L)
    (hA₀ : (forcedClass Γ false).Nonempty) (hA₁ : (forcedClass Γ true).Nonempty) :
    (chainValues E Γ L).Nonempty := by
  obtain ⟨a, ha⟩ := hA₀
  obtain ⟨b, hb⟩ := hA₁
  exact ⟨_, 1, le_rfl, hL, ![a, b], ha, hb, rfl⟩

theorem key [Fintype ι] (E : Experiment ι Z) (Γ : ι → Set Bool)
    (hA₀ : (forcedClass Γ false).Nonempty) (hA₁ : (forcedClass Γ true).Nonempty)
    {L : ℕ} (hL : 1 ≤ L) (G : SimpleGraph ι) (R : ℝ → Prop)
    (hG : ∀ i j, G.Adj i j ↔ i ≠ j ∧ R (hellinger (E.P i) (E.P j)))
    (hmax : ∀ ℓ (Q : Fin (ℓ + 1) → ι), 1 ≤ ℓ →
      (R (chainMaxStep E Q) ↔ ∀ j : Fin ℓ, R (hellinger (E.P (Q j.castSucc)) (E.P (Q j.succ)))))
    (hmono : ∀ x y, x ≤ y → R y → R x) :
    forcedDist G Γ false true ≤ L ↔ R (hopSeparation E Γ L) := by
  have hbdd : BddBelow (chainValues E Γ L) := by
    refine ⟨0, ?_⟩
    rintro v ⟨ℓ, -, -, Q, -, -, rfl⟩
    exact chainMaxStep_nonneg E Q
  rw [forcedDist_le_iff]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    obtain ⟨ℓ, h1, hℓ, Q, hQ0, hQl, hadj⟩ := chain_of_edist_le G (ne_of_forced ha hb) h
    have hv : chainMaxStep E Q ∈ chainValues E Γ L :=
      ⟨ℓ, h1, hℓ, Q, hQ0 ▸ ha, hQl ▸ hb, rfl⟩
    refine hmono _ _ (csInf_le hbdd hv) ((hmax ℓ Q h1).2 fun j => ((hG _ _).1 (hadj j)).2)
  · intro h
    have hmem : hopSeparation E Γ L ∈ chainValues E Γ L :=
      (chainValues_nonempty E Γ hL hA₀ hA₁).csInf_mem (chainValues_finite E Γ L)
    obtain ⟨ℓ, h1, hℓ, Q, hQ0, hQl, hv⟩ := hmem
    rw [hv] at h
    have hsteps := (hmax ℓ Q h1).1 h
    refine ⟨Q 0, hQ0, Q (Fin.last ℓ), hQl, le_trans (edist_chain_le G Q fun j => ?_) ?_⟩
    · by_cases he : Q j.castSucc = Q j.succ
      · exact Or.inr he
      · exact Or.inl ((hG _ _).2 ⟨he, hsteps j⟩)
    · exact_mod_cast hℓ

theorem max_le_iff (E : Experiment ι Z) {ℓ : ℕ} (Q : Fin (ℓ + 1) → ι) (h1 : 1 ≤ ℓ) (r : ℝ) :
    chainMaxStep E Q ≤ r ↔ ∀ j : Fin ℓ, hellinger (E.P (Q j.castSucc)) (E.P (Q j.succ)) ≤ r := by
  have : Nonempty (Fin ℓ) := ⟨⟨0, h1⟩⟩
  exact ciSup_le_iff (Set.finite_range _).bddAbove

theorem max_lt_iff (E : Experiment ι Z) {ℓ : ℕ} (Q : Fin (ℓ + 1) → ι) (h1 : 1 ≤ ℓ) (r : ℝ) :
    chainMaxStep E Q < r ↔ ∀ j : Fin ℓ, hellinger (E.P (Q j.castSucc)) (E.P (Q j.succ)) < r := by
  have : Nonempty (Fin ℓ) := ⟨⟨0, h1⟩⟩
  obtain ⟨j₀, hj₀⟩ := exists_eq_ciSup_of_finite
    (f := fun j : Fin ℓ => hellinger (E.P (Q j.castSucc)) (E.P (Q j.succ)))
  unfold chainMaxStep
  constructor
  · intro h j
    exact lt_of_le_of_lt (le_ciSup (f := fun j : Fin ℓ => hellinger (E.P (Q j.castSucc)) (E.P (Q j.succ))) (Set.finite_range _).bddAbove j) h
  · intro h
    rw [← hj₀]; exact h j₀

end ReplicableDecisions.L22

open ReplicableDecisions ReplicableDecisions.L22 in
theorem solution {ι : Type*} {Z : Type} [Fintype ι] [Fintype Z] (E : Experiment ι Z)
    (Γ : ι → Set Bool) (hΓ : ∀ i, (Γ i).Nonempty) (hA₀ : (forcedClass Γ false).Nonempty)
    (hA₁ : (forcedClass Γ true).Nonempty) {r : ℝ} (hr : 0 < r) {L : ℕ} (hL : 1 ≤ L) :
    (forcedDist (weakGraph E r) Γ false true ≤ L ↔ hopSeparation E Γ L ≤ r) ∧
      (forcedDist (strictGraph E r) Γ false true ≤ L ↔ hopSeparation E Γ L < r) :=
  ⟨key E Γ hA₀ hA₁ hL _ (· ≤ r) (fun _ _ => Iff.rfl) (fun _ Q h1 => max_le_iff E Q h1 r)
      (fun _ _ hxy hy => le_trans hxy hy),
    key E Γ hA₀ hA₁ hL _ (· < r) (fun _ _ => Iff.rfl) (fun _ Q h1 => max_lt_iff E Q h1 r)
      (fun _ _ hxy hy => lt_of_le_of_lt hxy hy)⟩
