-- Prove2me | solution 1 for Dangalchev2026.thm2
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T10:17:25.268196+00:00
-- url     : https://prove2.me/submissions/efdb9d40-d44b-498c-90f8-78035a4f0c47

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Mathlib

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

open Dangalchev2026 SimpleGraph in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    closeness (compPrism G) = (1 / 8 : ℚ) * ∑ u, (n2 G u : ℚ) + (1 / 8 : ℚ) * ∑ u, (n2 Gᶜ u : ℚ) +
      (9 * (Fintype.card V : ℚ) ^ 2 - Fintype.card V) / 8 := by
  classical
  have two : ∀ {W : Type _} (H : SimpleGraph W) (x y : W), H.edist x y ≤ 2 →
      x = y ∨ H.Adj x y ∨ ∃ w, H.Adj x w ∧ H.Adj w y := by
    intro W H x y h
    lift H.edist x y to ℕ using ne_top_of_le_ne_top (by simp) h with k hk
    have : k ≤ 2 := by exact_mod_cast h
    interval_cases k
    · exact Or.inl (edist_eq_zero_iff.1 hk.symm)
    · exact Or.inr (Or.inl (edist_eq_one_iff_adj.1 hk.symm))
    · obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe hk.symm
      cases p with
      | cons h1 p => cases p with
        | cons h2 p => cases p with
          | nil => exact Or.inr (Or.inr ⟨_, h1, h2⟩)
          | cons => simp at hp
        | nil => simp at hp
      | nil => simp at hp
  have ge2 : ∀ {W : Type _} (H : SimpleGraph W) (x y : W), x ≠ y → ¬ H.Adj x y →
      2 ≤ H.edist x y := by
    intro W H x y hne hadj
    by_contra h
    rw [not_le] at h
    lift H.edist x y to ℕ using h.ne_top with k hk
    have : k < 2 := by exact_mod_cast h
    interval_cases k
    · exact hne (edist_eq_zero_iff.1 hk.symm)
    · exact hadj (edist_eq_one_iff_adj.1 hk.symm)
  have w2 : ∀ {W : Type _} (H : SimpleGraph W) {x y z : W}, H.Adj x y → H.Adj y z →
      H.edist x z ≤ 2 := by
    intro W H x y z h1 h2
    exact (edist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))).trans (by simp)
  have key : ∀ (H : SimpleGraph V) (u v : V), u ≠ v →
      weight ((compPrism H).edist (.inl u) (.inl v)) =
        if H.Adj u v then 1 / 2 else if H.edist u v = 2 then 1 / 4 else 1 / 8 := by
    intro H u v huv
    by_cases h1 : H.Adj u v
    · simp [h1, edist_eq_one_iff_adj.2 (show (compPrism H).Adj (.inl u) (.inl v) from h1), weight]
    · rw [if_neg h1]
      have g2 := ge2 (compPrism H) (.inl u) (.inl v) (by simpa using huv) h1
      by_cases h2 : H.edist u v = 2
      · rw [if_pos h2]
        obtain ⟨w, hw1, hw2⟩ : ∃ w, H.Adj u w ∧ H.Adj w v := by
          rcases two H u v h2.le with h | h | h
          · exact absurd h huv
          · exact absurd h h1
          · exact h
        have : (compPrism H).edist (.inl u) (.inl v) = 2 :=
          le_antisymm (w2 (compPrism H) (y := .inl w) hw1 hw2) g2
        simp [this, weight]
        norm_num
      · rw [if_neg h2]
        have : (compPrism H).edist (.inl u) (.inl v) = 3 := by
          refine le_antisymm ?_ ?_
          · exact (edist_le (Walk.cons (show (compPrism H).Adj (.inl u) (.inr u) from rfl)
              (Walk.cons (show (compPrism H).Adj (.inr u) (.inr v) from ⟨huv, h1⟩)
              (Walk.cons (show (compPrism H).Adj (.inr v) (.inl v) from rfl) Walk.nil)))).trans
              (by simp)
          · by_contra hlt
            rw [not_le] at hlt
            rcases two _ _ _ ((ENat.lt_add_one_iff (by simp)).1 (by
              rw [show (2 : ℕ∞) + 1 = 3 by norm_num]; exact hlt)) with h | h | ⟨w, hw1, hw2⟩
            · exact huv (Sum.inl_injective h)
            · exact h1 h
            · cases w with
              | inl a => exact h2 (le_antisymm (w2 H hw1 hw2) (ge2 H u v huv h1))
              | inr a => exact huv ((show u = a from hw1).trans (show a = v from hw2))
        simp [this, weight]
        norm_num
  have hom : ∀ {X Y : Type _} (P : SimpleGraph X) (Q : SimpleGraph Y) (f : P →g Q) (x y : X),
      Q.edist (f x) (f y) ≤ P.edist x y := by
    intro X Y P Q f x y
    by_cases h : P.edist x y = ⊤
    · simp [h]
    · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top h
      rw [← hp]
      simpa using edist_le (p.map f)
  have swp : ∀ (H : SimpleGraph V) (u v : V), (compPrism H).edist (.inr u) (.inr v) =
      (compPrism Hᶜ).edist (.inl u) (.inl v) := by
    intro H u v
    let f : compPrism H ≃g compPrism Hᶜ :=
      ⟨Equiv.sumComm V V, by
        intro x y
        cases x <;> cases y <;> simp [compPrism, prismAdj]⟩
    exact le_antisymm (hom _ _ f.symm.toHom (.inl u) (.inl v)) (hom _ _ f.toHom (.inr u) (.inr v))
  have lr : ∀ u v : V, weight ((compPrism G).edist (.inl u) (.inr v)) =
      1 / 4 + 1 / 4 * (if v = u then 1 else 0) := by
    intro u v
    by_cases h : v = u
    · subst h
      simp [edist_eq_one_iff_adj.2 (show (compPrism G).Adj (.inl v) (.inr v) from rfl), weight]
      norm_num
    · have huv : u ≠ v := Ne.symm h
      have g2 := ge2 (compPrism G) (.inl u) (.inr v) (by simp) (fun h' => huv (h' : u = v))
      have : (compPrism G).edist (.inl u) (.inr v) = 2 := by
        refine le_antisymm ?_ g2
        by_cases ha : G.Adj u v
        · exact w2 _ (show (compPrism G).Adj (.inl u) (.inl v) from ha)
            (show (compPrism G).Adj (.inl v) (.inr v) from rfl)
        · exact w2 _ (show (compPrism G).Adj (.inl u) (.inr u) from rfl)
            (show (compPrism G).Adj (.inr u) (.inr v) from ⟨huv, ha⟩)
      simp [this, weight, h]
      norm_num
  have rl : ∀ u v : V, weight ((compPrism G).edist (.inr u) (.inl v)) =
      1 / 4 + 1 / 4 * (if v = u then 1 else 0) := by
    intro u v
    rw [SimpleGraph.edist_comm, lr]
    simp [eq_comm]
  have fll : ∀ (H : SimpleGraph V) (u v : V), weight ((compPrism H).edist (.inl u) (.inl v)) =
      1 / 8 + 3 / 8 * (if H.Adj u v then 1 else 0) + 1 / 8 * (if H.edist u v = 2 then 1 else 0) +
        7 / 8 * (if v = u then 1 else 0) := by
    intro H u v
    by_cases h : v = u
    · subst h
      simp [weight]
      norm_num
    · rw [key H u v (Ne.symm h)]
      by_cases ha : H.Adj u v
      · have : H.edist u v ≠ 2 := by simp [edist_eq_one_iff_adj.2 ha]
        simp [ha, this, h]
        norm_num
      · by_cases h2 : H.edist u v = 2
        · simp [ha, h2, h]; norm_num
        · simp [ha, h2, h]
  have hC : closeness (compPrism G) =
      ∑ i, ∑ j, weight ((compPrism G).edist i j) - Fintype.card (V ⊕ V) := by
    simp only [closeness]
    have : ∀ i, ∑ j ∈ Finset.univ.erase i, weight ((compPrism G).edist i j) =
        ∑ j, weight ((compPrism G).edist i j) - 1 := fun i => by
      have := Finset.sum_erase_add Finset.univ (fun j => weight ((compPrism G).edist i j))
        (Finset.mem_univ i)
      have hi : weight ((compPrism G).edist i i) = 1 := by simp [weight]
      simp only [hi] at this
      linarith
    simp [this, Finset.sum_sub_distrib]
  have hAA : ∀ H K : SimpleGraph V, K = Hᶜ → ∑ i, ∑ j, (if H.Adj i j then (1 : ℚ) else 0) +
      ∑ i, ∑ j, (if K.Adj i j then (1 : ℚ) else 0) = Fintype.card V * (Fintype.card V - 1) := by
    intro H K hK
    rw [← Finset.sum_add_distrib]
    have : ∀ i, ∑ j, (if H.Adj i j then (1 : ℚ) else 0) + ∑ j, (if K.Adj i j then (1 : ℚ) else 0)
        = Fintype.card V - 1 := by
      intro i
      rw [← Finset.sum_add_distrib]
      have : ∀ j, ((if H.Adj i j then (1 : ℚ) else 0) + if K.Adj i j then 1 else 0) =
          1 - if j = i then 1 else 0 := by
        intro j
        by_cases h : j = i <;> by_cases ha : H.Adj i j <;> simp_all [eq_comm]
      rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_sub_distrib]
      simp
    rw [Finset.sum_congr rfl (fun i _ => this i)]
    simp
    ring
  have e : ∀ H : SimpleGraph V, ∑ i, ∑ j, (if H.edist i j = 2 then (1 : ℚ) else 0) =
      ∑ u, (n2 H u : ℚ) := by
    intro H
    simp [n2, Finset.sum_boole]
  rw [hC]
  simp only [Fintype.sum_sum_type, swp, fll, lr, rl, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [e, Fintype.card_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Nat.cast_add]
  linear_combination (3 / 8) * hAA G Gᶜ rfl
