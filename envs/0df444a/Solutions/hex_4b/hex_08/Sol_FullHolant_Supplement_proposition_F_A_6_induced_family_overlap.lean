-- Prove2me | solution 1 for FullHolant.Supplement.proposition_F_A_6_induced_family_overlap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:59:51.869099+00:00
-- url     : https://prove2.me/submissions/fc2df712-78a6-43dd-ba05-eda3202ee670

import Mathlib

set_option autoImplicit false

theorem solution {n : ℕ} (hn : 6 ≤ n) (σ : Equiv.Perm (Fin n)) (hfix : ∀ u, σ u ≠ u)
    (hinv : ∀ u, σ (σ u) = u) (κ : Fin n → Fin n → Fin n → Fin n)
    (hκ : ∀ a e u, κ a e u = if σ u = a then σ e else if σ u = e then σ a else σ u) :
    ∃ a b c : Fin n, b ≠ a ∧ c ≠ a ∧ b ≠ c ∧
      ∃ u : Fin n, u ≠ a ∧ u ≠ b ∧ u ≠ c ∧
        κ a b u = κ a c u ∧ κ a b u ≠ a ∧ κ a b u ≠ b ∧ κ a b u ≠ c := by
  have hσeq : ∀ u v, σ u = v ↔ u = σ v := by
    intro u v; constructor
    · rintro rfl; exact (hinv u).symm
    · rintro rfl; exact hinv v
  set a : Fin n := ⟨0, by omega⟩
  -- a third vertex `c` off the edge `{a, σ a}`
  obtain ⟨c, hc⟩ : (Finset.univ \ ({a, σ a} : Finset (Fin n))).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
    have : ({a, σ a} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    omega
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hc
  obtain ⟨hca, hcσa⟩ := hc
  -- a vertex `u` off both edges `{a, σ a}` and `{c, σ c}`
  obtain ⟨u, hu⟩ : (Finset.univ \ ({a, σ a, c, σ c} : Finset (Fin n))).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
    have : ({a, σ a, c, σ c} : Finset (Fin n)).card ≤ 4 := Finset.card_le_four
    omega
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hu
  obtain ⟨hua, huσa, huc, huσc⟩ := hu
  have h1 : σ u ≠ a := fun h => huσa ((hσeq u a).1 h)
  have h2 : σ u ≠ σ a := fun h => hua (σ.injective h)
  have h3 : σ u ≠ c := fun h => huσc ((hσeq u c).1 h)
  have hab : κ a (σ a) u = σ u := by rw [hκ, if_neg h1, if_neg h2]
  have hac : κ a c u = σ u := by rw [hκ, if_neg h1, if_neg h3]
  refine ⟨a, σ a, c, hfix a, hca, Ne.symm hcσa, u, hua, huσa, huc, ?_, ?_, ?_, ?_⟩
  · rw [hab, hac]
  · rw [hab]; exact h1
  · rw [hab]; exact h2
  · rw [hab]; exact h3
