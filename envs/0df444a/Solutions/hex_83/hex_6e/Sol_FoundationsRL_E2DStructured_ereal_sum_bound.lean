-- Prove2me | solution 1 for FoundationsRL.E2DStructured.ereal_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:37:27.019769+00:00
-- url     : https://prove2.me/submissions/83c0ee4a-8363-4756-a271-5f079329115c

import Mathlib

open MeasureTheory
open scoped ENNReal

namespace FoundationsRL.E2DStructured.SumAux

theorem ereal_coe_ennreal_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ≥0∞) :
    ((∑ i ∈ s, g i : ℝ≥0∞) : EReal) = ∑ i ∈ s, (g i : EReal) :=
  map_sum (⟨⟨(↑), EReal.coe_ennreal_zero⟩, EReal.coe_ennreal_add⟩ : ℝ≥0∞ →+ EReal) g s

theorem ereal_sum_bound_aux (T : ℕ) (γ : ℝ) (hγ : 0 ≤ γ) (g s : ℕ → ℝ≥0∞) (d : ℕ → EReal) (est : ℝ)
    (hround : ∀ t < T, (g t : EReal) - (γ : EReal) * (s t : EReal) ≤ d t)
    (hest : ((∑ t ∈ Finset.range T, s t : ℝ≥0∞) : EReal) ≤ (est : EReal)) :
    ((∑ t ∈ Finset.range T, g t : ℝ≥0∞) : EReal) ≤
      ∑ t ∈ Finset.range T, d t + (γ : EReal) * (est : EReal) := by
  have hsum_ne : (∑ t ∈ Finset.range T, s t) ≠ ∞ := by
    intro h; rw [h] at hest; simp at hest
  have hs_ne : ∀ t ∈ Finset.range T, s t ≠ ∞ := fun t ht =>
    ne_top_of_le_ne_top hsum_ne (Finset.single_le_sum (fun _ _ => bot_le) ht)
  have hstep : ∀ t ∈ Finset.range T,
      (g t : EReal) ≤ d t + (((γ * (s t).toReal : ℝ)) : EReal) := by
    intro t ht
    have h1 := hround t (Finset.mem_range.1 ht)
    rw [← EReal.coe_ennreal_toReal (hs_ne t ht), ← EReal.coe_mul] at h1
    exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).1 h1
  have hreal : (((∑ t ∈ Finset.range T, s t).toReal : ℝ) : EReal) ≤ (est : EReal) := by
    rwa [EReal.coe_ennreal_toReal hsum_ne]
  have hreal' : (∑ t ∈ Finset.range T, s t).toReal ≤ est := EReal.coe_le_coe_iff.1 hreal
  rw [ereal_coe_ennreal_sum]
  calc ∑ t ∈ Finset.range T, (g t : EReal)
      ≤ ∑ t ∈ Finset.range T, (d t + (((γ * (s t).toReal : ℝ)) : EReal)) :=
        Finset.sum_le_sum hstep
    _ = ∑ t ∈ Finset.range T, d t + ((γ * (∑ t ∈ Finset.range T, s t).toReal : ℝ) : EReal) := by
        rw [Finset.sum_add_distrib, ENNReal.toReal_sum hs_ne, Finset.mul_sum]
        congr 1
        exact (map_sum (⟨⟨((↑) : ℝ → EReal), EReal.coe_zero⟩, EReal.coe_add⟩ : ℝ →+ EReal) _ _).symm
    _ ≤ ∑ t ∈ Finset.range T, d t + (γ : EReal) * (est : EReal) := by
        gcongr
        rw [← EReal.coe_mul]
        exact EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonneg_left hreal' hγ)

end FoundationsRL.E2DStructured.SumAux

open FoundationsRL.E2DStructured.SumAux in
theorem solution (T : ℕ) (γ : ℝ) (hγ : 0 ≤ γ) (g s : ℕ → ℝ≥0∞) (d : ℕ → EReal) (est : ℝ)
    (hround : ∀ t < T, (g t : EReal) - (γ : EReal) * (s t : EReal) ≤ d t)
    (hest : ((∑ t ∈ Finset.range T, s t : ℝ≥0∞) : EReal) ≤ (est : EReal)) :
    ((∑ t ∈ Finset.range T, g t : ℝ≥0∞) : EReal) ≤
      ∑ t ∈ Finset.range T, d t + (γ : EReal) * (est : EReal) :=
  ereal_sum_bound_aux T γ hγ g s d est hround hest
