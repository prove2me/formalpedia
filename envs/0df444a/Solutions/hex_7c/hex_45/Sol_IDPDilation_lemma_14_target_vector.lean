-- Prove2me | solution 1 for IDPDilation.lemma_14_target_vector
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:48:34.470359+00:00
-- url     : https://prove2.me/submissions/a216a6f5-0de7-4fe1-905f-90bd570127e6

import Mathlib

theorem solution {r ℓ : ℕ} (hℓ : 1 ≤ ℓ) (v : Fin r → ℤ) (w : Fin ℓ → Fin r → ℤ)
    (hw : ∑ l, w l = v) (c : Fin r) :
    ∑ l, ⌊(w l c : ℝ) - (v c : ℝ) / ℓ⌋ = v c + (ℓ : ℤ) * ⌊-(v c : ℝ) / ℓ⌋ ∧
    (((v c + (ℓ : ℤ) * ⌊-(v c : ℝ) / ℓ⌋ : ℤ) : ℝ) = (ℓ : ℝ) * ((⌊-(v c : ℝ) / ℓ⌋ : ℝ) + (v c : ℝ) / ℓ)) ∧
    -(ℓ : ℤ) < v c + (ℓ : ℤ) * ⌊-(v c : ℝ) / ℓ⌋ ∧ v c + (ℓ : ℤ) * ⌊-(v c : ℝ) / ℓ⌋ ≤ 0 := by
  have hℓr : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have key : ∀ a : ℤ, ⌊(a : ℝ) - (v c : ℝ) / ℓ⌋ = a + ⌊-(v c : ℝ) / ℓ⌋ := by
    intro a
    rw [show (a : ℝ) - (v c : ℝ) / ℓ = (a : ℝ) + (-(v c : ℝ) / ℓ) by ring, Int.floor_intCast_add]
  have hsum : ∑ l, w l c = v c := by rw [← hw, Finset.sum_apply]
  set F := ⌊-(v c : ℝ) / ℓ⌋ with hF
  have hneg : -(v c : ℝ) / ℓ = -((v c : ℝ) / ℓ) := by ring
  have h1 : (F : ℝ) ≤ -((v c : ℝ) / ℓ) := hneg ▸ Int.floor_le (-(v c : ℝ) / ℓ)
  have h2 : -((v c : ℝ) / ℓ) < (F : ℝ) + 1 := hneg ▸ Int.lt_floor_add_one (-(v c : ℝ) / ℓ)
  have hreal : (((v c + (ℓ : ℤ) * F : ℤ)) : ℝ) = (ℓ : ℝ) * ((F : ℝ) + (v c : ℝ) / ℓ) := by
    push_cast; field_simp; ring
  refine ⟨?_, hreal, ?_, ?_⟩
  · simp only [key, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hsum]
  · have : (-(ℓ : ℝ)) < (((v c + (ℓ : ℤ) * F : ℤ)) : ℝ) := by
      rw [hreal]
      have h3 : (-1 : ℝ) < (F : ℝ) + (v c : ℝ) / ℓ := by linarith
      nlinarith
    exact_mod_cast this
  · have : (((v c + (ℓ : ℤ) * F : ℤ)) : ℝ) ≤ 0 := by
      rw [hreal]
      have h3 : (F : ℝ) + (v c : ℝ) / ℓ ≤ 0 := by linarith
      nlinarith
    exact_mod_cast this
