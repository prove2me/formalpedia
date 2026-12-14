-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P10.smLemmaI1_exchange
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:14:16.090235+00:00
-- url     : https://prove2.me/submissions/240fae23-7b99-41bf-a09d-488576aa908b

import Definitions.hex_0b.hex_33.Def_QAlgorithms_Papers_Independent_Extend50_P10

noncomputable section

open scoped Matrix
open QAlgorithms QAlgorithms.Schur
open QAlgorithms.Papers.Independent.Extend50.P10

attribute [local instance] Classical.propDecidable

private lemma spinPairEntry {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (A : Matrix Bool Bool ℂ) (x y : Fin n → Fin 2) :
    (spinOperator i A * spinOperator j A) x y =
      if ∀ k, k ≠ i → k ≠ j → x k = y k then
        (1 / 4 : ℂ) * (A (finTwoEquiv (x i)) (finTwoEquiv (y i)) *
          A (finTwoEquiv (x j)) (finTwoEquiv (y j)))
      else 0 := by
  let w := Function.update x i (y i)
  have wi : w i = y i := Function.update_self ..
  have wk (k : Fin n) (hk : k ≠ i) : w k = x k := Function.update_of_ne hk ..
  have hw : (∀ k, k ≠ j → w k = y k) ↔ (∀ k, k ≠ i → k ≠ j → x k = y k) := by
    constructor
    · intro h k hki hkj
      exact (wk k hki).symm.trans (h k hkj)
    · intro h k hkj
      by_cases hki : k = i
      · exact hki.symm ▸ wi
      · exact (wk k hki).trans (h k hki hkj)
  rw [Matrix.mul_apply, Finset.sum_eq_single w]
  · have hx : ∀ k, k ≠ i → x k = w k := fun k hk => (wk k hk).symm
    simp only [spinOperator, Matrix.smul_apply, smul_eq_mul, quditSiteMatrix,
      Matrix.of_apply, if_pos hx, hw, wi, wk j hij.symm]
    split <;> ring
  · intro z _ hzw
    simp only [spinOperator, Matrix.smul_apply, smul_eq_mul, quditSiteMatrix, Matrix.of_apply]
    by_cases hx : ∀ k, k ≠ i → x k = z k
    · have hy : ¬ (∀ k, k ≠ j → z k = y k) := by
        intro hy
        apply hzw
        funext k
        by_cases hk : k = i
        · subst k
          exact (hy i hij).trans wi.symm
        · exact (hx k hk).symm.trans (wk k hk).symm
      simp [hy]
    · simp [hx]
  · simp

private lemma pauliPairEntry (a b c d : Bool) :
    (1 / 4 : ℂ) * (pauliX a c * pauliX b d) +
    (1 / 4 : ℂ) * (pauliY a c * pauliY b d) +
    (1 / 4 : ℂ) * (pauliZ a c * pauliZ b d) =
    (1 / 2 : ℂ) * (if a = d ∧ b = c then 1 else 0) -
    (1 / 4 : ℂ) * (if a = c ∧ b = d then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [pauliX, pauliY, pauliZ, Matrix.diagonal_apply, Complex.I_mul_I]

theorem solution {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    spinDot i j = (1 / 2 : ℂ) • tensorPermutation 2 n (Equiv.swap i j) -
      (1 / 4 : ℂ) • (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) := by
  ext x y
  have pair (z : Fin n → Fin 2) (hz : ∀ k, k ≠ i → k ≠ j → z k = y k) :
      x = z ↔ (∀ k, k ≠ i → k ≠ j → x k = y k) ∧ x i = z i ∧ x j = z j := by
    constructor
    · rintro rfl
      exact ⟨hz, rfl, rfl⟩
    · rintro ⟨h, hi, hj⟩
      funext k
      by_cases hki : k = i
      · exact hki.symm ▸ hi
      by_cases hkj : k = j
      · exact hkj.symm ▸ hj
      exact (h k hki hkj).trans (hz k hki hkj).symm
  have hs : ∀ k, k ≠ i → k ≠ j → (y ∘ Equiv.swap i j) k = y k := by
    intro k hki hkj
    simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  simp only [spinDot, Matrix.add_apply, spinPairEntry i j hij, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, tensorPermutation, Matrix.of_apply, Matrix.one_apply,
    Equiv.symm_swap, pair _ hs, pair y (fun _ _ _ => rfl), Function.comp_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  by_cases h : ∀ k, k ≠ i → k ≠ j → x k = y k
  · simp only [if_pos h, and_iff_right h, pauliPairEntry, Equiv.apply_eq_iff_eq]
  · simp [h]

end
