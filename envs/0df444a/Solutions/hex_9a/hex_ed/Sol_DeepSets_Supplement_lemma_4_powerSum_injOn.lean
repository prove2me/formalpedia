-- Prove2me | solution 1 for DeepSets.Supplement.lemma_4_powerSum_injOn
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:20:40.840345+00:00
-- url     : https://prove2.me/submissions/0734edb6-34f6-4716-83b3-028ed68aafd1

import Definitions.hex_29.hex_2e.Def_DeepSets_Supplement_sortedUnitCube
import Definitions.hex_23.hex_5e.Def_DeepSets_Supplement_powerSumMap

open DeepSets.Supplement

theorem solution (M : ℕ) : Set.InjOn (powerSumMap M) (sortedUnitCube M) := by
  classical
  intro x hx y hy hxy
  have hpsum (k : ℕ) (hk : k ≤ M) :
      MvPolynomial.aeval x (MvPolynomial.psum (Fin M) ℝ k) =
        MvPolynomial.aeval y (MvPolynomial.psum (Fin M) ℝ k) := by
    have heq := congrFun hxy ⟨k, Nat.lt_succ_of_le hk⟩
    simpa [powerSumMap, MvPolynomial.psum] using heq
  have he : ∀ k : ℕ, k ≤ M →
      MvPolynomial.aeval x (MvPolynomial.esymm (Fin M) ℝ k) =
        MvPolynomial.aeval y (MvPolynomial.esymm (Fin M) ℝ k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases hk0 : k = 0
      · subst k
        simp
      have hnx := congrArg (MvPolynomial.aeval x : MvPolynomial (Fin M) ℝ → ℝ)
        (MvPolynomial.mul_esymm_eq_sum (Fin M) ℝ k)
      have hny := congrArg (MvPolynomial.aeval y : MvPolynomial (Fin M) ℝ → ℝ)
        (MvPolynomial.mul_esymm_eq_sum (Fin M) ℝ k)
      simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum] at hnx hny
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hk0 : (k : ℝ) ≠ 0)
      rw [hnx, hny]
      congr 1
      apply Finset.sum_congr rfl
      intro a ha
      obtain ⟨haeq, halt⟩ := Finset.mem_filter.mp ha
      have hab := Finset.HasAntidiagonal.mem_antidiagonal.mp haeq
      rw [ih a.1 halt (by omega), hpsum a.2 (by omega)]
  let sx : Multiset ℝ := (Finset.univ : Finset (Fin M)).val.map x
  let sy : Multiset ℝ := (Finset.univ : Finset (Fin M)).val.map y
  have hes (k : ℕ) (hk : k ≤ M) : sx.esymm k = sy.esymm k := by
    simpa only [MvPolynomial.aeval_esymm_eq_multiset_esymm] using he k hk
  have hcx : sx.card = M := by simp [sx]
  have hcy : sy.card = M := by simp [sy]
  have hpoly : (sx.map fun t => Polynomial.X - Polynomial.C t).prod =
      (sy.map fun t => Polynomial.X - Polynomial.C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, hcx, hcy]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hes j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  have hmult : sx = sy := by
    simpa only [Polynomial.roots_multiset_prod_X_sub_C] using
      congrArg Polynomial.roots hpoly
  have hperm : List.Perm (List.ofFn x) (List.ofFn y) := by
    apply Multiset.coe_eq_coe.mp
    simpa only [sx, sy, Fin.univ_val_map] using hmult
  have hlist : List.ofFn x = List.ofFn y :=
    List.Perm.eq_of_sortedLE (List.sortedLE_ofFn_iff.mpr hx.2)
      (List.sortedLE_ofFn_iff.mpr hy.2) hperm
  exact List.ofFn_injective hlist

