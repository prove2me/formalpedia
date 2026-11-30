-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.ValuationPow.v_pow_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:47:36.202449+00:00
-- url     : https://prove2.me/submissions/403354d0-e682-493a-8353-60cd05e5bc89

import Mathlib
import Definitions.hex_51.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_VSumPowNonneg
import Theorems.hex_ed.hex_dc.Thm_Formalism_MainNotions_N_Ln03_Pf_ValuationPow_v_nat_nonneg
import Theorems.hex_d0.hex_16.Thm_Formalism_MainNotions_N_Ln03_Pf_ValuationPow_v_nonneg_of
import Theorems.hex_a4.hex_bd.Thm_Formalism_MainNotions_N_Ln03_Pf_ValuationPow_v_pow_sub_one_ge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.N.Ln03.Pf.ValuationPow
open Finset
variable {LL : Type} [Field LL] (v : AddValuation LL (WithTop ℚ))
private theorem pow_sub_one_eq_sub_one_mul_geom_sum (w : LL) (n : ℕ) :
    w ^ n - 1 = (w - 1) * ∑ j ∈ Finset.range n, w ^ j := by
  first
  | exact (mul_geom_sum w n).symm
  | (rw [mul_comm]; exact (geom_sum_mul w n).symm)
private theorem geom_sum_sub_card_eq_sum_pow_sub_one (w : LL) (n : ℕ) :
    (∑ j ∈ Finset.range n, w ^ j) - (n : LL) = ∑ j ∈ Finset.range n, (w ^ j - 1) := by
  first
  | (rw [Finset.sum_sub_distrib]; simp)
  | simp [Finset.sum_sub_distrib]
private theorem le_val_sum_range_of_forall_lt (g : WithTop ℚ) (f : ℕ → LL) (n : ℕ) (h : ∀ j, j < n → g ≤ v (f j)) :
    g ≤ v (∑ j ∈ Finset.range n, f j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact le_trans (le_min (ih (fun j hj => h j (by omega))) (h n (by omega)))
      (AddValuation.map_add v _ _)
private theorem val_eq_of_val_lt_val_sub (x y : LL) (h : v y < v (x - y)) : v x = v y := by
  have h1 : v y ≤ v x := by
    have h3 := AddValuation.map_add v (x - y) y
    rw [sub_add_cancel] at h3
    exact le_trans (le_min h.le le_rfl) h3
  have h2 := AddValuation.map_add v x (-(x - y))
  rw [AddValuation.map_neg, show x + -(x - y) = y by ring] at h2
  rcases min_le_iff.mp h2 with h4 | h4
  · exact le_antisymm h4 h1
  · exact absurd h4 (not_le.mpr h)
private theorem val_sub_one_le_val_geom_sum_sub_card (w : LL) (hw : (0 : WithTop ℚ) ≤ v w) (n : ℕ) :
    v (w - 1) ≤ v ((∑ j ∈ Finset.range n, w ^ j) - (n : LL)) := by
  rw [geom_sum_sub_card_eq_sum_pow_sub_one]
  exact le_val_sum_range_of_forall_lt v (v (w - 1)) (fun j => w ^ j - 1) n
    (fun j _ => v_pow_sub_one_ge v w hw j)
private theorem withTop_rat_zero_lt_one : (0 : WithTop ℚ) < 1 := by
  first
  | exact WithTop.coe_lt_coe.mpr zero_lt_one
  | exact_mod_cast (zero_lt_one : (0 : ℚ) < 1)
  | simp
  | decide
private theorem withTop_rat_one_lt_one_add_one : (1 : WithTop ℚ) < 1 + 1 := by
  first
  | exact WithTop.coe_lt_coe.mpr (by norm_num : (1 : ℚ) < 1 + 1)
  | exact_mod_cast (by norm_num : (1 : ℚ) < 1 + 1)
  | (rw [← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_lt_coe]; norm_num)
  | simp
  | decide
private theorem exists_eq_two_mul_add_one_of_prime_ne_two (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) : ∃ k, p = 2 * k + 1 := by
  rcases hp.eq_two_or_odd with h | h
  · exact absurd h hodd
  · exact ⟨p / 2, by omega⟩
private theorem sum_range_two_mul_add_one_eq (k : ℕ) : ∑ i ∈ Finset.range (2 * k + 1), i = (2 * k + 1) * k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    ring
private theorem geom_sum_sub_card_eq_sub_one_mul (w : LL) (n : ℕ) :
    (∑ j ∈ Finset.range n, w ^ j) - (n : LL) =
      (w - 1) * ((∑ j ∈ Finset.range n, (j : LL)) +
        ∑ j ∈ Finset.range n, ((∑ i ∈ Finset.range j, w ^ i) - (j : LL))) := by
  rw [geom_sum_sub_card_eq_sum_pow_sub_one, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [pow_sub_one_eq_sub_one_mul_geom_sum w j]
  ring
end Formalism.MainNotions.N.Ln03.Pf.ValuationPow
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf Formalism.MainNotions.N.Ln03.Pf.ValuationPow
open Finset
variable {LL : Type} [Field LL] (v : AddValuation LL (WithTop ℚ))
namespace Formalism.MainNotions.N.Ln03.Pf.ValuationPow
theorem _root_.solution (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (hvp : v (p : LL) = 1) (w : LL)
    (hw : 1 ≤ v (w - 1)) : v (w ^ p - 1) = v (w - 1) + 1 := by
  obtain ⟨k, hpk⟩ : ∃ k, p = 2 * k + 1 := exists_eq_two_mul_add_one_of_prime_ne_two p hp hodd
  have hw1 : 0 < v (w - 1) := lt_of_lt_of_le withTop_rat_zero_lt_one hw
  have hw0 : (0 : WithTop ℚ) ≤ v w := v_nonneg_of v w hw1
  have hN : ∑ j ∈ Finset.range p, j = p * k := by rw [hpk]; exact sum_range_two_mul_add_one_eq k
  have hA : (∑ j ∈ Finset.range p, (j : LL)) = (p : LL) * (k : LL) := by
    first
    | exact_mod_cast congrArg (Nat.cast : ℕ → LL) hN
    | (have h := congrArg (Nat.cast : ℕ → LL) hN; push_cast at h; exact h)
  have hvA : 1 ≤ v (∑ j ∈ Finset.range p, (j : LL)) := by
    rw [hA, AddValuation.map_mul, hvp]
    exact le_add_of_nonneg_right (v_nat_nonneg v k)
  have hvE : v (w - 1) ≤
      v (∑ j ∈ Finset.range p, ((∑ i ∈ Finset.range j, w ^ i) - (j : LL))) :=
    le_val_sum_range_of_forall_lt v (v (w - 1)) (fun j => (∑ i ∈ Finset.range j, w ^ i) - (j : LL)) p
      (fun j _ => val_sub_one_le_val_geom_sum_sub_card v w hw0 j)
  have hvAE : 1 ≤ v ((∑ j ∈ Finset.range p, (j : LL)) +
      ∑ j ∈ Finset.range p, ((∑ i ∈ Finset.range j, w ^ i) - (j : LL))) :=
    le_trans (le_min hvA (le_trans hw hvE)) (AddValuation.map_add v _ _)
  have hlt : v (p : LL) < v ((∑ j ∈ Finset.range p, w ^ j) - (p : LL)) := by
    rw [geom_sum_sub_card_eq_sub_one_mul w p, AddValuation.map_mul, hvp]
    exact lt_of_lt_of_le withTop_rat_one_lt_one_add_one (add_le_add hw hvAE)
  have hS : v (∑ j ∈ Finset.range p, w ^ j) = 1 := (val_eq_of_val_lt_val_sub v _ _ hlt).trans hvp
  rw [pow_sub_one_eq_sub_one_mul_geom_sum w p, AddValuation.map_mul, hS]
end Formalism.MainNotions.N.Ln03.Pf.ValuationPow
