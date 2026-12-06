-- Prove2me | solution 1 for ssc_d1_mode_count
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:28.281503+00:00
-- url     : https://prove2.me/submissions/8be0d9ab-7bbb-477f-8b54-e2901f041693

import Theorems.hex_b4.hex_37.Thm_ssc_d1_mode_entropy
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
private theorem countAt {ι : Type} [Fintype ι] (n g p : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (weight : ι → Fin n) (modes : Finset (ι → Fin (p+1)))
    (multiplicity : ∀ j, (Finset.univ.filter (fun i => weight i = j)).card ≤ g)
    (budget : ∀ β ∈ modes, Finset.univ.sum (fun i => ((weight i).val+1)*(β i).val) ≤ p) :
    (modes.card : ℝ) ≤ Real.exp (θ*p + g*((∑' h : ℕ, 1/((h:ℝ)+1)^2)/θ)) := by
  classical
  let z := fun j : ℕ => Real.exp (-(θ*((j:ℝ)+1)))
  let y := fun j : ℕ => -Real.log (1-z j)
  let term := fun (i : ι) (b : Fin (p+1)) => z (weight i).val ^ b.val
  let wt := fun β : ι → Fin (p+1) => Finset.univ.sum (fun i => (((weight i).val:ℝ)+1)*(β i).val)
  have pos (j : ℕ) : 0 < z j := Real.exp_pos _
  have small (j : ℕ) : z j < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hθ (by positivity)))
  have nonneg (j : ℕ) : 0 ≤ y j := neg_nonneg.mpr (Real.log_nonpos (by linarith [small j]) (by linarith [pos j]))
  have factor (β : ι → Fin (p+1)) :
      Finset.univ.prod (fun i => term i (β i)) = Real.exp (-θ*wt β) := by
    dsimp [term,z]
    simp_rw [← Real.exp_nat_mul]
    rw [← Real.exp_sum]
    congr 1
    dsimp [wt]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have each (β : ι → Fin (p+1)) (hβ : β ∈ modes) :
      (1:ℝ) ≤ Real.exp (θ*p) * Finset.univ.prod (fun i => term i (β i)) := by
    rw [factor, ← Real.exp_add, Real.one_le_exp_iff]
    have bound : wt β ≤ p := by dsimp [wt]; exact_mod_cast budget β hβ
    nlinarith [mul_nonneg hθ.le (sub_nonneg.mpr bound)]
  have localBound (i : ι) : Finset.univ.sum (term i) ≤ Real.exp (y (weight i).val) := by
    let u := z (weight i).val
    change Finset.univ.sum (fun b : Fin (p+1) => u^b.val) ≤ Real.exp (-Real.log (1-u))
    rw [Fin.sum_univ_eq_sum_range, Real.exp_neg, Real.exp_log (sub_pos.mpr (small _))]
    exact sum_le_hasSum _ (fun _ _ => by positivity) (hasSum_geometric_of_lt_one (pos _).le (small _))
  have grouped : Finset.univ.sum (fun i => y (weight i).val) ≤
      (g:ℝ) * ((∑' h : ℕ, 1/((h:ℝ)+1)^2)/θ) := by
    calc
      _ = Finset.univ.sum (fun j : Fin n =>
          ((Finset.univ.filter (fun i => weight i = j)).card:ℝ) * y j.val) := by
        rw [← Finset.sum_fiberwise' Finset.univ weight (fun j => y j.val)]
        simp [nsmul_eq_mul]
      _ ≤ Finset.univ.sum (fun j : Fin n => (g:ℝ)*y j.val) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast multiplicity j) (nonneg _)
      _ = (g:ℝ)*(Finset.range n).sum y := by rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ssc_d1_mode_entropy n θ hθ) (by positivity)
  calc
    (modes.card:ℝ) = modes.sum (fun _ => (1:ℝ)) := by simp
    _ ≤ modes.sum (fun β => Real.exp (θ*p)*Finset.univ.prod (fun i => term i (β i))) := Finset.sum_le_sum each
    _ ≤ Finset.univ.sum (fun β : ι → Fin (p+1) =>
        Real.exp (θ*p)*Finset.univ.prod (fun i => term i (β i))) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro β _ _
      rw [factor]
      positivity
    _ = Real.exp (θ*p) * Finset.univ.prod (fun i => Finset.univ.sum (term i)) := by
      rw [← Finset.mul_sum, Fintype.prod_sum]
    _ ≤ Real.exp (θ*p) * Finset.univ.prod (fun i => Real.exp (y (weight i).val)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact Finset.prod_le_prod (fun i _ => Finset.sum_nonneg (fun b _ =>
        pow_nonneg (pos _).le _)) (fun i _ => localBound i)
    _ ≤ _ := by rw [← Real.exp_sum, ← Real.exp_add]; exact Real.exp_le_exp.mpr (add_le_add_right grouped _)

theorem solution {ι : Type} [Fintype ι] (n g p : ℕ) (hg : 0 < g) (hp : 0 < p)
    (weight : ι → Fin n) (modes : Finset (ι → Fin (p+1)))
    (multiplicity : ∀ j, (Finset.univ.filter (fun i => weight i = j)).card ≤ g)
    (budget : ∀ β ∈ modes, Finset.univ.sum (fun i => ((weight i).val+1)*(β i).val) ≤ p) :
    (modes.card : ℝ) ≤ Real.exp ((1 + ∑' h : ℕ, 1/((h:ℝ)+1)^2) * Real.sqrt ((g:ℝ)*p)) := by
  let θ := Real.sqrt g / Real.sqrt p
  have gpos : 0 < (g:ℝ) := by exact_mod_cast hg
  have ppos : 0 < (p:ℝ) := by exact_mod_cast hp
  have sg := Real.sqrt_pos.mpr gpos
  have sp := Real.sqrt_pos.mpr ppos
  have first : θ*(p:ℝ) = Real.sqrt g*Real.sqrt p := by
    change (Real.sqrt g / Real.sqrt p) * p = _
    field_simp
    rw [Real.sq_sqrt ppos.le]
  have second (K : ℝ) : (g:ℝ)*(K/θ) = K*(Real.sqrt g*Real.sqrt p) := by
    dsimp [θ]
    field_simp
    rw [Real.sq_sqrt gpos.le]
    ring
  refine (countAt n g p θ (div_pos sg sp) weight modes multiplicity budget).trans ?_
  rw [first, second, Real.sqrt_mul gpos.le, add_mul, one_mul]
