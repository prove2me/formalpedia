-- Prove2me | solution 1 for BypassMonster.Falcon.lemma_A_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:20:35.129047+00:00
-- url     : https://prove2.me/submissions/34e097c1-46ef-4d91-ba69-47c7617b12c8

import Mathlib
import Definitions.hex_d4.hex_89.Def_BypassMonster_Falcon_Model
import Definitions.hex_6a.hex_06.Def_BypassMonster_Falcon_Analysis

open MeasureTheory ProbabilityTheory BypassMonster.Falcon

namespace BypassMonsterA5Aux

lemma igw_sum {K : ℕ} (γ : ℝ) (amax : (Fin K → ℝ) → Fin K) (g : Fin K → ℝ) :
    ∑ a, igw γ amax g a = 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (amax g))]
  unfold igw
  rw [if_pos rfl, Finset.sum_congr rfl (fun b hb => if_neg (Finset.ne_of_mem_erase hb))]
  ring

lemma marg {X : Type*} [Fintype X] [DecidableEq X] {K : ℕ} (p : X → Fin K → ℝ)
    (hp : ∀ y, ∑ a, p y a = 1) (x : X) (h : Fin K → ℝ) :
    ∑ π : X → Fin K, (∏ y, p y (π y)) * h (π x) = ∑ a, p x a * h a := by
  have key := Fintype.prod_sum (fun y a => if y = x then p y a * h a else p y a)
  have lhs : ∏ y, ∑ a, (if y = x then p y a * h a else p y a) = ∑ a, p x a * h a := by
    rw [Finset.prod_congr rfl (fun y _ => (show ∑ a, (if y = x then p y a * h a else p y a)
        = if y = x then ∑ a, p x a * h a else 1 by
          split_ifs with hy
          · subst hy; rfl
          · exact hp y))]
    simp
  rw [← lhs, key]
  refine Finset.sum_congr rfl (fun π _ => ?_)
  rw [Finset.prod_congr rfl (fun y _ => (show (if y = x then p y (π y) * h (π y) else p y (π y))
        = p y (π y) * (if y = x then h (π x) else 1) by
          split_ifs with hy
          · subst hy; rfl
          · ring)), Finset.prod_mul_distrib]
  simp

lemma term_le {K : ℕ} (γ : ℝ) (hγ : 0 < γ) (amax : (Fin K → ℝ) → Fin K) (g : Fin K → ℝ)
    (hmax : ∀ a, g a ≤ g (amax g)) :
    ∑ a, igw γ amax g a * (g (amax g) - g a) ≤ (K : ℝ) / γ := by
  have : ∀ a, igw γ amax g a * (g (amax g) - g a) ≤ 1 / γ := by
    intro a
    unfold igw
    split_ifs with ha
    · subst ha; simp; positivity
    · have hd : 0 ≤ g (amax g) - g a := sub_nonneg.mpr (hmax a)
      have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      have hden : 0 < (K : ℝ) + γ * (g (amax g) - g a) ∨
          (K : ℝ) + γ * (g (amax g) - g a) = 0 := by
        rcases (add_nonneg hK (mul_nonneg hγ.le hd)).lt_or_eq with h | h
        · exact Or.inl h
        · exact Or.inr h.symm
      rcases hden with h | h
      · rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ h hγ]
        nlinarith
      · rw [h]; simp; positivity
  calc _ ≤ ∑ _a : Fin K, 1 / γ := Finset.sum_le_sum (fun a _ => this a)
    _ = (K : ℝ) / γ := by simp [div_eq_mul_inv]

end BypassMonsterA5Aux

open BypassMonsterA5Aux in
theorem solution
    {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {K : ℕ} [NeZero K]
    (DX : Measure X) [IsProbabilityMeasure DX]
    (ν : Kernel X (Fin K → ℝ)) [IsMarkovKernel ν]
    (A : BypassMonster.Falcon.Params X K) (πstar : X → Fin K)
    (M : ℕ) (hS : BypassMonster.Falcon.Setup2 DX ν A πstar M) (m : ℕ) (hm : 1 ≤ m)
    (ω : BypassMonster.Falcon.Params.Omega X K) :
    ∑ π : X → Fin K, A.Qm m ω π * A.RegHat DX m ω π ≤ (K : ℝ) / A.gamma m := by
  -- γ_m > 0
  have hγ : 0 < A.gamma m := by
    unfold BypassMonster.Falcon.Params.gamma
    split_ifs with h1
    · norm_num
    · have hK : (0 : ℝ) < K := by exact_mod_cast NeZero.pos K
      have hn : 1 ≤ A.τ (m - 1) - A.τ (m - 2) := by
        have := hS.hτ (show m - 2 < m - 1 by omega)
        omega
      have hδ' : 0 < A.δ / (2 * (m : ℝ) ^ 2) := by
        have : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
        have := hS.hδ
        positivity
      have hE := hS.hEpos _ _ hδ' hn
      have := Real.sqrt_pos.mpr (div_pos hK hE)
      positivity
  set γ := A.gamma m
  set g := A.fhat m ω
  set w : X → ℝ := fun x => DX.real {x}
  have hint : ∀ f : X → ℝ, ∫ x, f x ∂DX = ∑ x, w x * f x := by
    intro f
    rw [integral_fintype Integrable.of_finite]
    simp [w, smul_eq_mul]
  have hw0 : ∀ x, 0 ≤ w x := fun x => measureReal_nonneg
  have hw1 : ∑ x, w x = 1 := by
    simp only [w]
    rw [sum_measureReal_singleton]
    simp
  have hp : ∀ y, ∑ a, A.pm m ω y a = 1 := fun y => igw_sum _ _ _
  have hReg : ∀ π : X → Fin K, A.RegHat DX m ω π =
      ∑ x, w x * (g x (A.amax (g x)) - g x (π x)) := by
    intro π
    unfold BypassMonster.Falcon.Params.RegHat BypassMonster.Falcon.Params.Rhat
      BypassMonster.Falcon.Params.greedy
    rw [hint, hint, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  calc ∑ π : X → Fin K, A.Qm m ω π * A.RegHat DX m ω π
      = ∑ x, w x * ∑ π : X → Fin K, (∏ y, A.pm m ω y (π y)) *
          (g x (A.amax (g x)) - g x (π x)) := by
        simp_rw [hReg, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun π _ => ?_))
        unfold BypassMonster.Falcon.Params.Qm
        ring
    _ = ∑ x, w x * ∑ a, A.pm m ω x a * (g x (A.amax (g x)) - g x a) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [marg _ hp x (fun a => g x (A.amax (g x)) - g x a)]
    _ ≤ ∑ x, w x * ((K : ℝ) / γ) := by
        refine Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left ?_ (hw0 x))
        exact term_le γ hγ A.amax (g x) (hS.hamax (g x))
    _ = (K : ℝ) / γ := by rw [← Finset.sum_mul, hw1, one_mul]
