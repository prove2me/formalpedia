-- Prove2me | solution 1 for QuantumSepPoly.Frobenius.lemma_5_5
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:29:34.131182+00:00
-- url     : https://prove2.me/submissions/5a3b913a-5db7-4c5b-b968-c650f147940b

import Definitions.hex_2e.hex_7c.Def_QuantumSepPoly_Frobenius_CSPReduction

open scoped BigOperators
open QuantumSepPoly.Frobenius

set_option maxHeartbeats 1200000

private def quadEquiv (α : Type*) : (Fin 4 → α) ≃ α × α × α × α where
  toFun t := (t 0, t 1, t 2, t 3)
  invFun x := ![x.1, x.2.1, x.2.2.1, x.2.2.2]
  left_inv t := by funext i; fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨a, b, c, e⟩; rfl

private theorem sum_four {α R : Type*} [Fintype α] [AddCommMonoid R]
    (f : α → α → α → α → R) :
    (∑ t : Fin 4 → α, f (t 0) (t 1) (t 2) (t 3)) =
      ∑ a, ∑ b, ∑ c, ∑ e, f a b c e := by
  classical
  have h := (quadEquiv α).sum_comp
    (fun x : α × α × α × α => f x.1 x.2.1 x.2.2.1 x.2.2.2)
  simpa only [quadEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type] using h

private theorem sum_first_pair (d : ℕ) (u : Fin d → ℝ) (lam : ℝ) :
    (∑ t : Fin 4 → Fin d, lam * u (t 0) * u (t 1)) =
      (d : ℝ)^2 * lam * (∑ i, u i)^2 := by
  classical
  rw [sum_four (fun a b _ _ => lam * u a * u b)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

private theorem sum_last_pair (d : ℕ) (u : Fin d → ℝ) (lam : ℝ) :
    (∑ t : Fin 4 → Fin d, lam * u (t 2) * u (t 3)) =
      (d : ℝ)^2 * lam * (∑ i, u i)^2 := by
  classical
  rw [sum_four (fun _ _ c e => lam * u c * u e)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

private theorem sum_matrix_term (d : ℕ) (D : Bip d) (x y : Vec d) :
    (∑ t : Fin 4 → Fin d,
      ((d : ℂ)^2 * D (t 0, t 2) (t 1, t 3) *
        star (x (t 0)) * x (t 1) * star (y (t 2)) * y (t 3)).re) =
      (d : ℝ)^2 * productValue D x y := by
  classical
  have hp (a b c e : Fin d) :
      ((d : ℂ)^2 * D (a, c) (b, e) * star (x a) * x b * star (y c) * y e).re =
        (d : ℝ)^2 * (star (x a * y c) * D (a, c) (b, e) * (x b * y e)).re := by
    calc
      _ = (Complex.ofReal ((d : ℝ)^2) *
          (star (x a * y c) * D (a, c) (b, e) * (x b * y e))).re := by
        congr 1
        push_cast
        simp only [star_mul]
        ring
      _ = _ := Complex.re_ofReal_mul _ _
  rw [sum_four (fun a b c e =>
    ((d : ℂ)^2 * D (a, c) (b, e) * star (x a) * x b * star (y c) * y e).re)]
  simp_rw [hp, ← Finset.mul_sum]
  congr 1
  unfold productValue
  simp only [Fintype.sum_prod_type, tensorVec, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_comm]

theorem solution (d : ℕ) (hd : 0 < d) (D : Bip d) (η : ℝ)
    (z : Fin d → ReductionSymbol (reductionGamma D) η) :
    cspValue (reductionInstance hd D η) z = 1/2 +
      penalty D (discLambda (reductionGamma D) η) (fun i => (z i).val.1)
        (fun i => (z i).val.2) / (2*cspScale (reductionGamma D) η) := by
  classical
  let x : Vec d := fun i => (z i).val.1
  let y : Vec d := fun i => (z i).val.2
  let lam := discLambda (reductionGamma D) η
  let s := cspScale (reductionGamma D) η
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hxs : (∑ i : Fin d, (‖x i‖^2 - 1)) = vecSq x - d := by
    simp [vecSq, Finset.sum_sub_distrib]
  have hys : (∑ i : Fin d, (‖y i‖^2 - 1)) = vecSq y - d := by
    simp [vecSq, Finset.sum_sub_distrib]
  have hx := sum_first_pair d (fun i => ‖x i‖^2 - 1) lam
  have hy := sum_last_pair d (fun i => ‖y i‖^2 - 1) lam
  rw [hxs] at hx
  rw [hys] at hy
  have hm := sum_matrix_term d D x y
  change (∑ t : Fin 4 → Fin d,
    (1/2 + (((d : ℂ)^2 * D (t 0, t 2) (t 1, t 3) *
      star (x (t 0)) * x (t 1) * star (y (t 2)) * y (t 3)).re -
      lam * (‖x (t 0)‖^2 - 1) * (‖x (t 1)‖^2 - 1) -
      lam * (‖y (t 2)‖^2 - 1) * (‖y (t 3)‖^2 - 1)) / (2*s))) /
      ((Finset.univ : Finset (Fin 4 → Fin d)).card : ℝ) =
        1/2 + (productValue D x y / (d : ℝ)^2 -
          lam * (vecSq x / d - 1)^2 - lam * (vecSq y / d - 1)^2) / (2*s)
  rw [Finset.sum_add_distrib]
  simp_rw [← Finset.sum_div, Finset.sum_sub_distrib]
  rw [hm, hx, hy]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, nsmul_eq_mul]
  by_cases hs : s = 0
  · simp [hs]
    field_simp [hd0]
  · field_simp [hd0, hs]
    <;> ring

#print axioms solution
