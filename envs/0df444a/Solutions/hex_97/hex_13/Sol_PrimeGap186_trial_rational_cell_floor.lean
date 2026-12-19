-- Prove2me | solution 1 for PrimeGap186.trial_rational_cell_floor
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:32:41.059373+00:00
-- url     : https://prove2.me/submissions/863711f1-c9c5-4c89-9b46-30a730d88d01

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory Set PrimeGap186
open Polynomial
noncomputable section
namespace PrimeGap186.CellRat
def prim (p : ℚ[X]) : ℚ[X] :=
  ∑ i ∈ p.support, monomial (i+1) (p.coeff i / ((i:ℚ)+1))
def base (p : ℚ[X]) (b : ℚ) := prim p - C ((prim p).eval b)
lemma deriv (p : ℚ[X]) : derivative (prim p) = p := by
  unfold prim
  rw [derivative_sum]
  have h (i : ℕ) : (i:ℚ)+1 ≠ 0 := by positivity
  simp only [derivative_monomial_succ, div_mul_cancel₀ _ (h _)]
  exact sum_monomial_eq p
def val (p : ℚ[X]) (x : ℝ) := p.eval₂ (Rat.castHom ℝ) x
lemma integ (p : ℚ[X]) (a b : ℝ) :
    (∫ x in a..b, val p x) = val (prim p) b - val (prim p) a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    simpa only [derivative_map,deriv,eval_map] using!
      ((prim p).map (Rat.castHom ℝ)).hasDerivAt x
  · apply Continuous.intervalIntegrable
    apply continuous_iff_continuousAt.mpr
    intro x
    simpa only [eval_map] using! ((p.map (Rat.castHom ℝ)).hasDerivAt x).continuousAt
lemma atRat (p : ℚ[X]) (x : ℚ) : val p x = ((p.eval x : ℚ) : ℝ) :=
  eval₂_at_apply (Rat.castHom ℝ) x
lemma anchored (p : ℚ[X]) (a : ℚ) (b : ℝ) :
    (∫ x in (a:ℝ)..b, val p x) = val (base p a) b := by
  rw [integ, atRat]
  unfold base val
  rw [eval₂_sub, eval₂_C]
  rfl
end PrimeGap186.CellRat
open PrimeGap186.CellRat
set_option maxHeartbeats 1400000 in
theorem solution (k j n : ℕ) :
    let R := fun t : ℝ => (∑ i ∈ Finset.range n, (1-t/(2*(k:ℝ)))^i) / (2*(k:ℝ))
    let P := fun t : ℝ => ∫ u in (k:ℝ)..t, R u
    let Q := fun t : ℝ => ∫ u in 2*(k:ℝ)..t, P (u-k) * R u
    let a := ∫ x in (j:ℝ)..(j:ℝ)+1,
        1 - P x + if 2*k ≤ j then Q x else 0
    let I := fun p : ℚ[X] => ∑ i ∈ p.support,
      monomial (i+1) (p.coeff i / ((i:ℚ)+1))
    let J := fun (p : ℚ[X]) (b : ℚ) => I p - C ((I p).eval b)
    let w := (2*(k:ℚ))⁻¹
    let r := (∑ i ∈ Finset.range n, (1-X*C w)^i) * C w
    let p := J r k
    let q := J (p.comp (X-C (k:ℚ)) * r) (2*k)
    let F := I (1 - p + if 2*k ≤ j then q else 0)
    ⌊(2:ℝ)^n * a⌋ = ⌊(2:ℚ)^n * (F.eval ((j:ℚ)+1) - F.eval (j:ℚ))⌋ := by
  intro R P Q a I J w r p q F
  have hr : R = val r := by
    funext x
    simp [R,val,r,w,eval₂_pow,eval₂_finsetSum,div_eq_mul_inv]
  have hp : P = val p := by
    funext x
    unfold P
    rw [hr]
    simpa only [Rat.cast_natCast] using! anchored r (k:ℚ) x
  have hq : Q = val q := by
    funext x
    unfold Q
    rw [hp,hr]
    have h : (fun u : ℝ => val p (u-k) * val r u) =
        val (p.comp (X-C (k:ℚ)) * r) := by
      funext u
      simp [val, eval₂_comp]
    rw [h]
    simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast] using!
      anchored (p.comp (X-C (k:ℚ)) * r) (2*k) x
  let g := 1 - p + if 2*k ≤ j then q else 0
  have ha : a = ((F.eval ((j:ℚ)+1) - F.eval (j:ℚ) : ℚ) : ℝ) := by
    unfold a
    rw [hp,hq]
    have h : (fun x : ℝ => 1 - val p x + if 2*k ≤ j then val q x else 0) = val g := by
      funext x
      by_cases hj : 2*k ≤ j <;> simp [g,hj,val]
    rw [h,integ,Rat.cast_sub,← atRat,← atRat,Rat.cast_add,Rat.cast_one,Rat.cast_natCast]
    rfl
  rw [ha,← Rat.floor_cast (α := ℝ) ((2:ℚ)^n * _),Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
