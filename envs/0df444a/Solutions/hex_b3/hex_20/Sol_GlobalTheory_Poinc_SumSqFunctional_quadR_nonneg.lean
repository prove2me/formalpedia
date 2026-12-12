-- Prove2me | solution 1 for GlobalTheory.Poinc.SumSqFunctional.quadR_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T23:13:25.764774+00:00
-- url     : https://prove2.me/submissions/45fffca9-41f1-43f8-8a0b-fa1c11e01fe7

import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

open Matrix

private theorem clearDenominators {r : ℕ} (q : Fin r → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ w : Fin r → ℤ, ∀ i, (w i : ℚ) = d * q i := by
  classical
  let d : ℕ := ∏ i, (q i).den
  have hd : 0 < d := Finset.prod_pos fun i _ => (q i).den_pos
  have hw (i : Fin r) : ∃ z : ℤ, (z : ℚ) = d * q i := by
    obtain ⟨k, hk⟩ : (q i).den ∣ d :=
      Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
    refine ⟨(k : ℤ) * (q i).num, ?_⟩
    rw [hk]
    push_cast
    rw [mul_comm ((q i).den : ℚ) (k : ℚ), mul_assoc, Rat.den_mul_eq_num]
  choose w hw using hw
  exact ⟨d, hd, w, hw⟩

theorem solution {r : ℕ} (L : Matrix (Fin r) (Fin r) ℤ)
    (hp : ∀ v : Fin r → ℤ, v ≠ 0 → 0 < v ⬝ᵥ L *ᵥ v) (x : Fin r → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * (L i j : ℝ) * x j := by
  classical
  let quad (y : Fin r → ℝ) : ℝ := ∑ i, ∑ j, y i * (L i j : ℝ) * y j
  change 0 ≤ quad x
  have hcontinuous : Continuous quad := by
    unfold quad
    fun_prop
  let embed := Pi.map (fun (_ : Fin r) (t : ℚ) => (t : ℝ))
  have hdense : DenseRange embed := DenseRange.piMap fun _ => Rat.denseRange_cast
  refine hdense.induction_on (p := fun y => 0 ≤ quad y) x
    (isClosed_le continuous_const hcontinuous) ?_
  intro q
  obtain ⟨d, hd, w, hw⟩ := clearDenominators q
  have hwR (i : Fin r) : (w i : ℝ) = (d : ℝ) * (q i : ℝ) := by
    exact_mod_cast hw i
  have hint : 0 ≤ w ⬝ᵥ L *ᵥ w := by
    by_cases h : w = 0
    · simp [h]
    · exact (hp w h).le
  have hcast : quad (fun i => (w i : ℝ)) = ((w ⬝ᵥ L *ᵥ w : ℤ) : ℝ) := by
    simp [quad, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  have hscale : quad (fun i => (w i : ℝ)) = (d : ℝ) ^ 2 * quad (embed q) := by
    simp only [quad, hwR, Finset.mul_sum, embed, Pi.map_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hnonneg : 0 ≤ (d : ℝ) ^ 2 * quad (embed q) := by
    rw [← hscale, hcast]
    exact_mod_cast hint
  exact nonneg_of_mul_nonneg_right hnonneg (by positivity)
