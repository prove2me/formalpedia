-- Prove2me | solution 1 for GRH.primitive_nonprincipal_ordinary_prime_prefix_average_lower_windows
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T05:29:17.054845+00:00
-- url     : https://prove2.me/submissions/f16a84ce-27a8-4549-bb16-ede70eeb5647

import Theorems.hex_4b.hex_46.Thm_GRH_nonprincipal_prime_prefix_average_at_polynomial_cutoffs
import Theorems.hex_d8.hex_85.Thm_GRH_primitive_nonprincipal_quartic_prime_race_lower_windows
import Mathlib
open Finset Filter ArithmeticFunction
open scoped Topology


private lemma longCutoff (k : ℕ) (hk : 2 ≤ k) : k^4 ≤ k^((Nat.log 2 k+1)^2) := by
  have l : 1 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) (by simpa using hk)
  apply Nat.pow_le_pow_right (by omega)
  have h : (2:ℕ) ≤ Nat.log 2 k+1 := by omega
  exact Nat.pow_le_pow_left h 2

theorem solution :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
      ∀ θ : ℝ, 1/2 < θ → θ ≤ (0.8749570698:ℝ) → ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
        ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ 1 ≤ K ∧
          ∀ j : ℕ, K ≤ j → (j-1)^4 ≤ ⌊((K^4 : ℕ):ℝ)^(1+δ)⌋₊+1 →
          let k := j^4
          let M := k^((Nat.log 2 k+1)^2)
          let A := fun n : ℕ => ∑ i ∈ range (n+1),
            (if i.Prime then Real.log i else 0)*(χ (i:ZMod q)).re;
          -(C*(k:ℝ)^θ) ≤ (k:ℝ)*∑ n ∈ Ico k M, A n/((n:ℝ)*((n:ℝ)+1)) := by
  intro q _ χ hprim hn θ hθ hrec
  obtain ⟨B,hB,hpoint,_,hpoly⟩ :=
    GRH.nonprincipal_prime_prefix_average_at_polynomial_cutoffs q χ hn
  have twoB : 0 ≤ 2*B := by positivity
  rcases lt_or_eq_of_le hrec with hlt | heq
  · obtain ⟨δ,C,hδ,hC,good⟩ :=
      GRH.primitive_nonprincipal_quartic_prime_race_lower_windows q χ hprim hn θ hθ hlt
    refine ⟨δ,C+2*B,hδ,add_nonneg hC twoB,?_⟩
    intro K₀
    obtain ⟨K,hK,hK1,win⟩ := good (max K₀ 2)
    refine ⟨K,(le_max_left _ _).trans hK,hK1,?_⟩
    intro j hKj hj
    let k := j^4
    let L := k^((Nat.log 2 k+1)^2)
    have hj2 : 2 ≤ j := ((le_max_right K₀ 2).trans hK).trans hKj
    have hk : 2 ≤ k := (show 2 ≤ j^4 by nlinarith [Nat.pow_le_pow_left hj2 4])
    have hk1 : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have t := hpoly k 4 L hk (by decide) (longCutoff k hk)
    have lb := win j hKj hj
    dsimp only at lb ⊢
    have expo : 1+(4:ℝ)*((0.8749570698:ℝ)-1) ≤ θ := by linarith only [hθ]
    have power := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hk1 expo) twoB
    have low := (abs_le.mp t).1
    dsimp only [k,L] at low power
    norm_num only [Nat.cast_ofNat] at low
    linarith only [low,lb,power]
  · subst θ
    refine ⟨1,2*B,by norm_num,twoB,?_⟩
    intro K₀
    refine ⟨max K₀ 2,le_max_left _ _,by omega,?_⟩
    intro j hj _
    have hj2 : 2 ≤ j := (le_max_right K₀ 2).trans hj
    have hk : 2 ≤ j^4 := by nlinarith [Nat.pow_le_pow_left hj2 4]
    have hkl : j^4 ≤ (j^4)^4 :=
      by simpa using (Nat.pow_le_pow_right (by omega : 0 < j^4) (by decide : 1 ≤ 4))
    exact (abs_le.mp (hpoint (j^4) _ hk (hkl.trans (longCutoff _ hk)))).1
