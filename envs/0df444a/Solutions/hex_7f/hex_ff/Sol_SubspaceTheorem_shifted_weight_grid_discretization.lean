-- Prove2me | solution 1 for SubspaceTheorem.shifted_weight_grid_discretization
-- status  : ACCEPTED   (disprove)
-- author  : @FormallyCorrect
-- created : 2026-12-12T05:44:18.665091+00:00
-- url     : https://prove2.me/submissions/c35a5937-4c07-4f1d-a156-8f52160e66cb

import Mathlib
import Definitions.hex_14.hex_fa.Def_SubspaceTheorem_compound_lattice

/-!
# A counterexample to the grid without a scaling product bound
-/

set_option autoImplicit false

open SubspaceTheorem

open scoped BigOperators

/-- The original grid proposition fails for two identity forms and an integral unit vector. -/
theorem solution :
    ¬ (∀ (N : ℕ) (_hN : 2 ≤ N)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin N) (Fin N) ℝ)
    (_hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin N) (Fin N) ℚ_[p])
    (_hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (E_inf : Fin N → ℝ) (E_p : ℕ → Fin N → ℚ)
    (_hsum : (∑ i : Fin N, E_inf i) + (∑ p ∈ S, ∑ i : Fin N, (E_p p i : ℝ)) = 0)
    (C0' C3 δ1 : ℝ) (_hC0' : 0 < C0') (_hC3 : 0 < C3) (_hδ1 : 0 < δ1),
    ∃ (Q_grid : ℕ) (δ' : ℝ) (Grid : Finset (Fin N → ℚ)),
      2 ≤ Q_grid ∧ 0 < δ' ∧
      (∀ q ∈ Grid, (∑ i : Fin N, q i) + (∑ p ∈ S, ∑ i : Fin N, E_p p i) = 0) ∧
      ∀ (Q : ℕ), Q_grid ≤ Q → ∀ (w0 : Fin N → ℚ) (μ0 : ℝ) (ρ : Fin N → ℝ),
        w0 ≠ 0 → 0 < μ0 → IsSIntVec S w0 →
        (∀ i : Fin N, |L_inf.mulVec (fun r => (w0 r : ℝ)) i| ≤ μ0 * (Q : ℝ) ^ (E_inf i)) →
        (∀ (p : ℕ) (hp : p ∈ S),
          haveI : Fact p.Prime := ⟨hS p hp⟩
          ∀ i : Fin N, ‖(L_p p).mulVec (fun r => (w0 r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (E_p p i : ℝ)) →
        (∀ i : Fin N, μ0 ^ N / C0' ≤ ρ i ∧ ρ i ≤ C0' / μ0 ^ N) →
        ∃ q ∈ Grid, ∀ i : Fin N,
          C3 * (Q : ℝ) ^ (-δ1 / (N : ℝ)) * ((Q : ℝ) ^ (E_inf i) / ρ i) ≤
            (Q : ℝ) ^ (-δ') * (Q : ℝ) ^ (q i : ℝ)) := by
  intro grid
  let E : Fin 2 → ℝ := ![1, -1]
  let w : Fin 2 → ℚ := ![1, 0]
  let Lp (p : ℕ) [Fact p.Prime] : Matrix (Fin 2) (Fin 2) ℚ_[p] := 1
  have hE : (∑ i : Fin 2, E i) = 0 := by norm_num [E, Fin.sum_univ_two]
  obtain ⟨Q, δ, G, hQ, hδ, hsum, hgrid⟩ := grid 2 le_rfl ∅ (by simp)
    1 (by simp) Lp (by simp) E (fun _ _ => 0) (by simpa only [Finset.sum_empty, add_zero] using hE)
    1 1 2 (by norm_num) (by norm_num) (by norm_num)
  let A : ℝ := Q
  let μ : ℝ := A⁻¹
  let ρ : Fin 2 → ℝ := fun _ => μ^2
  have hA : 1 < A := by
    dsimp only [A]
    exact_mod_cast (show 1 < Q by omega)
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have hμ : 0 < μ := inv_pos.mpr hA₀
  have hw : w ≠ 0 := by
    intro h
    have h₀ := congrFun h (0 : Fin 2)
    norm_num [w] at h₀
  have hwint : IsSIntVec ∅ w := by
    refine ⟨1, by decide, ?_, ?_⟩
    · intro q hq hd
      exact (hq.ne_one (Nat.dvd_one.mp hd)).elim
    · intro i
      fin_cases i
      · exact ⟨1, by norm_num [w]⟩
      · exact ⟨0, by norm_num [w]⟩
  have hwreal (i : Fin 2) :
      |(1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec (fun r => (w r : ℝ)) i| ≤ μ*A^(E i) := by
    rw [Matrix.one_mulVec]
    fin_cases i
    · simp [w, E, μ, inv_mul_cancel₀ hA₀.ne']
    · simp [w]
      positivity
  have hρ (i : Fin 2) : μ^2/1 ≤ ρ i ∧ ρ i ≤ 1/μ^2 := by
    constructor
    · simp [ρ]
    · change (A⁻¹)^2 ≤ 1/(A⁻¹)^2
      rw [inv_pow, one_div, inv_inv, ← one_div, div_le_iff₀ (by positivity : 0 < A^2)]
      have hA₂ : 1 ≤ A^2 := one_le_pow₀ hA.le
      exact one_le_mul_of_one_le_of_one_le hA₂ hA₂
  obtain ⟨q, hq, he⟩ := hgrid Q le_rfl w μ ρ hw hμ hwint hwreal (by simp) hρ
  have hqsum : (q 0 : ℝ) + (q 1 : ℝ) = 0 := by
    have h := hsum q hq
    rw [Finset.sum_empty, add_zero, Fin.sum_univ_two] at h
    exact_mod_cast h
  have hzero : A^2 ≤ A^(-δ) * A^(q 0 : ℝ) := by
    refine (le_of_eq ?_).trans (he 0)
    change A^2 = 1 * A^(-(2:ℝ)/(2:ℝ)) * (A^(E 0)/(A⁻¹)^2)
    norm_num [E, Real.rpow_neg_one]
    field_simp
  have hone : 1 ≤ A^(-δ) * A^(q 1 : ℝ) := by
    refine (le_of_eq ?_).trans (he 1)
    change 1 = 1 * A^(-(2:ℝ)/(2:ℝ)) * (A^(E 1)/(A⁻¹)^2)
    norm_num [E, Real.rpow_neg_one]
    field_simp
  rw [← Real.rpow_add hA₀] at hzero hone
  have h0 : (2:ℝ) ≤ -δ + (q 0 : ℝ) := by
    apply (Real.rpow_le_rpow_left_iff hA).mp
    rw [Real.rpow_two]
    exact hzero
  have h1 : 0 ≤ -δ + (q 1 : ℝ) := by
    apply (Real.rpow_le_rpow_left_iff hA).mp
    simpa only [Real.rpow_zero] using hone
  linarith only [h0, h1, hqsum, hδ]
