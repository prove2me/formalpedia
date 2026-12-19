-- Prove2me | solution 1 for MixedPB.bos_alpha_rho_affordable_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:48:44.622484+00:00
-- url     : https://prove2.me/submissions/ff2799a0-4f7d-4093-9554-a2255c69f995

import Definitions.hex_83.hex_31.Def_MixedPB_Instance
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) (p : P) (α : ℝ) (hα : 0 < α) :
    (∃ ρ : ℝ, 0 ≤ ρ ∧ α * I.cost p = ∑ i ∈ supporters I p, min (b i) (α * ρ * I.cost p)) ↔
      α * I.cost p ≤ ∑ i ∈ supporters I p, b i := by
  have hc := I.cost_pos p
  have hαc : 0 < α * I.cost p := mul_pos hα hc
  constructor
  · rintro ⟨ρ, _, h⟩
    rw [h]
    exact Finset.sum_le_sum fun i _ => min_le_left _ _
  · intro hS
    set S := ∑ i ∈ supporters I p, b i
    set g : ℝ → ℝ := fun ρ => ∑ i ∈ supporters I p, min (b i) (α * ρ * I.cost p) with hg
    have hcont : Continuous g := by simp only [hg]; fun_prop
    have hg0 : g 0 = 0 := by
      simp only [hg]
      apply Finset.sum_eq_zero
      intro i _
      simp [min_eq_right (hb i)]
    set M := S / (α * I.cost p)
    have hM : 0 ≤ M := div_nonneg (by linarith) hαc.le
    have hgM : g M = S := by
      simp only [hg]
      have hk : α * M * I.cost p = S := by
        simp only [M]; field_simp
      rw [hk]
      apply Finset.sum_congr rfl
      intro i hi
      apply min_eq_left
      exact Finset.single_le_sum (f := b) (fun j _ => hb j) hi
    obtain ⟨ρ, hρ, hρg⟩ := intermediate_value_Icc hM hcont.continuousOn
      (show α * I.cost p ∈ Set.Icc (g 0) (g M) from ⟨by rw [hg0]; exact hαc.le, by rw [hgM]; exact hS⟩)
    exact ⟨ρ, hρ.1, hρg.symm⟩
