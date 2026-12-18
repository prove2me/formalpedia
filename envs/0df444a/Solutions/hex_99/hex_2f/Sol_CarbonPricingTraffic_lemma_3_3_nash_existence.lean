-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_3_3_nash_existence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:01:48.159753+00:00
-- url     : https://prove2.me/submissions/404096fb-5c8a-4ec3-9fa1-0a2e324e1168

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_c4.hex_72.Thm_CarbonPricingTraffic_lemma_3_3
import Theorems.hex_cd.hex_ea.Thm_CarbonPricingTraffic_lemma_3_1_wardrop_existence

open CarbonPricingTraffic in
theorem solution (n : ℕ) [NeZero n] (A B : Matrix (Fin n) (Fin n) ℝ) :
    ∃ x ∈ stdSimplex ℝ (Fin n), ∃ y ∈ stdSimplex ℝ (Fin n),
      (∀ x' ∈ stdSimplex ℝ (Fin n), x ⬝ᵥ (A.mulVec y) ≤ x' ⬝ᵥ (A.mulVec y)) ∧
      (∀ y' ∈ stdSimplex ℝ (Fin n), (Matrix.vecMul x B) ⬝ᵥ y ≤ (Matrix.vecMul x B) ⬝ᵥ y') := by
  let N : Inst := { I := Fin 2, P := fun _ => Fin n, d := fun _ => 1, d_pos := fun _ => one_pos }
  let τ : N.Flow → N.Flow := fun z ip =>
    if ip.1 = 0 then ∑ l, A ip.2 l * z ⟨1, l⟩ else ∑ k, z ⟨0, k⟩ * B k ip.2
  have hτ : Continuous τ := by
    refine continuous_pi fun ip => ?_
    by_cases h : ip.1 = 0
    · simp only [τ, h, if_true]; fun_prop
    · simp only [τ, h, if_false]; fun_prop
  obtain ⟨z, hz, -, hW⟩ := lemma_3_1_wardrop_existence N τ hτ.continuousOn
  set x : Fin n → ℝ := fun k => z ⟨0, k⟩ with hxdef
  set y : Fin n → ℝ := fun l => z ⟨1, l⟩ with hydef
  have hsimp : ∀ i : Fin 2, (Finset.univ : Finset (N.P i)) = Finset.univ := fun _ => rfl
  have hx : x ∈ stdSimplex ℝ (Fin n) := ⟨fun k => hz.1 ⟨0, k⟩, by simpa [N] using hz.2 0⟩
  have hy : y ∈ stdSimplex ℝ (Fin n) := ⟨fun l => hz.1 ⟨1, l⟩, by simpa [N] using hz.2 1⟩
  have hzeq : (fun ip : N.Path => if ip.1 = 0 then x ip.2 else y ip.2) = z := by
    funext ⟨i, p⟩
    fin_cases i
    · rfl
    · rfl
  have L := lemma_3_3 n A B x y hx hy
  simp only at L
  rw [hzeq] at L
  exact ⟨x, hx, y, hy, L.1 hW⟩
