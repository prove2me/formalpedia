-- Prove2me | solution 1 for QLSSimOpt.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T12:45:52.801957+00:00
-- url     : https://prove2.me/submissions/58c00b63-989e-4b5e-a4b1-a7e056730a6a

import Mathlib
import Definitions.hex_3d.hex_08.Def_QLSSimOpt_Refine

open QAlgorithms Matrix
open scoped ComplexConjugate

theorem solution (κ η : ℝ) (p : Polynomial ℝ) (hκ : 2 ≤ κ) (hη0 : 0 < η) (hη : η < 1 / 2)
    (hp : QLSSimOpt.IsNegPowApprox κ⁻¹ η p) :
    (∀ x : ℝ, (QLSSimOpt.corrPoly p).eval (-x) = (QLSSimOpt.corrPoly p).eval x) ∧
    (QLSSimOpt.corrPoly p).natDegree ≤ p.natDegree ∧
    (∀ x : ℝ, |x| ≤ 1 → |(QLSSimOpt.corrPoly p).eval x| ≤ 3 / 4) ∧
    ∀ x : ℝ, κ⁻¹ ≤ |x| → |x| ≤ 1 →
      |(QLSSimOpt.corrPoly p).eval x - (1 + (κ ^ 2)⁻¹ * (x ^ 2)⁻¹) / 4| ≤ η / 2 := by
  obtain ⟨hev, hbd, hap⟩ := hp
  have hc : ∀ x : ℝ, (QLSSimOpt.corrPoly p).eval x = 1 / 4 + 1 / 2 * p.eval x := by
    intro x; simp [QLSSimOpt.corrPoly]
  refine ⟨fun x => by rw [hc, hc, hev], ?_, fun x hx => ?_, fun x h1 h2 => ?_⟩
  · unfold QLSSimOpt.corrPoly
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact Polynomial.natDegree_C_mul_le _ _
  · rw [hc]
    have := hbd x hx
    rw [abs_le] at this ⊢
    constructor <;> linarith [this.1, this.2]
  · rw [hc]
    have h := hap x h1 h2
    have hx0 : x ≠ 0 := by
      intro h0; subst h0; simp at h1; linarith [inv_pos.mpr (by linarith : (0:ℝ) < κ)]
    have heq : 1 / 4 + 1 / 2 * p.eval x - (1 + (κ ^ 2)⁻¹ * (x ^ 2)⁻¹) / 4
        = (p.eval x - κ⁻¹ ^ 2 / (2 * x ^ 2)) / 2 := by
      field_simp; ring
    rw [heq, abs_div, abs_two]
    linarith
