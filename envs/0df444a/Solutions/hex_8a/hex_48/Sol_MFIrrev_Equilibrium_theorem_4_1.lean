-- Prove2me | solution 1 for MFIrrev.Equilibrium.theorem_4_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T04:58:15.737829+00:00
-- url     : https://prove2.me/submissions/aa8b258d-8342-45d2-b0e3-973e9602af17
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_a5.hex_13.Thm_MFIrrev_Equilibrium_proposition_4_3
import Theorems.hex_12.hex_f7.Thm_MFIrrev_Equilibrium_theorem_4_1_fixed_point
import Theorems.hex_bd.hex_c7.Thm_MFIrrev_Equilibrium_theorem_4_1_aggregate_unique
import Theorems.hex_bd.hex_0a.Thm_MFIrrev_Equilibrium_optimal_control_unique

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open MFIrrev.Equilibrium

/-- The linear system (4.18) is uniquely solvable: its determinant is `ρ² + ρ(p₁+p₂) > 0`. -/
lemma sys418_solvable (ρ p0 p1 c0 c1 : ℝ) (hρ : 0 < ρ) (hp0 : 0 < p0) (hp1 : 0 < p1) :
    ∃ k : Fin 2 → ℝ, -(ρ + p0) * k 0 + p0 * k 1 + c0 = 0 ∧ p1 * k 0 - (ρ + p1) * k 1 + c1 = 0 := by
  have h1 : ρ ≠ 0 := hρ.ne'
  have h2 : ρ + p0 + p1 ≠ 0 := by linarith
  refine ⟨![(c0 * (ρ + p1) + p0 * c1) / (ρ * (ρ + p0 + p1)),
    (p1 * c0 + (ρ + p0) * c1) / (ρ * (ρ + p0 + p1))], ?_, ?_⟩ <;>
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring

theorem solution (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hα0 : 0 < m.α) (hα1 : m.α < 1) (hφρδ : ∀ j, m.ρ + m.δ < m.φ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    (hθ : ∀ θ : ℝ, -1 ≤ θ → θ < 0 → phiBar m θ ≠ 0)
    (hpin : ∀ j, (m.ρ + m.δ) * m.κ < m.φ j)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (x : ℝ) (hx : 0 < x) (i : Fin 2) :
    ∃ a Q : Fin 2 → ℝ, (∀ j, 0 < a j) ∧ IsMFE m P S x i (barrier m S a x) Q ∧
      ∀ (I : ℝ≥0 → Ω → ℝ) (Q' : Fin 2 → ℝ), IsMFE m P S x i I Q' →
        Q' = Q ∧ ∀ᵐ ω ∂(Pcond P S i), ∀ t, I t ω = barrier m S a x t ω := by
  obtain ⟨Q, hQ, a, ha, hreg, μ, hμ, hmean⟩ :=
    theorem_4_1_fixed_point m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21 hθ hpin P S hS x hx i
  -- the constants `k` of (4.18)
  obtain ⟨k, hk0, hk1⟩ := sys418_solvable m.ρ (m.p 0) (m.p 1)
    ((eta m Q 0 - m.δ * m.κ) * a 0 - m.c * a 0 ^ 2 - m.p 0 * ∫ y in (a 0)..(a 1), vStop m P S Q y 1)
    ((eta m Q 1 - m.δ * m.κ) * a 1 - m.c * a 1 ^ 2 + m.p 1 * ∫ y in (a 0)..(a 1), vStop m P S Q y 0)
    hρ (hp 0).1 (hp 1).1
  have h43 := proposition_4_3 m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21 P S hS Q hQ a ha hreg k
    (by linarith) (by linarith) x hx i
  obtain ⟨hadm, hval, hdom⟩ := h43
  have hMFE : IsMFE m P S x i (barrier m S a x) Q :=
    ⟨hQ, hadm, fun I' hI' => hval ▸ hdom I' hI', μ, hμ, hmean⟩
  refine ⟨a, Q, ha, hMFE, fun I Q' hIQ' => ?_⟩
  have hQQ' : Q = Q' := theorem_4_1_aggregate_unique m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21
    hθ hpin P S hS x hx i _ _ Q Q' hMFE hIQ'
  subst hQQ'
  refine ⟨rfl, ?_⟩
  exact optimal_control_unique m hρ hc P S hS x hx i Q I (barrier m S a x) hIQ'.2.1 hadm
    hIQ'.2.2.1 hMFE.2.2.1
