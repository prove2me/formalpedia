-- Prove2me | solution 1 for MFIrrev.Equilibrium.verif_finite_eq_barrier
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:00:09.392489+00:00
-- url     : https://prove2.me/submissions/b6260dc0-4d97-407b-a970-d40ccb1ff01e

import Theorems.hex_6a.hex_5a.Thm_MFIrrev_Equilibrium_verif_finite_le_loc
import Theorems.hex_ef.hex_3d.Thm_MFIrrev_Equilibrium_verif_finite_ge_barrier
import Theorems.hex_16.hex_01.Thm_MFIrrev_Equilibrium_barrier_skorokhod

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

open MFIrrev.Equilibrium in
theorem solution (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hα0 : 0 < m.α) (hα1 : m.α < 1) (hφρδ : ∀ j, m.ρ + m.δ < m.φ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j)
    (w : ℝ → Fin 2 → ℝ)
    (hw_smooth : ∀ j, ContDiffOn ℝ 2 (fun y => w y j) (Ici 0))
    (hw_growth : ∃ K : ℝ, 0 < K ∧ ∀ j, ∀ y : ℝ, 0 ≤ y → |w y j| ≤ K * (1 + |y| ^ 2))
    (a : Fin 2 → ℝ) (ha : ∀ j, 0 < a j)
    (hw_eq : ∀ j, ∀ y : ℝ, 0 < y → a j ≤ y →
      genL m w y j - m.ρ * w y j + eta m Q j * y - m.c * y ^ 2 = 0)
    (hw_flat : ∀ j, ∀ y : ℝ, 0 < y → y ≤ a j → deriv (fun z => w z j) y = m.κ)
    (hw_deriv : ∀ j, ∀ y : ℝ, 0 < y → deriv (fun z => w z j) y ≤ m.κ)
    (x : ℝ) (hx : 0 < x) (i : Fin 2) (hadm : IsAdmissible m P S x i (barrier m S a x)) (T : ℝ≥0) :
    ∫ ω, (Real.exp (-m.ρ * T) * w (X m S x (barrier m S a x) T ω) (S.ε T ω)
        + (∫ t in Icc (0 : ℝ) T, Real.exp (-m.ρ * t) *
            (eta m Q (S.ε t.toNNReal ω) * X m S x (barrier m S a x) t.toNNReal ω - m.c * X m S x (barrier m S a x) t.toNNReal ω ^ 2))
        - m.κ * (∫⁻ t in Icc (0 : ℝ) T,
            ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω) ∂(expMeasure (barrier m S a x) ω)).toReal)
      ∂(Pcond P S i) = w x i :=
  le_antisymm
    (verif_finite_le_loc m hδ hσ hp hρ hc hκ hφ hζ P S hS Q hQ w hw_smooth hw_growth hw_deriv a ha
      hw_eq hw_flat x hx i (barrier m S a x) hadm (barrier_skorokhod m P S hS a ha x hx).1 T)
    (verif_finite_ge_barrier m hδ hσ hp hρ hc hκ hφ hζ P S hS Q hQ w hw_smooth hw_growth hw_deriv a ha
      hw_eq hw_flat x hx i hadm T)
