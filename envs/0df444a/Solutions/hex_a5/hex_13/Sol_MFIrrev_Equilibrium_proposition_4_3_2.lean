-- Prove2me | solution 2 for MFIrrev.Equilibrium.proposition_4_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T17:36:32.130134+00:00
-- url     : https://prove2.me/submissions/7932eb18-3a45-44a4-b075-f5f9ce2851d5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_0e.hex_16.Thm_MFIrrev_Equilibrium_proposition_4_1
import Theorems.hex_c0.hex_ef.Thm_MFIrrev_Equilibrium_vStop_C1
import Theorems.hex_98.hex_19.Thm_MFIrrev_Equilibrium_vStop_free_boundary
import Theorems.hex_a1.hex_d7.Thm_MFIrrev_Equilibrium_vStop_le_kappa
import Theorems.hex_f6.hex_46.Thm_MFIrrev_Equilibrium_vStop_linear_growth
import Theorems.hex_44.hex_1b.Thm_MFIrrev_Equilibrium_integrated_value_hjb

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open MFIrrev.Equilibrium

theorem solution (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hα0 : 0 < m.α) (hα1 : m.α < 1) (hφρδ : ∀ j, m.ρ + m.δ < m.φ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j)
    (a : Fin 2 → ℝ) (ha : ∀ j, 0 < a j)
    (hreg : ∀ j, ∀ y : ℝ, 0 < y → (vStop m P S Q y j < m.κ ↔ a j < y))
    (k : Fin 2 → ℝ)
    (h418_1 : -(m.ρ + m.p 0) * k 0 + m.p 0 * k 1 + (eta m Q 0 - m.δ * m.κ) * a 0 - m.c * a 0 ^ 2
      - m.p 0 * ∫ y in (a 0)..(a 1), vStop m P S Q y 1 = 0)
    (h418_2 : m.p 1 * k 0 - (m.ρ + m.p 1) * k 1 + (eta m Q 1 - m.δ * m.κ) * a 1 - m.c * a 1 ^ 2
      + m.p 1 * ∫ y in (a 0)..(a 1), vStop m P S Q y 0 = 0) :
    ∀ x : ℝ, 0 < x → ∀ i : Fin 2,
      IsAdmissible m P S x i (barrier m S a x) ∧
      J m P S x i Q (barrier m S a x) = k i + ∫ y in (a i)..x, vStop m P S Q y i ∧
      ∀ I, IsAdmissible m P S x i I →
        J m P S x i Q I ≤ k i + ∫ y in (a i)..x, vStop m P S Q y i := by
  have hv1 := vStop_C1 m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21 P S hS Q hQ
  obtain ⟨hv2, -, h417_1, h417_2⟩ := vStop_free_boundary m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21
    P S hS Q hQ a (fun j => (ha j).le) hreg
  have hle := vStop_le_kappa m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21 P S hS Q hQ
  have h417_3 : ∀ j, ∀ y : ℝ, 0 < y → y ≤ a j → m.κ - vStop m P S Q y j = 0 := by
    intro j y hy hya
    have h1 : ¬ vStop m P S Q y j < m.κ := fun h => absurd ((hreg j y hy).1 h) (not_lt.2 hya)
    have h2 := hle j y hy
    linarith [not_lt.1 h1]
  have hgr := vStop_linear_growth m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21 P S hS Q hQ
  obtain ⟨hsm, hgw, h49, h410_1, h410_2, h410_3, h410_4⟩ :=
    integrated_value_hjb m Q (fun y j => vStop m P S Q y j) a k ha hv1 hv2 h417_1 h417_2 h417_3
      hreg hgr h418_1 h418_2
  intro x hx i
  exact proposition_4_1 m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21 P S hS Q hQ
    (fun z j => k j + ∫ u in (a j)..z, vStop m P S Q u j) hsm hgw a ha h49 h410_1 h410_2
    h410_3 h410_4 x hx i
