-- Prove2me | solution 1 for MFIrrev.Equilibrium.Xbar_value_iteration_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T21:18:32.713525+00:00
-- url     : https://prove2.me/submissions/24bd151a-d9c4-40b0-95e3-22493a312978

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
import Theorems.hex_50.hex_65.Thm_MFIrrev_Equilibrium_Xbar_grid_value
import Theorems.hex_fd.hex_08.Thm_MFIrrev_Equilibrium_Xbar_grid_verification
import Theorems.hex_c0.hex_bd.Thm_MFIrrev_Equilibrium_stopPayoff_dyadic_approx

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrevVIT
open MFIrrev.Equilibrium

theorem vit_main (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω)
    (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hc : 0 < m.c)
    (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j) (g : ℕ → ℕ → ℝ → Fin 2 → ℝ) (K : ℕ → ℝ)
    (hg : ∀ n k, Measurable fun q : ℝ × Fin 2 => g n k q.1 q.2)
    (hgb : ∀ n k y j, 0 ≤ y → |g n k y j| ≤ K n * (1 + y)) (hg0 : ∀ n y j, g n 0 y j = m.κ)
    (hgk : ∀ n k y j, g n (k + 1) y j = min m.κ
        (∫ ω', ((∫ t in (0 : ℝ)..(((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ), runCost m S Q y t ω')
          + Real.exp (-(m.ρ + m.δ) * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ)) *
            g n k (Xbar m S y ((1 : ℝ≥0) / 2 ^ n) ω') (S.ε ((1 : ℝ≥0) / 2 ^ n) ω'))
          ∂(Pcond P S j)))
    (M : ℕ → ℕ) (hM : Tendsto (fun n => (M n : ℝ) / 2 ^ n) atTop atTop)
    (x : ℝ) (hx : 0 ≤ x) (i : Fin 2) :
    Tendsto (fun n => g n (M n) x i) atTop (𝓝 (vStop m P S Q x i)) := by
  have hlow : ∀ n, vStop m P S Q x i ≤ g n (M n) x i := fun n =>
    (Xbar_grid_value m P S hρ hδ hc hκ hφ hζ hA21 hS Q hQ n (M n) (g n) (hg n) (K n) (hgb n)
      (hg0 n) (hgk n) x hx i).choose_spec.2.2.2.2
  have hup : ∀ τ : Ω → WithTop ℝ≥0, IsStoppingTime S.ℱ τ → ∀ b,
      ∫ ω, stopPayoff m S Q x τ ω ∂(Pcond P S i) < b → ∀ᶠ n in atTop, g n (M n) x i < b := by
    intro τ hτ b hb
    obtain ⟨σ, hσ, hσg, hlim⟩ := stopPayoff_dyadic_approx m P S hρ hδ hc hκ hφ hζ hA21 hS Q hQ
      x hx i τ hτ M hM
    filter_upwards [hlim.eventually (gt_mem_nhds hb)] with n hn
    have hle : ∀ k y j, g n k y j ≤ m.κ := by
      intro k y j
      cases k with
      | zero => rw [hg0]
      | succ k => rw [hgk]; exact min_le_left _ _
    have hv := (Xbar_grid_verification m P S hρ hδ hS Q n (M n) (g n) (hg n) (K n) (hgb n)
      (fun y j _ => hle 0 y j) (fun k y j _ => ⟨hle (k + 1) y j, by
        rw [hgk]; exact min_le_right _ _⟩) x hx (σ n) (hσ n) (hσg n) i).2
    exact hv.trans_lt hn
  haveI : Nonempty {τ : Ω → WithTop ℝ≥0 // IsStoppingTime S.ℱ τ} :=
    ⟨⟨fun _ => ((0 : ℝ≥0) : WithTop ℝ≥0), isStoppingTime_const S.ℱ _⟩⟩
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (hlow n), fun b hb => ?_⟩
  have : vStop m P S Q x i < b := hb
  unfold vStop at this
  obtain ⟨τ, hτ⟩ := exists_lt_of_ciInf_lt this
  exact hup τ.1 τ.2 b hτ

end MFIrrevVIT

open MFIrrev.Equilibrium in
theorem solution (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω)
    (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hc : 0 < m.c)
    (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j) (g : ℕ → ℕ → ℝ → Fin 2 → ℝ) (K : ℕ → ℝ)
    (hg : ∀ n k, Measurable fun q : ℝ × Fin 2 => g n k q.1 q.2)
    (hgb : ∀ n k y j, 0 ≤ y → |g n k y j| ≤ K n * (1 + y)) (hg0 : ∀ n y j, g n 0 y j = m.κ)
    (hgk : ∀ n k y j, g n (k + 1) y j = min m.κ
        (∫ ω', ((∫ t in (0 : ℝ)..(((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ), runCost m S Q y t ω')
          + Real.exp (-(m.ρ + m.δ) * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ)) *
            g n k (Xbar m S y ((1 : ℝ≥0) / 2 ^ n) ω') (S.ε ((1 : ℝ≥0) / 2 ^ n) ω'))
          ∂(Pcond P S j)))
    (M : ℕ → ℕ) (hM : Tendsto (fun n => (M n : ℝ) / 2 ^ n) atTop atTop)
    (x : ℝ) (hx : 0 ≤ x) (i : Fin 2) :
    Tendsto (fun n => g n (M n) x i) atTop (𝓝 (vStop m P S Q x i)) :=
  MFIrrevVIT.vit_main m P S hρ hδ hc hκ hφ hζ hA21 hS Q hQ g K hg hgb hg0 hgk M hM x hx i
