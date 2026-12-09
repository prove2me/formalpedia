-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.primitiveDerivativeUnderShiftAverage
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:55:17.715409+00:00
-- url     : https://prove2.me/submissions/27f396f5-8969-47d1-9e1c-f99bd314b62e

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Theorems.hex_c5.hex_ba.Thm_Renaud2019_Parisian_Bridges_averageDerivativeOffOrigin
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (F g ρ : ℝ → ℝ) (ε x : ℝ) (hρ : Measurable ρ)
    (hρI : IntegrableOn ρ (Ioo 0 ε))
    (hF : ∀ y, HasDerivAt F (g y) y) (hg : Measurable g)
    (MF : ℝ≥0) (hLF : LipschitzWith MF F)
    (hFi : ∀ y, IntegrableOn (fun t => ρ t*F (y+t)) (Ioo 0 ε)) :
    let A (f : ℝ → ℝ) (y : ℝ) := ∫ t in Ioo 0 ε, ρ t*f (y+t)
    (∀ y, HasDerivAt (A F) (A g y) y) ∧ (deriv (A F) = A (deriv F)) ∧
    (∀ (M : ℝ≥0) (_ : LipschitzWith M g)
      (_ : ∀ y, IntegrableOn (fun t => ρ t*g (y+t)) (Ioo 0 ε))
      (_ : ∀ y ≠ 0, DifferentiableAt ℝ g y),
      iteratedDeriv 2 (A F) x = A (iteratedDeriv 2 F) x) := by
  dsimp only
  let A (f : ℝ → ℝ) (y : ℝ) := ∫ t in Ioo 0 ε, ρ t*f (y+t)
  have hD (y : ℝ) : HasDerivAt (A F) (A g y) y :=
    Renaud2019.Parisian.Bridges.averageDerivativeOffOrigin F g ρ MF hLF hg hρ ε y hρI (hFi y)
      (fun z _ => hF z)
  have hFg : deriv F = g := funext (fun z => (hF z).deriv)
  have hAF : deriv (A F) = A g := funext (fun z => (hD z).deriv)
  refine ⟨hD, by rw [hAF,hFg],?_⟩
  intro M hLg hgi hdg
  have H := Renaud2019.Parisian.Bridges.averageDerivativeOffOrigin g (deriv g) ρ M
    hLg (measurable_deriv _) hρ ε x hρI (hgi x) (fun z hz => (hdg z hz).hasDerivAt)
  change iteratedDeriv 2 (A F) x = A (iteratedDeriv 2 F) x
  simp only [show (2:ℕ)=1+1 from rfl,iteratedDeriv_succ',iteratedDeriv_one,iteratedDeriv_zero,hAF,hFg]
  exact H.deriv
