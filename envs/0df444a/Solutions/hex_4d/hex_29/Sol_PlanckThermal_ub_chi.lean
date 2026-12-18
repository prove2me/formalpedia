-- Prove2me | solution 1 for PlanckThermal.ub_chi
-- status  : ACCEPTED   (disprove)
-- author  : @wurtle
-- created : 2026-12-17T21:55:50.164799+00:00
-- url     : https://prove2.me/submissions/1e17d067-8633-45f1-b817-7a1b96febeb6

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic
import Definitions.hex_35.hex_67.Def_PlanckThermal_Machine

open Matrix
open scoped ComplexOrder

open PlanckThermal

/-- On the empty index type every `0 × 0` matrix is `0`; the Bures angle of the two (zero)
"Gibbs states" is `arccos 0 = π/2`. -/
private lemma ubchi_angle_empty (β : ℝ) (H₁ H₂ : Matrix Empty Empty ℂ) :
    buresAngle (gibbs β H₁) (gibbs β H₂) = Real.pi / 2 := by
  unfold buresAngle WildeQIT.fidelity WildeQIT.rootFidelity WildeQIT.traceNorm
  simp [Matrix.trace]

/-- On the empty index type the Rayleigh set is empty, so the seminorm is `0`. -/
private lemma ubchi_seminorm_empty (A : Matrix Empty Empty ℂ) : specSeminorm A = 0 := by
  unfold specSeminorm lamMax lamMin rayleighSet
  have : {r : ℝ | ∃ v : Empty → ℂ, star v ⬝ᵥ v = 1 ∧ r = (star v ⬝ᵥ (A *ᵥ v)).re} = ∅ := by
    ext r; simp [dotProduct]
  rw [this, Real.sSup_empty, Real.sInf_empty, sub_self]

theorem solution : ¬ (∀ {d : Type} [Fintype d] [DecidableEq d] (β : ℝ) (hβ : 0 < β)
    (Hbar : Matrix d d ℂ) (hHbar : Hbar.IsHermitian) (δ : ℝ) (hδ : 0 < δ) (ε : ℝ) (hε : 0 ≤ ε),
    chiBall β Hbar δ ε ≤ (((1 / 2 - 2 * ε / (β * δ)) : ℝ) : EReal) ∧
    (0 < chiBall β Hbar δ ε → ε < β * δ / 4) ∧
    (∀ H₁ H₂ : Matrix d d ℂ, H₁.IsHermitian → H₂.IsHermitian →
        buresAngle (gibbs β H₁) (gibbs β H₂) ≤ β * specSeminorm (H₁ - H₂) / 4)) := by
  intro h
  have h3 := (@h Empty _ _ 1 one_pos 0 (by simp [Matrix.IsHermitian]) 1 one_pos 0 le_rfl).2.2
    0 0 (by simp [Matrix.IsHermitian]) (by simp [Matrix.IsHermitian])
  rw [ubchi_angle_empty, ubchi_seminorm_empty] at h3
  linarith [Real.pi_pos]
