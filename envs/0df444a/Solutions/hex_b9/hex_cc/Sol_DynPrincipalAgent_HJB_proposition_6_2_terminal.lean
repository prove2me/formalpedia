-- Prove2me | solution 1 for DynPrincipalAgent.HJB.proposition_6_2_terminal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:42:22.49674+00:00
-- url     : https://prove2.me/submissions/f1ef8ab4-b130-4fc1-b89a-1fdd30ce3eb4

import Mathlib
import Definitions.hex_58.hex_f9.Def_DynPrincipalAgent_HJB_Quitting

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q62a

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ)

/-- Proposition 6.2 (iii), terminal value: a contract started at the horizon has payoff `0` (every
quitting time equals `T`), so `u_∞(θ; T, x) = 0` and `ū_∞(T) = −c^P_T`. -/
theorem uInf_T {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) :
    (∀ (θ : Θ) (x : ℝ), M.uInf S θ M.T x = 0) ∧ M.uInfBar S M.T = -M.cP M.T := by
  have hu : ∀ (θ : Θ) (x : ℝ), M.uInf S θ M.T x = 0 := by
    intro θ x
    have h0 : ∀ v ∈ M.valSetInf S θ M.T x, v = 0 := by
      rintro v ⟨η, Z, ζ, J, τ, X, I, hA, _, _, _, rfl⟩
      have hassoc := hA.2.2.2.2.2
      have hpay : ∀ᵐ ω ∂S.P, M.payoffInf M.T η Z ζ τ ω = 0 := by
        filter_upwards [hassoc] with ω hω
        obtain ⟨h0, _, _, hstep⟩ := hω
        have hτ : ∀ i, τ i ω = M.T := by
          intro i
          induction i with
          | zero => exact h0
          | succ i ih =>
            rw [(hstep i).1]
            refine le_antisymm (hittingBtwn_le ω) ?_
            have := le_hittingBtwn (u := fun s ω' => M.fwd (ζ (τ i ω) ω) (τ i ω) (X (τ i ω) ω)
              η Z J s ω' - M.Lund (ζ (τ i ω) ω) s) (s := Iic 0) (ih.le) ω
            exact (le_of_eq ih.symm).trans this
        have hq : M.quitCost τ ω = 0 := by
          unfold Model.quitCost
          simp [hτ]
        unfold Model.payoffInf
        rw [hq, sub_zero]
        exact setIntegral_measure_zero _ (by simp)
      have hac : M.girsanov S M.T (M.alpha ζ Z) I ≪ S.P := withDensity_absolutelyContinuous _ _
      rw [integral_congr_ae (hac.ae_le hpay)]
      simp
    show sSup (M.valSetInf S θ (M.T : ℝ).toNNReal x) = 0
    rw [Real.toNNReal_coe]
    rcases (M.valSetInf S θ M.T x).eq_empty_or_nonempty with he | hne
    · rw [he, Real.sSup_empty]
    · have : M.valSetInf S θ M.T x = {0} :=
        (Set.eq_singleton_iff_nonempty_unique_mem).2 ⟨hne, h0⟩
      rw [this, csSup_singleton]
  refine ⟨hu, ?_⟩
  unfold Model.uInfBar
  simp only [hu, Real.iSup_const_zero, zero_sub]

end Q62a
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) :
    (∀ (θ : Θ) (x : ℝ), M.uInf S θ M.T x = 0) ∧ M.uInfBar S M.T = -M.cP M.T :=
  DynPrincipalAgent.HJB.Q62a.uInf_T M S
