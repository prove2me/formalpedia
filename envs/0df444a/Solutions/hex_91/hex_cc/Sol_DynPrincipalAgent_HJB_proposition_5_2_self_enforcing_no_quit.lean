-- Prove2me | solution 1 for DynPrincipalAgent.HJB.proposition_5_2_self_enforcing_no_quit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:03:03.474522+00:00
-- url     : https://prove2.me/submissions/ee9f28e4-5e5a-4032-a311-7399abdb9e34

import Mathlib
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q52a

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ)

/-- Proof of Proposition 5.2: a self-enforcing contract is never quit, so its value `J_P(θ; t, η)` is
also the value of the same contract in the problem with quitting, for every new-hire value `g`; and the
starting point `x = Y^{θ,η}_t` lies above the reservation `R^θ_t`. -/
theorem selfEnforcing_mem (hM : M.Standing) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (g : ℝ → ℝ) (θ : Θ) (t : ℝ≥0) (ht : t ≤ M.T) (v : ℝ) (hv : v ∈ M.valSet0 S θ t) :
    ∃ x : ℝ, M.R θ t ≤ x ∧ v ∈ M.valSetWith S g θ t x := by
  obtain ⟨x, η, Z, J, I, hA, hR, hI, hint, hInt, rfl⟩ := hv
  have := S.isProb
  have hΛ : 0 < M.Λ₀ := lt_of_lt_of_le one_pos hM.a22.Λ₀_ge_one
  -- the quitting time is `T` almost surely
  have hhit : ∀ᵐ ω ∂S.P, M.hitTime θ t x η Z J ω = M.T := by
    filter_upwards [hR] with ω hω
    unfold Model.hitTime
    rw [hittingBtwn_eq_end_iff]
    rintro ⟨j, hj, hjs⟩
    simp only [mem_Iic] at hjs
    have h1 := hω j hj.1 hj.2
    have hj0 : (j : ℝ) ∈ Icc (0:ℝ) M.T := ⟨NNReal.coe_nonneg j, by exact_mod_cast hj.2⟩
    have h2 := hM.a31.c_ge θ j hj0
    have : 0 < 1 / M.Λ₀ := by positivity
    unfold Model.Lund at hjs
    linarith
  -- the starting point is above the reservation
  have hx : M.R θ t ≤ x := by
    obtain ⟨ω, hω⟩ := hR.exists
    have := hω t le_rfl ht
    simpa [Model.fwd] using this
  refine ⟨x, hx, η, Z, J, I, hA, hI, hint, ?_, ?_⟩
  · have hac : M.girsanov S t (M.alpha (fun _ _ => θ) Z) I ≪ S.P :=
      withDensity_absolutelyContinuous _ _
    refine hInt.congr (hac.ae_le ?_)
    filter_upwards [hhit] with ω hω
    rw [hω, if_neg (lt_irrefl _), add_zero]
  · have hac : M.girsanov S t (M.alpha (fun _ _ => θ) Z) I ≪ S.P :=
      withDensity_absolutelyContinuous _ _
    refine integral_congr_ae (hac.ae_le ?_)
    filter_upwards [hhit] with ω hω
    rw [hω, if_neg (lt_irrefl _), add_zero]

end Q52a
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (hM : M.Standing) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (g : ℝ → ℝ) (θ : Θ) (t : ℝ≥0) (ht : t ≤ M.T) (v : ℝ) (hv : v ∈ M.valSet0 S θ t) :
    ∃ x : ℝ, M.R θ t ≤ x ∧ v ∈ M.valSetWith S g θ t x :=
  DynPrincipalAgent.HJB.Q52a.selfEnforcing_mem M hM S g θ t ht v hv
