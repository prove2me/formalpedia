-- Prove2me | solution 1 for RobustTechReg.theorem2_infinite_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:45:22.594323+00:00
-- url     : https://prove2.me/submissions/4a739bb2-f477-432c-bc1a-353a86269f08
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_5f.hex_64.Thm_RobustTechReg_theorem2_undominated_degenerate_v2
import Theorems.hex_52.hex_b1.Thm_RobustTechReg_theorem2_infinite_interior_v2

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

open RobustTechReg in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hinf : ¬ L.carrier.Finite) :
    Undominated_v2 S (sandbox ℓbar) ∧
      (0 < M.prior → M.prior < 1 → (∀ᵐ ω ∂M.P, ((ℓbar ω : L.Lvl) : ℝ) < L.top) →
        ∀ φ, SolvesD_v2 S φ → NoInfSubsidy S φ → IsRegular S φ →
          ¬ EquivMech S φ (sandbox ℓbar) → Dominates S (sandbox ℓbar) φ) := by
  by_cases hdeg : M.prior = 0 ∨ M.prior = 1
  · refine ⟨theorem2_undominated_degenerate_v2 S ℓbar hℓbar huniq hdeg, fun h0 h1 => ?_⟩
    rcases hdeg with h | h
    · exact absurd h h0.ne'
    · exact absurd h h1.ne
  · push_neg at hdeg
    have h0 : 0 ≤ M.prior := integral_nonneg fun ω => by
      rcases M.θ_binary ω with h | h <;> rw [h] <;> norm_num
    have h1 : M.prior ≤ 1 := by
      haveI := M.isProb
      have : M.prior ≤ ∫ _ω, (1 : ℝ) ∂M.P := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ?_) (integrable_const _)
          (Filter.Eventually.of_forall fun ω => ?_)
        · rcases M.θ_binary ω with h | h <;> rw [h] <;> norm_num
        · rcases M.θ_binary ω with h | h <;> rw [h] <;> norm_num
      simpa using this
    obtain ⟨hU, hD⟩ := theorem2_infinite_interior_v2 S ℓbar hℓbar huniq hinf
      ⟨lt_of_le_of_ne h0 (Ne.symm hdeg.1), lt_of_le_of_ne h1 hdeg.2⟩
    exact ⟨hU, fun _ _ => hD⟩
