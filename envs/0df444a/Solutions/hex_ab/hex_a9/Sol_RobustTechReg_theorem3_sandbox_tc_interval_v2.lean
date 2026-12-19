-- Prove2me | solution 1 for RobustTechReg.theorem3_sandbox_tc_interval_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:45:22.156651+00:00
-- url     : https://prove2.me/submissions/77fbdb22-8609-4f95-8f93-3d9d87611ef0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_33.hex_99.Thm_RobustTechReg_theorem3_tc_degenerate_prior_v2
import Theorems.hex_77.hex_cd.Thm_RobustTechReg_theorem3_sandbox_tc_interval_interior_v2

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

open RobustTechReg in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (a b : ℝ) (hab : a ≤ b) (hL : L.carrier = Set.Icc a b) :
    TimeConsistent_v2 S (sandbox ℓbar) := by
  by_cases hdeg : M.prior = 0 ∨ M.prior = 1
  · exact theorem3_tc_degenerate_prior_v2 S ℓbar hℓbar huniq hdeg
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
    exact theorem3_sandbox_tc_interval_interior_v2 S ℓbar hℓbar huniq a b hab hL
      ⟨lt_of_le_of_ne h0 (Ne.symm hdeg.1), lt_of_le_of_ne h1 hdeg.2⟩
