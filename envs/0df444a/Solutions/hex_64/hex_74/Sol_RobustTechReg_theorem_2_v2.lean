-- Prove2me | solution 1 for RobustTechReg.theorem_2_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:31:50.176416+00:00
-- url     : https://prove2.me/submissions/f9f7c807-d9b7-43f9-bf1f-305d8113b6cb
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_5f.hex_64.Thm_RobustTechReg_theorem2_undominated_degenerate_v2
import Theorems.hex_ea.hex_01.Thm_RobustTechReg_theorem2_undominated_finite_all_v2
import Theorems.hex_ff.hex_b8.Thm_RobustTechReg_theorem2_undominated_finite_infsubsidy_v2
import Theorems.hex_35.hex_14.Thm_RobustTechReg_theorem2_dominance_finite_v2
import Theorems.hex_b7.hex_6e.Thm_RobustTechReg_theorem2_infinite_v2

set_option autoImplicit false

open MeasureTheory

open RobustTechReg in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) :
    Undominated_v2 S (sandbox ℓbar) ∧
      (0 < M.prior → M.prior < 1 → (∀ᵐ ω ∂M.P, ((ℓbar ω : L.Lvl) : ℝ) < L.top) →
        ∀ φ, SolvesD_v2 S φ → NoInfSubsidy S φ → IsRegular S φ →
          ¬ EquivMech S φ (sandbox ℓbar) → Dominates S (sandbox ℓbar) φ) := by
  by_cases hfin : L.carrier.Finite
  swap
  · exact theorem2_infinite_v2 S ℓbar hℓbar huniq hfin
  refine ⟨?_, fun hp0 hp1 hlt φ hφ hninf hreg hneq =>
    theorem2_dominance_finite_v2 S ℓbar hℓbar huniq hfin hp0 hp1 hlt φ hφ hninf hreg hneq⟩
  by_cases hdeg : M.prior = 0 ∨ M.prior = 1
  · exact theorem2_undominated_degenerate_v2 S ℓbar hℓbar huniq hdeg
  haveI := M.isProb
  have hθ0 : ∀ ω, 0 ≤ M.θ ω := fun ω => by
    rcases M.θ_binary ω with h | h <;> rw [h] <;> norm_num
  have hθ1 : ∀ ω, M.θ ω ≤ 1 := fun ω => by
    rcases M.θ_binary ω with h | h <;> rw [h] <;> norm_num
  have hint : Integrable M.θ M.P := Integrable.of_bound M.θ_meas.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hθ0 ω)]; exact hθ1 ω)
  have h0 : 0 ≤ M.prior := integral_nonneg hθ0
  have h1 : M.prior ≤ 1 := by
    have := integral_mono hint (integrable_const (1 : ℝ)) hθ1
    simpa [Model.prior] using this
  rw [not_or] at hdeg
  have hp0 : 0 < M.prior := lt_of_le_of_ne h0 (Ne.symm hdeg.1)
  have hp1 : M.prior < 1 := lt_of_le_of_ne h1 hdeg.2
  rintro ⟨φ, hφ, hdom⟩
  by_cases hninf : NoInfSubsidy S φ
  · exact theorem2_undominated_finite_all_v2 S ℓbar hℓbar huniq hfin hp0 hp1 ⟨φ, hφ, hninf, hdom⟩
  · exact theorem2_undominated_finite_infsubsidy_v2 S ℓbar hℓbar huniq hfin hp0 hp1
      ⟨φ, hφ, hninf, hdom⟩
