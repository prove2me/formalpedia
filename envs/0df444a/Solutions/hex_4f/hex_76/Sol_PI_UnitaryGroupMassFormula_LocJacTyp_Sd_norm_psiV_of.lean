-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.LocJacTyp.Sd.norm_psiV_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:17:43.026581+00:00
-- url     : https://prove2.me/submissions/4d57a492-4138-418f-b493-3c5157f381d4

import Mathlib
import Definitions.hex_d5.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_ContinuousTrESymm
import Definitions.hex_7e.hex_cf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_ContinuousPsiVOf
import Theorems.hex_f6.hex_b1.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_piu_ne
import Theorems.hex_ac.hex_f5.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_piu_tendsto
import Theorems.hex_12.hex_4f.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_psiV_neg_mul
import Theorems.hex_08.hex_fa.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_psiV_nsmul
import Theorems.hex_75.hex_20.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_continuous_psiV_of
import Theorems.hex_b7.hex_86.Thm_PI_VolStabSW_locallyCompact_Fv
import Theorems.hex_ff.hex_7a.Thm_PI_VolStabSW_secondCountable_Fv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.LocJacTyp PI.UnitaryGroupMassFormula.LocJacTyp.Sd
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory NumberField IsDedekindDomain Topology Filter PI.LocJacTyp
open scoped TensorProduct
attribute [local instance] PI.VolStabSW.secondCountable_Fv PI.VolStabSW.locallyCompact_Fv finDim
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
variable (ψ : AddChar (AF F) ℂ)
namespace PI.UnitaryGroupMassFormula.LocJacTyp.Sd
theorem _root_.solution (h : OpenKer v ψ) (r : Fv F v) : ‖psiV F ψ v r‖ = 1 := by
  have hc := continuous_psiV_of v ψ h

  have hbd : ∀ x : Fv F v, ∃ B : ℝ, ∀ n : ℕ, ‖psiV F ψ v x‖ ^ n ≤ B := by
    intro x
    obtain ⟨j, hj⟩ := ((piu_tendsto v).mul_const x).eventually
      ((Valued.isOpen_valuationSubring (Fv F v)).mem_nhds (by simp [zero_mem]) :
        ((v.adicCompletionIntegers F : Set (Fv F v))) ∈ 𝓝 (0 * x)) |>.exists
    set H : Set (Fv F v) := {t | piu v ^ j * t ∈ v.adicCompletionIntegers F}
    have hHc : IsCompact H := by
      have e : H = (fun t => (piu v ^ j)⁻¹ * t) '' (v.adicCompletionIntegers F : Set (Fv F v)) := by
        ext t
        constructor
        · intro ht
          refine ⟨piu v ^ j * t, ht, ?_⟩
          simp [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero j (piu_ne v))]
        · rintro ⟨s, hs, rfl⟩
          simpa [H, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero j (piu_ne v))] using hs
      rw [e]
      exact (PI.AdicCompletionValuation.isCompact_adicCompletionIntegers F v).image (continuous_const.mul continuous_id)
    obtain ⟨B, hB⟩ := hHc.exists_bound_of_continuousOn (hc.norm.continuousOn)
    refine ⟨B, fun n => ?_⟩
    have hn : (n • x) ∈ H := by
      show piu v ^ j * (n • x) ∈ v.adicCompletionIntegers F
      rw [mul_smul_comm]
      exact (v.adicCompletionIntegers F).toAddSubgroup.nsmul_mem hj n
    have h2 := hB _ hn
    rw [psiV_nsmul, norm_norm, norm_pow] at h2
    exact h2
  have hle : ∀ x : Fv F v, ‖psiV F ψ v x‖ ≤ 1 := by
    intro x
    obtain ⟨B, hB⟩ := hbd x
    by_contra hgt
    push Not at hgt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B hgt
    exact absurd (hB n) (not_le.2 hn)
  have h1 := hle r
  have h2 := hle (-r)
  have h3 : ‖psiV F ψ v (-r)‖ * ‖psiV F ψ v r‖ = 1 := by rw [← norm_mul, psiV_neg_mul, norm_one]
  nlinarith [norm_nonneg (psiV F ψ v r), norm_nonneg (psiV F ψ v (-r))]
end PI.UnitaryGroupMassFormula.LocJacTyp.Sd
