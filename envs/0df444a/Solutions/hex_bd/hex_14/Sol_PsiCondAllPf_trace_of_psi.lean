-- Prove2me | solution 1 for PsiCondAllPf.trace_of_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:48:09.543601+00:00
-- url     : https://prove2.me/submissions/232d2d26-1cb0-4b50-ac4a-22f50dbccc1a

import Mathlib
import Definitions.hex_e7.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedLoc
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_d2.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_EmbeddingTraceSumAlt_NormUnitsOfCalculation
import Definitions.hex_67.hex_d0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PsiCondAll
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a6.hex_4f.Thm_PI_ScPsiExists_UnitaryGroupMassFormula_psiEinf_eq
import Theorems.hex_db.hex_fe.Thm_PI_ScPsiExists_UnitaryGroupMassFormula_sHom_coe
import Theorems.hex_d5.hex_c7.Thm_PI_ScPsiExists_UnitaryGroupMassFormula_sum_embedding_eq_trace
import Theorems.hex_e4.hex_58.Thm_PI_ScPsiExists_UnitaryGroupMassFormula_tau_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct nonZeroDivisors
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Formalism.MainNotions.S
open PsiCondAllPf
variable (I : AutInst)
namespace PsiCondAllPf
theorem _root_.solution (x : I.E) (h : Formalism.L2.SG.HidaSetting.psiEinf I x = 1) :
    ∃ n : ℤ, Algebra.trace ℚ I.F (PI.ScPsiExists.UnitaryGroupMassFormula.tau I.cm.fixed x) = n := by
  have := I.cm.totReal
  have h' : PI.ScPsiExists.psiEinf I x = 1 := h
  rw [PI.ScPsiExists.UnitaryGroupMassFormula.psiEinf_eq] at h'
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h'
  refine ⟨n, ?_⟩
  have h2 : ∀ v : InfinitePlace I.F,
      I.φ v x + star (I.φ v x) = v.embedding (PI.ScPsiExists.UnitaryGroupMassFormula.tau I.cm.fixed x) := by
    intro v
    rw [← I.φ_over, PI.ScPsiExists.UnitaryGroupMassFormula.tau_apply, map_add, I.cm.cmUnram.2.1 (I.φ v) x]
    rfl
  have h3 : ((PI.ScPsiExists.UnitaryGroupMassFormula.sHom I x : ℝ) : ℂ) =
      algebraMap ℚ ℂ (Algebra.trace ℚ I.F (PI.ScPsiExists.UnitaryGroupMassFormula.tau I.cm.fixed x)) := by
    rw [PI.ScPsiExists.UnitaryGroupMassFormula.sHom_coe, Finset.sum_congr rfl (fun v _ => h2 v),
      PI.ScPsiExists.UnitaryGroupMassFormula.sum_embedding_eq_trace]
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero
  have h4 : ((PI.ScPsiExists.UnitaryGroupMassFormula.sHom I x : ℝ) : ℂ) = (n : ℂ) := by
    apply mul_left_cancel₀ hpi
    rw [hn]; ring
  rw [h3, show (n : ℂ) = algebraMap ℚ ℂ (n : ℚ) by rw [map_intCast]] at h4
  exact (algebraMap ℚ ℂ).injective h4
end PsiCondAllPf
