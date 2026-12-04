-- Prove2me | solution 1 for Formalism.L2.KerInert.AlgP.taylor_mem_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:20:03.079234+00:00
-- url     : https://prove2.me/submissions/db3af288-f207-4c79-a79d-a4ba00622653

import Mathlib
import Definitions.hex_0c.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlg
import Definitions.hex_48.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_KerTransAll
import Definitions.hex_d9.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_GoodModelLattice
import Definitions.hex_e8.hex_a0.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_BaseChangeCompatible
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_77.hex_e4.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_GeneralIntegrality
import Definitions.hex_58.hex_71.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsIntegralOfMemQbar
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_a3.hex_41.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMM
import Definitions.hex_5d.hex_5e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntStd
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
import Theorems.hex_08.hex_95.Thm_Formalism_L2_KerInert_AlgP_taylor_eq_rat_mul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_83.hex_d1.Thm_Formalism_L2_Th1_E_AnaSys_prod_mem
import Theorems.hex_f5.hex_cf.Thm_Formalism_L2_Th1_F_EndoZ_T_prod
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open Formalism.L2.Th1.H (taylorMv tens4)
open Formalism.L2.KerInert.AlgP
variable (D : D7) (N N' : ℕ)
namespace Formalism.L2.KerInert.AlgP
theorem _root_.solution (G : Formalism.MainNotions.TaylorLogMetric.VC D N N' → ℂ) (hG : AnalyticOnNhd ℂ (G ∘ (unc D N N').symm) Set.univ)
    (M : IntermediateField ℚ ℂ) (hM : CoefInMv (G ∘ (unc D N N').symm) M) (α : Formalism.MainNotions.TaylorLogMetric.Mono D N N') :
    Formalism.MainNotions.TaylorLogMetric.taylor D G α ∈ M := by
  obtain ⟨r, hr, h⟩ := taylor_eq_rat_mul D N N' G hG α
  have h0 : (α.prod fun _ n => (n.factorial : ℂ)) ≠ 0 := by
    rw [Finsupp.prod]
    exact Finset.prod_ne_zero_iff.2 fun _ _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have e : Formalism.MainNotions.TaylorLogMetric.taylor D G α = MvPowerSeries.coeff α (taylorMv (G ∘ (unc D N N').symm)) /
      ((r : ℂ) * (α.prod fun _ n => (n.factorial : ℂ))) := by
    rw [h]
    field_simp
  rw [e]
  refine div_mem (hM α) (mul_mem ?_ ?_)
  · exact_mod_cast (algebraMap ℚ M r).2
  · rw [Finsupp.prod]
    refine prod_mem fun i _ => ?_
    exact_mod_cast (algebraMap ℚ M ((α i).factorial : ℚ)).2
end Formalism.L2.KerInert.AlgP
