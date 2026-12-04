-- Prove2me | solution 1 for Formalism.L2.KerInert.AlgP.rec1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:44:51.660595+00:00
-- url     : https://prove2.me/submissions/3d26f9ee-470a-4a21-8017-eacb3f7afcb3

import Definitions.hex_48.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_KerTransAll
import Definitions.hex_4b.hex_26.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgTrans
import Definitions.hex_b4.hex_e8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SigmaAlg
import Definitions.hex_e5.hex_4e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_SigmaLogDeriv2
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_10.hex_93.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_IsogenyFormulaInstance
import Definitions.hex_e6.hex_38.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_Th0TranslateProduct
import Definitions.hex_62.hex_14.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_Taylor
import Definitions.hex_d2.hex_3c.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_PDeriv
import Definitions.hex_e8.hex_a0.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_BaseChangeCompatible
import Definitions.hex_ad.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaloisTorsionConjugacy_TorsValsFinite
import Definitions.hex_e9.hex_79.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKlein
import Theorems.hex_7b.hex_62.Thm_Formalism_L2_KerInert_AlgP_mem_of_mul_mem
import Theorems.hex_cf.hex_03.Thm_Formalism_L2_KerInert_AlgP_succ_mem
import Theorems.hex_c0.hex_c1.Thm_Formalism_L2_KerInert_AlgP_succ_ne
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open scoped ComplexConjugate Topology
open Formalism.L2.KerInert.AlgP
variable (M : IntermediateField ℚ ℂ)
namespace Formalism.L2.KerInert.AlgP
theorem _root_.solution (P V : PowerSeries ℂ) (h : PowerSeries.derivative ℂ P = V * P)
    (hV : ∀ k, PowerSeries.coeff k V ∈ M) (h0 : PowerSeries.coeff 0 P ∈ M) : ∀ n, PowerSeries.coeff n P ∈ M := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact h0
    | succ m =>
      have e := congrArg (PowerSeries.coeff m) h
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at e
      refine mem_of_mul_mem M (succ_mem M m) (succ_ne m) ?_
      rw [e]
      refine sum_mem fun p hp => mul_mem (hV _) (ih _ ?_)
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      omega
end Formalism.L2.KerInert.AlgP
