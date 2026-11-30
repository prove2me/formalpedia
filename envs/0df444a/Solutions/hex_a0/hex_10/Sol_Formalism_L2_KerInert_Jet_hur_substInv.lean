-- Prove2me | solution 1 for Formalism.L2.KerInert.Jet.hur_substInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:01:00.775285+00:00
-- url     : https://prove2.me/submissions/1f7baa00-b4d1-499f-851c-e91a29245000

import Mathlib
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_3b.hex_21.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementZ
import Definitions.hex_d1.hex_71.Def_Formalism_LocalToGlobal_InertKernelTheory_Adm11OfBeProp
import Definitions.hex_89.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnInParamKProd
import Definitions.hex_44.hex_75.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_WittTeichmullerRoot
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_88.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_DegreeLeOfMemAntidiagonal
import Definitions.hex_4c.hex_7f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HurwitzSubstituteTwoSeries
import Theorems.hex_d7.hex_61.Thm_Formalism_L2_KerInert_Jet_hur_of_closed
import Theorems.hex_20.hex_65.Thm_Formalism_L2_KerInert_Jet_cc_subst
import Theorems.hex_13.hex_7e.Thm_Formalism_L2_KerInert_Jet_int_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Jet
open MvPowerSeries Finset
variable {K : Type*} [Field K] (R : Subring K)
namespace Formalism.L2.KerInert.Jet
theorem _root_.solution {L : PowerSeries K} (hL0 : PowerSeries.constantCoeff L = 0)
    (hL1 : IsUnit (PowerSeries.coeff 1 L))
    (hLd1 : PowerSeries.constantCoeff (PowerSeries.derivative K L) = 1)
    (hLd : ∀ n, PowerSeries.coeff n (PowerSeries.derivative K L) ∈ R) :
    Hur R ((L.substInvOfIsUnit hL1 : PowerSeries K) : MvPowerSeries Unit K) := by
  set E : PowerSeries K := L.substInvOfIsUnit hL1 with hEdef
  have hE0 : PowerSeries.constantCoeff E = 0 := PowerSeries.constantCoeff_substInvOfIsUnit _ _
  have hs : PowerSeries.HasSubst E := PowerSeries.HasSubst.of_constantCoeff_zero' hE0
  have hLE : PowerSeries.subst E L = PowerSeries.X :=
    PowerSeries.subst_substInvOfIsUnit_right (P := L) (hP := hL0) (hP' := hL1)
  set w : PowerSeries K := (PowerSeries.derivative K L)⁻¹ with hw
  have hwi : ∀ n, PowerSeries.coeff n w ∈ R := int_inv R hLd1 hLd
  have hwL : w * PowerSeries.derivative K L = 1 :=
    PowerSeries.inv_mul_cancel _ (by rw [hLd1]; exact one_ne_zero)
  have hone : PowerSeries.subst E (1 : PowerSeries K) = 1 := by
    rw [← PowerSeries.coe_substAlgHom hs, map_one]
  have hdE : PowerSeries.derivative K E = PowerSeries.subst E w := by
    have h1 : PowerSeries.subst E (PowerSeries.derivative K L) * PowerSeries.derivative K E = 1 := by
      have := congrArg (PowerSeries.derivative K) hLE
      rwa [PowerSeries.derivative_subst hs, PowerSeries.derivative_X] at this
    calc PowerSeries.derivative K E
        = (PowerSeries.subst E w * PowerSeries.subst E (PowerSeries.derivative K L)) *
            PowerSeries.derivative K E := by
          rw [← PowerSeries.subst_mul hs, hwL, hone, one_mul]
      _ = PowerSeries.subst E w := by rw [mul_assoc, h1, mul_one]
  let S : Set (MvPowerSeries Unit K) :=
    {F | ∃ h : PowerSeries K, (∀ n, PowerSeries.coeff n h ∈ R) ∧ F = PowerSeries.subst E h}
  have h0 : ∀ F ∈ S, constantCoeff F ∈ R := by
    rintro F ⟨h, hh, rfl⟩
    rw [PowerSeries.subst_def, cc_subst (fun _ => hE0)]
    have := hh 0
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
  have hd : ∀ F ∈ S, ∀ i, pderiv K i F ∈ S := by
    rintro F ⟨h, hh, rfl⟩ i
    refine ⟨PowerSeries.derivative K h * w, fun n => ?_, ?_⟩
    · rw [PowerSeries.coeff_mul]
      refine R.sum_mem fun x _ => R.mul_mem ?_ (hwi _)
      rw [PowerSeries.coeff_derivative]
      exact R.mul_mem (hh _) (R.add_mem (natCast_mem R _) R.one_mem)
    · have e : pderiv K i (PowerSeries.subst E h : MvPowerSeries Unit K) =
          PowerSeries.derivative K (PowerSeries.subst E h) := rfl
      rw [e, PowerSeries.derivative_subst hs, hdE, PowerSeries.subst_mul hs]
  have hX : (E : MvPowerSeries Unit K) ∈ S :=
    ⟨PowerSeries.X, fun n => by
      rw [PowerSeries.coeff_X]
      split_ifs
      · exact R.one_mem
      · exact R.zero_mem, by rw [PowerSeries.subst_X hs]⟩
  exact hur_of_closed R S h0 hd _ hX
end Formalism.L2.KerInert.Jet
