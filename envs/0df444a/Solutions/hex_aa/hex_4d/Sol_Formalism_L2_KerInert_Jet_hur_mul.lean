-- Prove2me | solution 1 for Formalism.L2.KerInert.Jet.hur_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:49:55.482143+00:00
-- url     : https://prove2.me/submissions/29fcb1b4-fd7b-4adb-b19e-559bff41913f

import Mathlib
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_3b.hex_21.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementZ
import Definitions.hex_d1.hex_71.Def_Formalism_LocalToGlobal_InertKernelTheory_Adm11OfBeProp
import Definitions.hex_89.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnInParamKProd
import Definitions.hex_44.hex_75.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_WittTeichmullerRoot
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_88.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_DegreeLeOfMemAntidiagonal
import Definitions.hex_4c.hex_7f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HurwitzSubstituteTwoSeries
import Theorems.hex_cc.hex_62.Thm_Formalism_L2_KerInert_Jet_fc_of_subset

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
variable {K : Type*} [Field K] {σ : Type*}
variable (R : Subring K)
namespace Formalism.L2.KerInert.Jet
theorem _root_.solution [DecidableEq σ] {f g : MvPowerSeries σ K} (hf : Hur R f) (hg : Hur R g) : Hur R (f * g) := by
  intro n
  rw [MvPowerSeries.coeff_mul, Finset.mul_sum]
  refine R.sum_mem (fun p hp => ?_)
  have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have h1 : p.1.support ⊆ n.support := by
    intro x hx
    rw [Finsupp.mem_support_iff] at hx ⊢
    rw [← hp', Finsupp.add_apply]
    omega
  have h2 : p.2.support ⊆ n.support := by
    intro x hx
    rw [Finsupp.mem_support_iff] at hx ⊢
    rw [← hp', Finsupp.add_apply]
    omega
  have key : (fc n : K) = (∏ x ∈ n.support, (((n x).choose (p.2 x) : ℕ) : K)) * fc p.1 * fc p.2 := by
    rw [fc_of_subset (Finset.Subset.refl _), fc_of_subset h1, fc_of_subset h2, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun x _ => ?_)
    rw [← hp', Finsupp.add_apply]
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.add_choose_mul_factorial_mul_factorial]
  rw [key, show (∏ x ∈ n.support, (((n x).choose (p.2 x) : ℕ) : K)) * fc p.1 * fc p.2 *
      (coeff p.1 f * coeff p.2 g) =
      (∏ x ∈ n.support, (((n x).choose (p.2 x) : ℕ) : K)) * ((fc p.1 * coeff p.1 f) * (fc p.2 * coeff p.2 g)) by ring]
  exact R.mul_mem (prod_mem (fun x _ => natCast_mem R _)) (R.mul_mem (hf _) (hg _))
end Formalism.L2.KerInert.Jet
