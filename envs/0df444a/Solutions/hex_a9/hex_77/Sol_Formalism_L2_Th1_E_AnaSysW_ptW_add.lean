-- Prove2me | solution 1 for Formalism.L2.Th1.E.AnaSysW.ptW_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:34:20.059074+00:00
-- url     : https://prove2.me/submissions/af891557-7276-4863-a056-888749895b8b

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_11.hex_27.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftPtsInt
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Theorems.hex_af.hex_7c.Thm_Formalism_L2_Th1_E_AnaSysW_ptW_mem
import Theorems.hex_82.hex_21.Thm_Formalism_L2_Th1_E_AnaSysW_ptW_add_lattice
import Theorems.hex_30.hex_50.Thm_Formalism_L2_Th1_E_AnaSysW_ptW_neg
import Theorems.hex_e8.hex_61.Thm_Formalism_L2_Th1_E_AnaSysW_ptW_add_generic
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_b3.hex_23.Thm_Formalism_L2_Th1_E_AddThm_exists_finite_part_one_idele_split_congruence_quotient
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.E.AnaSysW
open Formalism.L2.Th1
variable (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l]) (W : WeierstrassCurve ℂ_[l])
variable {l ι W}
variable (l ι W)
variable {l L ι W}
variable (l L ι W)
variable {l L ι W}
variable (l L ι W)
variable {l L ι W}
variable [DecidableEq ℂ_[l]]
namespace Formalism.L2.Th1.E.AnaSysW
theorem _root_.solution (hU : Unif l L ι W) (s t : ℂ) :
    ptW l L ι W (s + t) = ptW l L ι W s + ptW l L ι W t := by
  by_cases hs : s ∈ L.lattice
  · rw [add_comm s t, ptW_add_lattice hU t s hs, ptW_mem l L ι W s hs, zero_add]
  by_cases ht : t ∈ L.lattice
  · rw [ptW_add_lattice hU s t ht, ptW_mem l L ι W t ht, add_zero]
  by_cases hp : s + t ∈ L.lattice
  · have h : ptW l L ι W t = -ptW l L ι W s := by
      rw [← ptW_neg hU, ← ptW_add_lattice hU (-s) (s + t) hp]
      congr 1
      ring
    rw [ptW_mem l L ι W _ hp, h, add_neg_cancel]
  by_cases hm : s - t ∈ L.lattice
  · have h1 : ptW l L ι W s = ptW l L ι W t := by
      rw [← ptW_add_lattice hU t (s - t) hm]
      congr 1
      ring
    have h2 : ptW l L ι W (s + t) = ptW l L ι W (t + t) := by
      rw [← ptW_add_lattice hU (t + t) (s - t) hm]
      congr 1
      ring
    have htt : t + t ∉ L.lattice := fun h => hp (by
      have := L.lattice.add_mem h hm
      convert this using 1
      ring)
    obtain ⟨u, hu2, hup, hum⟩ := AddThm.exists_finite_part_one_idele_split_congruence_quotient L t
    have hu : u ∉ L.lattice := fun h => hu2 (by
      rw [two_mul]
      exact L.lattice.add_mem h h)
    have hu' : -u ∉ L.lattice := fun h => hu (by simpa using L.lattice.neg_mem h)
    have a1 : ptW l L ι W ((t + u) + (t - u)) = ptW l L ι W (t + u) + ptW l L ι W (t - u) :=
      ptW_add_generic hU _ _ hup hum (by convert htt using 2; ring) (by convert hu2 using 2; ring)
    have a2 : ptW l L ι W (t + u) = ptW l L ι W t + ptW l L ι W u :=
      ptW_add_generic hU _ _ ht hu hup hum
    have a3 : ptW l L ι W (t + -u) = ptW l L ι W t + ptW l L ι W (-u) :=
      ptW_add_generic hU _ _ ht hu' (by rwa [← sub_eq_add_neg]) (by rwa [sub_neg_eq_add])
    rw [h2, h1]
    have e : t + t = (t + u) + (t - u) := by ring
    rw [e, a1, a2, sub_eq_add_neg, a3, ptW_neg hU]
    abel
  exact ptW_add_generic hU s t hs ht hp hm
end Formalism.L2.Th1.E.AnaSysW
