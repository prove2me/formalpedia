-- Prove2me | solution 1 for Formalism.L2.Th1.E.AnaSysW.ptW_add_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:22:29.891583+00:00
-- url     : https://prove2.me/submissions/cf5c3f00-3b59-4776-8783-4caabaeda013

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_11.hex_27.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftPtsInt
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Theorems.hex_a1.hex_a4.Thm_Formalism_L2_Th1_E_AnaSysW_ptW_notMem
import Theorems.hex_af.hex_7c.Thm_Formalism_L2_Th1_E_AnaSysW_ptW_mem
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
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
namespace Formalism.L2.Th1.E.AnaSysW
theorem _root_.solution (hU : Unif l L ι W) (t ω : ℂ) (hω : ω ∈ L.lattice) :
    ptW l L ι W (t + ω) = ptW l L ι W t := by
  by_cases ht : t ∈ L.lattice
  · have h' : t + ω ∈ L.lattice := add_mem ht hω
    rw [ptW_mem (l := l) (L := L) (ι := ι) (W := W) _ h', ptW_mem (l := l) (L := L) (ι := ι) (W := W) _ ht]
  · have h' : t + ω ∉ L.lattice := fun h => ht (by simpa using sub_mem h hω)
    have e1 : L.weierstrassP (t + ω) = L.weierstrassP t := by
      first
      | exact L.weierstrassP_add_coe t ⟨ω, hω⟩
      | exact L.weierstrassP_add_coe ⟨ω, hω⟩ t
      | simpa using L.weierstrassP_add_coe t ⟨ω, hω⟩
    have e2 : L.derivWeierstrassP (t + ω) = L.derivWeierstrassP t := by
      first
      | exact L.derivWeierstrassP_add_coe t ⟨ω, hω⟩
      | exact L.derivWeierstrassP_add_coe ⟨ω, hω⟩ t
      | simpa using L.derivWeierstrassP_add_coe t ⟨ω, hω⟩
    rw [ptW_notMem hU _ h', ptW_notMem hU _ ht, WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨by simp only [xc, e1], by simp only [yc, e1, e2]⟩
end Formalism.L2.Th1.E.AnaSysW
