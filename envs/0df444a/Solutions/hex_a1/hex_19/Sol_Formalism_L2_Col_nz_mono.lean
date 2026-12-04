-- Prove2me | solution 1 for Formalism.L2.Col.nz_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:35:40.911147+00:00
-- url     : https://prove2.me/submissions/3982ecbe-81f5-4861-b8e6-f1647228fb7a

import Mathlib
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_6a.hex_58.Def_Formalism_LocalToGlobal_Columns_RowFormsNZa
import Theorems.hex_0e.hex_be.Thm_Formalism_L2_Col_nz_two_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Col
theorem _root_.solution (hconj : ∀ (φ : E →+* ℂ) (x : E), φ (star x) = starRingEnd ℂ (φ x)) {ι : Type} [Fintype ι]
    (x : ι → 𝓞 E) (h : ∑ i, star ((x i : 𝓞 E) : E) * ((x i : 𝓞 E) : E) = 1) :
    ∃ i, star ((x i : 𝓞 E) : E) * ((x i : 𝓞 E) : E) = 1 ∧ ∀ j, j ≠ i → x j = 0 := by
  classical
  have hex : ∃ i, x i ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [Finset.sum_eq_zero (fun i _ => by rw [hc i]; simp)] at h
    exact zero_ne_one h
  obtain ⟨i, hi⟩ := hex
  have hz : ∀ j, j ≠ i → x j = 0 := fun j hj => nz_two_zero hconj x h (Ne.symm hj) hi
  refine ⟨i, ?_, hz⟩
  rw [← h]
  symm
  apply Finset.sum_eq_single i
  · intro j _ hj
    rw [hz j hj]
    simp
  · intro hn
    exact absurd (Finset.mem_univ i) hn
end Formalism.L2.Col
