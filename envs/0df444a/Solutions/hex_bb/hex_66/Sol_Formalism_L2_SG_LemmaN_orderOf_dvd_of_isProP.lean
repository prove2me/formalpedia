-- Prove2me | solution 1 for Formalism.L2.SG.LemmaN.orderOf_dvd_of_isProP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T06:59:16.474722+00:00
-- url     : https://prove2.me/submissions/93a21baa-d878-408a-b3d9-632c28351e66

import Mathlib
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_e2.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_LemmaN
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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LemmaN
open NumberField IsDedekindDomain Ideal
namespace Formalism.L2.SG.LemmaN
theorem _root_.solution {p : ℕ} {Q : Type} [Group Q] [TopologicalSpace Q]
    (hQ : IsProP p Q) {y : Q} (hy : IsOfFinOrder y) : ∃ k : ℕ, orderOf y ∣ p ^ k := by
  obtain ⟨htg, ht2, hc, htd, hidx⟩ := hQ
  classical
  let S : Finset Q := ((Finset.range (orderOf y)).image (fun k => y ^ k)).filter (· ≠ 1)
  have hUo : IsOpen ((S : Set Q)ᶜ) := (S.finite_toSet.isClosed).isOpen_compl
  have h1U : (1 : Q) ∈ ((S : Set Q)ᶜ) := by simp [S]
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hUo h1U
  obtain ⟨k, hk⟩ := hidx H
  refine ⟨k, ?_⟩
  let Hs : Subgroup Q := (H.toOpenSubgroup : Subgroup Q)
  have : Hs.Normal := H.isNormal'
  have hdvd : orderOf (QuotientGroup.mk' Hs y) ∣ p ^ k := by
    rw [← hk, Subgroup.index]
    exact orderOf_dvd_natCard _
  refine dvd_trans (orderOf_dvd_of_pow_eq_one ?_) hdvd
  have hm : QuotientGroup.mk' Hs y ^ orderOf (QuotientGroup.mk' Hs y) = 1 := pow_orderOf_eq_one _
  rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hm
  set m := orderOf (QuotientGroup.mk' Hs y)
  rw [← pow_mod_orderOf] at hm ⊢
  by_contra hne
  have hmem : y ^ (m % orderOf y) ∈ (S : Set Q) := by
    simp only [S, Finset.coe_filter, Finset.mem_image, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨⟨m % orderOf y, Nat.mod_lt _ hy.orderOf_pos, rfl⟩, hne⟩
  exact hH hm hmem
end Formalism.L2.SG.LemmaN
