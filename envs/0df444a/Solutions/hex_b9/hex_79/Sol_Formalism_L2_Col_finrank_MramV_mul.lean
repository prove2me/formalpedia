-- Prove2me | solution 1 for Formalism.L2.Col.finrank_MramV_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:57:29.142928+00:00
-- url     : https://prove2.me/submissions/63209f60-7a3d-45ee-9831-5da1922a54cc

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Theorems.hex_e2.hex_17.Thm_Formalism_L2_Col_colDiaFree
import Theorems.hex_0a.hex_c6.Thm_Formalism_L2_Col_card_resU
import Theorems.hex_d0.hex_40.Thm_Formalism_L2_Col_finrank_ColRamV_of_slice
import Theorems.hex_15.hex_d3.Thm_Formalism_L2_Col_finrank_ColV_of_slice
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d1.hex_20.Thm_Formalism_L2_Col_GSD_exists_slice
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
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.BasicNotions
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hbig : 2 * X.f * R.k < Pr.g 0 - 1) (u : Pr.Word) :
    finrank X.K (MramV W Ch u) * (Pr.T u - 1) ^ X.f = finrank X.K (MfV W Ch u) * (Pr.T u - 2) ^ X.f := by
  classical
  obtain ⟨σ⟩ := GSD.exists_slice (hf := colDiaFree W Ch hX hPr hbig u)
  have h1 := finrank_ColRamV_of_slice W Ch hX u 0 σ
  have h2 := finrank_ColV_of_slice W Ch hX u 0 σ
  simp only [card_resU hPr u] at h1 h2
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hPr.vT_card u] at h1 h2
  show finrank X.K (ColRamV W Ch u 0) * _ = finrank X.K (ColV W Ch u 0) * _
  have e : Pr.T u - 1 - 1 = Pr.T u - 2 := by omega
  rw [h1, h2, e]
  ring
end Formalism.L2.Col
