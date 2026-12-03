-- Prove2me | solution 1 for Formalism.L2.Col.anti_sub_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:31:25.736233+00:00
-- url     : https://prove2.me/submissions/edd410f8-bd8c-4991-b3f6-f38777a4aeb9

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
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
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
namespace Formalism.L2.Col
theorem _root_.solution {N : ℕ} (x : ℕ → ℚ) (h : ∀ n, n + 1 < N → x (n + 1) + 1 ≤ x n) :
    Antitone (fun i : Fin N => x i.1 - rhoVec N i) := by
  have key : ∀ d n : ℕ, n + d < N → x (n + d) + ((n + d : ℕ) : ℚ) ≤ x n + (n : ℚ) := by
    intro d
    induction d with
    | zero => intro n _; simp
    | succ d ih =>
      intro n hn
      have h1 := h (n + d) (by omega)
      have h2 := ih n (by omega)
      rw [show n + (d + 1) = n + d + 1 by omega]
      push_cast at h2 ⊢
      linarith
  intro i j hij
  have hle : i.1 ≤ j.1 := hij
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  have hj := j.2
  have hk := key d i.1 (by omega)
  rw [← hd] at hk
  simp only [rhoVec]
  linarith
end Formalism.L2.Col
