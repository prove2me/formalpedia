-- Prove2me | solution 1 for Formalism.L2.Col.nz_tel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:24:10.119152+00:00
-- url     : https://prove2.me/submissions/db00ed23-ac15-46c2-aea8-e0de2c44b844

import Mathlib
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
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
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.GradedWeylDivisibility
variable (K : Type) [Field K] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (ν : Fin n → ℕ) (hν : Antitone ν) (b : Fin n) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => b ≤ i), (ν i - nuNext ν i) = ν b := by
  obtain ⟨k, hk⟩ : ∃ k, k = n - b.val := ⟨_, rfl⟩
  induction k generalizing b with
  | zero => have := b.2; omega
  | succ k ih =>
    by_cases hb : b.val + 1 < n
    · have hfil : Finset.univ.filter (fun i : Fin n => b ≤ i) =
          insert b (Finset.univ.filter (fun i : Fin n => (⟨b.val + 1, hb⟩ : Fin n) ≤ i)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
        omega
      have hnot : b ∉ Finset.univ.filter (fun i : Fin n => (⟨b.val + 1, hb⟩ : Fin n) ≤ i) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        omega
      rw [hfil, Finset.sum_insert hnot, ih ⟨b.val + 1, hb⟩ (by simp only; omega)]
      have h1 : nuNext ν b = ν ⟨b.val + 1, hb⟩ := by
        unfold nuNext
        rw [dif_pos hb]
      have h2 : ν ⟨b.val + 1, hb⟩ ≤ ν b := hν (by rw [Fin.le_def]; simp)
      rw [h1]
      omega
    · have hfil : Finset.univ.filter (fun i : Fin n => b ≤ i) = {b} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
        have := i.2
        omega
      have h1 : nuNext ν b = 0 := by
        unfold nuNext
        rw [dif_neg hb]
      rw [hfil, Finset.sum_singleton, h1, Nat.sub_zero]
end Formalism.L2.Col
