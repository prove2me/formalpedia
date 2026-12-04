-- Prove2me | solution 1 for Formalism.L2.Col.HPar_inf_fixCol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:39:21.355373+00:00
-- url     : https://prove2.me/submissions/eab83b45-6749-4c2c-b775-0137d83d7951

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_76.hex_59.Thm_Formalism_L2_Col_blockZero_val
import Theorems.hex_aa.hex_14.Thm_Formalism_L2_Col_uniUT_eq_HPar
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
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {κ K : Type} [CommRing κ] [Field K] {n r : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (h : r ≤ n) (bl : List ℕ) {c : ℕ} (hc : c < r) :
    HPar n κ h bl (HU κ r ⊓ fixCol r κ c) = uniUT n κ r bl ⊓ fixCol n κ c := by
  ext M
  rw [Subgroup.mem_inf, uniUT_eq_HPar h bl, mem_HPar, mem_HPar]
  constructor
  · rintro ⟨hM, h1, h2⟩
    refine ⟨⟨hM, h1⟩, fun i j hj => ?_⟩
    by_cases hi : i.val < r
    · have := h2 ⟨i.val, hi⟩ ⟨j.val, by omega⟩ hj
      rw [blockZero_val] at this
      have e : restr h (M : Matrix (Fin n) (Fin n) κ) ⟨i.val, hi⟩ ⟨j.val, by omega⟩ = (M : Matrix (Fin n) (Fin n) κ) i j := rfl
      rw [e] at this
      rw [this]
      simp only [Matrix.one_apply, Fin.ext_iff]
    · have h0 : (M : Matrix (Fin n) (Fin n) κ) i j = 0 := by
        apply hM
        show coarse r bl j.val < coarse r bl i.val
        rw [coarse_of_lt (by omega), coarse_of_le (Nat.not_lt.mp hi)]
        omega
      rw [h0, Matrix.one_apply_ne]
      intro e
      rw [e] at hi
      omega
  · rintro ⟨⟨hM, h1⟩, h2⟩
    refine ⟨hM, h1, fun i j hj => ?_⟩
    rw [blockZero_val]
    have := h2 (Fin.castLE h i) (Fin.castLE h j) hj
    show (M : Matrix (Fin n) (Fin n) κ) (Fin.castLE h i) (Fin.castLE h j) = _
    rw [this]
    simp only [Matrix.one_apply, Fin.ext_iff, Fin.val_castLE]
end Formalism.L2.Col
