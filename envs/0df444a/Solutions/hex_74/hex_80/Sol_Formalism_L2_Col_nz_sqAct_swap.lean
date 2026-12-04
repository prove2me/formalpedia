-- Prove2me | solution 1 for Formalism.L2.Col.nz_sqAct_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:48:01.1678+00:00
-- url     : https://prove2.me/submissions/913383d8-fd2b-4fb9-8aa2-7f50f12ea62d

import Mathlib
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Theorems.hex_2b.hex_d4.Thm_Formalism_L2_Col_nz_hw_swap
import Theorems.hex_da.hex_17.Thm_Formalism_L2_Col_nz_det_pM
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_81.hex_fd.Thm_Formalism_L2_Col_permGL_val
import Theorems.hex_9d.hex_73.Thm_Formalism_L2_DIV_natW_antitone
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
theorem _root_.solution (lam : DomWeight n) {a b : Fin n} (hab : a < b) (h : lam.w a = lam.w b) :
    sqAct K n lam (permGL K (Equiv.swap a b)) (extremal K n lam) = ((-1 : K) ^ lam.w b) • extremal K n lam := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) b.2
  have hge : ∀ x : Fin n, lam.detShift ≤ lam.w x := by
    intro x
    unfold DomWeight.detShift
    rw [dif_pos hn]
    exact lam.anti (by rw [Fin.le_def]; have := x.2; simp only; omega)
  have hnat : ∀ x : Fin n, ((lam.natW x : ℕ) : ℤ) = lam.w x - lam.detShift := by
    intro x
    unfold DomWeight.natW
    rw [Int.toNat_of_nonneg (by have := hge x; omega)]
  have hab' : lam.natW a = lam.natW b := by
    have := hnat a
    have := hnat b
    omega
  unfold sqAct extremal
  rw [permGL_val, nz_hw_swap K lam.natW (natW_antitone lam) hab hab']
  have hdet : detPow K n (permGL K (Equiv.swap a b)) lam.detShift = (-1 : K) ^ lam.detShift := by
    unfold detPow
    rw [Units.val_zpow_eq_zpow_val]
    congr 1
    show ((permGL K (Equiv.swap a b) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det = -1
    rw [permGL_val, nz_det_pM, Equiv.Perm.sign_swap (ne_of_lt hab)]
    simp
  rw [hdet]
  have hw : lam.w b = lam.detShift + ((lam.natW b : ℕ) : ℤ) := by rw [hnat b]; ring
  rw [hw, zpow_add₀ (by norm_num : (-1 : K) ≠ 0), zpow_natCast, mul_smul]
  congr 1
  rw [smul_eq_C_mul, map_pow, map_neg, C_1]
end Formalism.L2.Col
