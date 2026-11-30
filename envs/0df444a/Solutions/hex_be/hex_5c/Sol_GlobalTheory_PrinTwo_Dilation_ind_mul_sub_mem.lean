-- Prove2me | solution 1 for GlobalTheory.PrinTwo.Dilation.ind_mul_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:46:55.706323+00:00
-- url     : https://prove2.me/submissions/04d05a94-dcab-4979-ae4b-cfd0a8ce6850

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_f2.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DilationDifferenceMemSpan
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_PrinTwo_Dilation_ind_mul_sub_mem_of_le
import Theorems.hex_c9.hex_97.Thm_GlobalTheory_PrinTwo_Dilation_nabs_inv
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_PrinTwo_bchar_one
import Theorems.hex_20.hex_34.Thm_GlobalTheory_PrinTwo_coordL_apply
import Theorems.hex_a8.hex_07.Thm_GlobalTheory_PrinTwo_evL_apply
import Theorems.hex_0a.hex_ac.Thm_GlobalTheory_PrinTwo_val_bor
import Theorems.hex_80.hex_73.Thm_GlobalTheory_PrinTwo_val_nL
import Theorems.hex_60.hex_9b.Thm_GlobalTheory_PrinTwo_val_nU
import Theorems.hex_56.hex_f5.Thm_GlobalTheory_PrinTwo_val_tD
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_PrinTwo_val_wE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PrinTwo.bchar_one
attribute [local simp] GlobalTheory.PrinTwo.coordL_apply
attribute [local simp] GlobalTheory.PrinTwo.evL_apply
attribute [local simp] GlobalTheory.PrinTwo.val_bor
attribute [local simp] GlobalTheory.PrinTwo.val_nL
attribute [local simp] GlobalTheory.PrinTwo.val_nU
attribute [local simp] GlobalTheory.PrinTwo.val_tD
attribute [local simp] GlobalTheory.PrinTwo.val_wE



set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.Dilation
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.PrinTwo.Dilation
theorem _root_.solution (b t : kˣ) : ind (b * t) - ((nabs k b : ℝ) : ℂ) • ind t ∈ elemSpan k := by
  rcases le_total (valuation k (b : k)) 1 with hb | hb
  · exact ind_mul_sub_mem_of_le hb t
  · have hb' : valuation k ((b⁻¹ : kˣ) : k) ≤ 1 := by
      rw [Units.val_inv_eq_inv_val, map_inv₀]; exact inv_le_one_of_one_le₀ hb
    have h := ind_mul_sub_mem_of_le hb' (b * t)
    rw [inv_mul_cancel_left] at h
    have hne : ((nabs k b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (nabs_pos' k b).ne'
    have : ind (b * t) - ((nabs k b : ℝ) : ℂ) • ind t =
        (-((nabs k b : ℝ) : ℂ)) • (ind t - ((nabs k b⁻¹ : ℝ) : ℂ) • ind (b * t)) := by
      rw [nabs_inv]
      funext x
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
      ring
    rw [this]
    exact Submodule.smul_mem _ _ h
end GlobalTheory.PrinTwo.Dilation
