-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.UpFBr.precomplete_RR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:27:06.981717+00:00
-- url     : https://prove2.me/submissions/660c8602-e043-427b-aebf-460cad68ffc6

import Definitions.hex_ef.hex_c2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrR
import Definitions.hex_30.hex_38.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrRP
import Theorems.hex_65.hex_2f.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_mem_pow_iff
import Theorems.hex_bc.hex_94.Thm_Formalism_BaseCaseIdentities_HasWt_add
import Theorems.hex_67.hex_28.Thm_Formalism_BaseCaseIdentities_HasWt_neg
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_ca.hex_49.Thm_Formalism_BaseCaseIdentities_OrdGE_neg
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_56.hex_d1.Thm_Formalism_L2_FormalSeriesBounds_InL_add
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add
import Theorems.hex_ba.hex_0e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_neg
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_86.hex_db.Thm_ReciprocityTheory_PGsh_Up_MulStable_add
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.UpFBr
open ValuationFitting
variable {C : Type} [Field C] (V : VF C)
variable {V}
variable (V)
variable {V}
variable (V)
variable {V}
namespace Formalism.L2.FormalSeriesBounds.UpFBr
theorem _root_.solution
    (hc : ∀ s : ℕ → C, (∀ n : ℕ, V.Ge n (s (n + 1) - s n)) → ∃ x, ∀ n : ℕ, V.Ge n (x - s n)) :
    IsPrecomplete (Ideal.span {((V.l : ℕ) : V.RR)}) V.RR where
  prec' := by
    intro f hf
    obtain ⟨x, hx⟩ := hc (fun n => (f n : C)) (fun n => by
      have h1 := hf (Nat.le_succ n)
      rw [SModEq.sub_mem, mem_pow_iff] at h1
      have h2 := h1.neg
      have e : -(((f n - f (n + 1) : V.RR)) : C) = (f (n + 1) : C) - (f n : C) := by
        push_cast
        ring
      rw [e] at h2
      exact h2)
    have hx0 : V.Ge 0 x := by
      have h1 : V.Ge 0 (x - (f 0 : C)) := by simpa using hx 0
      have h2 : V.Ge 0 ((f 0 : V.RR) : C) := (f 0).2
      have := h1.add h2
      simpa using this
    refine ⟨⟨x, hx0⟩, fun n => ?_⟩
    rw [SModEq.sub_mem, mem_pow_iff]
    have h2 := (hx n).neg
    have e : -(x - (f n : C)) = (((f n - (⟨x, hx0⟩ : V.RR) : V.RR)) : C) := by
      push_cast
      ring
    rw [e] at h2
    exact h2
end Formalism.L2.FormalSeriesBounds.UpFBr
