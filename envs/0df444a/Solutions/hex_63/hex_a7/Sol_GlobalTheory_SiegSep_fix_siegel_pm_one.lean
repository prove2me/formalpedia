-- Prove2me | solution 1 for GlobalTheory.SiegSep.fix_siegel_pm_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:59:54.508552+00:00
-- url     : https://prove2.me/submissions/68b3a6e5-6097-4af7-a177-701aec1553e3

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVectorStatement
import Definitions.hex_ce.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficientsStatement
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
import Definitions.hex_bd.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitIndexAddIntVector
import Definitions.hex_23.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdmissibleOfSl2Action
import Definitions.hex_f4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelInvarianceImpliesCongruence
import Theorems.hex_9d.hex_fe.Thm_GlobalTheory_SiegSep_isAdmissibleSmoothingFactor_of_int_index
import Theorems.hex_c8.hex_ed.Thm_GlobalTheory_SiegSep_siegel_eq_imp
import Theorems.hex_1c.hex_d2.Thm_GlobalTheory_SiegSep_act_int
import Theorems.hex_26.hex_22.Thm_GlobalTheory_SiegSep_prim_act
import Theorems.hex_10.hex_be.Thm_GlobalTheory_T_siegelUnitInTower_sl_action_rowVector


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.SiegSep
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.SiegQ
namespace GlobalTheory.SiegSep
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : GlobalTheory.KZ.Tower Ω ε), ∀ (M c : ℕ) (γ : SL(2, ℤ)), 0 < M → 1 < c → Nat.Coprime c 6 → c ≡ 1 [MOD M] → (∀ a b : ℤ, ¬ ((M : ℤ) ∣ a ∧ (M : ℤ) ∣ b) → X.sl (ofSL γ) (siegel X c ![(a : ℚ) / M, (b : ℚ) / M]) = siegel X c ![(a : ℚ) / M, (b : ℚ) / M]) → γ ∈ CongruenceSubgroup.Gamma M ∨ -γ ∈ CongruenceSubgroup.Gamma M := by
  intro Ω _ _ _ ε X M c γ hM hc h6 hcM H
  rcases Nat.lt_or_ge M 2 with hM1 | hM2
  · left
    obtain rfl : M = 1 := by omega
    rw [CongruenceSubgroup.Gamma_one_top]; trivial
  have hfix : ∀ a b : ℤ, ¬ ((M : ℤ) ∣ a ∧ (M : ℤ) ∣ b) →
      siegel X c ![((a * en γ 0 0 + b * en γ 1 0 : ℤ) : ℚ) / M, ((a * en γ 0 1 + b * en γ 1 1 : ℤ) : ℚ) / M] =
      siegel X c ![(a : ℚ) / M, (b : ℚ) / M] := fun a b hab => by
    rw [← act_int, ← GlobalTheory.T.siegelUnitInTower_sl_action_rowVector Ω ε X c _ γ (isAdmissibleSmoothingFactor_of_int_index hM hc h6 hcM hab)]; exact H a b hab
  have hM1' : ¬ ((M : ℤ) ∣ 1) := by
    intro h; have := Int.le_of_dvd one_pos h; omega
  have p01 : ¬ ((M : ℤ) ∣ 0 ∧ (M : ℤ) ∣ 1) := fun h => hM1' h.2
  have p10 : ¬ ((M : ℤ) ∣ 1 ∧ (M : ℤ) ∣ 0) := fun h => hM1' h.1
  have hr := siegel_eq_imp ε X hM hc h6 hcM (prim_act p01 γ) p01 (hfix 0 1 p01)
  have hp := siegel_eq_imp ε X hM hc h6 hcM (prim_act p10 γ) p10 (hfix 1 0 p10)
  have hS := congrArg (X.sl (ofSL ModularGroup.S)) (hfix 1 0 p10)
  rw [GlobalTheory.T.siegelUnitInTower_sl_action_rowVector Ω ε X c _ _ (isAdmissibleSmoothingFactor_of_int_index hM hc h6 hcM (prim_act p10 γ)),
    GlobalTheory.T.siegelUnitInTower_sl_action_rowVector Ω ε X c _ _ (isAdmissibleSmoothingFactor_of_int_index hM hc h6 hcM p10), act_int, act_int] at hS
  have hq := siegel_eq_imp ε X hM hc h6 hcM (prim_act (prim_act p10 γ) ModularGroup.S) (prim_act p10 ModularGroup.S) hS
  have hd : en γ 0 0 * en γ 1 1 - en γ 0 1 * en γ 1 0 = 1 := by
    have := γ.det_coe; rw [Matrix.det_fin_two] at this; simpa [en] using this
  simp [en, ModularGroup.S] at hr hp hq
  simp only [en] at hd
  have hMpos : (0 : ℤ) < M := by exact_mod_cast hM
  have hr' : (M : ℤ) ∣ γ 1 0 := hr.resolve_right fun h => (Int.emod_lt_of_pos _ hMpos).ne h
  have hq' : (M : ℤ) ∣ γ 0 1 := hq.resolve_right fun h => (Int.emod_lt_of_pos _ hMpos).ne h
  have h1 : (1 : ℤ) % M = 1 := Int.emod_eq_of_lt (by norm_num) (by omega)
  rw [h1] at hp
  have z10 : ((γ 1 0 : ℤ) : ZMod M) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hr'
  have z01 : ((γ 0 1 : ℤ) : ZMod M) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hq'
  have hdZ : ((γ 0 0 : ℤ) : ZMod M) * ((γ 1 1 : ℤ) : ZMod M) = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod M) hd
    push_cast at this
    rw [z10, mul_zero, sub_zero] at this
    exact this
  rcases hp with hp | hp
  · left
    have e00 : ((γ 0 0 : ℤ) : ZMod M) = 1 := by
      have := (ZMod.intCast_eq_intCast_iff' (γ 0 0) 1 M).2 (by rw [hp, h1])
      simpa using this
    rw [e00, one_mul] at hdZ
    rw [CongruenceSubgroup.Gamma_mem]
    exact ⟨e00, z01, z10, hdZ⟩
  · right
    have e00 : ((γ 0 0 : ℤ) : ZMod M) = -1 := by
      have h2 : (((γ 0 0 + 1 : ℤ)) : ZMod M) = 0 := by
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ⟨γ 0 0 / M + 1, ?_⟩
        have := Int.emod_add_mul_ediv (γ 0 0) M
        linear_combination -this + hp
      push_cast at h2
      linear_combination h2
    rw [e00] at hdZ
    have e11 : ((γ 1 1 : ℤ) : ZMod M) = -1 := by linear_combination -hdZ
    rw [CongruenceSubgroup.Gamma_mem]
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg, e00, e11, z01, z10]
    norm_num
end GlobalTheory.SiegSep
