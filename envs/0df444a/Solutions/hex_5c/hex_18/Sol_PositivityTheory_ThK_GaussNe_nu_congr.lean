-- Prove2me | solution 1 for PositivityTheory.ThK.GaussNe.nu_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:08:07.021592+00:00
-- url     : https://prove2.me/submissions/edee0a33-e603-4bf7-af63-dda5c9ef24ca

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussSumNeZeroOfRamified
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_70.hex_4c.Def_Development_WeilBound_ThetaLifts_WeilDomination_FacNeGauss
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_73.hex_b1.Thm_GlobalTheory_LocLanglands_IsTateEps_ne_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
noncomputable section
open ValuativeRel Topology
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitFlip
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.GaussNe
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.ThK.GaussNe
theorem _root_.solution {ϖ : kˣ} (hϖ : IsUnif ϖ) {c : ℕ} (hc1 : 1 ≤ c) {ν : kˣ →* ℂˣ} (hc : CondLE ϖ c ν) {a b : kˣ}
    (hb : valuation k (b : k) = 1) (h : valuation k ((a : k) - b) ≤ valuation k (ϖ : k) ^ c) : ν a = ν b := by
  have hlt : valuation k ((a : k) - b) < valuation k (b : k) := by
    rw [hb]; exact lt_of_le_of_lt h (val_pow_lt_one hϖ hc1)
  have ha : valuation k (a : k) = 1 := by
    have e : (a : k) = ((a : k) - b) + b := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ hlt, hb]
  have hmem : a * b⁻¹ ∈ unitCong (ϖ ^ c) := by
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, ha, hb, inv_one, mul_one]
    · have e : (a : k) * (b : k)⁻¹ - 1 = ((a : k) - b) * (b : k)⁻¹ := by
        rw [sub_mul, mul_inv_cancel₀ b.ne_zero]
      rw [Units.val_mul, Units.val_inv_eq_inv_val, e, map_mul, map_inv₀, hb, inv_one, mul_one,
        Units.val_pow_eq_pow_val, map_pow]
      exact h
  have h1 := hc _ hmem
  calc ν a = ν (a * b⁻¹ * b) := by rw [inv_mul_cancel_right]
    _ = ν (a * b⁻¹) * ν b := map_mul _ _ _
    _ = ν b := by rw [h1, one_mul]
end PositivityTheory.ThK.GaussNe
