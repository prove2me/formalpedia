-- Prove2me | solution 1 for GroundTheory.LocalField.herbrandPhi_lubinTateField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:08:43.942437+00:00
-- url     : https://prove2.me/submissions/4be98186-56de-443f-99ee-03ba27060c83

import Mathlib
import Definitions.hex_50.hex_9b.Def_GroundTheory_LocalFields_ConductorFormalGroup
import Definitions.hex_18.hex_99.Def_GroundTheory_LocalFields_LubinTatePrimitive
import Definitions.hex_5a.hex_b4.Def_GroundTheory_LocalFields_LubinTateTowerMaps
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_db.hex_90.Def_GroundTheory_LocalFields_SeparableClosureValuation
import Definitions.hex_4f.hex_29.Def_GroundTheory_LocalFields_Monogenic
import Definitions.hex_f4.hex_29.Def_GroundTheory_LocalFields_Different
import Definitions.hex_f4.hex_82.Def_GroundTheory_LocalFields_UpperNumbering
import Definitions.hex_05.hex_7c.Def_GroundTheory_LocalFields_ConductorLubinTate
import Theorems.hex_02.hex_77.Thm_GroundTheory_LocalField_sum_enatMin_lowerIndex_lubinTateField
import Theorems.hex_8f.hex_cd.Thm_GroundTheory_LocalField_FormalGroup_ramificationIndex_lubinTateField
import Theorems.hex_ab.hex_87.Thm_GroundTheory_LocalField_card_lowerRamificationGroup_zero
import Theorems.hex_ef.hex_f3.Thm_GroundTheory_LocalField_herbrandPhi_eq_sum_lowerIndex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel IsDiscreteValuationRing GroundTheory.LocalField.FormalGroup
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [IsSepClosed Ω]
variable {π : 𝒪[K]} (hπ : Irreducible π) {f : PowerSeries 𝒪[K]}
namespace GroundTheory.LocalField
theorem _root_.solution (hf : IsLubinTateSeries π f) {n k : ℕ} (hk : k < n) :
    herbrandPhi K (lubinTateField Ω hπ hf n) (((Nat.card 𝓀[K] ^ k : ℕ) : ℝ) - 1) = k := by
  have hn : 0 < n := by omega
  have hq : 1 ≤ Nat.card 𝓀[K] := Finite.one_lt_card.le
  have hqk : (1 : ℝ) ≤ ((Nat.card 𝓀[K] ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hq
  rw [herbrandPhi_eq_sum_lowerIndex (by linarith), sub_add_cancel]
  push_cast
  rw [sum_enatMin_lowerIndex_lubinTateField hπ hf hk, card_lowerRamificationGroup_zero,
    ramificationIndex_lubinTateField hπ hf hn, ← IsGalois.card_aut_eq_finrank]
  have hG : (0 : ℝ) < Nat.card (lubinTateField Ω hπ hf n ≃ₐ[K] lubinTateField Ω hπ hf n) := by
    exact_mod_cast Nat.card_pos
  field_simp
  ring
end GroundTheory.LocalField
