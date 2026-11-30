-- Prove2me | solution 1 for GroundTheory.Global.QuasiCharacter.norm_eq_one_of_mem_normOneSubgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:33:04.949942+00:00
-- url     : https://prove2.me/submissions/8b16220f-1fa9-4363-84d2-4b8bebe2e2e5

import Mathlib
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_f5.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureNormOne
import Definitions.hex_fb.hex_06.Def_GroundTheory_GlobalFields_WeilGroups_QuasiCharacter
import Theorems.hex_06.hex_b7.Thm_GroundTheory_Global_QuasiCharacter_norm_apply_pos
import Theorems.hex_a9.hex_18.Thm_GroundTheory_Global_QuasiCharacter_norm_apply_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Topology NumberField
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Global
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
open GroundTheory.Global.QuasiCharacter
variable {K}
variable (ψ : QuasiCharacter K)
namespace GroundTheory.Global.QuasiCharacter
theorem _root_.solution {c : IdeleClassGroup K}
    (hc : c ∈ IdeleClassGroup.normOneSubgroup K) : ‖((ψ c : ℂˣ) : ℂ)‖ = 1 := by
  obtain ⟨C, hC⟩ := (IdeleClassGroup.isCompact_normOneSubgroup K).exists_bound_of_continuousOn
    (f := fun c ↦ ((ψ c : ℂˣ) : ℂ)) (Units.continuous_val.comp ψ.continuous).continuousOn
  have hle : ∀ d ∈ IdeleClassGroup.normOneSubgroup K, ‖((ψ d : ℂˣ) : ℂ)‖ ≤ 1 := by
    intro d hd
    by_contra h
    push Not at h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C h
    have hb := hC (d ^ n) (pow_mem hd n)
    rw [map_pow, Units.val_pow_eq_pow_val, norm_pow] at hb
    exact (not_le.2 hn) hb
  have h1 := hle c hc
  have h2 := hle c⁻¹ (inv_mem hc)
  rw [norm_apply_inv] at h2
  have hpos := ψ.norm_apply_pos c
  exact le_antisymm h1 (by rwa [inv_le_one₀ hpos] at h2)
end GroundTheory.Global.QuasiCharacter
