-- Prove2me | solution 1 for GroundTheory.Global.differentiable_tateZetaAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:20:32.332005+00:00
-- url     : https://prove2.me/submissions/bd1d3a1c-b0f9-4687-9761-76860d808ce7

import Mathlib
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Definitions.hex_6d.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_ArchCharsUnitary
import Definitions.hex_02.hex_0e.Def_GroundTheory_GlobalFields_TateThesis_TateMain
import Theorems.hex_ce.hex_79.Thm_GroundTheory_Global_tateZetaAt_eq
import Theorems.hex_4f.hex_67.Thm_GroundTheory_Global_thetaConstant_eq_zero
import Theorems.hex_fc.hex_7c.Thm_GroundTheory_Global_toIdele_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory Complex
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
namespace GroundTheory.Global
theorem _root_.solution (w : InfinitePlace K) {F : 𝔸[K] → ℂ}
    (hF : F ∈ schwartzBruhat K) {χ : HeckeCharacter K}
    (hχ : ∃ v : normOneSubgroup K, χ.toIdele (v : IdeleGroup K) ≠ 1) :
    Differentiable ℂ (tateZetaAt w F χ) := by
  have hχ' : ∃ v : normOneSubgroup K, χ⁻¹.toIdele (v : IdeleGroup K) ≠ 1 := by
    obtain ⟨v, hv⟩ := hχ
    exact ⟨v, by rw [toIdele_inv, ne_eq, inv_eq_one]; exact hv⟩
  rw [tateZetaAt_eq w hF]
  intro s
  exact ((thetaPair w hF χ).differentiableAt_Λ (Or.inr (thetaConstant_eq_zero hχ F))
    (Or.inr (thetaConstant_eq_zero hχ' _))).comp s (differentiableAt_id.add_const _)
end GroundTheory.Global
