-- Prove2me | solution 1 for LevelTowerAlt.sum_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:23:29.11213+00:00
-- url     : https://prove2.me/submissions/c1efe5e4-53df-4b62-9d7f-56aca6b1638f

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Theorems.hex_03.hex_aa.Thm_LevelTowerAlt_act_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E]
variable {W : Type} [AddCommGroup W] [Module ℂ W]
variable (ρ : 𝓞 E →+* Module.End ℂ W)
namespace LevelTowerAlt
theorem _root_.solution (x : W) : ∑ s : 𝓞 E →+* ℂ, proj ρ s x = x := by
  have h := act_apply ρ 1 x
  simp only [map_one, one_smul, Module.End.one_apply] at h
  exact h.symm
end LevelTowerAlt
