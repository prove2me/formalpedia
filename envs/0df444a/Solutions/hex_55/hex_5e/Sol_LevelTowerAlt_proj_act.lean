-- Prove2me | solution 1 for LevelTowerAlt.proj_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:34:27.897991+00:00
-- url     : https://prove2.me/submissions/7cf53303-e645-4af5-8c41-312944ff0773

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Theorems.hex_c6.hex_fb.Thm_LevelTowerAlt_proj_apply
import Theorems.hex_3c.hex_08.Thm_LevelTowerAlt_act_proj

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
theorem _root_.solution (s : 𝓞 E →+* ℂ) (a : 𝓞 E) (x : W) : proj ρ s (ρ a x) = s a • proj ρ s x := by
  rw [← act_proj, proj_apply, proj_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  congr 1
  show (ρ _ * ρ a) x = (ρ a * ρ _) x
  rw [← map_mul, ← map_mul, mul_comm]
end LevelTowerAlt
