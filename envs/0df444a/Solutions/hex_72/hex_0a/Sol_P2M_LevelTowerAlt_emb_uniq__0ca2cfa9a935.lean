-- Prove2me | solution 1 for P2M_LevelTowerAlt_emb_uniq__0ca2cfa9a935
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:57:31.323052+00:00
-- url     : https://prove2.me/submissions/ac115942-1d75-4494-bd0f-87618a7f8a93

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply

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
namespace LevelTowerAlt
theorem _root_.solution {w w' : (𝓞 E →+* ℂ) → W}
    (h : ∀ a, ∑ s : 𝓞 E →+* ℂ, s a • w s = ∑ s : 𝓞 E →+* ℂ, s a • w' s) (s : 𝓞 E →+* ℂ) : w s = w' s := by
  rw [← sub_eq_zero]
  refine emb_uniq (w := fun s => w s - w' s) (fun a => ?_) s
  simp only [smul_sub, Finset.sum_sub_distrib, h a, sub_self]
end LevelTowerAlt
