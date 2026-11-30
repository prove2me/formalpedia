-- Prove2me | solution 1 for LevelTowerAlt.coef_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:58:49.709609+00:00
-- url     : https://prove2.me/submissions/5a281079-8376-41a7-8a82-9f9b9c3845b1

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
theorem _root_.solution (a : 𝓞 E) (j : Module.Free.ChooseBasisIndex ℤ (𝓞 E)) :
    (((RingOfIntegers.basis E).repr a j : ℤ) : ℂ) = ∑ s : 𝓞 E →+* ℂ, s a * coef j s :=
  (exists_coef E).choose_spec a j
end LevelTowerAlt
