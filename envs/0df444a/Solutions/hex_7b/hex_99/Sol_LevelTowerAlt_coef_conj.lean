-- Prove2me | solution 1 for LevelTowerAlt.coef_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:12:07.192279+00:00
-- url     : https://prove2.me/submissions/c2e9fe5e-9622-4133-8e3f-d95d8df9dd96

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Theorems.hex_e5.hex_0e.Thm_LevelTowerAlt_conj_of_real
import Theorems.hex_60.hex_e3.Thm_LevelTowerAlt_coef_spec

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
theorem _root_.solution (j : Module.Free.ChooseBasisIndex ℤ (𝓞 E)) (s : 𝓞 E →+* ℂ) :
    coef j ((starRingEnd ℂ).comp s) = conj (coef j s) :=
  conj_of_real (h := coef j) (fun a => by rw [← coef_spec, Complex.intCast_im]) s
end LevelTowerAlt
