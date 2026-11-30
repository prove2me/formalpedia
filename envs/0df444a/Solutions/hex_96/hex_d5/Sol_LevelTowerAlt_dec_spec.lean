-- Prove2me | solution 1 for LevelTowerAlt.dec_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:07:08.907126+00:00
-- url     : https://prove2.me/submissions/bc1bd7fc-de90-4909-b88e-d9c405f82667

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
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
theorem _root_.solution (f : 𝓞 E →+ W) (a : 𝓞 E) :
    f a = ∑ s : 𝓞 E →+* ℂ, s a • ∑ j, coef j s • f (RingOfIntegers.basis E j) := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← coef_spec]
  conv_lhs => rw [← (RingOfIntegers.basis E).sum_repr a]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, Int.cast_smul_eq_zsmul]
end LevelTowerAlt
