-- Prove2me | solution 1 for LevelTowerAlt.index_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:54:45.852273+00:00
-- url     : https://prove2.me/submissions/a5866c3a-cac5-4936-bdb1-1970bbfd2494

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Definitions.hex_5c.hex_98.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FiniteOfTorsion
import Theorems.hex_4c.hex_97.Thm_LevelTowerAlt_finite_of_torsion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate ComplexOrder
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] {M N : Type} [AddCommGroup M] [Module (𝓞 E) M] [AddCommGroup N]
  [Module (𝓞 E) N]
namespace LevelTowerAlt
theorem _root_.solution [Module.Finite (𝓞 E) M] (J : Submodule (𝓞 E) M)
    (h : Module.finrank (𝓞 E) J = Module.finrank (𝓞 E) M) : J.toAddSubgroup.index ≠ 0 := by
  have h1 := J.finrank_quotient_add_finrank
  have h2 : Module.finrank (𝓞 E) (M ⧸ J) = 0 := by omega
  have h3 : Finite (M ⧸ J) := finite_of_torsion (Module.finrank_eq_zero_iff_isTorsion.1 h2)
  have : Finite (M ⧸ J.toAddSubgroup) := h3
  exact AddSubgroup.index_ne_zero_of_finite
end LevelTowerAlt
