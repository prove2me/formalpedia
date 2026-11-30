-- Prove2me | solution 1 for GlobalTheory.T.clusterDepthAtPrime_eq_leastPowerDepth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:38:36.11394+00:00
-- url     : https://prove2.me/submissions/6459c84f-0654-45d2-a887-6ed8041716c2

import Mathlib
import Definitions.hex_98.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClusterDepthAtPrimeEqLeastPowerDepth
import Definitions.hex_39.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotDvdCondN
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_e0.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParametersClusterDepthAtPrimeEqLeastPowerDepthStatement
import Theorems.hex_c6.hex_a1.Thm_GlobalTheory_HTW_Rec_jA_eq_depth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HTW GlobalTheory.HTW.Rec Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {D : D7} (L : SizeData₂ D) (l : ℕ), 11 ≤ l → (l : ℝ) < LevelStarExponents.lA L → jA L l = depth L l := by
  first | exact @GlobalTheory.HTW.Rec.jA_eq_depth | exact GlobalTheory.HTW.Rec.jA_eq_depth | (intros; apply GlobalTheory.HTW.Rec.jA_eq_depth <;> assumption)
end _root_.GlobalTheory.T
