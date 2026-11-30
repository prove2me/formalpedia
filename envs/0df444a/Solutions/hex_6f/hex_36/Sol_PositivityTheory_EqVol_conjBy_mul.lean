-- Prove2me | solution 1 for PositivityTheory.EqVol.conjBy_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:33:00.384501+00:00
-- url     : https://prove2.me/submissions/f89d3e0b-ebdb-4739-84fa-5859b8733026

import Definitions.hex_68.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RelIndexInfEqOfMemMul
import Definitions.hex_78.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RelIndexRatioCocycle
import Definitions.hex_0a.hex_76.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_EqOneOfPowEqLeExponent
import Definitions.hex_4e.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsFundamentalDomainOfRelIndexNeZero
import Definitions.hex_94.hex_6f.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_IsIsotropicHermitianSetting
import Definitions.hex_36.hex_09.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_Master

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.EqVol
open MeasureTheory
open scoped ENNReal
variable {G : Type} [Group G]
namespace PositivityTheory.EqVol
theorem _root_.solution (g h : G) (K : Subgroup G) : conjBy (g * h) K = conjBy g (conjBy h K) := by
  simp only [conjBy, Subgroup.map_map, map_mul]
  rfl
end PositivityTheory.EqVol
