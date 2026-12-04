-- Prove2me | solution 1 for Formalism.MainNotions.Ext.CutA.lemma_three_one_third_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:33:41.339928+00:00
-- url     : https://prove2.me/submissions/98130fa3-d0d3-4cd7-a4cd-df13b4dcc17e

import Definitions.hex_e8.hex_bf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_BeConjOfNormHolds
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Definitions.hex_12.hex_bf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FormalGroupLawFirstHalfHolds
import Definitions.hex_16.hex_dd.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitZeroG
import Definitions.hex_0b.hex_45.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FglTriFactor
import Definitions.hex_e7.hex_75.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FglChordFactor
import Definitions.hex_fd.hex_a2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CubicExponentialFactor
import Definitions.hex_45.hex_89.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PhiCubeOfFactor
import Definitions.hex_f3.hex_ce.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremOfCubeOfAdditionFormulas
import Theorems.hex_6c.hex_e0.Thm_formal_group_tri_factor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA
open Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3r7
namespace Formalism.MainNotions.Ext.CutA
theorem _root_.solution : LemmaThreeOneThird := by
  intro p hp g hOk hI
  obtain ⟨⟨h1, h2, h3, h4, h6, hΔ⟩, hW, he0, hel⟩ := hOk
  exact formal_group_tri_factor p g.W g.wq g.ex h1 h2 h3 h4 h6 hΔ hW he0 hel hI
end Formalism.MainNotions.Ext.CutA
