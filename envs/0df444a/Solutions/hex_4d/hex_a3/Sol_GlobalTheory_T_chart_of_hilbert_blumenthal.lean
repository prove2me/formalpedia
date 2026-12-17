-- Prove2me | solution 1 for GlobalTheory.T.chart_of_hilbert_blumenthal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:18:24.332485+00:00
-- url     : https://prove2.me/submissions/fdbb95dd-1d05-463d-aff7-06b4bfd6268c

import Mathlib
import Definitions.hex_12.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartOfHilbertBlumenthal
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_50.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartOfHilbertBlumenthalStatement
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_8b.hex_09.Thm_GlobalTheory_LatJet_An_chart_of_hilbertBlumenthal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatJet.An
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.HilbertBlumenthal → Chart := by
  first | exact @GlobalTheory.LatJet.An.chart_of_hilbertBlumenthal | exact GlobalTheory.LatJet.An.chart_of_hilbertBlumenthal | (intros; apply GlobalTheory.LatJet.An.chart_of_hilbertBlumenthal <;> assumption)
end _root_.GlobalTheory.T
