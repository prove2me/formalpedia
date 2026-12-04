-- Prove2me | solution 1 for P2M_PositivityTheory_CW_HilbertSchmidtSqEq__hs2_eq_830a78a50025
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:59:18.289158+00:00
-- url     : https://prove2.me/submissions/508ce7b2-07dc-4803-a53b-06c0fb25ffa3

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_e3.hex_80.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_EigenspacesOrthogonal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open ReciprocityTheory.ChartRestriction.DS (actM casimirK)
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.CW
open PositivityTheory.CW.HilbertSchmidtSqEq₂
namespace PositivityTheory.CW.HilbertSchmidtSqEq₂
theorem _root_.solution {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) : hs2 g = hs g := rfl
end PositivityTheory.CW.HilbertSchmidtSqEq₂
