-- Prove2me | solution 1 for SquareStatements.good_tower_antisymmetry_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T02:02:01.69626+00:00
-- url     : https://prove2.me/submissions/07628b3a-1a0b-4b16-b1df-990a755fce45

import Definitions.hex_1a.hex_5e.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_ChooseTwoAdd
import Definitions.hex_4c.hex_b6.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SqOf
import Definitions.hex_19.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AntisymmetryStatement
import Definitions.hex_8e.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AgreementPositiveStatement
import Definitions.hex_bc.hex_da.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_GoodTowerAntisymmetryOf
import Theorems.hex_75.hex_cc.Thm_GlobalTheory_CompanionTheory_Ar_Top_HostNumbers_host_numbers
import Theorems.hex_9f.hex_63.Thm_GlobalTheory_T_agreement_positive
import Theorems.hex_12.hex_f5.Thm_P2M_GlobalTheory_T_antisymmetry__2a7c455e59e3
import Theorems.hex_61.hex_86.Thm_SquareStatements_sq_of
import Theorems.hex_94.hex_46.Thm_SquareStatements_tie_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SquareStatements
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
namespace SquareStatements
theorem _root_.solution (hX : StX) (hAlg : StAlg) (hHt : StHt) (hSing : StSing) (hBase : StBase) (hCmp : StCmp)
    (hI8 : AntisymmetryFibreSquares) : GoodTowerAntisymmetry := by
  intro hC hG hW E _ _ _ H D Xo l c Y _ T o II hE hII hp hq
  obtain ⟨-, hne, -⟩ := GlobalTheory.CompanionTheory.Ar.Top.HostNumbers.host_numbers E H
  exact hI8 GlobalTheory.T.antisymmetry' GlobalTheory.T.agreement_positive hG.2.2.2.2.2.2.2.2.2.1 II hII _ _ T _
    (sq_of (tie_of hX hAlg hHt hSing hBase) hCmp hC hG hW E H D Xo l c Y T o II hE hII hp hq)
end SquareStatements
