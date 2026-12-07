-- Prove2me | solution 1 for GlobalTheory.T.pointHT_of_fargues_hodge_tate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:02:56.173483+00:00
-- url     : https://prove2.me/submissions/afecd298-0cb6-4ab8-8607-1b6f3ba302b7

import Mathlib
import Definitions.hex_38.hex_02.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PointHTOfFarguesHodgeTate
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_d2.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PointHTOfFarguesHodgeTateStatement
import Theorems.hex_05.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_HT_Fargues_pointHT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G.Semi
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : FarguesHodgeTate → PointHT := by
  first | exact @GlobalTheory.CompanionTheory.Ar.HT.Fargues.pointHT | exact GlobalTheory.CompanionTheory.Ar.HT.Fargues.pointHT | (intros; apply GlobalTheory.CompanionTheory.Ar.HT.Fargues.pointHT <;> assumption)
end _root_.GlobalTheory.T
