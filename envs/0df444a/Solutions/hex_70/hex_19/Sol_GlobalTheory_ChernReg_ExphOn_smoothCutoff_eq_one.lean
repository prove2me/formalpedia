-- Prove2me | solution 1 for GlobalTheory.ChernReg.ExphOn.smoothCutoff_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:37:44.550959+00:00
-- url     : https://prove2.me/submissions/d76fc355-bfee-4ec9-adbf-2d3504717364

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_ed.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsExphOnEmpty
import Definitions.hex_81.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartMatrixSmoothInvertibleStatement
import Definitions.hex_9a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsExphOfIsExphOnUniv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChernReg GlobalTheory.ChernReg.ExphOn
open Set
namespace GlobalTheory.ChernReg.ExphOn
theorem _root_.solution {ε s : ℝ} (hε : 0 < ε) (hs : s ≤ ε / 4) : shortCut ε s = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 (by linarith))
end GlobalTheory.ChernReg.ExphOn
