-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RswCellInv.continuous_smul_quot
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:48:59.368976+00:00
-- url     : https://prove2.me/submissions/dde34abc-0a1e-4f38-ab61-e40a0a251946

import Mathlib
import Definitions.hex_16.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellAbs
import Definitions.hex_0c.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSmulQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RswCellInv
open PositivityTheory.Rg.Rsw.Cell
variable {G : Type} [Group G] [TopologicalSpace G]
variable [IsTopologicalGroup G]
theorem solution {P : Subgroup G} (x : G) : Continuous fun q : G ⧸ P => x • q := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
