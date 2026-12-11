-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ColumnSplitting.Cov.measurable_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T05:00:30.125527+00:00
-- url     : https://prove2.me/submissions/25ccd7e4-61f0-4ab2-b690-776d4c51b893

import Mathlib
import Definitions.hex_eb.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SigmaFiniteParameterProductMeasure
import Definitions.hex_54.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoefficientLeviEquivariance
import Definitions.hex_a4.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondColumnsMulBlockDiagonal
import Definitions.hex_54.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrbitMeasureGLRightScaling
import Theorems.hex_e3.hex_58.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_top_mx
import Theorems.hex_33.hex_4e.Thm_GlobalTheory_Doubling_isTopologicalRing_tens
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open GlobalTheory.CompanionTheory.ColumnSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ColumnSplitting GlobalTheory.CompanionTheory.ColumnSplitting.Cov
variable {D : D7} {n t : ℕ} {B W : HSp D}
namespace GlobalTheory.CompanionTheory.ColumnSplitting.Cov
theorem _root_.solution (a b : ℕ) (g : Mx D b b) : Measurable (fun y : Mx D a b => mm y g) := by
  obtain ⟨-, -, -, -, h5⟩ := top_mx (D := D) a b
  have hring := isTopologicalRing_tens (F := D.host.F) (E := D.host.E) (R := AF D.host.F)
  exact (continuous_id.matrix_mul continuous_const).measurable
end GlobalTheory.CompanionTheory.ColumnSplitting.Cov
