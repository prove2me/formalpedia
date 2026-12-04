-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BcLoc.sub_of_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:54:54.357317+00:00
-- url     : https://prove2.me/submissions/bc049449-a7ec-48fd-9138-d9eaa45c72ed

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_9d.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinatesStatement
import Definitions.hex_58.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGoodStatement
import Definitions.hex_c5.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartDividedPowersGradedConstantStatement
import Definitions.hex_14.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationPropertyStatement
import Definitions.hex_d6.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarMultiplicationShiftsFiltrationStatement
import Definitions.hex_58.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartTensorBaseCompatStatement
import Definitions.hex_39.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedSplitRangeIsoOfIntervalStatement
import Definitions.hex_6b.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PdPBotPos
import Theorems.hex_30.hex_79.Thm_GlobalTheory_CompanionTheory_GrTens_sumEquiv_apply
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.GrTens.sumEquiv_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BcLoc
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {F : C ⥤ CommAlgCat.{0} R}
namespace GlobalTheory.CompanionTheory.BcLoc
theorem _root_.solution (a b : IdF F) (T : C) (h : a.S T = ⊥) : Subsingleton (sqM a b T) := by
  refine ⟨fun x y => Subtype.ext ?_⟩
  have hx := x.2
  have hy := y.2
  simp only [sqM, h, Ideal.map_bot] at hx hy
  exact (show (x.1 : F.obj T ⧸ b.S T) = 0 from hx).trans (show (y.1 : F.obj T ⧸ b.S T) = 0 from hy).symm
end GlobalTheory.CompanionTheory.BcLoc
