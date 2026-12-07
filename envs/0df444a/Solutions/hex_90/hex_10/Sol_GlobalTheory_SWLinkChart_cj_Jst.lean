-- Prove2me | solution 1 for GlobalTheory.SWLinkChart.cj_Jst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:33:31.916625+00:00
-- url     : https://prove2.me/submissions/5f5028a2-d151-4985-bbbb-24d1be79f3cb

import Mathlib
import Definitions.hex_a5.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixTwoByTwoFinTranspose
import Definitions.hex_34.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittChangeBasisUnitaryIso
import Theorems.hex_34.hex_48.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_cj_neg
import Theorems.hex_ec.hex_96.Thm_GlobalTheory_SWLink_block_matrix_map
import Theorems.hex_a9.hex_da.Thm_GlobalTheory_SWLink_rat_Jst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.SWLit
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (UA incM ratU)
open GlobalTheory.WeilM (Darboux symp schA thetaSum UG)
open GlobalTheory.SiegelFormula (coord)
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SWLink
open GlobalTheory GlobalTheory.SWLinkChart
namespace GlobalTheory.SWLinkChart
theorem _root_.solution (D : D7) (n : ℕ) :
    cj (rat (StdUnn.Jst D n) : Mx D (n + n) (n + n)) = rat (StdUnn.Jst D n) := by
  rw [rat_Jst, cj, block_matrix_map]
  change StdUnn.blk4 (cj 0) (cj 1) (cj (-1)) (cj 0) = _
  rw [cj_neg, cj_zero, cj_one]
end GlobalTheory.SWLinkChart
