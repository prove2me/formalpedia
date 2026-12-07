-- Prove2me | solution 1 for GlobalTheory.SWLinkChart.conj_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:10:30.14886+00:00
-- url     : https://prove2.me/submissions/e4a22e76-fb6e-4872-b6bb-feec42451749

import Mathlib
import Definitions.hex_a5.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixTwoByTwoFinTranspose
import Definitions.hex_34.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittChangeBasisUnitaryIso
import Theorems.hex_89.hex_e4.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_cj_cj
import Theorems.hex_20.hex_6c.Thm_Formalism_MainNotions_StandardLattice_cj_cj
import Theorems.hex_a4.hex_35.Thm_GlobalTheory_SWLink_adj_eq
import Theorems.hex_59.hex_d9.Thm_GlobalTheory_SWLink_cj_mul
import Theorems.hex_50.hex_c3.Thm_GlobalTheory_SWLink_cj_transpose
import Theorems.hex_84.hex_bb.Thm_GlobalTheory_ThetaLatIndex_cj_cj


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
theorem _root_.solution {D : D7} {k : ℕ} (x W : Mx D k k) (hW : cj W = W) :
    xᵀ * W * cj x = W ↔ adj x * W * x = W := by
  constructor
  · intro h
    have := congrArg cj h
    rwa [cj_mul, cj_mul, cj_cj, hW, cj_transpose, ← adj_eq] at this
  · intro h
    have := congrArg cj h
    rwa [cj_mul, cj_mul, hW, adj_eq, cj_transpose, cj_cj] at this
end GlobalTheory.SWLinkChart
