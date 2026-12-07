-- Prove2me | solution 1 for GlobalTheory.SWLinkChart.mat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:10:48.269746+00:00
-- url     : https://prove2.me/submissions/23fc7140-4a9d-4ad5-82e2-274f85a89fbd

import Mathlib
import Definitions.hex_a5.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixTwoByTwoFinTranspose
import Definitions.hex_34.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittChangeBasisUnitaryIso
import Theorems.hex_c0.hex_ab.Thm_GlobalTheory_SWLinkChart_gram_iff
import Theorems.hex_69.hex_85.Thm_GlobalTheory_SWLinkChart_conj_iff
import Theorems.hex_8c.hex_53.Thm_Formalism_TwoAdicCyclotomicDecomposition_UnitConjugation_conj_iff
import Theorems.hex_59.hex_d9.Thm_GlobalTheory_SWLink_cj_mul
import Theorems.hex_db.hex_6d.Thm_GlobalTheory_SatakeWeyl_Heis_conj_iff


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
theorem _root_.solution {D : D7} {k : ℕ} (g S S' J W : Mx D k k) (h1 : S * S' = 1) (hG : Sᵀ * J * cj S = W) (hW : cj W = W) :
    gᵀ * J * cj g = J ↔ adj (S' * g * S) * W * (S' * g * S) = W := by
  have hc : cj S * cj S' = 1 := by rw [← cj_mul, h1, cj_one]
  rw [← conj_iff _ _ hW, cj_mul, cj_mul, ← hG]
  exact gram_iff g (cj g) S S' (cj S) (cj S') J h1 hc
end GlobalTheory.SWLinkChart
