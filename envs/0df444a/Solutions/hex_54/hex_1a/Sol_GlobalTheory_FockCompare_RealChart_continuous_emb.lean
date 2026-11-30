-- Prove2me | solution 1 for GlobalTheory.FockCompare.RealChart.continuous_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:41:12.022838+00:00
-- url     : https://prove2.me/submissions/8fa72e88-ed33-42e7-8fc0-7d9e8ffdc12d

import Mathlib
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_98.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsArchimedeanAdeleChartOfRealChart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix GlobalTheory.FockCompare GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
open scoped TensorProduct ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FockCompare GlobalTheory.FockCompare.RealChart
variable {D : D7} {θ : InfFam D}
namespace GlobalTheory.FockCompare.RealChart
theorem _root_.solution (e : D.host.E) : Continuous (emb D e) := by
  have h1 : Continuous fun a : Ainf D.host.F => pairA D.host.F a 0 :=
    Continuous.prodMk continuous_id continuous_const
  have h2 : Continuous fun a : AF D.host.F => a • ((1 : AF D.host.F) ⊗ₜ[D.host.F] e : AE D) :=
    continuous_smul.comp (continuous_id.prodMk continuous_const)
  refine (h2.comp h1).congr fun a => ?_
  show pairA D.host.F a 0 • ((1 : AF D.host.F) ⊗ₜ[D.host.F] e : AE D) = pairA D.host.F a 0 ⊗ₜ[D.host.F] e
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
end GlobalTheory.FockCompare.RealChart
