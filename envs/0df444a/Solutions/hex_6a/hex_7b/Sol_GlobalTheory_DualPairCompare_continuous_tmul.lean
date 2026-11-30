-- Prove2me | solution 1 for GlobalTheory.DualPairCompare.continuous_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:39:10.645922+00:00
-- url     : https://prove2.me/submissions/2d8e2151-620a-4542-afca-d108ce89c7b2

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_ab.hex_13.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasSign
import Definitions.hex_29.hex_a1.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_WeilIdempotents
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.DualPairCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.DualPairCompare
theorem _root_.solution (D : D7) (e : D.host.E) : Continuous fun a : AF D.host.F => (a ⊗ₜ[D.host.F] e : AE D) := by
  have : (fun a : AF D.host.F => (a ⊗ₜ[D.host.F] e : AE D)) = fun a => a • ((1 : AF D.host.F) ⊗ₜ[D.host.F] e : AE D) := by
    funext a
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [this]
  haveI : ContinuousSMul (AF D.host.F) (AE D) := IsModuleTopology.toContinuousSMul (AF D.host.F) _
  exact Continuous.smul (f := fun a : AF D.host.F => a)
    (g := fun _ : AF D.host.F => ((1 : AF D.host.F) ⊗ₜ[D.host.F] e : AE D)) continuous_id continuous_const
end GlobalTheory.DualPairCompare
