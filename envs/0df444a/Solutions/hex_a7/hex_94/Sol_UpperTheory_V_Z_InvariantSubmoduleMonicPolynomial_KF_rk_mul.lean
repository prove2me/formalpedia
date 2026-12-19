-- Prove2me | solution 1 for UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KF.rk_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T02:05:02.522535+00:00
-- url     : https://prove2.me/submissions/5ecdb9cc-1845-4672-a1a6-7ef9b3f590d2

import Definitions.hex_5b.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_UnipotentBlockPairs
import Definitions.hex_4f.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosureOrbits_FinClosure
import Definitions.hex_0b.hex_26.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_FormsIrr
import Definitions.hex_41.hex_01.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ClsBasic
import Definitions.hex_91.hex_40.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible
import Definitions.hex_c0.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosureOrbits_OrbitStable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Set Filter Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Adel PositivityTheory.Rg.Tf.IntegralApplyAeEq
open scoped ENNReal NumberField.AdeleRing InnerProductSpace ComplexConjugate
open UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KF
open UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Dp UpperTheory.V GroundTheory.Automorphic.UnitaryAdmissible
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (μ : Measure (G1 K n)) [μ.IsHaarMeasure]
namespace UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KF
theorem _root_.solution (k k' : KG K n) (x : L2 μ) : rk μ (k * k') x = rk μ k (rk μ k' x) :=
  (rightRegularRep (Gam K n) μ).map_mul_apply (k : G1 K n) (k' : G1 K n) x
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KF
