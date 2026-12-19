-- Prove2me | solution 1 for UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.FinA.pf_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T02:28:52.667812+00:00
-- url     : https://prove2.me/submissions/23154d20-3cf3-4693-b4da-fc130f532332

import Definitions.hex_d7.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_KillExempt
import Definitions.hex_2c.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_HpSpec
import Definitions.hex_e3.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_UnipBlocks
import Definitions.hex_fe.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_TypeFin
import Definitions.hex_39.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_SecCrit
import Definitions.hex_38.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_ChebyshevNormEstimates_RepsRight
import Theorems.hex_25.hex_83.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_FinA_coe_pf
import Theorems.hex_fc.hex_e5.Thm_GroundTheory_Automorphic_AutomorphicForm_finEmb_mem_maxCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Ci PositivityTheory.Rg.Fx
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Adel PositivityTheory.Rg.Tf.IntegralApplyAeEq UpperTheory.V.Z.IntegralApplyAeEq UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.FinA
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
local notation "pf" => MultiplicityOne.finProj K n
namespace UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.FinA
theorem _root_.solution {k : AdelicGLn.FiniteAdelicGL K n} (hk : k ∈ AdelicGLn.integralFiniteGL K n) : pf k ∈ KG K n := by
  show ((pf k : G1 K n) : AdelicGLn.AdelicGL K n) ∈ Reduction.maxCompact
  rw [coe_pf hk]; exact finEmb_mem_maxCompact hk
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.FinA
