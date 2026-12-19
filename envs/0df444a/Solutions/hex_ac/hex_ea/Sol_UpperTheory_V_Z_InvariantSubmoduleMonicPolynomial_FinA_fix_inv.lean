-- Prove2me | solution 1 for UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.FinA.fix_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T02:32:20.589995+00:00
-- url     : https://prove2.me/submissions/4390397b-0ccf-405b-8787-4b536738d36f

import Definitions.hex_d7.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_KillExempt
import Definitions.hex_2c.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_HpSpec
import Definitions.hex_e3.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_UnipBlocks
import Definitions.hex_fe.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_TypeFin
import Definitions.hex_39.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_SecCrit
import Definitions.hex_38.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_ChebyshevNormEstimates_RepsRight
import Theorems.hex_25.hex_83.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_FinA_coe_pf
import Theorems.hex_d4.hex_43.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_FinA_pf_mem_iff
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_f3.hex_be.Thm_GroundTheory_Automorphic_AutomorphicForm_prodEquiv_finEmb
import Theorems.hex_ac.hex_50.Thm_GroundTheory_Automorphic_FourierWhittaker_IsLastRowUnit_inv
import Theorems.hex_10.hex_8a.Thm_GroundTheory_Automorphic_Whittaker_BiEquivariantSigmaInvariant_inv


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
variable {D : TypeDat K n} {Kf : Subgroup (AdelicGLn.FiniteAdelicGL K n)}
namespace UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.FinA
theorem _root_.solution (hL : D.Level Kf) (hle : Kf ≤ AdelicGLn.integralFiniteGL K n) {f : G1 K n → ℂ} (hf : D.Fix f) (g : G1 K n)
    {k : AdelicGLn.FiniteAdelicGL K n} (hk : k ∈ Kf) : f (g * pf k) = f g := by
  have hU := (pf_mem_iff hL (hle hk)).2 hk
  rw [← hf g, ← hf (g * pf k), ← (D.inv _ hU).integral_comp (MeasurableEquiv.mulLeft (pf k)).measurableEmbedding
    fun u => D.e u * f (g * u)]
  refine integral_congr_ae ?_
  filter_upwards [D.supp] with u hu
  rw [hL.2.2 _ hU (by rw [coe_pf (hle hk), prodEquiv_finEmb]) u hu, mul_assoc]
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.FinA
