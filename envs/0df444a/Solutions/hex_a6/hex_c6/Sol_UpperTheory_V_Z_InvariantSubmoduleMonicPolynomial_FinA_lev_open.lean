-- Prove2me | solution 1 for UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.FinA.lev_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T02:59:36.046631+00:00
-- url     : https://prove2.me/submissions/3686ffd0-af3e-4f1a-bffa-61fc6c0ed03e

import Definitions.hex_d7.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_KillExempt
import Definitions.hex_2c.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_HpSpec
import Definitions.hex_e3.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_UnipBlocks
import Definitions.hex_fe.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_TypeFin
import Definitions.hex_39.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_SecCrit
import Definitions.hex_38.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_ChebyshevNormEstimates_RepsRight
import Theorems.hex_25.hex_83.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_FinA_coe_pf
import Theorems.hex_8c.hex_f6.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_FinA_pf_mem
import Theorems.hex_d4.hex_43.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_FinA_pf_mem_iff
import Theorems.hex_8a.hex_4b.Thm_GroundTheory_Automorphic_AutomorphicForm_continuous_finEmb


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
theorem _root_.solution (hL : D.Level Kf) (hle : Kf ≤ AdelicGLn.integralFiniteGL K n) : IsOpen (Kf : Set (AdelicGLn.FiniteAdelicGL K n)) := by
  obtain ⟨O, hO, h⟩ := D.isOpen
  have : (Kf : Set (AdelicGLn.FiniteAdelicGL K n)) = finEmb K n ⁻¹' O ∩ AdelicGLn.integralFiniteGL K n := by
    ext k
    constructor
    · intro hk
      have := ((h _).1 ((pf_mem_iff hL (hle hk)).2 hk)).1
      rw [coe_pf (hle hk)] at this
      exact ⟨this, hle hk⟩
    · rintro ⟨h1, h2⟩
      refine (pf_mem_iff hL h2).1 ((h _).2 ⟨?_, pf_mem h2⟩)
      rw [coe_pf h2]; exact h1
  rw [this]
  exact (hO.preimage continuous_finEmb).inter (AdelicGLn.isOpen_integralFiniteGL K n)
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.FinA
