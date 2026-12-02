-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.weighted_log_joint_continuity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:52:26.056151+00:00
-- url     : https://prove2.me/submissions/ab536211-9859-4b43-ae5d-705c179fe08e

import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Definitions.hex_c0.hex_de.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportContinuity
import Theorems.hex_ef.hex_c0.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_continuousAt_weighted_cfc
import Theorems.hex_c3.hex_59.Thm_CFC_continuous_rpow_exponent
import Theorems.hex_4f.hex_db.Thm_GeneralizedPerspectiveFunction_isStrictlyPositive_of_pdSet
import Theorems.hex_18.hex_2e.Thm_QuantumState_continuous_re_trace
import Theorems.hex_aa.hex_01.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_cfc_weightedScalar_eq


set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology UniformConvergence
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {ρ σ : B H} (hρ : 0 ≤ ρ) (hσ : σ ∈ pdSet) :
    ContinuousAt (fun p : ℝ × ℝ =>
      (Tr ((CFC.rpow (CFC.rpow σ ((1 - p.1) / (2 * p.1)) * ρ *
        CFC.rpow σ ((1 - p.1) / (2 * p.1))) p.2 *
        CFC.log (CFC.rpow σ ((1 - p.1) / (2 * p.1)) * ρ *
          CFC.rpow σ ((1 - p.1) / (2 * p.1))) : B H) : L H)).re) (1, 1) := by
  let K : ℝ → B H := fun α => CFC.rpow σ ((1 - α) / (2 * α)) * ρ *
    CFC.rpow σ ((1 - α) / (2 * α))
  have hKnn (α : ℝ) : 0 ≤ K α := conjugate_nonneg_of_nonneg hρ CFC.rpow_nonneg
  have hc : ContinuousAt (fun α : ℝ => (1 - α) / (2 * α)) 1 := by
    apply ContinuousAt.div <;> [fun_prop; fun_prop; norm_num]
  have hp : ContinuousAt (fun α : ℝ => CFC.rpow σ ((1 - α) / (2 * α))) 1 :=
    (CFC.continuous_rpow_exponent
      (GeneralizedPerspectiveFunction.isStrictlyPositive_of_pdSet hσ)).continuousAt.comp hc
  have hK : ContinuousAt K 1 := (hp.mul continuousAt_const).mul hp
  have hKfst : ContinuousAt (fun p : ℝ × ℝ => K p.1) (1, 1) :=
    ContinuousAt.comp (f := Prod.fst) (x := ((1 : ℝ), (1 : ℝ))) hK continuousAt_fst
  have hw := continuousAt_weighted_cfc hKfst (fun p => hKnn p.1)
  have ht := QuantumState.continuous_re_trace.continuousAt.comp hw
  apply ht.congr_of_eventuallyEq
  filter_upwards [(continuousAt_snd : ContinuousAt Prod.snd ((1 : ℝ), (1 : ℝ))).eventually
    (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num))] with p hs
  exact congrArg (fun T : B H => (Tr (T : L H)).re)
    (cfc_weightedScalar_eq (hKnn p.1) hs).symm
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
