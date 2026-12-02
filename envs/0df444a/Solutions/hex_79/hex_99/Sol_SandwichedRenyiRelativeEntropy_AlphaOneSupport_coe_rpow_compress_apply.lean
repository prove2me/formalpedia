-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.coe_rpow_compress_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:55:22.446168+00:00
-- url     : https://prove2.me/submissions/bb6220ed-c198-40fd-91e5-341ab8dc53ac

import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Definitions.hex_5a.hex_ee.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportCompression
import Theorems.hex_4a.hex_04.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_coe_cfc_compress_apply_lm
import Theorems.hex_40.hex_c3.Thm_HaarUnitaryCLM_traceOutLeft_toLinearMap
import Theorems.hex_c5.hex_8e.Thm_HaarUnitaryCLM_traceOutRight_toLinearMap
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_20.hex_14.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_compress_nonneg
attribute [local simp] HaarUnitaryCLM.traceOutLeft_toLinearMap
attribute [local simp] HaarUnitaryCLM.traceOutRight_toLinearMap
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero



set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {A σ : L H} [Nontrivial (supportSpace σ)]
    (hA : 0 ≤ A) (hsupp : SupportLE A σ) (t : ℝ) (x : supportSpace σ) :
    (CFC.rpow (compress σ A) t x : H) = CFC.rpow A t (x : H) := by
  simp only [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real (ha := compress_nonneg hA),
    CFC.rpow_eq_cfc_real (ha := hA)]
  exact coe_cfc_compress_apply_lm hA hsupp (fun r => r ^ t) x
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
