-- Prove2me | solution 1 for Formalism.L2.Ker.lc_sqAct_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:28:36.067257+00:00
-- url     : https://prove2.me/submissions/c7b90c7a-5e55-436a-af27-2da502e9bdd6

import Mathlib
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_39.hex_e7.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_TensorFockHolds
import Definitions.hex_dc.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LowerTieChain
import Theorems.hex_d7.hex_dd.Thm_Formalism_L2_Ker_lc_rowAct_comp
import Theorems.hex_ea.hex_03.Thm_Formalism_BasicNotions_detPow_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility Formalism.REAL
variable {N n : ℕ} (hN : N = n + 1) (l : DomWeight N) (s : DomWeight n)
namespace Formalism.L2.Ker
theorem _root_.solution {k : ℕ} (m : DomWeight k) (g h : GL (Fin k) ℂ) (f : MvPolynomial (Fin k × Fin k) ℂ) :
    sqAct ℂ k m (g * h) f = sqAct ℂ k m g (sqAct ℂ k m h f) := by
  unfold sqAct
  rw [map_smul, smul_smul, lc_rowAct_comp, Matrix.GeneralLinearGroup.coe_mul, Matrix.transpose_mul, detPow_mul]
end Formalism.L2.Ker
