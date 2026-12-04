-- Prove2me | solution 1 for Formalism.L2.Ker.lc_sqAct_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:09:37.746142+00:00
-- url     : https://prove2.me/submissions/7dd948bf-b6db-4b5c-a904-e8eb593cb8c5

import Mathlib
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_39.hex_e7.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_TensorFockHolds
import Definitions.hex_dc.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LowerTieChain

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
theorem _root_.solution {k : ℕ} (m : DomWeight k) (g : GL (Fin k) ℂ) (c : ℂ) (f : MvPolynomial (Fin k × Fin k) ℂ) :
    sqAct ℂ k m g (c • f) = c • sqAct ℂ k m g f := by
  unfold sqAct
  rw [map_smul, smul_comm]
end Formalism.L2.Ker
