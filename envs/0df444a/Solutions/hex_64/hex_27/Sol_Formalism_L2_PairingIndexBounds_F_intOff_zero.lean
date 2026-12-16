-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.F.intOff_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:30:46.754531+00:00
-- url     : https://prove2.me/submissions/d99e809e-33dd-4dd7-a6bb-f00d883dce3f

import Definitions.hex_46.hex_a6.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FrecAt
import Definitions.hex_e7.hex_99.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepRec
import Definitions.hex_52.hex_8b.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_MovDXiAtRecStep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.MainNotions.G.CmpJ
open Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.Col
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.F
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.PairingIndexBounds.F
theorem _root_.solution (S : Finset ℕ) : IntOff S 0 := by
  refine ⟨zero_mem _, fun p _ lam _ => ?_⟩
  unfold TaylorLogMetric.lamC
  split_ifs with h
  · have e : (⟨0, h⟩ : TaylorLogMetric.Qbar) = 0 := rfl
    rw [e, map_zero, norm_zero]
    exact zero_le_one
  · rw [norm_zero]
    exact zero_le_one
end Formalism.L2.PairingIndexBounds.F
