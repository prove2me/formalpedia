-- Prove2me | solution 1 for Formalism.L2.KerInert.PullbackComparison.eval_RP
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:04:14.242715+00:00
-- url     : https://prove2.me/submissions/fb244e3e-d573-4c46-865c-aba92295b876

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Theorems.hex_c9.hex_55.Thm_Formalism_L2_KerInert_PullbackComparison_iter_expand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MvPolynomial Classical
variable (D : D7) {N N' : ℕ}
theorem solution (G : VC D N N' → ℂ) (n : ℕ) (z : VC D N N') :
    eval (cz D z) (RP D G n) = iteratedFDeriv ℂ n G 0 (fun _ => z) := by
  rw [iter_expand, RP, map_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  simp [map_prod, mul_comm]
