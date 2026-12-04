-- Prove2me | solution 1 for Formalism.L2.KerInert.ie_embV_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:12:13.280632+00:00
-- url     : https://prove2.me/submissions/1a9232d0-ab09-4b76-ae64-9ce47115b683

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_35.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntEasy
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
variable {D : D7} {N N' : ℕ}
namespace Formalism.L2.KerInert
theorem _root_.solution (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (k : ℕ) (A : Matrix (Fin N') (Fin N) D.host.E) :
    k • embV D (tor0 D cc δ) A = embV D (tor0 D cc δ) (((k : ℕ) : D.host.E) • A) := by
  funext τ i j
  show k • embT D τ (A i j) = embT D τ ((k : D.host.E) * A i j)
  rw [map_mul, map_natCast, nsmul_eq_mul]
end Formalism.L2.KerInert
