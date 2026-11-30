-- Prove2me | solution 1 for Formalism.L2.G.Pend.ec_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:35:24.908548+00:00
-- url     : https://prove2.me/submissions/e18ef8b5-f511-4273-9824-5be089d3a7e5

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Theorems.hex_a0.hex_67.Thm_Formalism_L2_G_Pend_cf_mul_cf_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
  (j : ℕ) (B : ∀ v : X.Pl, GL (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v))
namespace Formalism.L2.G.Pend
theorem _root_.solution (v : X.Pl) (s : Fin (X.G.P.n' v)) : ec X Kc j B v s ≠ 0 := by
  intro h
  have h1 := congrArg Matrix.det (cf_mul_cf_inv X Kc j B v s)
  rw [Matrix.det_mul, Matrix.det_one] at h1
  unfold ec at h
  rw [h, mul_zero] at h1
  exact zero_ne_one h1
end Formalism.L2.G.Pend
