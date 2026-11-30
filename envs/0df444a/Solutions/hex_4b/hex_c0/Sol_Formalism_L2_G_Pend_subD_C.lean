-- Prove2me | solution 1 for Formalism.L2.G.Pend.subD_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:00:25.377765+00:00
-- url     : https://prove2.me/submissions/5cf67950-1f98-4942-9917-324cc987e276

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Theorems.hex_30.hex_44.Thm_Formalism_L2_G_Pend_alg_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
namespace Formalism.L2.G.Pend
theorem _root_.solution (j : ℕ) (a : X.G.Kf) : subD X Kc j (MvPolynomial.C a) = cD X Kc j (algebraMap X.G.Kf Kc a) := by
  rw [← alg_eq, ← MvPolynomial.algebraMap_eq]
  exact AlgHom.commutes _ _
end Formalism.L2.G.Pend
