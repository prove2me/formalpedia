-- Prove2me | solution 1 for Formalism.L2.G.Pend.lamB_yMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:52:11.016053+00:00
-- url     : https://prove2.me/submissions/1dc7a477-e6a9-4b1d-8bda-fd4b4640601a

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc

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
theorem _root_.solution (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    (yMat X Kc j v s).map (lamB X Kc j B) = yMat X Kc j v s := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.map_apply]
  show lamB X Kc j B (MvPolynomial.C _) = _
  unfold lamB
  rw [MvPolynomial.aeval_C]
  rfl
end Formalism.L2.G.Pend
