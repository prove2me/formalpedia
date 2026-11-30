-- Prove2me | solution 1 for Formalism.L2.G.Pend.alg_det_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:31:55.823131+00:00
-- url     : https://prove2.me/submissions/78c5a57f-38bf-4f2d-babe-dd65d6ed9e24

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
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
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] (v : X.Pl) (s : Fin (X.G.P.n' v)) (M : Matrix n n (X.G.P.Qq v)) :
    algebraMap X.G.Kf Kc (M.map fun x => X.G.P.ι v ((X.G.P.σ v ^ s.val) x)).det = tw X Kc v s M.det :=
  (RingHom.map_det (algebraMap X.G.Kf Kc) _).trans (RingHom.map_det (tw X Kc v s) M).symm
end Formalism.L2.G.Pend
