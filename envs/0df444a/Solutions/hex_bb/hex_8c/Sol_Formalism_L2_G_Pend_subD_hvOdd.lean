-- Prove2me | solution 1 for Formalism.L2.G.Pend.subD_hvOdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T20:46:20.562332+00:00
-- url     : https://prove2.me/submissions/26127e18-7087-4fb2-bd4d-bd907127f044

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
import Theorems.hex_98.hex_57.Thm_Formalism_L2_G_Pend_map_catM
import Theorems.hex_9b.hex_58.Thm_Formalism_L2_G_Pend_subD_yL
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_84.hex_ba.Thm_Formalism_L2_G_Pend_ySub_odd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
namespace Formalism.L2.G.Pend
theorem _root_.solution (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) (hs : IsOddPos s)
    (x : Fin (NN X.G.P.m X.t j) → ℕ → X.G.Kf) (c : ℕ) (h : Fin c → ℕ) :
    subD X Kc j (hvOdd X j v s x c h) =
      ∏ k, (catM (h k) (YtMat X Kc j v s).adjugate fun a i => algebraMap X.G.Kf (DA X Kc j) (x a i)).det := by
  unfold hvOdd
  rw [map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [AlgHom.map_det]
  congr 1
  have := map_catM (subD X Kc j : (X.Pj j).Xsp →+* DA X Kc j) (h k) (yL X j v s) fun a i => MvPolynomial.C (x a i)
  rw [show (subD X Kc j).mapMatrix (catM (h k) (yL X j v s) fun a i => MvPolynomial.C (x a i)) =
    (catM (h k) (yL X j v s) fun a i => MvPolynomial.C (x a i)).map (subD X Kc j : (X.Pj j).Xsp →+* DA X Kc j) from rfl,
    this]
  congr 1
  · exact (subD_yL X Kc j v s).trans (ySub_odd X Kc j v s hs)
  · funext a i
    exact (subD X Kc j).commutes (x a i)
end Formalism.L2.G.Pend
