-- Prove2me | solution 1 for Formalism.L2.G.Pend.delF_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:35:36.569405+00:00
-- url     : https://prove2.me/submissions/58247905-4eda-470c-8b14-3214b997b0cf

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Theorems.hex_70.hex_c5.Thm_Formalism_L2_G_Pend_delF_core
import Theorems.hex_30.hex_f4.Thm_Formalism_L2_G_Pend_subD_natAct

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
theorem _root_.solution (j : ℕ) (A : ∀ v : Fin (X.Pj j).nV, GL (Fin ((X.Pj j).m + 1)) ((X.Pj j).Qq v)) (G : (X.Pj j).Xsp)
    (f : MvPowerSeries (X.ZA j) Kc) (hG : GoodG X Kc j G) (hO : OddDeg X j G) :
    GoodG X Kc j ((X.Pj j).natAct A G) ∧
      delF X Kc j ((X.Pj j).natAct A G) (SA X Kc j (glAt X j A) f) = cB X Kc j A • delF X Kc j G f :=
  delF_core X Kc j (glAt X j A) G _ _ (subD_natAct X Kc j A G hO) hG f
end Formalism.L2.G.Pend
