-- Prove2me | solution 2 for Formalism.L2.SG.Pf.TupGlobApprox.close_of_target
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:49:53.696493+00:00
-- url     : https://prove2.me/submissions/a5a4d8b4-375f-4ac6-9105-e5fcd4472729

import Mathlib
import Definitions.hex_7f.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxMono
import Definitions.hex_3c.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
import Definitions.hex_d6.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CloseOfTarget
import Theorems.hex_6f.hex_f3.Thm_Formalism_L2_SG_Pf_TupGlobApprox_ent_bmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupGlobApprox
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.Pf.ProdEApprox Formalism.L2.SG.Pf.PCount
variable {K : Type*} [CommRing K] {I : Subring K} {n : ℕ}
namespace Formalism.L2.SG.Pf.TupGlobApprox
theorem _root_.solution {t c : K} {x T G : Matrix (Fin n) (Fin n) K} (hxT : x * T = 1) (bx : ∀ i j, t * x i j ∈ I)
    (hG : EntIn (lat I (t * c)) (G - T)) : EntIn (lat I c) (x * G - 1) := by
  have e : x * G - 1 = x * (G - T) := by rw [Matrix.mul_sub, hxT]
  rw [e]
  exact ent_bmul bx hG
end Formalism.L2.SG.Pf.TupGlobApprox
