-- Prove2me | solution 1 for Formalism.MainNotions.G.Inhab.Htup_le_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:26:03.132134+00:00
-- url     : https://prove2.me/submissions/af6e0957-681c-4259-81b2-353176d79def

import Definitions.hex_5a.hex_c0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLP
import Definitions.hex_8d.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataRank
import Theorems.hex_77.hex_db.Thm_Formalism_MainNotions_G_Inhab_H0_degree_zero_le_constants
import Theorems.hex_08.hex_6c.Thm_Formalism_MainNotions_G_Inhab_tensorLat_le_const
import Theorems.hex_ce.hex_f6.Thm_Formalism_MainNotions_G_Inhab_tenV_le_const
import Theorems.hex_63.hex_c6.Thm_Formalism_MainNotions_G_Inhab_lamAt_zero
import Theorems.hex_c9.hex_44.Thm_Formalism_MainNotions_G_LatticeSystems_je_extO_lat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Inhab
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p : ℕ} (G : GAtP p) (h0 : ∀ v, G.P.lam0 v = fun _ _ => 0)
include h0
namespace Formalism.MainNotions.G.Inhab
theorem _root_.solution (L : G.P.Tup) (hL : G.P.IsLatTup L) : G.P.Htup L ≤ Submodule.span G.O {1} := by
  refine tenV_le_const G _ fun v => ?_
  unfold Hten
  refine tensorLat_le_const G.O G.Kf _ fun s => ?_
  rw [h0 v, lamAt_zero]
  exact H0_degree_zero_le_constants G.O G.Kf _ _ (LatticeSystems.je_extO_lat G v s.val (L v) (hL v))
end Formalism.MainNotions.G.Inhab
