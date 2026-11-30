-- Prove2me | solution 1 for Formalism.L2.Pj.recPJ_pt_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:47:19.52678+00:00
-- url     : https://prove2.me/submissions/a92ddc7b-dbc7-4f2c-b91d-6dbe196b5742

import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_1b.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecPJThAllNeBot
import Theorems.hex_ac.hex_d0.Thm_Formalism_L2_Pj_In66_liesTotal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
variable {D : D7}
variable (T : Top D)
variable {T} (h : LawsP T)
namespace Formalism.L2.Pj
theorem _root_.solution (j : ℕ) (hj : InR D j) (la : HeightOneSpectrum (𝓞 T.Q.c.F)) :
    Nonempty ((recPJ h j hj).Pt la) := by
  obtain ⟨S, io, e, ho, y, hy⟩ := h.ptNe j hj la
  obtain ⟨η, hη⟩ := T.G.liesTotal h.points_condition h.bc66 hj la S io e ho y hy
  exact ⟨PtV.mk la ho y hy η hη⟩
end Formalism.L2.Pj
