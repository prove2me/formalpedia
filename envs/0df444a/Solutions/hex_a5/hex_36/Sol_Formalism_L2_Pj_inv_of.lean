-- Prove2me | solution 1 for Formalism.L2.Pj.inv_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:57:20.804084+00:00
-- url     : https://prove2.me/submissions/b1d2ccfc-03bf-4b21-8ce5-17e6c76d6d1c

import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_ProjectiveLattices_MapRingEquivTransApply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_c7.hex_e9.Thm_Formalism_L2_Pj_isCoreIso_of_cx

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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions MeasureTheory
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.Pj
theorem _root_.solution (hp : ParTr D) (hc : CxIndep D) : INV D := by
  intro T T' h h' j hj
  obtain ⟨U, V, dict, mu, Kf, h'', fe, Φ, pl, A⟩ := hp T T' h h' j hj
  exact ⟨_, _, _, A.trans (isCoreIso_of_cx hc { T' with U := U, V := V, dict := dict, mu := mu, Kf := Kf } T'.U T'.V T'.dict T'.mu
    T'.Kf h''.toLawsM h'.toLawsM j hj)⟩
end Formalism.L2.Pj
