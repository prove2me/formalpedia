-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.ent_size_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:51:15.329614+00:00
-- url     : https://prove2.me/submissions/1670fa8e-2e2b-4e04-b5a2-e0359939c793

import Definitions.hex_27.hex_e9.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitPlaces
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_4a.hex_18.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitAdmissibleOfSplitBound
import Theorems.hex_98.hex_5b.Thm_Formalism_MainNotions_DIV_Inh_ent_nu_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces
variable {D : D7}
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (E E' : Ent D) (u : D.what₂.Word) (i : ℕ) (hi : i < D.R.m) (z : OrbitPlaces.Pl D) : E.size u i z = E'.size u i z := by
  unfold Ent.size
  rw [ent_nu_eq E E' u i hi z]
end Formalism.MainNotions.DIV.Inh
