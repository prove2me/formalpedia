-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.ent_row_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:35:18.939073+00:00
-- url     : https://prove2.me/submissions/600d5ff4-45d4-4b7a-8e31-1fdf3573de46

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
theorem _root_.solution (E E' : Ent D) (u : D.what₂.Word) (i : ℕ) (hi : i < D.R.m) (z : OrbitPlaces.Pl D) (r : ℕ) :
    E.row u i z r = E'.row u i z r := by
  unfold Ent.row
  rw [ent_nu_eq E E' u i hi z]
end Formalism.MainNotions.DIV.Inh
