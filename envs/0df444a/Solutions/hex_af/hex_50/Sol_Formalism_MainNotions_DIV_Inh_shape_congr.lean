-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.shape_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:01:59.73765+00:00
-- url     : https://prove2.me/submissions/faae92ab-c08e-4865-aa38-b7b4501d5e2f

import Definitions.hex_27.hex_e9.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitPlaces
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_4a.hex_18.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitAdmissibleOfSplitBound
import Theorems.hex_89.hex_0d.Thm_Formalism_MainNotions_DIV_Inh_ent_size_eq
import Theorems.hex_59.hex_f3.Thm_Formalism_MainNotions_DIV_Inh_ent_row_eq
import Theorems.hex_a2.hex_5a.Thm_Formalism_MainNotions_DIV_Inh_ent_cap_eq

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
variable {L : SizeData₂ D} {X : Inst D L}
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution {E : Ent D} (h : Shape D L X E) (E' : Ent D) : Shape D L X E' where
  wpos := h.wpos
  low := fun u i hi z hz => by
    rw [ent_size_eq E' E u i hi z]
    exact h.low u i hi z hz
  top := fun u i hi z hz => by
    rw [ent_size_eq E' E u i hi z, ent_row_eq E' E u i hi z]
    exact h.top u i hi z hz
  top1 := fun u i hi z hz => by
    rw [ent_row_eq E' E u i hi z]
    exact h.top1 u i hi z hz
  sizeA := fun u i hi z => by
    rw [ent_size_eq E' E u i hi z]
    exact h.sizeA u i hi z
  rankA := h.rankA
  xa := h.xa
  capW := fun u i hi z => by
    rw [ent_cap_eq E' E u i hi z]
    exact h.capW u i hi z
  alG := fun u i hi t ht => by
    rw [ent_row_eq E' E u i hi, ent_row_eq E' E u i hi]
    exact h.alG u i hi t ht
  capG := fun u i hi z => by
    rw [ent_cap_eq E' E u i hi z]
    exact h.capG u i hi z
end Formalism.MainNotions.DIV.Inh
