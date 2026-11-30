-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.nu_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:27:57.819762+00:00
-- url     : https://prove2.me/submissions/7f476022-a3f3-440a-bf2e-63f23244f0ec

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_27.hex_e9.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitPlaces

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
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau)
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (hk : 0 < D.R.k) :
    ((D.R.t : ℚ) + 3) / 2 < (D.hcW u τ).u ⟨D.R.k - 1, by omega⟩ + nuE D τ 0 := by
  have hm : 0 < D.R.m := lt_of_lt_of_le (by norm_num) D.R.two_le_m
  have h1 := (D.hcW u τ).u_last_gt hk hm
  have h2 := (D.hcW u τ).gap_be ⟨0, hm⟩
  have he : nuE D τ 0 = (D.hcW u τ).e ⟨0, hm⟩ := by
    unfold nuE
    rw [dif_pos hm, D.hcW_e u τ]
  rw [he]
  linarith
end Formalism.MainNotions.DIV.Inh
