-- Prove2me | solution 1 for Formalism.MainNotions.J.shift_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:01:05.992218+00:00
-- url     : https://prove2.me/submissions/4a82b720-ea6f-428d-bb8b-5382f5b16fba

import Definitions.hex_5d.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLm
import Definitions.hex_db.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_AlcoveOf
import Definitions.hex_3e.hex_dd.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLo
import Theorems.hex_ea.hex_80.Thm_Formalism_MainNotions_J_nums_basic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution {D : D7} {L : SizeData₂ D} {Cn cL : ℝ} (hcL : 1 ≤ cL) (hN : NumsL D L Cn cL) (u : D.what₂.Word) (i : ℕ)
    (hi : i ≤ D.R.m) : ((i * (D.R.t + 1) / 2 : ℕ) : ℝ) ≤ L.sc.b' := by
  have h1 : i * (D.R.t + 1) / 2 ≤ D.R.N D.R.m :=
    calc i * (D.R.t + 1) / 2 ≤ i * (D.R.t + 1) := Nat.div_le_self _ _
      _ ≤ D.R.m * (D.R.t + 1) := Nat.mul_le_mul_right _ hi
      _ ≤ D.R.k + D.R.m * (D.R.t + 1) := Nat.le_add_left _ _
      _ = D.R.N D.R.m := rfl
  have h2 : ((i * (D.R.t + 1) / 2 : ℕ) : ℝ) ≤ (D.R.N D.R.m : ℝ) := by exact_mod_cast h1
  exact h2.trans (nums_basic hcL u hN).2.1
end Formalism.MainNotions.J
