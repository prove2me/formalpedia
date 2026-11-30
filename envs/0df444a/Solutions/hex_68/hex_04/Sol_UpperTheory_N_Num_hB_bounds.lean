-- Prove2me | solution 1 for UpperTheory.N.Num.hB_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:23:59.50915+00:00
-- url     : https://prove2.me/submissions/8bc145f7-60e2-4f73-a5c6-082aecd865bb

import Mathlib
import Definitions.hex_2e.hex_ba.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumParameters
import Definitions.hex_d5.hex_cf.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumBounds
import Definitions.hex_3f.hex_65.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumCost
import Theorems.hex_9d.hex_1e.Thm_UpperTheory_N_Num_one_le_b
import Theorems.hex_5a.hex_68.Thm_UpperTheory_N_Num_sizes_le_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism Formalism.BasicNotions
open UpperTheory UpperTheory.N UpperTheory.N.Num
variable {D : D7}
namespace UpperTheory.N.Num
theorem _root_.solution (L : SizeData₂ D) (P : ParameterChoice' D L) :
    L.sc.b ≤ L.sc.b + L.Sc + L.etaSz + D.R.t + 2 ∧ L.sc.b + L.Sc + L.etaSz + D.R.t + 2 ≤ 6 * L.sc.b := by
  obtain ⟨h1, h2, h3⟩ := sizes_le_b L P
  have hb := one_le_b L
  have := L.Sc_pos
  have := L.etaSz_pos
  have : (0 : ℝ) ≤ D.R.t := Nat.cast_nonneg _
  constructor <;> linarith
end UpperTheory.N.Num
