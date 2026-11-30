-- Prove2me | solution 1 for GlobalTheory.SignedHC.GridData.nearMid_of_ceil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:20:16.940784+00:00
-- url     : https://prove2.me/submissions/3937e8fc-9dc1-4bbe-9b7b-81f0c9fb9cb6

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC
open GlobalTheory.SignedHC.GridData
variable (G : GridData)
namespace GlobalTheory.SignedHC.GridData
theorem _root_.solution (h : ∀ i ∈ Icc 1 G.m, G.cen i = ⌈G.mid i⌉ - 1) : G.NearMid := by
  intro i hi
  have h1 := Int.le_ceil (G.mid i)
  have h2 := Int.ceil_lt_add_one (G.mid i)
  rw [h i hi, abs_le]; push_cast; constructor <;> linarith
end GlobalTheory.SignedHC.GridData
