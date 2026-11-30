-- Prove2me | solution 1 for GlobalTheory.PD.Model.model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:07:45.789134+00:00
-- url     : https://prove2.me/submissions/30800df4-00fd-424e-95b0-631fd363b877

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_5a.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFracOfAdjoinEqTop
import Theorems.hex_8d.hex_43.Thm_GlobalTheory_PD_Model_xs_ne
import Theorems.hex_ea.hex_6d.Thm_GlobalTheory_PD_Model_isPd_xs
import Theorems.hex_01.hex_ca.Thm_GlobalTheory_PD_Model_isBundle_tw
import Theorems.hex_01.hex_3a.Thm_GlobalTheory_PD_Model_isFinCover_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.Model
open GlobalTheory.PD
variable (k : Type) [Field k] (d : ℕ)
namespace GlobalTheory.PD.Model
theorem _root_.solution (k : Type) [Field k] (d : ℕ) :
    IsPd k (xs k d) ∧ IsFinCover k (Fd k d) (xs k d) ∧ ∀ m : ℤ, IsBundle k (xs k d) (tw k (xs k d) m) :=
  ⟨isPd_xs k d, isFinCover_self k (xs k d) (isPd_xs k d), fun m => isBundle_tw k (xs k d) (xs_ne k d) m⟩
end GlobalTheory.PD.Model
