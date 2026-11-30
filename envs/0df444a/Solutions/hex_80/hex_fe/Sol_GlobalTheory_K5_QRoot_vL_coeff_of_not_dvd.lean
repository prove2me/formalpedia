-- Prove2me | solution 1 for GlobalTheory.K5.QRoot.vL_coeff_of_not_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:10:25.750073+00:00
-- url     : https://prove2.me/submissions/6c2a6b4f-1a7b-4518-b997-e4d6ecaa2cb5

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReparametrizationByTowerParameter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.QRoot
variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ)
namespace GlobalTheory.K5.QRoot
theorem _root_.solution (a : Lau p) (r : ℤ) (h : ¬ (p : ℤ) ^ n ∣ r) : (vL p n a).coeff r = 0 := by
  apply HahnSeries.embDomain_notin_image_support
  rintro ⟨i, -, hi⟩
  exact h ⟨i, hi.symm⟩
end GlobalTheory.K5.QRoot
