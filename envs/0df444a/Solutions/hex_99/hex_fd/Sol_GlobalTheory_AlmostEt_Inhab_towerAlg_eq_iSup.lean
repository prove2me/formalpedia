-- Prove2me | solution 1 for GlobalTheory.AlmostEt.Inhab.towerAlg_eq_iSup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:51:10.231456+00:00
-- url     : https://prove2.me/submissions/57f98618-eb7c-4ffb-863d-75015e761ee9

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Theorems.hex_8e.hex_9b.Thm_GlobalTheory_AlmostEt_Inhab_zS_mem
import Theorems.hex_55.hex_d9.Thm_GlobalTheory_AlmostEt_Inhab_qS_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AlmostEt GlobalTheory.AlmostEt.Inhab
open GlobalTheory.K5
variable {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.AlmostEt.Inhab
theorem _root_.solution (T : Tower p Ω) : towerAlg T = ⨆ n, levelAlg T n := by
  refine le_antisymm (Algebra.adjoin_le ?_) (iSup_le fun n => Algebra.adjoin_mono ?_)
  · rintro x (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact le_iSup (levelAlg T) n (zS_mem T n)
    · exact le_iSup (levelAlg T) n (qS_mem T n)
  · rintro x (rfl | rfl)
    · exact Or.inl ⟨n, rfl⟩
    · exact Or.inr ⟨n, rfl⟩
end GlobalTheory.AlmostEt.Inhab
