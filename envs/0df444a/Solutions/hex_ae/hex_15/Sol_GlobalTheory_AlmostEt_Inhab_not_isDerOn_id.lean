-- Prove2me | solution 1 for GlobalTheory.AlmostEt.Inhab.not_isDerOn_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:50:27.584937+00:00
-- url     : https://prove2.me/submissions/361f4314-9104-4c4e-a45a-90cbbac15d0f

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne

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
namespace GlobalTheory.AlmostEt.Inhab
theorem _root_.solution :
    ¬ IsDerOn (⊤ : Subalgebra ℚ (Polynomial ℚ)) (id : Polynomial ℚ → Polynomial ℚ) := by
  intro h
  simpa using h.alg 1
end GlobalTheory.AlmostEt.Inhab
