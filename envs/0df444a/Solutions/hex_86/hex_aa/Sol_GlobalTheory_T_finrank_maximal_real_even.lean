-- Prove2me | solution 1 for GlobalTheory.T.finrank_maximal_real_even
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:42:08.932751+00:00
-- url     : https://prove2.me/submissions/16cb024a-7a1e-45df-babb-c9991d7bf307

import Mathlib
import Definitions.hex_b6.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankMaximalRealEven
import Mathlib
import Definitions.hex_40.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_Imports
import Definitions.hex_71.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankMaximalRealEvenStatement
import Theorems.hex_01.hex_d4.Thm_GlobalTheory_RealGal_QCM_even_finrank_maximalRealSubfield
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
theorem solution : ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] (Q : GlobalTheory.RealGal.QCM E Ω), Even (Module.finrank ℚ (maximalRealSubfield Q.K)) := by
  first | exact @GlobalTheory.RealGal.QCM.even_finrank_maximalRealSubfield | exact GlobalTheory.RealGal.QCM.even_finrank_maximalRealSubfield | (intros; apply GlobalTheory.RealGal.QCM.even_finrank_maximalRealSubfield <;> assumption)
