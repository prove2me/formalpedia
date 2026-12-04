-- Prove2me | solution 1 for GlobalTheory.PlaceBallNormLemmas.norm_aut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:12:59.159624+00:00
-- url     : https://prove2.me/submissions/dde1d5af-394f-49e6-a821-734888f28257

import Definitions.hex_65.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwoClassFrameHasLevelSetting
import Definitions.hex_74.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockPairCycPow
import Definitions.hex_fc.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseRangeOfIsAlgClosed
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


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
open NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.PlaceBallNormLemmas
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.PlaceBallNormLemmas
theorem _root_.solution (σ : PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l) (x : PadicAlgCl l) : ‖σ x‖ = ‖x‖ :=
  (spectralNorm_eq_of_equiv σ x).symm
end GlobalTheory.PlaceBallNormLemmas
