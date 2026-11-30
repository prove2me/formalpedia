-- Prove2me | solution 1 for GlobalTheory.DegAsm.parith_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:27:42.901318+00:00
-- url     : https://prove2.me/submissions/309d8ace-1722-4862-914c-d23a5d2aedbe

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_0a.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AdaptSelf
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PairBdNonneg
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_c5.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumPairBdMulDatBdLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt GlobalTheory.DegAsm
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegAsm
namespace GlobalTheory.DegAsm
theorem _root_.solution (x x' Del Del' e : ℝ) (hx : 0 < x) (hx' : 0 < x') (hD : 0 ≤ Del) (hD' : 0 ≤ Del') :
    (x * x') ^ e * ((Del / x) ^ e * (Del' / x') ^ e) = Del ^ e * Del' ^ e := by
  rw [Real.mul_rpow hx.le hx'.le, Real.div_rpow hD hx.le, Real.div_rpow hD' hx'.le]
  have := Real.rpow_pos_of_pos hx e
  have := Real.rpow_pos_of_pos hx' e
  field_simp
end GlobalTheory.DegAsm
