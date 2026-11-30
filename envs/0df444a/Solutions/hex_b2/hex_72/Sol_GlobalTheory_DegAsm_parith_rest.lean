-- Prove2me | solution 1 for GlobalTheory.DegAsm.parith_rest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:27:49.924393+00:00
-- url     : https://prove2.me/submissions/634cedca-100c-48cf-b469-1e0099de6aae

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
theorem _root_.solution (r : ℕ) (hr : 1 ≤ r) (c f Del Db NT U : ℝ) (hc : c ≤ 4 * r) (hU : 1 ≤ U) (h8 : 8 ^ (r + 1) ≤ U)
    (hf : f ^ 2 ≤ U) (hD : 1 ≤ Del) (hDU : Del ≤ U) (hN : 0 ≤ NT) (hNU : NT ≤ U) (hDb : 0 ≤ Db) (hDbU : Db ≤ U ^ r) :
    8 ^ (r + 1) * f ^ 2 * Del ^ (3 * c + 6) * NT ^ 2 * (Db * Del * NT) ^ (10000 * (r + 1) ^ 3) ≤ U ^ (250000 * r ^ 4) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : Del ^ (3 * c + 6) ≤ U ^ (18 * r) := by
    calc Del ^ (3 * c + 6) ≤ Del ^ ((18 * r : ℕ) : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hD; push_cast; linarith
      _ = Del ^ (18 * r) := Real.rpow_natCast _ _
      _ ≤ _ := by gcongr
  calc _ ≤ U * U * U ^ (18 * r) * U ^ 2 * (U ^ r * U * U) ^ (10000 * (r + 1) ^ 3) := by gcongr
    _ = U ^ (4 + 18 * r + (r + 2) * (10000 * (r + 1) ^ 3)) := by
        rw [show U ^ r * U * U = U ^ (r + 2) by ring, ← pow_mul, pow_add, pow_add]; ring
    _ ≤ _ := by
        apply pow_le_pow_right₀ hU
        have a1 : (r + 1) ^ 3 ≤ (2 * r) ^ 3 := by gcongr; omega
        have a2 : (r + 2) * (10000 * (r + 1) ^ 3) ≤ (3 * r) * (10000 * (2 * r) ^ 3) := by gcongr; omega
        have a3 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
        have a4 : (3 * r) * (10000 * (2 * r) ^ 3) = 240000 * r ^ 4 := by ring
        omega
end GlobalTheory.DegAsm
