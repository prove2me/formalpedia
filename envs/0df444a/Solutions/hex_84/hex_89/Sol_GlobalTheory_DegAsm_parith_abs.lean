-- Prove2me | solution 1 for GlobalTheory.DegAsm.parith_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:27:18.240187+00:00
-- url     : https://prove2.me/submissions/a6e94a52-3ff9-4e56-98ae-161405e13c01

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
theorem _root_.solution (k r : ℕ) (A B S Ch : ℝ) (hA : 1 ≤ A) (hAB : A ≤ B) (hS : 1 ≤ S) (hCh : 300000 ≤ Ch)
    (hk : 300000 * r ^ 4 ≤ k) (E : ℝ) (hE : 0 ≤ E) :
    E * (A * S ^ 2) ^ (300000 * r ^ 4) * S ^ (14 * k) ≤ E * B ^ (Ch * (r : ℝ) ^ 4) * S ^ (16 * (k : ℝ)) := by
  have h1 : A ^ (300000 * r ^ 4) ≤ B ^ (Ch * (r : ℝ) ^ 4) := by
    calc _ ≤ B ^ (300000 * r ^ 4) := by gcongr
      _ = B ^ ((300000 * r ^ 4 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (by linarith); push_cast; gcongr
  have h2 : (S ^ 2) ^ (300000 * r ^ 4) * S ^ (14 * k) ≤ S ^ (16 * (k : ℝ)) := by
    rw [← pow_mul, ← pow_add, show (16 * (k : ℝ)) = ((16 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact pow_le_pow_right₀ hS (by omega)
  have hB : 0 ≤ B := by linarith
  rw [mul_pow, mul_assoc, mul_assoc, mul_assoc]
  gcongr
end GlobalTheory.DegAsm
