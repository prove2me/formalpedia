-- Prove2me | solution 1 for GlobalTheory.MomOne.Norm.div_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:37:18.080239+00:00
-- url     : https://prove2.me/submissions/09094110-c5e0-4cc6-af68-b47e33ca388c

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_8f.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MultiplicativeCoordAddAndComplexMulStatement
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallPointMultiplicativeCoordinateExistsUniqueStatement
import Definitions.hex_0a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesMultiplicativeShiftCompAndSubstStatement
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_46.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpBinomialPowerSubOneSeriesIntegralityCompositio
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Definitions.hex_07.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormalisedMultiplicativeChart
import Theorems.hex_ac.hex_c5.Thm_GlobalTheory_MomOne_Norm_norm_qpow
import Theorems.hex_66.hex_49.Thm_GlobalTheory_MomOne_Norm_norm_le
import Theorems.hex_c2.hex_dc.Thm_GlobalTheory_MomOne_OKArith_conj_el
import Theorems.hex_06.hex_b4.Thm_GlobalTheory_MomOne_okArith


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.Norm
variable {q : ℕ} [hq : Fact q.Prime]
variable {d : ℕ} (hd : d.Prime) (h16 : d % 16 = 7) (hs : Split d q)
include hd h16 hs
namespace GlobalTheory.MomOne.Norm
theorem _root_.solution (ι : ℂ ≃+* ℂ_[q]) (n : ℕ) (u b : ℤ) (hb : (q : ℤ) ^ n ∣ b)
    (hc : ‖ι (conj ((u : ℂ) + (b : ℂ) * wK d))‖ ≤ (q : ℝ) ^ (-(n : ℤ))) :
    InOK d (((u : ℂ) + (b : ℂ) * wK d) / (q : ℂ) ^ n) := by
  refine (okArith d q ι hd h16 hs).2.2.1 _ n ⟨u, b, rfl⟩ ?_ hc
  obtain ⟨c, rfl⟩ := hb
  have h1 : ‖ι (((-c : ℤ) : ℂ) + ((2 * c : ℤ) : ℂ) * wK d)‖ ≤ 1 := norm_le hd h16 hs ι ⟨_, _, rfl⟩
  have e : (u : ℂ) + (((q : ℤ) ^ n * c : ℤ) : ℂ) * wK d =
      conj ((u : ℂ) + (((q : ℤ) ^ n * c : ℤ) : ℂ) * wK d) +
        (q : ℂ) ^ n * (((-c : ℤ) : ℂ) + ((2 * c : ℤ) : ℂ) * wK d) := by
    rw [OKArith.conj_el]; push_cast; ring
  rw [e, map_add]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hc ?_)
  rw [map_mul, map_pow, map_natCast, norm_mul, norm_qpow]
  exact mul_le_of_le_one_right (by positivity) h1
end GlobalTheory.MomOne.Norm
