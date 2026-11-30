-- Prove2me | solution 1 for GlobalTheory.Glue.EvInj.dvd_C_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:08:02.741636+00:00
-- url     : https://prove2.me/submissions/76fe400f-077e-4f15-acf7-7fed3a846b8a

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisInvariantValuationIntegersEqIntegral
import Definitions.hex_9c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResidueLinearDisjointnessCoeffLtOneStatement
import Definitions.hex_e9.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralBasisOfIntegralAlgebraicElementsStatement
import Definitions.hex_30.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamifiedDivisibilityOfUnramifiedDivisibilityStatement
import Definitions.hex_80.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesCongIffCoeffAndIsUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups NNReal
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.EvInj
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.Glue.EvInj
theorem _root_.solution (k : ℕ) (z : ℤ_[p]) : (p : Lau p) ^ k ∣ HahnSeries.C z ↔ (p : ℤ_[p]) ^ k ∣ z := by
  rw [GlobalTheory.K5.Basic.natCast_pow_dvd_iff]
  constructor
  · intro h; simpa [HahnSeries.C_apply, HahnSeries.coeff_single] using h 0
  · intro h m
    by_cases hm : m = 0
    · simpa [hm, HahnSeries.C_apply, HahnSeries.coeff_single] using h
    · simp [hm, HahnSeries.C_apply, HahnSeries.coeff_single]
end GlobalTheory.Glue.EvInj
