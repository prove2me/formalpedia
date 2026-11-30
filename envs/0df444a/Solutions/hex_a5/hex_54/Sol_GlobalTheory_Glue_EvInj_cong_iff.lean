-- Prove2me | solution 1 for GlobalTheory.Glue.EvInj.cong_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:07:00.437413+00:00
-- url     : https://prove2.me/submissions/84185da8-662e-48cc-8cd6-94dd706c8bb8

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
variable (v : Valuation Ω ℝ≥0)
namespace GlobalTheory.Glue.EvInj
theorem _root_.solution (hv : ∀ x, v x ≤ 1 ↔ IsInt p x) (hp0 : 0 < v (p : Ω)) (k : ℕ) (y : Ω) :
    Cong p k y 0 ↔ v y ≤ v (p : Ω) ^ k := by
  have hpk : (p : Ω) ^ k ≠ 0 := by
    intro h
    have := congrArg v h
    rw [map_pow, map_zero] at this
    exact (pow_pos hp0 k).ne' this
  constructor
  · rintro ⟨z, hz, e⟩
    rw [sub_zero] at e
    rw [e, map_mul, map_pow]
    exact mul_le_of_le_one_right zero_le' ((hv z).2 hz)
  · intro hy
    refine ⟨y / (p : Ω) ^ k, (hv _).1 ?_, by rw [sub_zero]; field_simp⟩
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ hy zero_le'
end GlobalTheory.Glue.EvInj
