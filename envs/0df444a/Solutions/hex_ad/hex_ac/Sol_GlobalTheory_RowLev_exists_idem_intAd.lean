-- Prove2me | solution 1 for GlobalTheory.RowLev.exists_idem_intAd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T20:31:24.310916+00:00
-- url     : https://prove2.me/submissions/740394e6-b865-4b5d-8229-614b3e86b501

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_61.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralAdeleIdealOfIdealPrincipalAndInter
import Theorems.hex_4c.hex_e4.Thm_GlobalTheory_RowLev_exists_intAd
import Theorems.hex_9b.hex_5c.Thm_GlobalTheory_RowLev_intAd_ext
import Theorems.hex_f8.hex_c0.Thm_GlobalTheory_RowLev_isUnit_intAd
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_00.hex_93.Thm_GlobalTheory_RowLev_Red_map_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S GlobalTheory.RowLev NumberField IsDedekindDomain Matrix
open scoped InnerProductSpace ComplexOrder TensorProduct Pointwise Classical
open GlobalTheory GlobalTheory.RowLev
open Formalism.UG Formalism.UG.P Inhab
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.RowLev
theorem _root_.solution (x : intAd F) : ∃ μ : intAd F, (μ * x) * (μ * x) = μ * x ∧
    (1 - μ * x) * x ∈ Ideal.jacobson (⊥ : Ideal (intAd F)) := by
  classical
  have hx2 : ∀ v, (x : Af F) v ∈ v.adicCompletionIntegers F := x.2
  have hle : ∀ v, Valued.v ((x : Af F) v) ≤ 1 := fun v => by
    have := hx2 v
    rwa [HeightOneSpectrum.mem_adicCompletionIntegers] at this
  obtain ⟨μ, hμ⟩ := exists_intAd
    (fun v => if Valued.v ((x : Af F) v) = 1 then ((x : Af F) v)⁻¹ else 0)
    (fun v => by
      split_ifs with h
      · rw [map_inv₀, h, inv_one]
      · rw [map_zero]
        exact zero_le)
  have hprod : ∀ v, ((μ * x : intAd F) : Af F) v =
      if Valued.v ((x : Af F) v) = 1 then 1 else 0 := by
    intro v
    show (μ : Af F) v * (x : Af F) v = _
    rw [hμ v]
    split_ifs with h
    · refine inv_mul_cancel₀ fun h0 => ?_
      rw [h0, map_zero] at h
      exact zero_ne_one h
    · exact zero_mul _
  refine ⟨μ, intAd_ext fun v => ?_, Ideal.mem_jacobson_bot.2 fun y => isUnit_intAd _ fun v => ?_⟩
  · show ((μ * x : intAd F) : Af F) v * ((μ * x : intAd F) : Af F) v = ((μ * x : intAd F) : Af F) v
    rw [hprod v]
    split_ifs <;> simp
  · have hy2 : ∀ w, (y : Af F) w ∈ w.adicCompletionIntegers F := y.2
    have hyle : Valued.v ((y : Af F) v) ≤ 1 := by
      have := hy2 v
      rwa [HeightOneSpectrum.mem_adicCompletionIntegers] at this
    show Valued.v ((1 - ((μ * x : intAd F) : Af F) v) * (x : Af F) v * (y : Af F) v + 1) = 1
    by_cases h : Valued.v ((x : Af F) v) = 1
    · rw [hprod v, if_pos h, sub_self, zero_mul, zero_mul, zero_add, map_one]
    · rw [hprod v, if_neg h, sub_zero, one_mul, add_comm]
      apply Valuation.map_one_add_of_lt
      rw [map_mul]
      calc Valued.v ((x : Af F) v) * Valued.v ((y : Af F) v) ≤ Valued.v ((x : Af F) v) * 1 :=
            by gcongr
        _ < 1 := by
            rw [mul_one]
            exact lt_of_le_of_ne (hle v) h
end GlobalTheory.RowLev
