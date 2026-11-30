-- Prove2me | solution 1 for GlobalTheory.AlmostEt.exists_integer_coset_trace_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:42:14.510432+00:00
-- url     : https://prove2.me/submissions/a4d9c3be-ed2f-4083-909e-4a54cecb5a87

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_62.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CosetRepresentativeTraceFixedProperties
import Definitions.hex_e5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumMulCosetRepresentativeTraceEqStatement
import Definitions.hex_1c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerCosetRepresentativeTraceEqOfLtOne
import Theorems.hex_99.hex_ff.Thm_GlobalTheory_AlmostEt_cosetTrace_fixed_props
import Theorems.hex_2f.hex_32.Thm_GlobalTheory_T_sum_mul_cosetRepresentativeTrace_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt
namespace GlobalTheory.AlmostEt
theorem _root_.solution (L : Type) [Field L] (v : Valuation L ℝ≥0) (G : Type) [Group G]
    [MulSemiringAction G L] (hv : ∀ (g : G) (x : L), v (g • x) = v x) (U : Subgroup G)
    [Fintype (G ⧸ U)] (hU : AlmostSep v U) (e : L) (he : ∀ g : G, g • e = e) (he1 : v e < 1) :
    ∃ y ∈ Fix L U, v y ≤ 1 ∧ cosetTrace U y = e := by
  obtain ⟨n, a, b, c, hs, hc⟩ := hU (v e) he1
  have hid := GlobalTheory.T.sum_mul_cosetRepresentativeTrace_eq L v G U n a b c hs 1 (one_mem _)
  simp only [mul_one] at hid

  obtain ⟨i, hi⟩ : ∃ i, v e < v (cosetTrace U (b i)) := by
    by_contra h
    push_neg at h
    have : v (∑ i, a i * cosetTrace U (b i)) ≤ v e := by
      apply v.map_sum_le
      intro i _
      rw [v.map_mul]
      calc v (a i) * v (cosetTrace U (b i)) ≤ 1 * v (cosetTrace U (b i)) :=
            mul_le_mul_of_nonneg_right (hs.a_le i) zero_le
        _ = v (cosetTrace U (b i)) := one_mul _
        _ ≤ v e := h i
    rw [hid] at this
    exact absurd hc (not_lt.mpr this)
  set t := cosetTrace U (b i) with ht
  have hfix := GlobalTheory.AlmostEt.cosetTrace_fixed_props L v G hv U (b i) (hs.b_mem i)
  have ht0 : t ≠ 0 := by
    intro h0; rw [h0, v.map_zero] at hi; exact absurd hi (not_lt.mpr zero_le)
  have hvt0 : v t ≠ 0 := by rwa [Ne, Valuation.zero_iff]
  have hq : ∀ g : G, g • (e / t) = e / t := by
    intro g
    rw [smul_div₀', he g, hfix.1 g]
  refine ⟨e / t * b i, ?_, ?_, ?_⟩
  · have hb := hs.b_mem i
    intro m
    rw [smul_mul', hb m]
    congr 1
    exact hq (m : G)
  · rw [v.map_mul, map_div₀]
    calc v e / v t * v (b i) ≤ 1 * 1 := by
          apply mul_le_mul' _ (hs.b_le i)
          rw [div_le_one₀ (pos_iff_ne_zero.mpr hvt0)]
          exact hi.le
      _ = 1 := one_mul 1
  · rw [hfix.2.2 (e / t) hq, div_mul_cancel₀ e ht0]
end GlobalTheory.AlmostEt
