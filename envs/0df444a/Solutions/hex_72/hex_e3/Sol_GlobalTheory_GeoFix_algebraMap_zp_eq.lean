-- Prove2me | solution 1 for GlobalTheory.GeoFix.algebraMap_zp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:30:12.094387+00:00
-- url     : https://prove2.me/submissions/4d5c876c-8c60-49e9-bd0d-3ec135faec9c

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesAndDerivUniqueOfCoefficients
import Definitions.hex_c4.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompletedLaurentIsDVRStatement
import Definitions.hex_03.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnramifiedIntegersAdicComplete
import Definitions.hex_c2.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapZpInjective
import Theorems.hex_27.hex_5b.Thm_GlobalTheory_K5_o0_isAdicComplete_span_p


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.K5 GlobalTheory.Glue
open GlobalTheory GlobalTheory.GeoFix
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.GeoFix
theorem _root_.solution (m : ℤ_[p]) :
    algebraMap ℤ_[p] (O0 p) m = algebraMap (Lau p) (O0 p) (HahnSeries.C m) := by
  have hH := (o0_isAdicComplete_span_p p).toIsHausdorff
  refine sub_eq_zero.1 (hH.haus' _ fun K => ?_)
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hs := PadicInt.appr_spec K m
  rw [Ideal.mem_span_singleton] at hs
  obtain ⟨u, hu⟩ := hs
  have hm : m = (m.appr K : ℤ_[p]) + (p : ℤ_[p]) ^ K * u := by rw [← hu]; ring
  refine ⟨algebraMap ℤ_[p] (O0 p) u - algebraMap (Lau p) (O0 p) (HahnSeries.C u), ?_⟩
  conv_lhs => rw [hm]
  simp only [map_add, map_mul, map_pow, map_natCast]
  ring
end GlobalTheory.GeoFix
