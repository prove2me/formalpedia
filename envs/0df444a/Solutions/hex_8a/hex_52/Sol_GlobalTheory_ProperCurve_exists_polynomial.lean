-- Prove2me | solution 1 for GlobalTheory.ProperCurve.exists_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:29:50.648602+00:00
-- url     : https://prove2.me/submissions/ba331980-bff2-49d6-bb36-e152d34a985c

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_13.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsLineBundleExtension
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalSubringGenericPoint
import Theorems.hex_8e.hex_45.Thm_GlobalTheory_ProperCurve_mem_of_polynomial_mem
import Theorems.hex_f7.hex_be.Thm_GlobalTheory_ProperCurve_polynomial_mem
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Polynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ProperCurve
variable {k K : Type} [Field k] [Field K]
variable [Algebra k[X] K]
namespace GlobalTheory.ProperCurve
theorem _root_.solution [Algebra.IsAlgebraic k[X] K] {a : K} (ha : a ≠ 0) :
    ∃ p : k[X], p ≠ 0 ∧ ∀ q : k[X], p ∣ q → q.natDegree ≠ 0 → ∀ V : ValuationSubring K,
      (∀ c : k, algebraMap k[X] K (C c) ∈ V) → V.valuation a < 1 →
        V.valuation (algebraMap k[X] K q) ≠ 1 := by
  obtain ⟨b, hb, p, hp, e⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := k[X]) a).exists_nonzero_eq_adjoin_mul
    (mem_nonZeroDivisors_of_ne_zero ha)
  refine ⟨p, hp, ?_⟩
  rintro _ ⟨r, rfl⟩ hq V hV h h1
  have hX := mem_of_polynomial_mem V hV hq ((V.valuation_le_one_iff _).1 h1.le)
  have hp := polynomial_mem V hV hX
  have hbV : b ∈ V := by
    clear e
    induction hb using Algebra.adjoin_induction with
    | mem x hx => obtain rfl : x = a := hx; exact (V.valuation_le_one_iff _).1 h.le
    | algebraMap r => exact hp r
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  rw [map_mul, ← e, mul_assoc, map_mul] at h1
  exact (mul_lt_one_of_lt_of_le h ((V.valuation_le_one_iff _).2 (mul_mem hbV (hp r)))).ne h1
end GlobalTheory.ProperCurve
