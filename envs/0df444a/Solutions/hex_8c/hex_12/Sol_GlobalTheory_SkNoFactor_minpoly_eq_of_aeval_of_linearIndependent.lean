-- Prove2me | solution 1 for GlobalTheory.SkNoFactor.minpoly_eq_of_aeval_of_linearIndependent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:51:29.726486+00:00
-- url     : https://prove2.me/submissions/7d5f2cd5-bfbb-4d33-a84d-813cb61129ee

import Mathlib
import Definitions.hex_d9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsUnitMemOfSpanBaseChange
import Definitions.hex_cf.hex_f2.Def_GroundTheory_Brauer_BaseChangeCSA
import Definitions.hex_c2.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorRatAlgebraDecompFactorwiseStatement
import Definitions.hex_11.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinpolyEqOfAevalOfLinearIndependent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Polynomial
open GlobalTheory GlobalTheory.SkNoFactor
namespace GlobalTheory.SkNoFactor
theorem _root_.solution {L A : Type} [Field L] [Ring A] [Algebra L A]
    (p : L[X]) (y : A) (hm : p.Monic) (hy : aeval y p = 0)
    (hind : ∀ c : Fin p.natDegree → L, ∑ j, c j • y ^ (j : ℕ) = 0 → c = 0) : minpoly L y = p := by
  have hi : IsIntegral L y := ⟨p, hm, by rwa [← aeval_def]⟩
  have hdvd : minpoly L y ∣ p := minpoly.dvd L y hy
  have hle : p.natDegree ≤ (minpoly L y).natDegree := by
    by_contra hlt
    push_neg at hlt
    have hsum := aeval_eq_sum_range' hlt y
    rw [minpoly.aeval, ← Fin.sum_univ_eq_sum_range (fun i => (minpoly L y).coeff i • y ^ i)] at hsum
    have hc := hind (fun i => (minpoly L y).coeff i) hsum.symm
    apply minpoly.ne_zero hi
    ext i
    rw [coeff_zero]
    by_cases h : i < p.natDegree
    · exact congrFun hc ⟨i, h⟩
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) hdvd hle
  rw [this, hm.leadingCoeff, C_1, one_mul]
end GlobalTheory.SkNoFactor
