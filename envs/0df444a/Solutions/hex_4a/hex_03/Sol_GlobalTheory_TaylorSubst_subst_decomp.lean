-- Prove2me | solution 1 for GlobalTheory.TaylorSubst.subst_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:40:39.221219+00:00
-- url     : https://prove2.me/submissions/58d3c4cc-300e-42f0-b807-fa767e0543b7

import Mathlib
import Definitions.hex_c8.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesTaylorSubstFirstOrder

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
open GlobalTheory.TaylorSubst
variable {k : Type} [Field k]
namespace GlobalTheory.TaylorSubst
theorem _root_.solution (χ u : PowerSeries k) (hu : PowerSeries.constantCoeff u = 0) :
    (χ.subst u : PowerSeries k) =
      u * ((PowerSeries.mk fun p => PowerSeries.coeff (p + 1) χ).subst u : PowerSeries k)
        + PowerSeries.C (PowerSeries.constantCoeff χ) := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' hu
  conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const χ]
  rw [PowerSeries.subst_add hs, PowerSeries.subst_mul hs, PowerSeries.subst_X hs,
    PowerSeries.subst_C]
  rfl
end GlobalTheory.TaylorSubst
