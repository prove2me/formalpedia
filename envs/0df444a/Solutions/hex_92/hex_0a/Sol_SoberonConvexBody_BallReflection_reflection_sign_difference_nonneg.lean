-- Prove2me | solution 1 for SoberonConvexBody.BallReflection.reflection_sign_difference_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:01:05.168131+00:00
-- url     : https://prove2.me/submissions/5500864d-175e-414f-b4c4-629d67341589

import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
import Theorems.hex_44.hex_1e.Thm_SoberonConvexBody_BallReflection_closedSign_monotone

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallReflection
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal
namespace SoberonConvexBody.BallReflection
theorem _root_.solution (p q alpha : Real) (ha : 0 ≤ alpha) :
    0 ≤ closedSign p*(closedSign q-closedSign (q-2*alpha*p)) := by
  by_cases hp : 0 ≤ p
  · have hnonneg := mul_nonneg ha hp
    have hq := closedSign_monotone (show q-2*alpha*p ≤ q by nlinarith only [hnonneg])
    have hv : closedSign p=1 := if_pos hp
    rw [hv,one_mul]
    exact sub_nonneg.mpr hq
  · have hnonpos := mul_nonpos_of_nonneg_of_nonpos ha (le_of_lt (lt_of_not_ge hp))
    have hq := closedSign_monotone (show q ≤ q-2*alpha*p by nlinarith only [hnonpos])
    have hv : closedSign p=-1 := if_neg hp
    rw [hv,neg_one_mul]
    linarith only [hq]
end SoberonConvexBody.BallReflection
