-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.Hens.etaleColimit.exists_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T16:03:34.599271+00:00
-- url     : https://prove2.me/submissions/161e146c-1783-4b08-9980-61b2514aefd4

import Mathlib
import Definitions.hex_0e.hex_71.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHensA
import Definitions.hex_aa.hex_61.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHens
import Theorems.hex_09.hex_df.Thm_PositivityTheory_HtPt_Htat_Hens_stage_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.Hens
open CategoryTheory Polynomial IsLocalRing TensorProduct
open PositivityTheory.HtPt.Htat.Hens.etaleColimit
open PointedEtale
variable {R : Type} [CommRing R] {K : Type} [Field K] [Algebra R K]
variable [IsDomain R]
variable [IsIntegrallyClosed R]
namespace PositivityTheory.HtPt.Htat.Hens.etaleColimit
theorem _root_.solution {a : etaleColimit R K} (ha : a ≠ 0) : ∃ (b : etaleColimit R K) (r : R), r ≠ 0 ∧
    a * b = algebraMap R _ r := by
  obtain ⟨X, x, rfl⟩ := exists_of a
  obtain ⟨e, y, r, h1, h2, hr, h3⟩ := stage_idem (R := R) x
  have he : of X e * (1 - of X e) = 0 := by rw [mul_sub, ← map_mul, h1, mul_one, sub_self]
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (of X e) with hu | hu
  · have : of X e = 1 := (sub_eq_zero.1 (hu.mul_right_eq_zero.1 he)).symm
    exact ⟨of X y, r, hr, by rw [← map_mul, h3, map_mul, this, mul_one, of_algebraMap]⟩
  · exact absurd (by rw [← h2, map_mul, hu.mul_left_eq_zero.1 he, zero_mul]) ha
end PositivityTheory.HtPt.Htat.Hens.etaleColimit
