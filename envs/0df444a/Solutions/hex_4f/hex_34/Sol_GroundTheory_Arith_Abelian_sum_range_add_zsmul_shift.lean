-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.sum_range_add_zsmul_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:18:52.210901+00:00
-- url     : https://prove2.me/submissions/f042b07b-7d1a-47ad-812a-0bfbeb6ac9c3

import Mathlib
import Definitions.hex_73.hex_ee.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilTranslate
import Definitions.hex_ae.hex_78.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilFixedField
import Definitions.hex_e5.hex_c1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairing
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some



set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine AddSubgroup
universe u
variable {F : Type u} [Field F] [DecidableEq F] [IsAlgClosed F] (W : WeierstrassCurve F)
  [W.IsElliptic]
local notation "ι" => algebraMap F W.toAffine.FunctionField
variable {W}
variable (W)
variable {W}
omit [IsAlgClosed F] [W.IsElliptic]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {M : Type*} [AddCommGroup M] (φ : W.toAffine.Point → M) {n : ℕ}
    {T : W.toAffine.Point} (hT : n • T = 0) (Q : W.toAffine.Point) :
    ∑ i ∈ Finset.range n, φ (Q + T + (i : ℤ) • T) = ∑ i ∈ Finset.range n, φ (Q + (i : ℤ) • T) := by
  have h1 := Finset.sum_range_succ' (fun i : ℕ => φ (Q + (i : ℤ) • T)) n
  have h2 := Finset.sum_range_succ (fun i : ℕ => φ (Q + (i : ℤ) • T)) n
  rw [natCast_zsmul, hT, add_zero] at h2
  simp only [Nat.cast_zero, zero_smul, add_zero] at h1
  have h3 : ∀ i : ℕ, Q + ((i + 1 : ℕ) : ℤ) • T = Q + T + (i : ℤ) • T := fun i => by
    push_cast
    rw [add_zsmul, one_zsmul]
    abel
  simp only [h3] at h1
  exact add_right_cancel (h1.symm.trans h2)
end GroundTheory.Arith.Abelian
