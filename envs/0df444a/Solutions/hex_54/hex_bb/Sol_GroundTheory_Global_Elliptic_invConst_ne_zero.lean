-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.invConst_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:48:00.975089+00:00
-- url     : https://prove2.me/submissions/567a6b8b-7a26-4b0d-bf06-2e14d6aa41fd

import Mathlib
import Definitions.hex_60.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityGalois
import Definitions.hex_5e.hex_62.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescent
import Definitions.hex_34.hex_0f.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimesIsogeny
import Theorems.hex_89.hex_bd.Thm_GroundTheory_Global_Elliptic_invConst_dualOver_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian IsDedekindDomain
open scoped nonZeroDivisors
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F]
  {E E' E'' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
variable [CharZero F]
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (φ : Isogeny E E') : invConst φ ≠ 0 := by
  intro h
  have := invConst_dualOver_mul φ
  rw [h, mul_zero] at this
  exact (Nat.cast_ne_zero.2 φ.degree_pos.ne') this.symm
end GroundTheory.Global.Elliptic
