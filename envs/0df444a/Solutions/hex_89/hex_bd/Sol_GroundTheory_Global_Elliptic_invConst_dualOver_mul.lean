-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.invConst_dualOver_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:30:54.897195+00:00
-- url     : https://prove2.me/submissions/bd04e839-c62d-4ebd-951c-1ce6b47cd45c

import Mathlib
import Definitions.hex_60.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityGalois
import Definitions.hex_5e.hex_62.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescent
import Definitions.hex_34.hex_0f.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimesIsogeny
import Theorems.hex_1a.hex_19.Thm_GroundTheory_Global_Elliptic_invConst_comp
import Theorems.hex_36.hex_74.Thm_GroundTheory_Global_dualOver_comp
import Theorems.hex_03.hex_e1.Thm_GroundTheory_Global_invConst_mulIsogeny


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
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (φ : Isogeny E E') :
    invConst (dualOver φ) * invConst φ = φ.degree := by
  rw [← invConst_comp, dualOver_comp, invConst_mulIsogeny]
  push_cast
  rfl
end GroundTheory.Global.Elliptic
