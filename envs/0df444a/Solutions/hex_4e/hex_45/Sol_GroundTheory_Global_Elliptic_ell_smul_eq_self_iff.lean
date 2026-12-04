-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.ell_smul_eq_self_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:30:05.245651+00:00
-- url     : https://prove2.me/submissions/a4195f47-14f9-462a-b3f8-20a12c1e3e22

import Mathlib
import Definitions.hex_b4.hex_8a.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionLattice
import Definitions.hex_22.hex_2c.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantHomothety
import Definitions.hex_38.hex_ba.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupAction
import Theorems.hex_05.hex_10.Thm_GroundTheory_Global_Elliptic_ellMulAction_smul
import Theorems.hex_03.hex_14.Thm_GroundTheory_Global_Elliptic_existsUnique_smul_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
variable (K)
attribute [instance] CMCurve.isElliptic
variable {K}
variable (hK : finrank ℚ K = 2) [IsTotallyComplex K]
include hK
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (a : ClassGroup (𝓞 K)) (x : ELL K) :
    (ellMulAction σ hK).smul a x = x ↔ a = 1 := by
  constructor
  · intro h
    exact (existsUnique_smul_eq σ hK x x).unique h
      (by rw [ellMulAction_smul, one_mul, Equiv.apply_symm_apply])
  · rintro rfl
    rw [ellMulAction_smul, one_mul, Equiv.apply_symm_apply]
end GroundTheory.Global.Elliptic
