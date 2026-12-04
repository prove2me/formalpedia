-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.ell_isPretransitive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:32:37.766457+00:00
-- url     : https://prove2.me/submissions/a4ce13d3-d81f-4487-b2db-2d01ed3b5c84

import Mathlib
import Definitions.hex_b4.hex_8a.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionLattice
import Definitions.hex_22.hex_2c.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantHomothety
import Definitions.hex_38.hex_ba.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupAction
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
theorem _root_.solution :
    letI := ellMulAction σ hK
    MulAction.IsPretransitive (ClassGroup (𝓞 K)) (ELL K) := by
  letI := ellMulAction σ hK
  exact ⟨fun x y ↦ (existsUnique_smul_eq σ hK x y).exists⟩
end GroundTheory.Global.Elliptic
