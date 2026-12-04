-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.ellEquiv_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:31:37.759016+00:00
-- url     : https://prove2.me/submissions/91c6c4ee-c345-4fe2-96bd-5d56651eb294

import Mathlib
import Definitions.hex_b4.hex_8a.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionLattice
import Definitions.hex_22.hex_2c.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantHomothety
import Definitions.hex_38.hex_ba.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupAction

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
theorem _root_.solution (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ellEquiv σ hK (ClassGroup.mk K I) = ellOfIdeal σ hK I :=
  classToEll_mk σ hK I
end GroundTheory.Global.Elliptic
