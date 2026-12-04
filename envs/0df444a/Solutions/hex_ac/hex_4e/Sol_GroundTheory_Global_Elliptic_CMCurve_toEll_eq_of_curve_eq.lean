-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.CMCurve.toEll_eq_of_curve_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:38:47.777395+00:00
-- url     : https://prove2.me/submissions/330dfca6-47c8-4bfa-9606-64fa6b150071

import Mathlib
import Definitions.hex_38.hex_91.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityHom
import Definitions.hex_e1.hex_b5.Def_GroundTheory_GlobalFields_ComplexMultiplication_AutCFixed
import Definitions.hex_28.hex_ee.Def_GroundTheory_GlobalFields_ComplexMultiplication_Algebraicity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian IntermediateField
open scoped nonZeroDivisors
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global.Elliptic
namespace CMCurve
theorem _root_.solution {E E' : CMCurve K} (h : E.curve = E'.curve) :
    E.toEll = E'.toEll :=
  (CMCurve.toEll_eq_iff E E').2 ⟨1, by rw [one_smul, h]⟩
end CMCurve
end GroundTheory.Global.Elliptic
