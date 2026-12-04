-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.ELL.j_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:32:23.09144+00:00
-- url     : https://prove2.me/submissions/c666c10b-0974-4456-a783-17b8481a8a55

import Mathlib
import Definitions.hex_38.hex_91.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityHom
import Definitions.hex_e1.hex_b5.Def_GroundTheory_GlobalFields_ComplexMultiplication_AutCFixed
import Definitions.hex_28.hex_ee.Def_GroundTheory_GlobalFields_ComplexMultiplication_Algebraicity
import Theorems.hex_19.hex_31.Thm_GroundTheory_Global_Elliptic_ELL_j_toEll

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
namespace ELL
theorem _root_.solution : Function.Injective (ELL.j (K := K)) := by
  intro x y h
  obtain ⟨E, rfl⟩ := ELL.exists_eq x
  obtain ⟨E', rfl⟩ := ELL.exists_eq y
  rw [ELL.j_toEll, ELL.j_toEll] at h
  exact (CMCurve.toEll_eq_iff E E').2 (exists_variableChange_of_j_eq E.curve E'.curve h)
end ELL
end GroundTheory.Global.Elliptic
