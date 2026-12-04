-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.ELL.map_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:45:26.356772+00:00
-- url     : https://prove2.me/submissions/8e017313-8aa2-4e49-b4cb-b755d71081e5

import Mathlib
import Definitions.hex_38.hex_91.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityHom
import Definitions.hex_e1.hex_b5.Def_GroundTheory_GlobalFields_ComplexMultiplication_AutCFixed
import Definitions.hex_28.hex_ee.Def_GroundTheory_GlobalFields_ComplexMultiplication_Algebraicity
import Theorems.hex_ac.hex_4e.Thm_GroundTheory_Global_Elliptic_CMCurve_toEll_eq_of_curve_eq
import Theorems.hex_da.hex_61.Thm_GroundTheory_Global_Elliptic_ELL_map_toEll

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
theorem _root_.solution (x : ELL K) : ELL.map 1 x = x := by
  obtain ⟨E, rfl⟩ := ELL.exists_eq x
  rw [ELL.map_toEll]
  apply CMCurve.toEll_eq_of_curve_eq
  rw [CMCurve.map_curve]
  exact WeierstrassCurve.map_id E.curve
end ELL
end GroundTheory.Global.Elliptic
