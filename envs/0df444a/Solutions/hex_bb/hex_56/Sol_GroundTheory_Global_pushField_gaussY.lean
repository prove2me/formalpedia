-- Prove2me | solution 1 for GroundTheory.Global.pushField_gaussY
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:55:11.169123+00:00
-- url     : https://prove2.me/submissions/2b7a0192-d462-4d65-9ce9-88fdb7160073

import Mathlib
import Definitions.hex_08.hex_cc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionEval
import Definitions.hex_d2.hex_9d.Def_GroundTheory_GlobalFields_ComplexMultiplication_RespectsAddUniversal
import Definitions.hex_9d.hex_27.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChange
import Definitions.hex_ff.hex_a9.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionRespectsAdd
import Theorems.hex_1b.hex_e8.Thm_GroundTheory_Global_ffCongr_genY
import Theorems.hex_eb.hex_0c.Thm_GroundTheory_Global_ffMap_genY
import Theorems.hex_fe.hex_72.Thm_GroundTheory_Global_gaussResidue_gaussY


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
noncomputable section
open IsLocalRing Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped Polynomial.Bivariate
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (W : WeierstrassCurve 𝒪)
namespace GroundTheory.Global
theorem _root_.solution :
    pushField W (residue _ (gaussY (gaussCurve W W))) = genY _ := by
  rw [pushField, RingHom.comp_apply, RingHom.comp_apply, gaussResidue_gaussY, ffMap_genY]
  exact ffCongr_genY _
end GroundTheory.Global
