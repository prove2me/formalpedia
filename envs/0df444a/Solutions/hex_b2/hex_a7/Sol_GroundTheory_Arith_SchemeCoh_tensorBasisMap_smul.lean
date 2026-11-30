-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.tensorBasisMap_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:15:40.24824+00:00
-- url     : https://prove2.me/submissions/8afc6687-2ed9-4370-9645-76974a022fc9

import Mathlib
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
import Definitions.hex_98.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_InvertibleDual
import Definitions.hex_d4.hex_ba.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_IsQuasicoherentTensorOfInvertible
import Theorems.hex_74.hex_88.Thm_GroundTheory_Arith_SchemeCoh_tensorBasisMap_apply
import Theorems.hex_c3.hex_e3.Thm_GroundTheory_Arith_SchemeCoh_app_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
universe u
noncomputable section
variable {X : Scheme.{u}}
variable {M M' L : X.Modules} {U V : X.Opens} {s : ((preMod X).obj L).obj (op U)}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (h : V ≤ U) (r : Γ(X, V)) (m : Γ(M, V)) :
    tensorBasisMap M L s h (r • m) = r • tensorBasisMap M L s h m := by
  rw [tensorBasisMap_apply, tensorBasisMap_apply]
  have e : ((show ((preMod X).obj M).obj (op V) from r • m) ⊗ₜ resM ((preMod X).obj L) h s :
      ((preMod X).obj M ⊗ (preMod X).obj L).obj (op V)) =
      (show ringOn X V from r) • ((show ((preMod X).obj M).obj (op V) from m) ⊗ₜ
        resM ((preMod X).obj L) h s : ((preMod X).obj M ⊗ (preMod X).obj L).obj (op V)) := by
    rw [TensorProduct.smul_tmul']
    rfl
  rw [e]
  exact app_smul _ _ _
end GroundTheory.Arith.SchemeCoh
