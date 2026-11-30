-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.tensorBasisMap_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:29:16.516344+00:00
-- url     : https://prove2.me/submissions/71dece73-7200-49e0-9721-59db2d28d023

import Mathlib
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
import Definitions.hex_98.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_InvertibleDual
import Definitions.hex_d4.hex_ba.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_IsQuasicoherentTensorOfInvertible
import Theorems.hex_74.hex_88.Thm_GroundTheory_Arith_SchemeCoh_tensorBasisMap_apply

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
theorem _root_.solution {U' : X.Opens} (s' : ((preMod X).obj L).obj (op U')) (h : V ≤ U)
    (h' : V ≤ U') (c : ringOn X V) (hc : resM ((preMod X).obj L) h' s' = c • resM ((preMod X).obj L) h s)
    (m : Γ(M, V)) : tensorBasisMap M L s' h' m = tensorBasisMap M L s h ((show Γ(X, V) from c) • m) := by
  rw [tensorBasisMap_apply, tensorBasisMap_apply, hc]
  congr 1
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  rfl
end GroundTheory.Arith.SchemeCoh
