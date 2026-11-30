-- Prove2me | solution 1 for P2M_GroundTheory_Arith_SchemeCoh_biproduct___app___app_312b3cc6f49a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:42:46.726601+00:00
-- url     : https://prove2.me/submissions/d403df97-de88-4583-b001-78aa7aff2a11

import Mathlib
import Definitions.hex_dd.hex_df.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules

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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
variable {ι : Type} [Fintype ι] [DecidableEq ι] (M : ι → X.Modules)
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (U : X.Opens) (i j : ι) (x : Γ(M i, U)) :
    (biproduct.π M j).app U ((biproduct.ι M i).app U x) =
      if h : i = j then (eqToHom (congrArg M h)).app U x else 0 := by
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, biproduct.ι_π]
  split_ifs with h
  · rfl
  · rfl
end GroundTheory.Arith.SchemeCoh
