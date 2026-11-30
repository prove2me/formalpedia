-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.isIso_of_bijective_app_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:45:48.256555+00:00
-- url     : https://prove2.me/submissions/7a8ebed6-c59a-49b6-9500-de6e5b1f0961

import Mathlib
import Definitions.hex_6d.hex_b2.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_Support
import Definitions.hex_b6.hex_79.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPush
import Definitions.hex_43.hex_97.Def_GroundTheory_ArithmeticGeometry_EtaleCompletion_PullbackAffine
import Definitions.hex_d5.hex_88.Def_GroundTheory_ArithmeticGeometry_EtaleCompletion_QcohZariski
import Definitions.hex_f1.hex_cc.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackUnit
import Theorems.hex_9a.hex_e4.Thm_GroundTheory_Arith_SchemeCoh_isIso_of_bijective_app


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
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution {M N : X.Modules} (f : M ⟶ N)
    (h : ∀ U : X.Opens, IsAffineOpen U → Function.Bijective (f.app U)) : IsIso f := by
  have hB : Opens.IsBasis (Set.range fun U : X.affineOpens => (U : X.Opens)) := by
    rw [Subtype.range_coe]
    exact X.isBasis_affineOpens
  have : IsIso (modulesAbMap f) := TopCat.Sheaf.isIso_iff_isIso_basis hB
    fun U => (ConcreteCategory.isIso_iff_bijective _).2 (h U.1 U.2)
  refine isIso_of_bijective_app f fun U => ?_
  have h1 : IsIso ((sheafToPresheaf _ _).map (modulesAbMap f)) := inferInstance
  have h2 := NatIso.isIso_app_of_isIso ((sheafToPresheaf _ _).map (modulesAbMap f)) (op U)
  exact (ConcreteCategory.isIso_iff_bijective _).1 h2
end GroundTheory.Arith.SchemeCoh
