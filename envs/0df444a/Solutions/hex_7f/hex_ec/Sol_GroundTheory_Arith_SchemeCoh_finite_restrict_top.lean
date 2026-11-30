-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.finite_restrict_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:36:38.445515+00:00
-- url     : https://prove2.me/submissions/dd361b81-3c9b-4fee-a2e5-d8cdceb19218

import Mathlib
import Definitions.hex_e6.hex_ff.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_Annihilator
import Definitions.hex_f1.hex_cc.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackUnit
import Definitions.hex_83.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackCoherent
import Theorems.hex_54.hex_34.Thm_GroundTheory_Arith_SchemeCoh_finite_of_semilinear
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict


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
variable {X Y : Scheme.{u}}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (F : X.Modules) (U : X.Opens)
    [Module.Finite Γ(X, U.ι ''ᵁ ⊤) Γ(F, U.ι ''ᵁ ⊤)] :
    Module.Finite Γ(U, ⊤) Γ(F.restrict U.ι, ⊤) := by
  refine finite_of_semilinear (U.ι.appIso ⊤).inv.hom
    (ConcreteCategory.bijective_of_isIso (U.ι.appIso ⊤).inv).2
    (F.restrictAppIso U.ι ⊤).addCommGroupIsoToAddEquiv fun r m => ?_
  have hs := congrArg (fun φ : Γ(F.restrict U.ι, ⊤) ⟶ Γ(F, U.ι ''ᵁ ⊤) => φ m)
    (Scheme.Modules.smul_restrictAppIso_hom U.ι F ⊤ r)
  exact hs
end GroundTheory.Arith.SchemeCoh
