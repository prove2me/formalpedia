-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.isCoherent_cokernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:42:48.403301+00:00
-- url     : https://prove2.me/submissions/d0a14be8-b5a8-42ba-9d96-853d074871b8

import Mathlib
import Definitions.hex_e1.hex_65.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SupportMore
import Definitions.hex_dd.hex_df.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent
import Theorems.hex_79.hex_8b.Thm_P2M_GroundTheory_Arith_SchemeCoh_surjective_cokernel___app_b58b74391d78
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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}} {F G : X.Modules} (φ : F ⟶ G)
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution [F.IsQuasicoherent] (hG : IsCoherent G) :
    IsCoherent (cokernel φ) := by
  have := hG.1
  refine ⟨inferInstance, fun U hU => ?_⟩
  have := hG.2 U hU
  let π' : Γ(G, U) →ₗ[Γ(X, U)] Γ(cokernel φ, U) :=
    { toFun := (cokernel.π φ).app U
      map_add' := map_add _
      map_smul' := Scheme.Modules.Hom.app_smul _ }
  exact Module.Finite.of_surjective π' (surjective_cokernel_π_app φ hU)
end GroundTheory.Arith.SchemeCoh
