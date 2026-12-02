-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.surjective_app_of_epi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:43:06.884558+00:00
-- url     : https://prove2.me/submissions/d31f0827-4cc0-4b44-abe2-71d4a7147312

import Mathlib
import Definitions.hex_dd.hex_df.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Theorems.hex_53.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_bijective_app_of_iso
import Theorems.hex_79.hex_8b.Thm_P2M_GroundTheory_Arith_SchemeCoh_surjective_cokernel___app_b58b74391d78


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
theorem _root_.solution {P Q : X.Modules} (e : P ⟶ Q) [Epi e] [P.IsQuasicoherent]
    [Q.IsQuasicoherent] {V : X.Opens} (hV : IsAffineOpen V) : Function.Surjective (e.app V) := by
  have hc : IsColimit (CokernelCofork.ofπ e (kernel.condition e)) :=
    Abelian.epiIsCokernelOfKernel (KernelFork.ofι _ (kernel.condition e)) (kernelIsKernel e)
  let i : cokernel (kernel.ι e) ≅ Q := (cokernelIsCokernel (kernel.ι e)).coconePointUniqueUpToIso hc
  have hi : cokernel.π (kernel.ι e) ≫ i.hom = e :=
    (cokernelIsCokernel _).comp_coconePointUniqueUpToIso_hom hc WalkingParallelPair.one
  have h1 := surjective_cokernel_π_app (kernel.ι e) hV
  rw [← hi, Scheme.Modules.Hom.comp_app]
  exact (bijective_app_of_iso i V).2.comp h1
end GroundTheory.Arith.SchemeCoh
