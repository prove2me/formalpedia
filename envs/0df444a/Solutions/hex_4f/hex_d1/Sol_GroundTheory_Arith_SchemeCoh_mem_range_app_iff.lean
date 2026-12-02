-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.mem_range_app_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:15:19.170358+00:00
-- url     : https://prove2.me/submissions/3dff396f-ac89-4fe0-8559-ecbdfef311cb

import Mathlib
import Definitions.hex_dd.hex_df.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Theorems.hex_0e.hex_2c.Thm_P2M_GroundTheory_Arith_SchemeCoh_range_kernel___cokernel___app_b5955bd6202c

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
theorem _root_.solution {P G : X.Modules} (f : P ⟶ G) [P.IsQuasicoherent] [G.IsQuasicoherent]
    {V : X.Opens} (hV : IsAffineOpen V) (m : Γ(G, V)) :
    m ∈ Set.range (f.app V) ↔ (cokernel.π f).app V m = 0 := by
  constructor
  · rintro ⟨p, rfl⟩
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, cokernel.condition,
      Scheme.Modules.Hom.zero_app]
    rfl
  · intro hm
    obtain ⟨k, hk⟩ := kernel_ι_app_exact (cokernel.π f) V m hm
    rw [← range_kernel_ι_cokernel_π_app f hV]
    exact ⟨k, hk⟩
end GroundTheory.Arith.SchemeCoh
