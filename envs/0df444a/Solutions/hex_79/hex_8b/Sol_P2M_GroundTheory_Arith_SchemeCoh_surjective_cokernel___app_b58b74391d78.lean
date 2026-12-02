-- Prove2me | solution 1 for P2M_GroundTheory_Arith_SchemeCoh_surjective_cokernel___app_b58b74391d78
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:39:34.582668+00:00
-- url     : https://prove2.me/submissions/3aa40359-bb06-4dee-af44-34e6717ddba8

import Mathlib
import Definitions.hex_e1.hex_65.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SupportMore
import Definitions.hex_dd.hex_df.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent
import Theorems.hex_6a.hex_7d.Thm_P2M_GroundTheory_Arith_SchemeCoh_surjective_cokernel___app_top_8c5f0182697d
import Theorems.hex_53.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_bijective_app_of_iso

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
theorem _root_.solution [F.IsQuasicoherent] [G.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) : Function.Surjective ((cokernel.π φ).app U) := by
  let Rf := Scheme.Modules.restrictFunctor hU.fromSpec
  have : (Rf.obj F).IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor _ _
  have : (Rf.obj G).IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor _ _
  have h1 := surjective_cokernel_π_app_top (R := Γ(X, U)) (Rf.map φ)
  have h2 : Rf.map (cokernel.π φ) = cokernel.π (Rf.map φ) ≫ (PreservesCokernel.iso Rf φ).inv := by
    rw [PreservesCokernel.iso_inv, π_comp_cokernelComparison]
  have h3 : Function.Surjective ((Rf.map (cokernel.π φ)).app ⊤) := by
    rw [h2]
    exact (bijective_app_of_iso (PreservesCokernel.iso Rf φ).symm ⊤).2.comp h1
  rw [← fromSpec_image_top hU]
  exact h3
end GroundTheory.Arith.SchemeCoh
