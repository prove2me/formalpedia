-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_proof_2b411e65ec2c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T02:46:37.035794+00:00
-- url     : https://prove2.me/submissions/ddfb210c-c170-44e0-8b3b-72cb892c9568

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PPolySections
import Theorems.hex_d1.hex_55.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_exists_toLaurent_eq_cbaed5f33809
import Theorems.hex_54.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_lpoly_mem_ecc2133c407c
import Theorems.hex_d4.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_lpoly_injective_09689dc6e551
import Theorems.hex_9d.hex_64.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_lpoly_polySection_8e5e2d1ac4a7
import Theorems.hex_5b.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_polySection_add_1c30f4062ea3
import Theorems.hex_58.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_polySection_smul_ca7f4bb931eb
import Theorems.hex_61.hex_15.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_toLaurent_injective
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace GroundTheory.Arith.SchemeCoh
  GroundTheory.Arith.SchemeCoh.ProjSpace MvPolynomial
universe u
attribute [local instance] MvPolynomial.gradedAlgebra algebraOfOver
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLatticeFS GroundTheory.Heights₂.Heights.SectionsLatticeFS.PolySections
variable {A : Type u} [CommRing A] {N : ℕ}
namespace GroundTheory.Heights₂.Heights.SectionsLatticeFS.PolySections
theorem _root_.solution : SectionsLatticeFS.PolySections.Statement.{u} := by
  intro A _ N n
  let f : grading A N n →ₗ[A] (ProjScheme.self A N).H0 (ProjScheme.twistN A N n) :=
    { toFun := fun P => ProjScheme.polySection P.2
      map_add' := fun P Q => polySection_add P.2 Q.2 _
      map_smul' := fun a P => polySection_smul a P.2 _ }
  have hinj : Function.Injective f := by
    intro P Q h
    apply Subtype.ext
    apply toLaurent_injective
    rw [← lpoly_polySection P.2, ← lpoly_polySection Q.2]
    exact congrArg (lpoly A N n) h
  have hsurj : Function.Surjective f := by
    intro s
    obtain ⟨P, hP, hPs⟩ := exists_toLaurent_eq (lpoly_mem n s)
    exact ⟨⟨P, hP⟩, lpoly_injective n (by rw [← hPs]; exact lpoly_polySection hP)⟩
  exact ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩, fun P => rfl⟩
end GroundTheory.Heights₂.Heights.SectionsLatticeFS.PolySections
