-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_lpoly_polySection_8e5e2d1ac4a7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T02:41:31.086651+00:00
-- url     : https://prove2.me/submissions/8db30875-f3af-4a13-936d-051f0f889289

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PPolySections
import Theorems.hex_b9.hex_53.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_toLaurent_mem_LDeg_c886575f94fb
import Theorems.hex_3e.hex_25.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_algebraMap_mem_awayDeg_a12540f453eb
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_41.hex_65.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayToLaurent_algebraMap
import Theorems.hex_c1.hex_1e.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_val_theta
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_a5.hex_1e.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_locMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply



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
theorem _root_.solution {n : ℕ} {P : MvPolynomial (Fin (N + 1)) A} (hP : P ∈ grading A N n) :
    lpoly A N n (ProjScheme.polySection hP) = toLaurent A N P := by
  have hz : (awayDegEquiv (fun _ : Fin 1 => (0 : Fin (N + 1))) (n : ℤ)).symm
      ⟨toLaurent A N P, toLaurent_mem_LDeg hP _⟩ = ⟨_, algebraMap_mem_awayDeg hP _⟩ := by
    rw [AddEquiv.symm_apply_eq]
    apply Subtype.ext
    rw [awayDegEquiv_apply, awayToLaurent_algebraMap]
  have key : (globalCocycle (twistAb A N n) (cover A N) (ProjScheme.polySection hP)).1
      (fun _ => 0) = theta (fun _ : Fin 1 => (0 : Fin (N + 1))) (n : ℤ)
        ⟨toLaurent A N P, toLaurent_mem_LDeg hP _⟩ := by
    apply ProjTwist.ext
    funext x
    rw [val_theta, hz]
    refine Eq.trans ?_ (ProjTwist.locMap_algebraMap (𝒜 := grading A N) x.1 _ P).symm
    rw [← Localization.mk_one_eq_algebraMap]
    rfl
  rw [lpoly, lval, key, AddEquiv.symm_apply_apply]
end GroundTheory.Heights₂.Heights.SectionsLatticeFS.PolySections
