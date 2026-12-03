-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_polySection_smul_ca7f4bb931eb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T02:39:14.683524+00:00
-- url     : https://prove2.me/submissions/18b1cfeb-365e-4478-902d-bb6e75d326ae

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PPolySections
import Theorems.hex_62.hex_ce.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_projValue_algebraMap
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
theorem _root_.solution {n : ℕ} (a : A) {P : MvPolynomial (Fin (N + 1)) A} (hP : P ∈ grading A N n)
    (haP : a • P ∈ grading A N n) :
    ProjScheme.polySection haP = a • ProjScheme.polySection hP := by
  apply ProjTwist.ext
  funext x
  change Localization.mk (a • P) 1 =
    projValue (grading A N) (algebraMap A Γ(projectiveSpace A N, ⊤) a) x.1 trivial *
      Localization.mk P 1
  rw [projValue_algebraMap, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one,
    smul_eq_C_mul]
end GroundTheory.Heights₂.Heights.SectionsLatticeFS.PolySections
