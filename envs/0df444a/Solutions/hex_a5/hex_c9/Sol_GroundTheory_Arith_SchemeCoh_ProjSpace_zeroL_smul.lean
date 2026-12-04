-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.zeroL_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:40:13.558572+00:00
-- url     : https://prove2.me/submissions/7183cab0-0185-47f6-a419-b079ec80f835

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_64.hex_9e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology
import Definitions.hex_db.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_NaturalLeray
import Definitions.hex_f8.hex_5f.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Ordered
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
import Theorems.hex_0a.hex_f3.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_push_smul
import Theorems.hex_99.hex_0f.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_smul_cls
import Theorems.hex_f7.hex_32.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_zeroL_cls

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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable {A : Type u} [CommRing A] {n : ℕ}
attribute [local instance] algebraOfOver
namespace GroundTheory.Arith.SchemeCoh.ProjSpace
private theorem p2mOriginalCandidate {k : ℤ} (a : A) (c : cechH (twistAb A n k) (cover A n) 0) :
    zeroL k (a • c) = a • zeroL k c := by
  obtain ⟨σ, hσ, rfl⟩ := exists_cls c
  rw [smul_cls, zeroL_cls, zeroL_cls, lval_push_smul]

private abbrev p2mClaim : Prop := type_of% (@p2mOriginalCandidate.{u})
theorem _root_.solution : @p2mClaim.{u} := @p2mOriginalCandidate.{u}
end GroundTheory.Arith.SchemeCoh.ProjSpace
