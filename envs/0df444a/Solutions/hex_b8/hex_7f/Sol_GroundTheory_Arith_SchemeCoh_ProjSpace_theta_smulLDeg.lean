-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.theta_smulLDeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:04:35.822357+00:00
-- url     : https://prove2.me/submissions/72c8eeaa-4137-418f-b240-7d5d14e15cd3

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_64.hex_9e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology
import Definitions.hex_db.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_NaturalLeray
import Definitions.hex_f8.hex_5f.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Ordered
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
import Theorems.hex_62.hex_ce.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_projValue_algebraMap
import Theorems.hex_51.hex_10.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_toLaurent_C
import Theorems.hex_ca.hex_7b.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_single_zero_mul_eq_smul
import Theorems.hex_b1.hex_45.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_algebraMap_C_mem_awayDeg
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_41.hex_65.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayToLaurent_algebraMap
import Theorems.hex_c1.hex_1e.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_val_theta
import Theorems.hex_bc.hex_80.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_xprod_mem
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_a5.hex_1e.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_locMap_algebraMap
import Theorems.hex_41.hex_3e.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_mul_mem_awayDeg
import Theorems.hex_48.hex_69.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_smul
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
theorem _root_.solution {p : ℕ} (i : Fin (p + 1) → Fin (n + 1)) (k : ℤ) (a : A)
    (ℓ : LDeg A (Set.range i) k) :
    theta i k (smulLDeg a ℓ) =
      (restrictTop (inter (cover A n) i) (algebraMap A Γ(projectiveSpace A n, ⊤) a) •
        (show Γ(twistingSheaf (grading A n) k, inter (cover A n) i) from theta i k ℓ)) := by
  set z := (awayDegEquiv (A := A) i k).symm ℓ with hz
  have hmem : algebraMap (MvPolynomial (Fin (n + 1)) A) (Localization.Away (xprod (A := A) i)) (C a) *
      z.1 ∈ ProjTwist.awayDeg (grading A n) (xprod_mem i) (Nat.succ_pos p) k := by
    have := ProjTwist.mul_mem_awayDeg (xprod_mem i) (Nat.succ_pos p)
      (algebraMap_C_mem_awayDeg i a) z.2
    rwa [zero_add] at this
  have h2 : (awayDegEquiv (A := A) i k).symm (smulLDeg a ℓ) = ⟨_, hmem⟩ := by
    rw [AddEquiv.symm_apply_eq]
    apply Subtype.ext
    rw [awayDegEquiv_apply, map_mul, awayToLaurent_algebraMap, smulLDeg_val, toLaurent_C,
      single_zero_mul_eq_smul]
    congr 1
    rw [← awayDegEquiv_apply, hz, AddEquiv.apply_symm_apply]
  apply ProjTwist.ext
  funext x
  rw [ProjTwist.val_smul, val_theta, val_theta, h2]
  change ProjTwist.locMap x.1 _ (_ * _) = _
  rw [map_mul]
  congr 1
  exact (ProjTwist.locMap_algebraMap (𝒜 := grading A n) x.1 _ (C a)).trans
    (projValue_algebraMap a x.1).symm
end GroundTheory.Arith.SchemeCoh.ProjSpace
