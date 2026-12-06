-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.finite_H_twistingSheaf
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:01:03.703044+00:00
-- url     : https://prove2.me/submissions/40720d85-960c-42cb-8abb-e39d2d8bb681

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_64.hex_9e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology
import Definitions.hex_db.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_NaturalLeray
import Definitions.hex_f8.hex_5f.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Ordered
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
import Theorems.hex_9d.hex_5d.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_exists_zeroL_eq
import Theorems.hex_68.hex_86.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_finite_allowed
import Theorems.hex_a6.hex_8e.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_finite_cechH_top
import Theorems.hex_18.hex_15.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_single_mem_LDeg
import Theorems.hex_ad.hex_90.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_subsingleton_cechH_of_gt
import Theorems.hex_1e.hex_f6.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_subsingleton_cechH_of_lt
import Theorems.hex_c9.hex_38.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_zeroL_injective
import Theorems.hex_17.hex_3f.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_zeroL_mem
import Theorems.hex_a5.hex_c9.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_zeroL_smul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1

section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry TopologicalSpace CategoryTheory Opposite MvPolynomial
universe u
noncomputable section
open scoped Classical
namespace ProjSpace
variable {A : Type u} [CommRing A] {n : ℕ}
end ProjSpace
end
end GroundTheory.Arith.SchemeCoh
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
namespace ProjSpace
variable {A : Type u} [CommRing A] {n : ℕ}
attribute [local instance] algebraOfOver
theorem finite_cechH_zero (k : ℤ) : Module.Finite A (cechH (twistAb A n k) (cover A n) 0) := by
  let ζ : cechH (twistAb A n k) (cover A n) 0 →ₗ[A] Laurent A n :=
    { zeroL k with map_smul' := zeroL_smul }
  have hζ : Function.Injective ζ := zeroL_injective
  let T : Set (Laurent A n) :=
    (fun m => AddMonoidAlgebra.single m (1 : A)) '' {m | ∀ j, Allowed {j} k m}
  have hrange : LinearMap.range ζ = Submodule.span A T := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      have hmem := zeroL_mem (A := A) c
      set ℓ := zeroL k c
      have hℓ : ℓ = ∑ m ∈ ℓ.coeff.support, ℓ.coeff m • AddMonoidAlgebra.single m (1 : A) := by
        apply AddMonoidAlgebra.coeff_injective
        ext m
        rw [coeff_sum']
        simp only [AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq']
        split_ifs with hm
        · rfl
        · exact Finsupp.notMem_support_iff.mp hm
      change ℓ ∈ _
      rw [hℓ]
      refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨m, fun j => hmem j m (Finsupp.mem_support_iff.mp hm), rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨m, hm, rfl⟩
      obtain ⟨c, hc⟩ := exists_zeroL_eq (A := A) (k := k) _ fun j => single_mem_LDeg (hm j) 1
      exact ⟨c, hc⟩
  have : Module.Finite A (LinearMap.range ζ) := by
    rw [Module.Finite.iff_fg, hrange]
    exact Submodule.fg_span ((finite_allowed k).image _)
  exact Module.Finite.equiv (LinearEquiv.ofInjective ζ hζ).symm
end ProjSpace
end
end GroundTheory.Arith.SchemeCoh
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
namespace ProjSpace
variable {A : Type u} [CommRing A] {n : ℕ}
attribute [local instance] algebraOfOver
theorem finite_cechH (k : ℤ) (p : ℕ) : Module.Finite A (cechH (twistAb A n k) (cover A n) p) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact finite_cechH_zero k
  rcases lt_trichotomy p n with h | rfl | h
  · have := subsingleton_cechH_of_lt (A := A) (k := k) hp h
    infer_instance
  · obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    exact finite_cechH_top k m
  · have := subsingleton_cechH_of_gt (A := A) (k := k) h
    infer_instance
end ProjSpace
end
end GroundTheory.Arith.SchemeCoh
end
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
  [HasExt.{w'} (Sheaf (Opens.grothendieckTopology (projectiveSpace A n).toTopCat) AddCommGrpCat.{u})]
attribute [local instance] algebraOfOver
theorem solution (k : ℤ) (p : ℕ) :
    Module.Finite A (Sheaf.H.{w'} (modulesAb (twistingSheaf (grading A n) k)) p) := by
  exact have := finite_cechH (A := A) (n := n) k p
  Module.Finite.equiv (cechHLinearEquivTwist k p)
