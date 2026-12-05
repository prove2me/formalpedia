-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.finite_H
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:06:41.472934+00:00
-- url     : https://prove2.me/submissions/88c28158-9713-4272-af82-e162079e177a

import Mathlib
import Definitions.hex_42.hex_28.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_GlobalGen
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
import Definitions.hex_06.hex_c4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ModulesAbExact
import Definitions.hex_8c.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafH
import Definitions.hex_9b.hex_13.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_SerrePAux
import Definitions.hex_3f.hex_43.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_SerreP
import Theorems.hex_9d.hex_6b.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_H_twist_free_eq
import Theorems.hex_3d.hex_06.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_exists_generatingSections_twist
import Theorems.hex_9d.hex_5d.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_exists_zeroL_eq
import Theorems.hex_68.hex_86.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_finite_allowed
import Theorems.hex_a6.hex_8e.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_finite_cechH_top
import Theorems.hex_0a.hex_08.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_isCoherent_freeP
import Theorems.hex_21.hex_c3.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_isCoherent_twist
import Theorems.hex_18.hex_15.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_single_mem_LDeg
import Theorems.hex_0b.hex_57.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_subsingleton_H_of_lt
import Theorems.hex_68.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_subsingleton_H_twist_free
import Theorems.hex_ad.hex_90.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_subsingleton_cechH_of_gt
import Theorems.hex_1e.hex_f6.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_subsingleton_cechH_of_lt
import Theorems.hex_c9.hex_38.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_zeroL_injective
import Theorems.hex_17.hex_3f.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_zeroL_mem
import Theorems.hex_a5.hex_c9.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_zeroL_smul
import Theorems.hex_de.hex_1d.Thm_GroundTheory_Arith_SchemeCoh_isCoherent_kernel
import Theorems.hex_c0.hex_71.Thm_GroundTheory_Arith_SchemeCoh_shortExact_tensorEquiv
import Theorems.hex_ba.hex_4c.Thm_GroundTheory_Arith_SchemeCoh_tensorEquivOfInvertible_functor
import Theorems.hex_c7.hex_f2.Thm_P2M_GroundTheory_Arith_SchemeCoh_finite_H_X__e868f55d8f16
import Theorems.hex_68.hex_e7.Thm_P2M_GroundTheory_Arith_SchemeCoh_subsingleton_H_X__21182fd668e8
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
  [HasExt.{w'} (Sheaf (Opens.grothendieckTopology (projectiveSpace A n).toTopCat) AddCommGrpCat.{u})]
attribute [local instance] algebraOfOver
theorem finite_H_twistingSheaf (k : ℤ) (p : ℕ) :
    Module.Finite A (Sheaf.H.{w'} (modulesAb (twistingSheaf (grading A n) k)) p) :=
  have := finite_cechH (A := A) (n := n) k p
  Module.Finite.equiv (cechHLinearEquivTwist k p)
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
variable [HasExt.{w'} (Sheaf (Opens.grothendieckTopology (projectiveSpace A n).toTopCat) AddCommGrpCat.{u})]
attribute [local instance] algebraOfOver
lemma finite_H_twist_free (I : Type u) [Finite I] (k : ℤ) (p : ℕ) :
    Module.Finite A (Sheaf.H.{w'}
      (modulesAb ((twistEquiv (A := A) (n := n) k).functor.obj (freeP A n I))) p) := by
  classical
  have := Fintype.ofFinite I
  have h1 : Module.Finite A (Sheaf.H.{w'} (modulesAb ((twistEquiv (A := A) (n := n) k).functor.obj
      (𝟙_ (projectiveSpace A n).Modules))) p) :=
    have := finite_H_twistingSheaf.{w'} (A := A) (n := n) k p
    Module.Finite.equiv (H_twistUnitEquiv (A := A) (n := n) k p).symm
  let Φ : (I → Sheaf.H.{w'} (modulesAb ((twistEquiv (A := A) (n := n) k).functor.obj
      (𝟙_ (projectiveSpace A n).Modules))) p) →ₗ[A]
      Sheaf.H.{w'} (modulesAb ((twistEquiv (A := A) (n := n) k).functor.obj (freeP A n I))) p :=
    ∑ i, (H.linearMap A ((twistEquiv k).functor.map (ιP i)) p).comp (LinearMap.proj i)
  refine Module.Finite.of_surjective Φ fun x => ⟨fun i =>
    H.linearMap A ((twistEquiv k).functor.map (πP i)) p x, ?_⟩
  conv_rhs => rw [H_twist_free_eq k p x]
  simp [Φ, LinearMap.sum_apply]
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
variable {A : Type u} [CommRing A] [IsNoetherianRing A] {n : ℕ}
  [HasExt.{w'} (Sheaf (Opens.grothendieckTopology (projectiveSpace A n).toTopCat) AddCommGrpCat.{u})]
attribute [local instance] algebraOfOver
theorem serre_step (p : ℕ)
    (ih : ∀ R : (projectiveSpace A n).Modules, IsCoherent R →
      Module.Finite A (Sheaf.H.{w'} (modulesAb R) (p + 1)) ∧
      ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → Subsingleton (Sheaf.H.{w'} (modulesAb (twist R q)) (p + 1)))
    (G : (projectiveSpace A n).Modules) (hG : IsCoherent G) :
    Module.Finite A (Sheaf.H.{w'} (modulesAb G) p) ∧
      (0 < p → ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
        Subsingleton (Sheaf.H.{w'} (modulesAb (twist G q)) p)) := by
  have := hG.1
  obtain ⟨q₀, hq₀⟩ := exists_generatingSections_twist G hG
  obtain ⟨σ, hσ⟩ := hq₀ q₀ le_rfl
  have : Finite σ.I := hσ.finite
  let ψ : freeP A n σ.I ⟶ twist G q₀ := σ.π
  have : Epi ψ := σ.epi
  have hK : IsCoherent (kernel ψ) := isCoherent_kernel ψ (isCoherent_freeP σ.I)
  let S : ShortComplex (projectiveSpace A n).Modules :=
    ShortComplex.mk (kernel.ι ψ) ψ (kernel.condition ψ)
  have hS : S.ShortExact := ⟨S.exact_of_f_is_kernel (kernelIsKernel ψ)⟩
  have hSk : ∀ k : ℤ, (S.map (twistEquiv (A := A) (n := n) k).functor).ShortExact := fun k =>
    shortExact_tensorEquiv _ hS
  have eK : ∀ k : ℤ, (S.map (twistEquiv (A := A) (n := n) k).functor).X₁ ≅ twist (kernel ψ) k :=
    fun k => eqToIso (twistEquiv_obj k _)
  have eG : ∀ k : ℤ, (S.map (twistEquiv (A := A) (n := n) k).functor).X₃ ≅ twist G (q₀ + k) :=
    fun k => eqToIso (twistEquiv_obj k _) ≪≫ twistTwistIso G q₀ k
  constructor
  · have h1 : Module.Finite A (Sheaf.H.{w'}
        (modulesAb (S.map (twistEquiv (A := A) (n := n) (-q₀)).functor).X₁) (p + 1)) :=
      have := (ih _ (isCoherent_twist hK (-q₀))).1
      Module.Finite.equiv (H.linearEquivOfIso A (eK (-q₀)) (p + 1)).symm
    have h2 : Module.Finite A (Sheaf.H.{w'}
        (modulesAb (S.map (twistEquiv (A := A) (n := n) (-q₀)).functor).X₂) p) :=
      finite_H_twist_free σ.I (-q₀) p
    have h3 := finite_H_X₃ A (hSk (-q₀)) p
    have e : (S.map (twistEquiv (A := A) (n := n) (-q₀)).functor).X₃ ≅ G :=
      eG (-q₀) ≪≫ eqToIso (congrArg (twist G) (add_neg_cancel (q₀ : ℤ))) ≪≫ twistZero G
    exact Module.Finite.equiv (H.linearEquivOfIso A e p)
  · intro hp
    obtain ⟨q₁, hq₁⟩ := (ih (kernel ψ) hK).2
    refine ⟨q₀ + q₁, fun q hq => ?_⟩
    have h1 : Subsingleton (Sheaf.H.{w'}
        (modulesAb (S.map (twistEquiv (A := A) (n := n) ((q - q₀ : ℕ) : ℤ)).functor).X₁) (p + 1)) :=
      have := hq₁ (q - q₀) (by omega)
      (H.linearEquivOfIso A (eK ((q - q₀ : ℕ) : ℤ)) (p + 1)).toEquiv.subsingleton
    have h2 : Subsingleton (Sheaf.H.{w'}
        (modulesAb (S.map (twistEquiv (A := A) (n := n) ((q - q₀ : ℕ) : ℤ)).functor).X₂) p) :=
      subsingleton_H_twist_free σ.I (Int.natCast_nonneg _) hp
    have h3 := subsingleton_H_X₃ (hSk ((q - q₀ : ℕ) : ℤ)) p
    have e : (S.map (twistEquiv (A := A) (n := n) ((q - q₀ : ℕ) : ℤ)).functor).X₃ ≅ twist G q :=
      eG _ ≪≫ eqToIso (congrArg (twist G) (by omega))
    exact (H.linearEquivOfIso A e p).symm.toEquiv.subsingleton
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
variable {A : Type u} [CommRing A] [IsNoetherianRing A] {n : ℕ}
  [HasExt.{w'} (Sheaf (Opens.grothendieckTopology (projectiveSpace A n).toTopCat) AddCommGrpCat.{u})]
attribute [local instance] algebraOfOver
theorem serre_all (d : ℕ) : ∀ p : ℕ, n < p + d →
    ∀ G : (projectiveSpace A n).Modules, IsCoherent G →
      Module.Finite A (Sheaf.H.{w'} (modulesAb G) p) ∧
      (0 < p → ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
        Subsingleton (Sheaf.H.{w'} (modulesAb (twist G q)) p)) := by
  induction d with
  | zero =>
    intro p hp G hG
    have := hG.1
    have : Subsingleton (Sheaf.H.{w'} (modulesAb G) p) := subsingleton_H_of_lt G (by omega)
    exact ⟨Module.Finite.of_finite, fun _ =>
      ⟨0, fun q _ => subsingleton_H_of_lt (twist G q) (by omega)⟩⟩
  | succ d ih =>
    intro p hp G hG
    exact serre_step p (fun R hR => ⟨(ih (p + 1) (by omega) R hR).1,
      (ih (p + 1) (by omega) R hR).2 (Nat.succ_pos p)⟩) G hG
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
variable {A : Type u} [CommRing A] [IsNoetherianRing A] {n : ℕ}
  [HasExt.{w'} (Sheaf (Opens.grothendieckTopology (projectiveSpace A n).toTopCat) AddCommGrpCat.{u})]
attribute [local instance] algebraOfOver
theorem solution (G : (projectiveSpace A n).Modules) (hG : IsCoherent G) (p : ℕ) :
    Module.Finite A (Sheaf.H.{w'} (modulesAb G) p) := by
  exact (serre_all (n + 1) p (by omega) G hG).1
