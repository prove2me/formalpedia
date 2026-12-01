-- Prove2me | solution 1 for APSCounting893.Main.algebraic_laurent_coordinate_branch
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T23:30:03.02296+00:00
-- url     : https://prove2.me/submissions/2991c678-0385-497a-9121-6881aeff50b6

import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
import Theorems.hex_94.hex_75.Thm_APSCounting893_Main_finite_curve_prescribed_laurent_branch
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
open scoped RatFunc
namespace APSCounting893.Main
lemma algebraic_laurent_coordinate_branch_proof
    (K : Type) [Field K] [IsAlgClosed K] (D : LaurentValuationData K)
    (E : Type) [Field E] [Algebra K E]
    [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E]
    [Algebra.IsAlgebraic (RatFunc K) E]
    [Algebra (Polynomial K) E] [IsScalarTower K (Polynomial K) E]
    [IsScalarTower (Polynomial K) (RatFunc K) E]
    {m : ℕ} (v : Fin m → E) (y : Affine K m)
    (tau : Polynomials K m)
    (hTau : MvPolynomial.aeval v tau =
      algebraMap (RatFunc K) E (algebraMap (Polynomial K) (RatFunc K) Polynomial.X))
    (hyTau : eval y tau = 0)
    (hv : ∀ j, IsIntegral (Polynomial K) (v j))
    (hker : RingHom.ker (MvPolynomial.aeval v).toRingHom ≤ RingHom.ker (MvPolynomial.eval y)) :
    ∃ rho : E →+* AlgebraicLaurentField K, Function.Injective rho ∧
      (∀ c : K, rho (algebraMap K E c) = LaurentValuationData.constantEmbedding K c) ∧
      rho (algebraMap (RatFunc K) E
        (algebraMap (Polynomial K) (RatFunc K) Polynomial.X)) = D.parameter.val ∧
      ∀ j, ∃ w : D.ring, w.val = rho (v j) ∧ D.residue w = y j := by
  classical
  let f : Polynomials K m →ₐ[K] E := MvPolynomial.aeval v
  let A := f.range
  let tA : A := f.rangeRestrict tau
  let pA : Polynomial K →+* A := Polynomial.eval₂RingHom (algebraMap K A) tA
  letI : Algebra (Polynomial K) A := pA.toAlgebra
  letI : IsScalarTower K (Polynomial K) A := IsScalarTower.of_algebraMap_eq (fun c => by
    change algebraMap K A c = pA (Polynomial.C c)
    simp [pA])
  have htA : (tA : E) =
      algebraMap (RatFunc K) E (algebraMap (Polynomial K) (RatFunc K) Polynomial.X) := hTau
  letI : IsScalarTower (Polynomial K) A E := IsScalarTower.of_algebraMap_eq' (by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply]
      change algebraMap (Polynomial K) E (algebraMap K (Polynomial K) c) = _
      rw [← IsScalarTower.algebraMap_apply K (Polynomial K) E]
      change algebraMap K E c = (pA (Polynomial.C c)).val
      simp [pA]
    · change algebraMap (Polynomial K) E Polynomial.X = (pA Polynomial.X).val
      simp only [pA, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) E]
      exact htA.symm)
  have hpAinj : Function.Injective (algebraMap (Polynomial K) A) := by
    have h := (algebraMap (RatFunc K) E).injective.comp
      (IsFractionRing.injective (Polynomial K) (RatFunc K))
    intro p q hpq
    apply h
    change algebraMap (RatFunc K) E (algebraMap (Polynomial K) (RatFunc K) p) =
      algebraMap (RatFunc K) E (algebraMap (Polynomial K) (RatFunc K) q)
    rw [← IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) E,
      ← IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) E,
      IsScalarTower.algebraMap_apply (Polynomial K) A E,
      IsScalarTower.algebraMap_apply (Polynomial K) A E]
    exact congrArg (algebraMap A E) hpq
  letI : Module.IsTorsionFree (Polynomial K) A :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hpAinj
  let u : Fin m → A := fun j => f.rangeRestrict (MvPolynomial.X j)
  have hu (j : Fin m) : (u j : E) = v j := by simp [u, f]
  have hadjoin : Algebra.adjoin (Polynomial K) (Set.range u) = ⊤ := by
    apply top_unique
    intro a _
    obtain ⟨p, hp⟩ := a.property
    have hh (p : Polynomials K m) : f.rangeRestrict p ∈ Algebra.adjoin (Polynomial K) (Set.range u) := by
      induction p using MvPolynomial.induction_on with
      | C c =>
          have heq : f.rangeRestrict (MvPolynomial.C c) = algebraMap (Polynomial K) A (Polynomial.C c) := by
            apply Subtype.ext
            change f (MvPolynomial.C c) = (pA (Polynomial.C c)).val
            simp [f, pA]
          rw [heq]
          exact (Algebra.adjoin (Polynomial K) (Set.range u)).algebraMap_mem _
      | add p q hp hq => simpa only [map_add] using (Algebra.adjoin (Polynomial K) (Set.range u)).add_mem hp hq
      | mul_X p j hp =>
          simpa only [map_mul] using (Algebra.adjoin (Polynomial K) (Set.range u)).mul_mem hp
            (Algebra.subset_adjoin ⟨j, rfl⟩)
    have heq : f.rangeRestrict p = a := Subtype.ext hp
    rw [← heq]
    exact hh p
  have hui (j : Fin m) : IsIntegral (Polynomial K) (u j) := by
    let incl : A →ₐ[Polynomial K] E := IsScalarTower.toAlgHom (Polynomial K) A E
    apply (isIntegral_algHom_iff incl Subtype.val_injective).mp
    change IsIntegral (Polynomial K) ((u j : A) : E)
    rw [hu]
    exact hv j
  have hfin := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range u)
    (by rintro z ⟨j, rfl⟩; exact hui j)
  rw [hadjoin] at hfin
  letI := hfin
  letI : Module.Finite (Polynomial K) A := Module.Finite.of_surjective
    (Subalgebra.topEquiv.toLinearMap : (⊤ : Subalgebra (Polynomial K) A) →ₗ[Polynomial K] A)
    Subalgebra.topEquiv.surjective
  letI : Module.Flat (Polynomial K) A := inferInstance
  let ψ : A →ₐ[K] K := AlgHom.liftOfSurjective f.rangeRestrict f.rangeRestrict_surjective
    (MvPolynomial.aeval y) (by
      intro p hp
      apply hker
      exact congrArg Subtype.val hp)
  have hψ (p : Polynomials K m) : ψ (f.rangeRestrict p) = eval y p := by
    simpa only [ψ, MvPolynomial.aeval_def, Algebra.algebraMap_self, eval₂_id] using
      AlgHom.liftOfSurjective_apply f.rangeRestrict f.rangeRestrict_surjective
        (MvPolynomial.aeval y) (show RingHom.ker f.rangeRestrict.toRingHom ≤
          RingHom.ker (MvPolynomial.aeval y).toRingHom from by
            intro p hp; exact hker (congrArg Subtype.val hp)) p
  have hψcomp : ψ.toRingHom.comp (algebraMap (Polynomial K) A) = Polynomial.evalRingHom (0 : K) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_C]
      change ψ (pA (Polynomial.C c)) = c
      simpa only [pA, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Algebra.algebraMap_self, RingHom.id_apply] using ψ.commutes c
    · simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_X]
      change ψ (pA Polynomial.X) = 0
      simpa only [pA, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, tA, hψ] using hyTau
  letI : Algebra.IsAlgebraic (Polynomial K) E :=
    (IsFractionRing.comap_isAlgebraic_iff (A := Polynomial K) (K := RatFunc K) (C := E)).mpr inferInstance
  letI : Algebra.IsAlgebraic A E := Algebra.IsAlgebraic.extendScalars hpAinj
  have hPoint : ψ (algebraMap (Polynomial K) A Polynomial.X) = 0 := by
    change ψ (pA Polynomial.X) = 0
    simpa only [pA, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, tA, hψ] using hyTau
  obtain ⟨rho, hRhoInj, hRhoConst, hRhoT, hRhoA⟩ :=
    finite_curve_prescribed_laurent_branch K D A E ψ hPoint
  have hRhoT' : rho (algebraMap (RatFunc K) E
      (algebraMap (Polynomial K) (RatFunc K) Polynomial.X)) = D.parameter.val := by
    change rho ((pA Polynomial.X).val) = _ at hRhoT
    simp only [pA, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at hRhoT
    rwa [htA] at hRhoT
  refine ⟨rho, hRhoInj, hRhoConst, hRhoT', ?_⟩
  intro j
  obtain ⟨w, hw, hres⟩ := hRhoA (u j)
  change w.val = rho (u j).val at hw
  rw [hu] at hw
  refine ⟨w, hw, hres.trans ?_⟩
  simpa [u] using hψ (MvPolynomial.X j)

end APSCounting893.Main
end Component_0

open APSCounting893.Main
open MvPolynomial
open scoped RatFunc
theorem solution
    (K : Type) [Field K] [IsAlgClosed K] (D : LaurentValuationData K)
    (E : Type) [Field E] [Algebra K E]
    [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E]
    [Algebra.IsAlgebraic (RatFunc K) E]
    [Algebra (Polynomial K) E] [IsScalarTower K (Polynomial K) E]
    [IsScalarTower (Polynomial K) (RatFunc K) E]
    {m : ℕ} (v : Fin m → E) (y : Affine K m)
    (tau : Polynomials K m)
    (hTau : MvPolynomial.aeval v tau =
      algebraMap (RatFunc K) E (algebraMap (Polynomial K) (RatFunc K) Polynomial.X))
    (hyTau : eval y tau = 0)
    (hv : ∀ j, IsIntegral (Polynomial K) (v j))
    (hker : RingHom.ker (MvPolynomial.aeval v).toRingHom ≤ RingHom.ker (MvPolynomial.eval y)) :
    ∃ rho : E →+* AlgebraicLaurentField K, Function.Injective rho ∧
      (∀ c : K, rho (algebraMap K E c) = LaurentValuationData.constantEmbedding K c) ∧
      rho (algebraMap (RatFunc K) E
        (algebraMap (Polynomial K) (RatFunc K) Polynomial.X)) = D.parameter.val ∧
      ∀ j, ∃ w : D.ring, w.val = rho (v j) ∧ D.residue w = y j := by
  exact algebraic_laurent_coordinate_branch_proof K D E v y tau hTau hyTau hv hker
