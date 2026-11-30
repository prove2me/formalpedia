-- Prove2me | solution 1 for APSCounting893.Main.initial_homotopy_root_truncation_formula
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T23:45:00.849975+00:00
-- url     : https://prove2.me/submissions/cedb7cb9-121a-46bd-9f70-b9e64a0edf1c

import Definitions.hex_0d.hex_4e.Def_APSCounting893_Main_PolynomialSystemNormalizationData
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.PowerSeries.Trunc
import Theorems.hex_e4.hex_f9.Thm_APSCounting893_Main_actual_homotopy_root_coefficient
import Theorems.hex_5c.hex_25.Thm_APSCounting893_Main_formal_root_at_constant_point
import Theorems.hex_44.hex_a2.Thm_APSCounting893_Main_initial_system_jacobian_nonsingular
import Theorems.hex_f4.hex_6a.Thm_APSCounting893_Main_initial_system_roots_all_extensions
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
lemma initial_system_root_and_inverse {n : ℕ} (A : Fin n → Finset ℚ)
    (hA : ∀ i j,i≠j → Disjoint (A i) (A j)) (r : Fin n → ℚ) (hr : ∀ i,r i ∈ A i) :
    (∀ i : Fin n,MvPolynomial.eval (initialRootCoordinates r) (initialAffineSystemEquation (A i))=0) ∧
      (Matrix.of (fun i j=>MvPolynomial.eval (initialRootCoordinates r)
        (MvPolynomial.pderiv j (initialAffineSystemEquation (A i))))).det≠0 := by
  have hRoots:=initial_system_roots_all_extensions (K:=ℚ) A hA
  have hRoot : ∀ i : Fin n,MvPolynomial.eval (initialRootCoordinates r) (initialAffineSystemEquation (A i))=0 := by
    have hh:=(hRoots.1 (initialRootCoordinates r)).mpr ⟨r,hr,by simp⟩
    simpa only [Algebra.algebraMap_self,MvPolynomial.map_id] using hh
  have hJac:=initial_system_jacobian_nonsingular A hA r hr
  exact ⟨hRoot,hJac.2.1⟩
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
lemma polynomial_jacobian_base_change {R S : Type} [CommRing R] [CommRing S] {n : ℕ}
    (f : R →+* S) (H : Fin n → MvPolynomial (Fin n) R) :
    MvPolynomial.map f (Matrix.of (fun i j=>MvPolynomial.pderiv j (H i))).det=
      (Matrix.of (fun i j=>MvPolynomial.pderiv j (MvPolynomial.map f (H i)))).det := by
  classical
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  exact MvPolynomial.pderiv_map.symm
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
lemma homotopy_specialization_zero {R : Type} [CommRing R] {n : ℕ}
    (G F : MvPolynomial (Fin n) R) :
    MvPolynomial.map (Polynomial.evalRingHom 0)
      ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C G+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C F)=G := by
  let phi : Polynomial R →+* R:=Polynomial.evalRingHom 0
  have hX : phi Polynomial.X=0:=by simp [phi]
  have hComp : phi.comp Polynomial.C=RingHom.id R := by ext a;simp [phi]
  change MvPolynomial.map phi _=_
  simp only [map_add,map_mul,map_sub,map_one,MvPolynomial.map_C,hX,map_zero,sub_zero,
    one_mul,zero_mul,add_zero,MvPolynomial.map_map,hComp,MvPolynomial.map_id]
lemma homotopy_formal_root_unique {R : Type} [CommRing R] {n : ℕ}
    (G F : Fin n → MvPolynomial (Fin n) R) (r : Fin n → R)
    (hRoot : ∀ i,MvPolynomial.eval r (G i)=0)
    (hJac : IsUnit (Matrix.of
      (fun i j : Fin n=>MvPolynomial.eval r (MvPolynomial.pderiv j (G i)))).det) :
    ∃! rho : Fin n → PowerSeries R,
      (∀ i,PowerSeries.constantCoeff (rho i)=r i) ∧
      ∀ i,MvPolynomial.aeval rho
        ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G i)+
          MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i))=0 := by
  let H : Fin n → MvPolynomial (Fin n) (Polynomial R):=fun i=>
    (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G i)+
      MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i)
  let phi : Polynomial R →+* R:=Polynomial.evalRingHom 0
  have hMap : ∀ i,MvPolynomial.map phi (H i)=G i:=fun i=>homotopy_specialization_zero (G i) (F i)
  have hEval (p : MvPolynomial (Fin n) (Polynomial R)) :
      MvPolynomial.eval₂ phi r p=MvPolynomial.eval r (MvPolynomial.map phi p) := by
    rw [MvPolynomial.eval_map]
  have hZero : ∀ i,MvPolynomial.eval₂ phi r (H i)=0 := by
    intro i
    rw [hEval,hMap]
    exact hRoot i
  have hUnit : IsUnit (MvPolynomial.eval₂ phi r
      (Matrix.of (fun i j : Fin n=>MvPolynomial.pderiv j (H i))).det) := by
    rw [hEval,polynomial_jacobian_base_change]
    simp_rw [hMap]
    rw [RingHom.map_det]
    exact hJac
  exact formal_root_at_constant_point H r hZero hUnit
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def polynomialAtParameter {K : Type} [CommRing K] (n : ℕ) :
    Polynomial K →+* MvPolynomial (Fin (n+1)) K :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
noncomputable def flattenPolynomialParameter {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial K)) : MvPolynomial (Fin (n+1)) K :=
  MvPolynomial.eval₂Hom (polynomialAtParameter n) (fun j=>MvPolynomial.X j.succ) p
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
lemma initial_homotopy_root_truncation_formula_proof {n : ℕ}
    (A : Fin n → Finset ℚ) (hA : ∀ i j,i≠j → Disjoint (A i) (A j))
    (c : Fin n → ℚ) (hc : ∀ i,c i∈A i)
    (F : Fin n → MvPolynomial (Fin n) ℚ) (M : ℕ) :
    let r:=initialRootCoordinates c
    let G : Fin n → MvPolynomial (Fin n) ℚ:=fun i=>initialAffineSystemEquation (A i)
    let J : Matrix (Fin n) (Fin n) ℚ:=Matrix.of (fun i j=>MvPolynomial.eval r (MvPolynomial.pderiv j (G i)))
    let H : Fin n → MvPolynomial (Fin n) (Polynomial ℚ):=fun i=>
      (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G i)+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i)
    let B : Matrix (Fin n) (Fin n) (Polynomial ℚ):=Matrix.of (fun i j=>Polynomial.C (J⁻¹ i j))
    let Q:=shiftScalePolynomialSystem H (fun j=>Polynomial.C (r j)) B
    let P : Fin n → MvPolynomial (Fin (n+1)) ℚ:=fun i=>flattenPolynomialParameter (Q i)
    let Delta:=(Matrix.of (fun a j : Fin n=>MvPolynomial.pderiv j.succ (P a))).det
    ∃ rho : Fin n → PowerSeries ℚ,
      (∀ i,PowerSeries.constantCoeff (rho i)=r i) ∧
      (∀ i,MvPolynomial.aeval rho (H i)=0) ∧
      ∀ i,PowerSeries.trunc (M+1) (rho i)=
        ∑ N∈Finset.range (M+1),Polynomial.monomial N
          ((if N=0 then r i else 0)+
            ∑ b : Fin n → Fin (2*N+1),
              if (∑ j : Fin n,(b j).val) ≤ 2*N then
                (-1 : ℚ)^(∑ j : Fin n,(b j).val)*
                  (MvPolynomial.X i.succ*(∏ j : Fin n,(P j-MvPolynomial.X j.succ)^((b j).val))*Delta).coeff
                    (Finsupp.single 0 N+
                      (Finsupp.onFinset Finset.univ (fun j=>(b j).val)
                        (by intro j hj;exact Finset.mem_univ j)).mapDomain Fin.succ)
              else 0) := by
  classical
  obtain ⟨hRoot,hDet⟩:=initial_system_root_and_inverse A hA c hc
  obtain ⟨rho,hRho,hUnique⟩:=homotopy_formal_root_unique
    (fun i=>initialAffineSystemEquation (A i)) F (initialRootCoordinates c)
      hRoot (isUnit_iff_ne_zero.mpr hDet)
  refine ⟨rho,hRho.1,hRho.2,?_⟩
  intro i
  rw [PowerSeries.trunc_apply,Nat.Ico_zero_eq_range]
  apply Finset.sum_congr rfl
  intro N hN
  apply congrArg (Polynomial.monomial N)
  exact actual_homotopy_root_coefficient (fun i=>initialAffineSystemEquation (A i)) F
    (initialRootCoordinates c) hRoot hDet rho hRho.1 hRho.2 i N
end APSCounting893.Main
end Component_4

open APSCounting893.Main
theorem solution {n : ℕ}
    (A : Fin n → Finset ℚ) (hA : ∀ i j,i≠j → Disjoint (A i) (A j))
    (c : Fin n → ℚ) (hc : ∀ i,c i∈A i)
    (F : Fin n → MvPolynomial (Fin n) ℚ) (M : ℕ) :
    let r:=initialRootCoordinates c
    let G : Fin n → MvPolynomial (Fin n) ℚ:=fun i=>initialAffineSystemEquation (A i)
    let J : Matrix (Fin n) (Fin n) ℚ:=Matrix.of (fun i j=>MvPolynomial.eval r (MvPolynomial.pderiv j (G i)))
    let H : Fin n → MvPolynomial (Fin n) (Polynomial ℚ):=fun i=>
      (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G i)+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i)
    let B : Matrix (Fin n) (Fin n) (Polynomial ℚ):=Matrix.of (fun i j=>Polynomial.C (J⁻¹ i j))
    let Q:=shiftScalePolynomialSystem H (fun j=>Polynomial.C (r j)) B
    let P : Fin n → MvPolynomial (Fin (n+1)) ℚ:=fun i=>MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
      (fun k : Fin n=>MvPolynomial.X k.succ) (Q i)
    let Delta:=(Matrix.of (fun a j : Fin n=>MvPolynomial.pderiv j.succ (P a))).det
    ∃ rho : Fin n → PowerSeries ℚ,
      (∀ i,PowerSeries.constantCoeff (rho i)=r i) ∧
      (∀ i,MvPolynomial.aeval rho (H i)=0) ∧
      ∀ i,PowerSeries.trunc (M+1) (rho i)=
        ∑ N∈Finset.range (M+1),Polynomial.monomial N
          ((if N=0 then r i else 0)+
            ∑ b : Fin n → Fin (2*N+1),
              if (∑ j : Fin n,(b j).val) ≤ 2*N then
                (-1 : ℚ)^(∑ j : Fin n,(b j).val)*
                  (MvPolynomial.X i.succ*(∏ j : Fin n,(P j-MvPolynomial.X j.succ)^((b j).val))*Delta).coeff
                    (Finsupp.single 0 N+
                      (Finsupp.onFinset Finset.univ (fun j=>(b j).val)
                        (by intro j hj;exact Finset.mem_univ j)).mapDomain Fin.succ)
              else 0) := by
  exact initial_homotopy_root_truncation_formula_proof A hA c hc F M
