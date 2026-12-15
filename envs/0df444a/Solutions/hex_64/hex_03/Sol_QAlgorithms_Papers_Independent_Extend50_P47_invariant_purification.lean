-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P47.invariant_purification
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:06:14.889214+00:00
-- url     : https://prove2.me/submissions/ba33ef0f-13aa-4349-a252-186e70b5c31f

import Definitions.hex_d8.hex_84.Def_QAlgorithms_Papers_Independent_Extend50_P47
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Extend50.P47
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace InvariantLift
variable {G I : Type*} [Fintype I] [DecidableEq I]
local notation:max "M" A:arg => Matrix A A ℂ
def coeff (v : EuclideanSpace ℂ (I×I)) : M I := fun i j => v (i,j)
theorem gram (v : EuclideanSpace ℂ (I×I)) : traceRight (pureDensity v)=coeff v*(coeff v)ᴴ := by
  ext i j; simp [traceRight,pureDensity,coeff,mul_apply,conjTranspose_apply,Complex.star_def]
theorem trace_gram (v : EuclideanSpace ℂ (I×I)) :
    (coeff v*(coeff v)ᴴ).trace.re=‖v‖^2 := by
  simp [PiLp.norm_sq_eq_of_L2,trace,diag,mul_apply,conjTranspose_apply,coeff,Complex.star_def,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,Fintype.sum_prod_type,Complex.re_sum,← Complex.ofReal_pow]
private theorem cov (A : M I) (v : EuclideanSpace ℂ (I×I)) :
    coeff (act (Matrix.kronecker A (A.map conj)) v)=A*coeff v*Aᴴ := by
  ext i j
  change (∑ p : I×I, (A i p.1 * conj (A j p.2))*v p)=_
  simp only [Fintype.sum_prod_type,Matrix.mul_apply,Matrix.conjTranspose_apply,coeff,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro k _
  change _ = _ * conj _; ring

theorem purify {R S : Type*} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    (U : G → Matrix.unitaryGroup (R×S) ℂ) (rho : M S) (hr : IsDensityMatrix rho) :
    SE (fun g => (U g).val) rho ↔ ∃ v : EuclideanSpace ℂ ((R×S)×(R×S)), ‖v‖=1 ∧
      traceLeft (traceRight (pureDensity v))=rho ∧ ∀ g,v=act (conjugateTensorAction (fun h => (U h).val) g) v := by
  constructor
  · rintro ⟨_,X,⟨hx,inv⟩,hm⟩
    let C := CFC.sqrt X
    have cp := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)
    have ch : Cᴴ=C := cp.1.eq
    have cc : C*C=X := CFC.sqrt_mul_sqrt_self _ hx.1.nonneg
    let v := WithLp.toLp 2 (fun p : (R×S)×(R×S) => C p.1 p.2)
    have cv : coeff v=C := rfl
    have gv : traceRight (pureDensity v)=X := by rw [gram,cv,ch,cc]
    have tr := trace_gram v
    rw [cv,ch,cc,hx.2] at tr
    refine ⟨v,by have := norm_nonneg v; norm_num at tr; nlinarith,gv ▸ hm,?_⟩
    intro g
    let A := (U g).val
    have unit : Aᴴ*A=1 := Unitary.coe_star_mul_self _
    have fixed : C=A*C*Aᴴ := by
      apply CFC.sqrt_unique
      · calc
          _ = A*(C*C)*Aᴴ := by simp only [Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ A,unit,Matrix.one_mul]
          _ = X := by rw [cc]; exact (inv g).symm
      · exact (cp.mul_mul_conjTranspose_same A).nonneg
    have eq := (cov A v).trans (cv ▸ fixed.symm)
    apply WithLp.ofLp_injective; funext p
    exact (congrFun (congrFun eq p.1) p.2).symm
  · rintro ⟨v,hv,hm,inv⟩
    let C := coeff v
    have ht : (C*Cᴴ).trace=1 := by
      apply Complex.ext
      · simpa [C,hv] using trace_gram v
      · exact (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose C).trace_nonneg).2.symm
    refine ⟨hr,C*Cᴴ,⟨⟨posSemidef_self_mul_conjTranspose C,ht⟩,?_⟩,by simpa [gram,C] using hm⟩
    intro g
    let A := (U g).val
    have fixed : C=A*C*Aᴴ := (congrArg coeff (inv g)).trans (cov A v)
    have unit : Aᴴ*A=1 := Unitary.coe_star_mul_self _
    calc C*Cᴴ = (A*C*Aᴴ)*(A*C*Aᴴ)ᴴ := congrArg (fun Z => Z*Zᴴ) fixed
         _ = _ := by simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ A,unit,one_mul]; rfl

theorem law [Group G] (U : G → Matrix.unitaryGroup I ℂ) (hu : IsProjectiveUnitaryLift U) (g h : G) :
    conjugateTensorAction (fun a => (U a).val) g * conjugateTensorAction (fun a => (U a).val) h =
    conjugateTensorAction (fun a => (U a).val) (g*h) := by
  obtain ⟨z,hz,eq⟩ := hu g h
  unfold conjugateTensorAction; dsimp only
  rw [show (U g).val.kronecker ((U g).val.map conj) * (U h).val.kronecker ((U h).val.map conj) = ((U g).val*(U h).val).kronecker (((U g).val.map conj)*((U h).val.map conj)) from (Matrix.mul_kronecker_mul _ _ _ _).symm,eq]
  have cm (A B : M I) : (A.map conj)*(B.map conj)=(A*B).map conj := by
    ext; simp [Matrix.mul_apply,Matrix.map_apply]
  have cs (A : M I) : (z • A).map conj=conj z • (A.map conj) := by ext; simp [Matrix.map_apply]
  rw [cm,cs]; ext i j
  have phase : z * conj z=1 := by simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
  let B := (U g).val*(U h).val
  change B i.1 j.1 * (B.map conj) i.2 j.2 = (z * B i.1 j.1) * (conj z * (B.map conj) i.2 j.2)
  linear_combination -(B i.1 j.1) * (B.map conj) i.2 j.2 * phase

theorem fixed_average [Fintype G] [Group G] (K : G → M I) (law : ∀ g h,K g*K h=K (g*h))
    (v : EuclideanSpace ℂ I) : (∀ g,v=act (K g) v) ↔ v=act (symmetryControlAverage K) v := by
  have eq (A : M I) : v=act A v ↔ A *ᵥ v.ofLp=v.ofLp := by
    rw [eq_comm]; exact (WithLp.toLp_injective 2).eq_iff
  simp only [eq]
  constructor
  · intro h
    simp only [symmetryControlAverage,Matrix.smul_mulVec,Matrix.sum_mulVec,h,Finset.sum_const,Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul]; simp
  · intro h g
    have gp : K g*symmetryControlAverage K=symmetryControlAverage K := by
      unfold symmetryControlAverage; rw [Matrix.mul_smul,Matrix.mul_sum]; simp_rw [law]
      exact congrArg (_ • ·) (Equiv.sum_comp (Equiv.mulLeft g) K)
    rw [← h,Matrix.mulVec_mulVec,gp]
end InvariantLift
end

noncomputable section

namespace QAlgorithms.Papers.Independent.Extend50.P47

open scoped ComplexConjugate ComplexOrder Matrix Matrix.Norms.L2Operator Manifold ContDiff

open MeasureTheory

open QAlgorithms.Papers.Independent.Information100.P60 (Mat)

open QAlgorithms.Papers.Independent.Information100.P56 (normalizedChoi)

variable {G S R P T A B C D R2 S2 : Type*}

variable [Fintype G] [Group G] [DecidableEq G]

variable [Fintype S] [DecidableEq S] [Nonempty S]

variable [Fintype R] [DecidableEq R] [Nonempty R]

variable [Fintype P] [DecidableEq P] [Nonempty P]

variable [Fintype T] [DecidableEq T] [Nonempty T]

variable [Fintype A] [DecidableEq A] [Nonempty A]

variable [Fintype B] [DecidableEq B] [Nonempty B]

variable [Fintype C] [DecidableEq C] [Nonempty C]

variable [Fintype D] [DecidableEq D] [Nonempty D]

variable [Fintype R2] [DecidableEq R2] [Nonempty R2]

variable [Fintype S2] [DecidableEq S2] [Nonempty S2]

/-- PDF p.5, Theorem 2.1; p.41 constructs the invariant purification.
Both the pointwise and average fixed-vector characterizations are conclusions. -/
theorem _root_.solution [Nonempty S] [Nonempty R] (U : G → Matrix.unitaryGroup (R × S) ℂ)
    (hU : IsProjectiveUnitaryLift U) (rho : Mat S) (hrho : IsDensityMatrix rho) :
    (SE (fun g => (U g : Mat (R × S))) rho ↔
      ∃ psi : EuclideanSpace ℂ ((R × S) × (R × S)), ‖psi‖ = 1 ∧
        traceLeft (traceRight (pureDensity psi)) = rho ∧
        ∀ g, psi = act (conjugateTensorAction (fun h => (U h : Mat (R × S))) g) psi) ∧
    (∀ psi : EuclideanSpace ℂ ((R × S) × (R × S)),
      (∀ g, psi = act (conjugateTensorAction (fun h => (U h : Mat (R × S))) g) psi) ↔
        psi = act (symmetryControlAverage (conjugateTensorAction (fun h => (U h : Mat (R × S))))) psi) := by
  exact ⟨InvariantLift.purify U rho hrho, fun psi =>
    InvariantLift.fixed_average _ (InvariantLift.law U hU) psi⟩

end QAlgorithms.Papers.Independent.Extend50.P47

end
