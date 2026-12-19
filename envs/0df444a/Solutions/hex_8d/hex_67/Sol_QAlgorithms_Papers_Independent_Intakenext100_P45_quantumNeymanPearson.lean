-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P45.quantumNeymanPearson
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T22:28:15.084644+00:00
-- url     : https://prove2.me/submissions/cea893da-4af6-46ce-860d-90d6fee861f0

import Definitions.hex_85.hex_8e.Def_QAlgorithms_Papers_Independent_Intakenext100_P45
noncomputable section
open QAlgorithms Matrix
open QAlgorithms.Papers.Independent.Information100.P07
  (operatorRange projection support positivePart positiveProjection IsProjection)
open scoped Matrix ComplexOrder ComplexConjugate MatrixOrder
namespace BinaryTest
set_option maxHeartbeats 1000000
variable {I : Type} [Fintype I] [DecidableEq I]
abbrev Mat (I : Type) := Matrix I I ℂ
lemma mult (X Y : Mat I) (z : EuclideanSpace ℂ I) :
    toEuclideanLin (X*Y) z = toEuclideanLin X (toEuclideanLin Y z) := by
  simp only [toEuclideanLin_apply,mulVec_mulVec]
lemma action (A : Mat I) (x : EuclideanSpace ℂ I) :
    toEuclideanLin (support A) x = (operatorRange A).starProjection x := by
  simp [support,projection]
lemma props (A : Mat I) : IsProjection (support A) ∧ IsEffect (support A) ∧ support A * A = A := by
  have h : (support A)ᴴ = support A := by
    apply toEuclideanLin.injective
    apply LinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [toEuclideanLin_conjTranspose_eq_adjoint,LinearMap.adjoint_inner_right,action,action,
      Submodule.inner_starProjection_left_eq_right]
  have e : support A * support A = support A := by
    apply toEuclideanLin.injective
    apply LinearMap.ext
    intro x
    rw [mult,action,action]
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
  refine ⟨⟨h,e⟩,⟨?_,?_⟩,?_⟩
  · simpa only [h,e] using posSemidef_conjTranspose_mul_self (support A)
  · have p := posSemidef_conjTranspose_mul_self (1-support A)
    rwa [conjTranspose_sub,conjTranspose_one,h,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
      Matrix.mul_one,e,sub_self,sub_zero] at p
  · apply toEuclideanLin.injective
    apply LinearMap.ext
    intro x
    rw [mult,action]
    exact Submodule.starProjection_eq_self_iff.mpr ⟨x,rfl⟩
lemma orth (A B : Mat I) (ha : A.PosSemidef) (hb : B.PosSemidef) (e : A*B = 0) :
    support A * B = 0 := by
  have h : B*A = 0 := by
    simpa only [conjTranspose_mul,ha.isHermitian.eq,hb.isHermitian.eq,conjTranspose_zero]
      using congrArg Matrix.conjTranspose e
  have l : B * support A = 0 := by
    apply toEuclideanLin.injective
    apply LinearMap.ext
    intro x
    rw [mult,action]
    obtain ⟨y,hy⟩ := (operatorRange A).starProjection_apply_mem x
    rw [← hy,← mult,h]
    simp
  simpa only [conjTranspose_mul,(props A).1.1.eq,hb.isHermitian.eq,conjTranspose_zero]
    using congrArg Matrix.conjTranspose l
lemma posTrace {A B : Mat I} (a : A.PosSemidef) (b : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  let U : Mat I := a.isHermitian.eigenvectorUnitary
  let d := a.isHermitian.eigenvalues
  have eq : A = U * diagonal (fun i => (d i:ℂ)) * Uᴴ := by
    refine a.isHermitian.spectral_theorem.trans ?_
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  rw [eq, Matrix.mul_assoc _ Uᴴ B, trace_mul_cycle, Matrix.mul_assoc Uᴴ,
    ← Matrix.mul_assoc Uᴴ B]
  have p := b.conjTranspose_mul_mul_same U
  rw [Matrix.trace,Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [diag_apply,mul_diagonal]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_nonneg (Complex.nonneg_iff.mp (show 0 ≤ (Uᴴ * B * U) i i from p.diag_nonneg)).1 (a.eigenvalues_nonneg i)

lemma diagProd (U : Mat I) (hu : Uᴴ * U = 1) (f g : I → ℂ) :
    U * diagonal f * Uᴴ * (U * diagonal g * Uᴴ) =
      U * diagonal (fun i => f i * g i) * Uᴴ := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ,hu,Matrix.mul_one,
      Matrix.mul_assoc U,diagonal_mul_diagonal]

lemma splitD (D : Mat I) (h : D.IsHermitian) :
    ∃ B : Mat I, (positivePart D).PosSemidef ∧ B.PosSemidef ∧ D = positivePart D - B ∧
      positivePart D * B = 0 := by
  let U : Mat I := h.eigenvectorUnitary
  let d := h.eigenvalues
  let p := fun i => (max (d i) 0 : ℝ)
  let q := fun i => (max (-d i) 0 : ℝ)
  have hu : Uᴴ * U = 1 := h.eigenvectorUnitary.property.1
  have a : positivePart D = U * diagonal (fun i => (p i:ℂ)) * Uᴴ := by
    rw [positivePart,h.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
    rfl
  have b : D = U * diagonal (fun i => (d i:ℂ)) * Uᴴ := by
    refine h.spectral_theorem.trans ?_
    rw [Unitary.conjStarAlgAut_apply]; rfl
  rw [a]
  refine ⟨U * diagonal (fun i => (q i:ℂ)) * Uᴴ,
    (PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr (le_max_right (d i) 0))).mul_mul_conjTranspose_same _,
    (PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr (le_max_right (-d i) 0))).mul_mul_conjTranspose_same _,?_,?_⟩
  · rw [b,← Matrix.sub_mul,← Matrix.mul_sub,diagonal_sub]
    have g : ∀ i, (p i:ℂ) - (q i:ℂ) = (d i:ℂ) := by
      intro i
      rw [← Complex.ofReal_sub]
      congr 1
      unfold p q
      grind
    simp only [g]
  · rw [diagProd U hu]
    have g (i : I) : (p i:ℂ) * (q i:ℂ) = 0 := by
      rcases le_total 0 (d i) with l|l
      · simp [q,max_eq_right (neg_nonpos.mpr l)]
      · simp [p,max_eq_right l]
    simp [g]
lemma variational (D : Mat I) (h : D.IsHermitian) :
    IsProjection (positiveProjection D) ∧ IsEffect (positiveProjection D) ∧
    positiveProjection D * D = positivePart D ∧
    ∀ P : Mat I, IsEffect P → (P*D).trace.re ≤ (positivePart D).trace.re := by
  obtain ⟨B,ha,hb,e,o⟩ := splitD D h
  obtain ⟨h1,h2,h3⟩ := props (positivePart D)
  refine ⟨h1,h2,?_,?_⟩
  · calc
      _ = support (positivePart D) * (positivePart D - B) := congrArg (support (positivePart D) * ·) e
      _ = _ := by rw [Matrix.mul_sub,h3,orth _ _ ha hb o,sub_zero]
  · intro P hp
    have u := posTrace hp.2 ha
    have v := posTrace hp.1 hb
    rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re] at u
    conv_lhs => rw [e,Matrix.mul_sub,trace_sub,Complex.sub_re]
    linarith
open QAlgorithms.Papers.Independent.Intakenext100.P45
  (bayesError typeIError typeIIError)
lemma risk (ρ σ P : Mat I) (b : ℝ) (hs : IsDensityMatrix σ) (a : ℝ) :
    bayesError ρ σ P a b = b - (P * ((b:ℂ) • σ - (a:ℂ) • ρ)).trace.re := by
  unfold bayesError typeIError typeIIError
  rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,hs.2,Matrix.mul_sub,Matrix.mul_smul,
    Matrix.mul_smul,trace_sub,trace_smul,trace_smul]
  simp only [Complex.sub_re,smul_eq_mul,Complex.mul_re,Complex.one_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  ring
lemma herm (ρ σ : Mat I) (hr : IsDensityMatrix ρ) (hs : IsDensityMatrix σ) (a b : ℝ) :
    ((b:ℂ) • σ - (a:ℂ) • ρ).IsHermitian := by
  unfold Matrix.IsHermitian
  simp [conjTranspose_smul,hr.1.isHermitian.eq,hs.1.isHermitian.eq]

end BinaryTest
open QAlgorithms.Papers.Independent.Intakenext100.P45
open QAlgorithms.Papers.Independent.Information100.P60 (Mat)
variable {I : Type} [Fintype I] [DecidableEq I]
theorem solution (rho sigma : Mat I)
    (hrho : IsDensityMatrix rho) (hsigma : IsDensityMatrix sigma)
    (T : ℝ) (hT : 0 < T) (P : Mat I) (hP : IsEffect P) :
    let Pstar := positiveProjection ((T : ℂ) • sigma-rho)
    IsProjection Pstar ∧ IsEffect Pstar ∧
    typeIError rho Pstar + T*typeIIError sigma Pstar ≤ typeIError rho P + T*typeIIError sigma P ∧
    typeIError rho Pstar + T*typeIIError sigma Pstar =
      T-(positivePart ((T : ℂ) • sigma-rho)).trace.re ∧
    (typeIError rho P ≤ typeIError rho Pstar → typeIIError sigma Pstar ≤ typeIIError sigma P) := by
  intro Pstar
  have h := BinaryTest.herm rho sigma hrho hsigma 1 T
  rw [Complex.ofReal_one,one_smul] at h
  obtain ⟨pr,ef,eq,bd⟩ := BinaryTest.variational _ h
  have r (Q : Mat I) := BinaryTest.risk rho sigma Q T hsigma 1
  simp only [bayesError,one_mul,Complex.ofReal_one,one_smul] at r
  have value := r Pstar
  rw [show Pstar * ((T:ℂ) • sigma-rho) = _ from eq] at value
  have opt := (r P).symm
  have le := sub_le_sub_left (bd P hP) T
  rw [opt,← value] at le
  refine ⟨pr,ef,le,value,?_⟩
  intro hy
  apply le_of_mul_le_mul_left _ hT
  linarith

end
