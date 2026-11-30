-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.eq_28_rounding_law
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:25:38.602123+00:00
-- url     : https://prove2.me/submissions/9cf3198d-b770-4bcb-adf7-e6cb7c0e345a

import Mathlib
import Definitions.hex_10.hex_72.Def_STOC2027BoolCSP_Approximation_Instance
import Definitions.hex_2a.hex_39.Def_STOC2027BoolCSP_Approximation_Encoding
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP
import Definitions.hex_8a.hex_ae.Def_STOC2027BoolCSP_Approximation_Pipeline

open MeasureTheory ProbabilityTheory Matrix WithLp Complex STOC2027BoolCSP.Approximation
open scoped RealInnerProductSpace MatrixOrder

namespace PipeEq28

theorem map_stdGaussian_mulVec {κ μι : Type*} [Fintype κ] [DecidableEq κ] [Fintype μι]
    [DecidableEq μι] (A : Matrix μι κ ℝ) :
    (stdGaussian (EuclideanSpace ℝ κ)).map (fun x => toLp 2 (A *ᵥ ofLp x)) =
      multivariateGaussian 0 (A * Aᵀ) := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ κ => toLp 2 (A *ᵥ ofLp x)) := by
    have : (fun x : EuclideanSpace ℝ κ => toLp 2 (A *ᵥ ofLp x)) =
        Matrix.toEuclideanLin A := by
      ext x; simp [Matrix.toEuclideanLin]
    rw [this]
    exact (LinearMap.continuous_of_finiteDimensional _).measurable
  have hPSD : (A * Aᵀ).PosSemidef := by
    simpa using Matrix.posSemidef_self_mul_conjTranspose A
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_multivariateGaussian hPSD, charFun_apply, integral_map hmeas.aemeasurable
    (by fun_prop)]
  have hin : ∀ x : EuclideanSpace ℝ κ,
      ⟪toLp 2 (A *ᵥ ofLp x), t⟫ = ⟪x, toLp 2 (Aᵀ *ᵥ ofLp t)⟫ := by
    intro x
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  simp_rw [hin]
  rw [← charFun_apply, charFun_stdGaussian]
  congr 1
  rw [← ofReal_pow, EuclideanSpace.real_norm_sq_eq]
  simp only [inner_zero_right, ofReal_zero, zero_mul, zero_sub]
  have : ∑ i, (Aᵀ *ᵥ ofLp t) i ^ 2 = ofLp t ⬝ᵥ (A * Aᵀ) *ᵥ ofLp t := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      dotProduct]
    simp [sq]
  rw [neg_div, this]

/-- The law of `A Z`, `Z` standard Gaussian on `ℝ^m`, is the image of `N(0, A Aᵀ)`. -/
theorem pi_map_mulVec {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    (Measure.pi fun _ : Fin m => gaussianReal 0 1).map (fun z => A *ᵥ z) =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) (A * Aᵀ)).map ofLp := by
  have hpi : Measure.pi (fun _ : Fin m => gaussianReal 0 1) =
      (stdGaussian (EuclideanSpace ℝ (Fin m))).map ofLp := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map (WithLp.measurable_ofLp _ _)
      (WithLp.measurable_toLp _ _)]
    have : (ofLp ∘ toLp 2 : (Fin m → ℝ) → (Fin m → ℝ)) = id := by funext x; rfl
    rw [this, Measure.map_id]
  have hlin : Measurable fun z : Fin m → ℝ => A *ᵥ z :=
    (Matrix.mulVecLin A).continuous_of_finiteDimensional.measurable
  have hlin2 : Measurable fun x : EuclideanSpace ℝ (Fin m) => toLp 2 (A *ᵥ ofLp x) := by
    have : (fun x : EuclideanSpace ℝ (Fin m) => toLp 2 (A *ᵥ ofLp x)) =
        Matrix.toEuclideanLin A := by
      ext x; simp [Matrix.toEuclideanLin]
    rw [this]
    exact (LinearMap.continuous_of_finiteDimensional _).measurable
  rw [hpi, Measure.map_map hlin (WithLp.measurable_ofLp _ _), ← map_stdGaussian_mulVec,
    Measure.map_map (WithLp.measurable_ofLp _ _) hlin2]
  rfl

end PipeEq28

open PipeEq28 in
theorem solution (k : ℕ) (hk : 3 ≤ k) (C : ConjInstance k) {ι : Type} [Fintype ι]
    (v : Idx C.n C.M → ι → ℝ) (c : Fin C.M) :
    C.clauseProb v c =
      (Measure.pi fun _ : Fin (C.n + 1) => gaussianReal 0 1).real
        {z | ∀ j, scoreAssignR C.n
            (psdSqrt (scoreCov k (sharedBlock (Matrix.of fun a b => v a ⬝ᵥ v b))) *ᵥ z)
            ((C.clause c).vars j) = (C.clause c).sign j} := by
  classical
  set δ := ConjInstance.roundDelta k with hδ
  have hδ0 : 0 < δ := by
    rw [hδ, ConjInstance.roundDelta]; exact div_pos Real.pi_pos (by positivity)
  have hδ1 : δ ≤ 1 := by
    rw [hδ, ConjInstance.roundDelta, div_le_one (by positivity)]
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith [Real.pi_le_four]
  set Bv := sharedBlock (Matrix.of fun a b => v a ⬝ᵥ v b) with hBv
  set H := scoreCov k Bv with hH
  set A := psdSqrt H with hA
  -- the shared vectors as a matrix
  let V : Matrix (Fin (C.n + 1)) ι ℝ := Matrix.of fun a i => v (Sum.inl a) i
  have hBV : Bv = V * Vᵀ := by
    ext a b; rw [Matrix.mul_apply]; simp [hBv, sharedBlock, V, dotProduct, Matrix.of_apply]
  have hBpsd : Bv.PosSemidef := by
    rw [hBV]; simpa using Matrix.posSemidef_self_mul_conjTranspose V
  have hHpsd : H.PosSemidef := by
    rw [hH, scoreCov]
    exact (hBpsd.smul hδ0.le).add (Matrix.PosSemidef.one.smul (by linarith))
  have hAA : A * Aᵀ = H := by
    have h0 : (0 : Matrix (Fin (C.n + 1)) (Fin (C.n + 1)) ℝ) ≤ H := by
      rwa [Matrix.nonneg_iff_posSemidef]
    have hT : Aᵀ = A := by
      have hA0 : (0 : Matrix (Fin (C.n + 1)) (Fin (C.n + 1)) ℝ) ≤ A := CFC.sqrt_nonneg H
      rw [Matrix.nonneg_iff_posSemidef] at hA0
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA0.isHermitian
    rw [hT, hA, psdSqrt]; exact CFC.sqrt_mul_sqrt_self H h0
  -- the rounding matrix `M = [√δ V | √(1-δ) I]`
  let M : Matrix (Fin (C.n + 1)) (ι ⊕ Fin (C.n + 1)) ℝ := Matrix.of fun a u =>
    Sum.elim (fun i => Real.sqrt δ * V a i)
      (fun b => if a = b then Real.sqrt (1 - δ) else 0) u
  have hMM : M * Mᵀ = H := by
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [Matrix.transpose_apply, M, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ i, Real.sqrt δ * V a i * (Real.sqrt δ * V b i) = δ * Bv a b := by
      rw [hBV, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := Real.mul_self_sqrt hδ0.le
      simp only [Matrix.transpose_apply]
      linear_combination (V a i * V b i) * this
    have h2 : ∑ x, (if a = x then Real.sqrt (1 - δ) else 0) * (if b = x then Real.sqrt (1 - δ) else 0)
        = (1 - δ) * (1 : Matrix (Fin (C.n + 1)) (Fin (C.n + 1)) ℝ) a b := by
      by_cases hab : a = b
      · subst hab
        rw [Finset.sum_eq_single a (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
        simp [Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ 1 - δ)]
      · rw [Finset.sum_eq_zero fun x _ => by
          by_cases hx : a = x
          · subst hx; simp [Ne.symm hab]
          · simp [hx]]
        simp [hab]
    rw [h1, h2, hH, scoreCov]
    simp [hδ]
  -- the score map
  let S : (ι → ℝ) × (Fin (C.n + 1) → ℝ) → Fin (C.n + 1) → ℝ := fun ω a =>
    Real.sqrt δ * (ω.1 ⬝ᵥ v (Sum.inl a)) + Real.sqrt (1 - δ) * ω.2 a
  have hround : ∀ ω, C.roundAssign v ω = scoreAssignR C.n (S ω) := fun ω => rfl
  let Ψ : EuclideanSpace ℝ (ι ⊕ Fin (C.n + 1)) ≃ᵐ (ι → ℝ) × (Fin (C.n + 1) → ℝ) :=
    (MeasurableEquiv.toLp 2 (ι ⊕ Fin (C.n + 1) → ℝ)).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ Fin (C.n + 1) => ℝ))
  have hroundM : ConjInstance.roundMeasure ι C.n =
      (stdGaussian (EuclideanSpace ℝ (ι ⊕ Fin (C.n + 1)))).map Ψ := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map Ψ.measurable (WithLp.measurable_toLp _ _)]
    have hc : (Ψ ∘ toLp 2) = MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ Fin (C.n + 1) => ℝ) := by
      funext x; rfl
    rw [hc, (measurePreserving_sumPiEquivProdPi
      (fun _ : ι ⊕ Fin (C.n + 1) => gaussianReal 0 1)).map_eq]
    rfl
  have hSΨ : S ∘ Ψ = ofLp ∘ fun x : EuclideanSpace ℝ (ι ⊕ Fin (C.n + 1)) => toLp 2 (M *ᵥ ofLp x) := by
    funext x a
    simp only [Function.comp_apply, S, Ψ, M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [if_true, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [MeasurableEquiv.sumPiEquivProdPi, V]; ring
    · simp [MeasurableEquiv.sumPiEquivProdPi]
  have hMlin : Measurable fun x : EuclideanSpace ℝ (ι ⊕ Fin (C.n + 1)) => toLp 2 (M *ᵥ ofLp x) := by
    have : (fun x : EuclideanSpace ℝ (ι ⊕ Fin (C.n + 1)) => toLp 2 (M *ᵥ ofLp x)) =
        Matrix.toEuclideanLin M := by
      ext x; simp [Matrix.toEuclideanLin]
    rw [this]
    exact (LinearMap.continuous_of_finiteDimensional _).measurable
  have hSm : Measurable S := by
    have : S = (S ∘ Ψ) ∘ Ψ.symm := by funext ω; simp
    rw [this, hSΨ]
    exact ((WithLp.measurable_ofLp _ _).comp hMlin).comp Ψ.symm.measurable
  have hlawS : (ConjInstance.roundMeasure ι C.n).map S =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (C.n + 1))) H).map ofLp := by
    rw [hroundM, Measure.map_map hSm Ψ.measurable, hSΨ, ← hMM, ← map_stdGaussian_mulVec,
      Measure.map_map (WithLp.measurable_ofLp _ _) hMlin]
  have hlawA : (Measure.pi fun _ : Fin (C.n + 1) => gaussianReal 0 1).map (fun z => A *ᵥ z) =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (C.n + 1))) H).map ofLp := by
    rw [pi_map_mulVec, hAA]
  -- the clause event
  set T := {x : Fin (C.n + 1) → ℝ | ∀ j, scoreAssignR C.n x ((C.clause c).vars j) =
    (C.clause c).sign j} with hT
  have hTm : MeasurableSet T := by
    have hsa : Measurable fun x : Fin (C.n + 1) → ℝ => scoreAssignR C.n x := by
      rw [measurable_pi_iff]
      intro i
      have hsB : Measurable ConjInstance.signB := by
        refine measurable_to_countable' fun b => ?_
        cases b
        · have : ConjInstance.signB ⁻¹' {false} = Set.Iio 0 := by
            ext s; simp [ConjInstance.signB]
          rw [this]; exact measurableSet_Iio
        · have : ConjInstance.signB ⁻¹' {true} = Set.Ici 0 := by
            ext s; simp [ConjInstance.signB]
          rw [this]; exact measurableSet_Ici
      have h1 : Measurable fun x : Fin (C.n + 1) → ℝ =>
          (ConjInstance.signB (x i.succ), ConjInstance.signB (x 0)) :=
        (hsB.comp (measurable_pi_apply _)).prodMk (hsB.comp (measurable_pi_apply _))
      exact (measurable_of_countable (fun p : Bool × Bool => p.1 == p.2)).comp h1
    exact hsa (Set.toFinite {x : Fin C.n → Bool | ∀ j, x ((C.clause c).vars j) =
      (C.clause c).sign j}).measurableSet
  have hAlin : Measurable fun z : Fin (C.n + 1) → ℝ => A *ᵥ z :=
    (Matrix.mulVecLin A).continuous_of_finiteDimensional.measurable
  have e1 : C.clauseProb v c = (ConjInstance.roundMeasure ι C.n).real (S ⁻¹' T) := by
    unfold ConjInstance.clauseProb
    congr 1
  have e2 : {z : Fin (C.n + 1) → ℝ | ∀ j, scoreAssignR C.n (A *ᵥ z) ((C.clause c).vars j) =
      (C.clause c).sign j} = (fun z => A *ᵥ z) ⁻¹' T := rfl
  rw [e1, e2, ← map_measureReal_apply hSm hTm, ← map_measureReal_apply hAlin hTm, hlawS, hlawA]
