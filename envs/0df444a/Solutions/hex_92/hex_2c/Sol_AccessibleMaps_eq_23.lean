-- Prove2me | solution 1 for AccessibleMaps.eq_23
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:07.264091+00:00
-- url     : https://prove2.me/submissions/b2a1c949-3c42-4d37-84cc-815aba50a831

import Mathlib
import Definitions.hex_2c.hex_39.Def_AccessibleMaps_accessibleMap
import Definitions.hex_ed.hex_03.Def_AccessibleMaps_dilationMap
import Definitions.hex_9f.hex_62.Def_AccessibleMaps_inhomogeneousPart

open AccessibleMaps QAlgorithms.Papers.Independent.Next46.P02
open ContinuousLinearMap
open scoped ComplexInnerProductSpace

section

variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma parseval_sq {I : Type*} (b : HilbertBasis I ℂ K) (x : K) :
    HasSum (fun i => ‖⟪x, b i⟫‖ ^ 2) (‖x‖ ^ 2) := by
  have h := (b.hasSum_inner_mul_inner x x).mapL (RCLike.reCLM : ℂ →L[ℝ] ℝ)
  change HasSum (fun i => RCLike.re (⟪x, b i⟫ * ⟪b i, x⟫)) (RCLike.re ⟪x, x⟫) at h
  rw [inner_self_eq_norm_sq] at h
  refine h.congr_fun fun i => ?_
  rw [inner_mul_symm_re_eq_norm, norm_mul, norm_inner_symm (b i) x, sq]

-- Transpose the nonnegative array of squared matrix coefficients.
private lemma sq_adjoint [CompleteSpace K] (T : K →L[ℂ] H)
    (hT : Summable (fun i : basisIndex ℂ K => ‖T (referenceBasis i)‖ ^ 2)) :
    Summable (fun j : basisIndex ℂ H => ‖adjoint T (referenceBasis j)‖ ^ 2) := by
  let b : HilbertBasis (basisIndex ℂ K) ℂ K := referenceBasis
  let c : HilbertBasis (basisIndex ℂ H) ℂ H := referenceBasis
  let f := fun p : basisIndex ℂ K × basisIndex ℂ H => ‖⟪T (b p.1), c p.2⟫‖ ^ 2
  have hf : Summable f := by
    apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    exact ⟨fun i => (parseval_sq c (T (b i))).summable,
      hT.congr fun i => (parseval_sq c (T (b i))).tsum_eq.symm⟩
  refine hf.prod_symm.prod.congr fun j => ?_
  refine (tsum_congr fun i => ?_).trans (parseval_sq b (adjoint T (c j))).tsum_eq
  dsimp [f]
  rw [adjoint_inner_left, norm_inner_symm]

private lemma sq_precomp [CompleteSpace K] (S : K →L[ℂ] K)
    (hS : Summable (fun i : basisIndex ℂ K => ‖S (referenceBasis i)‖ ^ 2)) (R : H →L[ℂ] K) :
    Summable (fun j : basisIndex ℂ H => ‖S (R (referenceBasis j))‖ ^ 2) := by
  have h : Summable (fun i : basisIndex ℂ K =>
      ‖(adjoint R ∘L adjoint S) (referenceBasis i)‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_)
      ((sq_adjoint S hS).mul_left (‖adjoint R‖ ^ 2))
    rw [comp_apply, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((adjoint R).le_opNorm _) 2
  simpa only [adjoint_comp, adjoint_adjoint, comp_apply] using
    sq_adjoint (adjoint R ∘L adjoint S) h

-- Absolute convergence of the trace after arbitrary bounded maps on either side.
private def Good (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : K →L[ℂ] K) : Prop :=
  ∀ (L : K →L[ℂ] H) (R : H →L[ℂ] K), Summable (fun i : basisIndex ℂ H =>
    ⟪referenceBasis i, L (T (R (referenceBasis i)))⟫)

private lemma good_density [CompleteSpace K] {T : K →L[ℂ] K} (hT : HayashiHoeffding.IsDensityOp T) :
    Good H T := by
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hT.1
  have hd : Summable (basisDiagonal referenceBasis (star S * S)) := by
    by_contra hn
    exact one_ne_zero (hT.2.2.symm.trans (tsum_eq_zero_of_not_summable hn))
  have hS : Summable (fun i : basisIndex ℂ K => ‖S (referenceBasis i)‖ ^ 2) := by
    refine (hd.hasSum.mapL (RCLike.reCLM : ℂ →L[ℝ] ℝ)).summable.congr fun i => ?_
    change RCLike.re ⟪referenceBasis i, adjoint S (S (referenceBasis i))⟫ = _
    rw [adjoint_inner_right, inner_self_eq_norm_sq]
  intro L R
  refine Summable.of_norm_bounded ((sq_precomp S hS (adjoint L)).add
    (sq_precomp S hS R)) fun i => ?_
  let e : H := referenceBasis i
  change ‖⟪e, L (adjoint S (S (R e)))⟫‖ ≤ ‖S (adjoint L e)‖ ^ 2 + ‖S (R e)‖ ^ 2
  rw [← adjoint_inner_left, adjoint_inner_right]
  apply (norm_inner_le_norm _ _).trans
  nlinarith [sq_nonneg (‖S (adjoint L e)‖ - ‖S (R e)‖)]

private lemma good_sum {I : Type*} [Fintype I] (T : I → K →L[ℂ] K)
    (h : ∀ i, Good H (T i)) : Good H (∑ i, T i) := by
  intro L R
  simp only [sum_apply, map_sum, inner_sum]
  exact summable_sum fun i _ => h i L R

private lemma good_comp {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    {T : K →L[ℂ] K} (h : Good H T) (A : K →L[ℂ] D) (B : D →L[ℂ] K) :
    Good H (A ∘L T ∘L B) := by
  intro L R
  exact h (L ∘L A) (B ∘L R)

private lemma good_smul {T : K →L[ℂ] K} (h : Good H T) (z : ℂ) : Good H (z • T) := by
  intro L R
  simp only [smul_apply, map_smul, inner_smul_right]
  exact (h L R).mul_left z

end

variable {a H : Type*} [Fintype a] [DecidableEq a] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

private lemma good_product {T : Composite a H →L[ℂ] Composite a H} (h : Good H T)
    (ρ : Matrix a a ℂ) : Good H (tensorOp ρ (trA T)) := by
  have hm : Good H (trA T) := by
    unfold trA
    exact good_sum _ fun i => good_comp h _ _
  unfold tensorOp
  exact good_sum _ fun i => good_sum _ fun j => good_comp (good_smul hm (ρ i j)) _ _

theorem solution (E : AffineAssignment a H) (U : unitary (Composite a H →L[ℂ] Composite a H))
    (ρ : Matrix a a ℂ) (hρ : ρ ∈ E.V) :
    accessibleMap E U ρ = dilationMap E U ρ ρ + inhomogeneousPart E U ρ := by
  have hT : Good H (E.assign ρ) := good_density (E.isDensityOp ρ hρ)
  have hP : Good H (tensorOp ρ (E.marginal ρ)) := good_product hT ρ
  ext i j
  let L := PiLp.proj 2 (fun _ : a => H) i ∘L U.val
  let R := adjoint U.val ∘L (inject j : H →L[ℂ] Composite a H)
  have hsub := (hT L R).tsum_sub (hP L R)
  simp only [accessibleMap, dilationMap, inhomogeneousPart, AffineAssignment.correlation,
    reducedEvolution, trB, Matrix.of_apply, Matrix.add_apply, basisOperatorTrace, basisDiagonal,
    block, comp_apply, sub_apply, map_sub, inner_sub_right]
  simp only [L, R, comp_apply] at hsub
  rw [hsub, add_sub_cancel]
