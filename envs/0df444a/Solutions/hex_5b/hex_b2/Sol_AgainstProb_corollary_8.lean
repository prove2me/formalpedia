-- Prove2me | solution 1 for AgainstProb.corollary_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:11:58.720784+00:00
-- url     : https://prove2.me/submissions/e7d590af-a587-4fe7-8d84-874578cecdf9

import Mathlib
import Definitions.hex_0c.hex_98.Def_AgainstProb_Decoding
import Theorems.hex_65.hex_82.Thm_AgainstProb_theorem_6

open QAlgorithms.Papers.Independent.Next46.P02 Filter Topology MeasureTheory
open scoped ENNReal InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace Cor8Aux

open AgainstProb ContinuousLinearMap InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma hilbertPositiveSqrt_eq' (A B : H →L[ℂ] H) (hB : B.IsPositive) (hBB : B.comp B = A) :
    hilbertPositiveSqrt A = B := by
  unfold hilbertPositiveSqrt
  have h2 : CFC.sqrt A = B :=
    CFC.sqrt_unique (by rw [mul_def, hBB]) ((nonneg_iff_isPositive B).2 hB)
  by_cases hA : A = 0
  · rw [if_pos hA]
    rw [hA, CFC.sqrt_zero] at h2
    exact h2
  · rw [if_neg hA]
    have hex : ∃ B : H →L[ℂ] H, B.IsPositive ∧ B.comp B = A := ⟨B, hB, hBB⟩
    rw [dif_pos hex]
    have hc := Classical.choose_spec hex
    have h1 : CFC.sqrt A = Classical.choose hex :=
      CFC.sqrt_unique (by rw [mul_def, hc.2]) ((nonneg_iff_isPositive _).2 hc.1)
    rw [← h1, h2]

lemma im_inner_self_of_sa (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (x : H) :
    (⟪x, A x⟫_ℂ).im = 0 := by
  have hAa : adjoint A = A := isSelfAdjoint_iff'.1 hA
  have h1 : ⟪x, A x⟫_ℂ = (starRingEnd ℂ) ⟪x, A x⟫_ℂ := by
    rw [inner_conj_symm, ← adjoint_inner_left, hAa]
  exact Complex.conj_eq_iff_im.1 h1.symm

/-- For a density operator, the diagonal of `ρ` in the reference basis has real sum `1`. -/
lemma hasSum_re_diag (ρ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ) :
    HasSum (fun i => RCLike.re (basisDiagonal referenceBasis ρ i)) 1 := by
  obtain ⟨hpos, htc, htr⟩ := hρ
  have hP : ρ.IsPositive := (nonneg_iff_isPositive ρ).1 hpos
  have hmod : hilbertOperatorModulus ρ = ρ := by
    unfold hilbertOperatorModulus
    apply hilbertPositiveSqrt_eq' _ ρ hP
    have : adjoint ρ = ρ := (isSelfAdjoint_iff'.1 hP.isSelfAdjoint)
    rw [this]
  unfold IsModulusTraceClass at htc
  rw [hmod] at htc
  have hre : ∀ i, ((RCLike.re (basisDiagonal referenceBasis ρ i) : ℝ) : ℂ) =
      basisDiagonal referenceBasis ρ i := by
    intro i
    apply Complex.ext
    · simp
    · simp only [Complex.ofReal_im]
      exact (im_inner_self_of_sa ρ hP.isSelfAdjoint _).symm
  have hs : Summable (fun i => basisDiagonal referenceBasis ρ i) := by
    have := (Complex.summable_ofReal).2 htc
    simpa only [hre] using this
  have h1 : (∑' i, basisDiagonal referenceBasis ρ i) = 1 := htr
  have h2 : ((∑' i, RCLike.re (basisDiagonal referenceBasis ρ i) : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_tsum]; simp only [hre]; exact h1
  have h3 : (∑' i, RCLike.re (basisDiagonal referenceBasis ρ i)) = 1 := by exact_mod_cast h2
  rw [← h3]
  exact htc.hasSum


section POVMBasics

lemma eff_isPos (N : POVM H) (F : Set N.Ω) : (N.eff F).IsPositive :=
  (nonneg_iff_isPositive _).1 (N.eff_nonneg F)

lemma eff_sa (N : POVM H) (F : Set N.Ω) : IsSelfAdjoint (N.eff F) :=
  (eff_isPos N F).isSelfAdjoint

lemma re_inner_eff_nonneg (N : POVM H) (F : Set N.Ω) (x : H) :
    0 ≤ RCLike.re ⟪x, N.eff F x⟫_ℂ :=
  (eff_isPos N F).re_inner_nonneg_right x

lemma re_inner_eff_union (N : POVM H) {F G : Set N.Ω} (hF : MeasurableSet F)
    (hG : MeasurableSet G) (hd : Disjoint F G) (x : H) :
    RCLike.re ⟪x, N.eff (F ∪ G) x⟫_ℂ =
      RCLike.re ⟪x, N.eff F x⟫_ℂ + RCLike.re ⟪x, N.eff G x⟫_ℂ := by
  obtain ⟨μ, hμ⟩ := N.sigma_additive x
  have h := measure_union hd hG (μ := μ)
  rw [hμ _ (hF.union hG), hμ _ hF, hμ _ hG] at h
  have h1 := re_inner_eff_nonneg N F x
  have h2 := re_inner_eff_nonneg N G x
  have h0 := re_inner_eff_nonneg N (F ∪ G) x
  rw [← ENNReal.ofReal_add h1 h2] at h
  exact (ENNReal.ofReal_eq_ofReal_iff h0 (add_nonneg h1 h2)).1 h

lemma re_inner_comm' (A : H →L[ℂ] H) (x : H) :
    RCLike.re ⟪A x, x⟫_ℂ = RCLike.re ⟪x, A x⟫_ℂ := by
  have h := inner_conj_symm (𝕜 := ℂ) (A x) x
  rw [← h]
  simp only [RCLike.re_to_complex, Complex.conj_re]

lemma eq_of_re_inner_eq {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (h : ∀ x, RCLike.re ⟪x, A x⟫_ℂ = RCLike.re ⟪x, B x⟫_ℂ) : A = B := by
  apply le_antisymm
  · rw [ContinuousLinearMap.le_def]
    refine ⟨(hB.sub hA).isSymmetric, fun x => ?_⟩
    rw [reApplyInnerSelf_apply, re_inner_comm', sub_apply, inner_sub_right, map_sub, h x]
    simp
  · rw [ContinuousLinearMap.le_def]
    refine ⟨(hA.sub hB).isSymmetric, fun x => ?_⟩
    rw [reApplyInnerSelf_apply, re_inner_comm', sub_apply, inner_sub_right, map_sub, h x]
    simp

lemma eff_union (N : POVM H) {F G : Set N.Ω} (hF : MeasurableSet F)
    (hG : MeasurableSet G) (hd : Disjoint F G) :
    N.eff (F ∪ G) = N.eff F + N.eff G := by
  apply eq_of_re_inner_eq (eff_sa N _) ((eff_sa N F).add (eff_sa N G))
  intro x
  rw [re_inner_eff_union N hF hG hd x, add_apply, inner_add_right, map_add]

lemma eff_empty (N : POVM H) : N.eff ∅ = 0 := by
  have h := eff_union N MeasurableSet.empty MeasurableSet.empty (Set.disjoint_empty ∅)
  rw [Set.empty_union] at h
  have : N.eff ∅ + N.eff ∅ = N.eff ∅ + 0 := by rw [← h, add_zero]
  exact add_left_cancel this

lemma eff_finset_union (N : POVM H) {ι : Type*} (s : Finset ι) (F : ι → Set N.Ω)
    (hF : ∀ i ∈ s, MeasurableSet (F i)) (hd : (↑s : Set ι).PairwiseDisjoint F) :
    N.eff (⋃ i ∈ s, F i) = ∑ i ∈ s, N.eff (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eff_empty]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hF' : ∀ i ∈ s, MeasurableSet (F i) := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hd' : (↑s : Set ι).PairwiseDisjoint F :=
      hd.subset (by intro x hx; exact Finset.mem_insert_of_mem hx)
    rw [← ih hF' hd']
    apply eff_union N (hF a (Finset.mem_insert_self a s))
      (Finset.measurableSet_biUnion s (fun i hi => hF' i hi))
    rw [Set.disjoint_iUnion₂_right]
    intro i hi
    exact hd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
      (fun h => ha (h ▸ hi))

lemma eff_add_compl (N : POVM H) {F : Set N.Ω} (hF : MeasurableSet F) :
    N.eff F + N.eff Fᶜ = 1 := by
  rw [← eff_union N hF hF.compl disjoint_compl_right, Set.union_compl_self, N.eff_univ]


lemma re_inner_eff_le (N : POVM H) (F : Set N.Ω) (x : H) :
    RCLike.re ⟪x, N.eff F x⟫_ℂ ≤ ‖x‖ ^ 2 := by
  by_cases hF : MeasurableSet F
  · have h := eff_add_compl N hF
    have h2 := re_inner_eff_nonneg N Fᶜ x
    have h3 : RCLike.re ⟪x, N.eff F x⟫_ℂ + RCLike.re ⟪x, N.eff Fᶜ x⟫_ℂ = ‖x‖ ^ 2 := by
      rw [← map_add, ← inner_add_right, ← ContinuousLinearMap.add_apply, h,
        ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K]
      first
        | (rw [← RCLike.ofReal_pow, RCLike.ofReal_re])
        | (norm_cast)
        | simp
    linarith
  · rw [N.eff_nonmeas F hF]; simp

end POVMBasics

section Kit

variable {ι : Type*} (b : HilbertBasis ι ℂ H)

lemma parseval_norm (x : H) : HasSum (fun j => ‖⟪b j, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := b.hasSum_inner_mul_inner x x
  have h' := h.mapL Complex.reCLM
  have e : ∀ i, Complex.reCLM (⟪x, b i⟫_ℂ * ⟪b i, x⟫_ℂ) = ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
    intro i
    rw [← inner_conj_symm, Complex.reCLM_apply, Complex.conj_mul']
    norm_cast
  simp only [e] at h'
  convert h' using 1
  simp only [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
  norm_cast

lemma hs_adjoint (A : H →L[ℂ] H) (hA : Summable (fun i => ‖A (b i)‖ ^ 2)) :
    Summable (fun i => ‖adjoint A (b i)‖ ^ 2) := by
  have e1 : ∀ i, ENNReal.ofReal (‖A (b i)‖ ^ 2) =
      ∑' j, ENNReal.ofReal (‖⟪b j, A (b i)⟫_ℂ‖ ^ 2) := by
    intro i
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (parseval_norm b _).summable,
      (parseval_norm b _).tsum_eq]
  have e2 : ∀ j, ENNReal.ofReal (‖adjoint A (b j)‖ ^ 2) =
      ∑' i, ENNReal.ofReal (‖⟪b j, A (b i)⟫_ℂ‖ ^ 2) := by
    intro j
    have hh : ∀ i, ‖⟪b j, A (b i)⟫_ℂ‖ = ‖⟪b i, adjoint A (b j)⟫_ℂ‖ := fun i => by
      rw [adjoint_inner_right, norm_inner_symm]
    simp only [hh]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (parseval_norm b _).summable,
      (parseval_norm b _).tsum_eq]
  have htot : ∑' j, ENNReal.ofReal (‖adjoint A (b j)‖ ^ 2) =
      ∑' i, ENNReal.ofReal (‖A (b i)‖ ^ 2) := by
    simp only [e1, e2]
    exact ENNReal.tsum_comm
  have hfin : ∑' j, ENNReal.ofReal (‖adjoint A (b j)‖ ^ 2) ≠ ⊤ := by
    rw [htot, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hA]
    exact ENNReal.ofReal_ne_top
  have := ENNReal.summable_toReal hfin
  simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using this

lemma hasSum_swap (A B : H →L[ℂ] H) (hA : Summable (fun i => ‖A (b i)‖ ^ 2))
    (hB : Summable (fun i => ‖B (b i)‖ ^ 2)) :
    HasSum (fun i => ⟪A (b i), B (b i)⟫_ℂ) (∑' j, ⟪adjoint B (b j), adjoint A (b j)⟫_ℂ) := by
  set f : ι × ι → ℂ := fun p => ⟪A (b p.1), b p.2⟫_ℂ * ⟪b p.2, B (b p.1)⟫_ℂ with hf
  set g : ι × ι → ℝ := fun p => (‖⟪b p.2, A (b p.1)⟫_ℂ‖ ^ 2 + ‖⟪b p.2, B (b p.1)⟫_ℂ‖ ^ 2) / 2
    with hg
  have hfg : ∀ p, ‖f p‖ ≤ g p := by
    intro p
    rw [hf, hg]
    simp only
    rw [norm_mul, norm_inner_symm (A (b p.1))]
    nlinarith [sq_nonneg (‖⟪b p.2, A (b p.1)⟫_ℂ‖ - ‖⟪b p.2, B (b p.1)⟫_ℂ‖)]
  have hgs : Summable g := by
    rw [summable_prod_of_nonneg (fun p => by rw [hg]; positivity)]
    refine ⟨fun i => ?_, ?_⟩
    · exact (((parseval_norm b (A (b i))).add (parseval_norm b (B (b i)))).div_const 2).summable
    · have : (fun i => ∑' j, g (i, j)) = fun i => (‖A (b i)‖ ^ 2 + ‖B (b i)‖ ^ 2) / 2 := by
        funext i
        exact (((parseval_norm b (A (b i))).add (parseval_norm b (B (b i)))).div_const 2).tsum_eq
      rw [this]
      exact (hA.add hB).div_const 2
  have hfs : Summable f := Summable.of_norm_bounded hgs hfg
  have h1 : ∀ i, HasSum (fun j => f (i, j)) ⟪A (b i), B (b i)⟫_ℂ := by
    intro i
    exact b.hasSum_inner_mul_inner (A (b i)) (B (b i))
  have h2 : ∀ j, HasSum (fun i => f (i, j)) ⟪adjoint B (b j), adjoint A (b j)⟫_ℂ := by
    intro j
    have h := b.hasSum_inner_mul_inner (adjoint B (b j)) (adjoint A (b j))
    refine h.congr_fun (fun i => ?_)
    rw [hf]
    simp only
    rw [adjoint_inner_left, adjoint_inner_right, mul_comm]
  have hA1 := hfs.hasSum.prod_fiberwise h1
  have hA2 := hfs.prod_symm.hasSum.prod_fiberwise h2
  have heq : ∑' j, ⟪adjoint B (b j), adjoint A (b j)⟫_ℂ = ∑' p, f p := by
    rw [hA2.tsum_eq]
    exact (Equiv.prodComm ι ι).tsum_eq f
  rw [heq]
  exact hA1

end Kit

section TraceDensity

lemma sqrt_facts (ρ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ) :
    (CFC.sqrt ρ).IsPositive ∧ adjoint (CFC.sqrt ρ) = CFC.sqrt ρ ∧
      CFC.sqrt ρ * CFC.sqrt ρ = ρ ∧
      HasSum (fun i => ‖CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) i)‖ ^ 2)
        1 := by
  set R := CFC.sqrt ρ with hR
  have hRR : R * R = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.1
  have hRpos : R.IsPositive := (nonneg_iff_isPositive R).1 (CFC.sqrt_nonneg ρ)
  have hRa : adjoint R = R := isSelfAdjoint_iff'.1 hRpos.isSelfAdjoint
  refine ⟨hRpos, hRa, hRR, ?_⟩
  have hdiag : ∀ i, ‖R ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) i)‖ ^ 2 =
      RCLike.re (basisDiagonal referenceBasis ρ i) := by
    intro i
    rw [basisDiagonal, ← hRR, ContinuousLinearMap.mul_apply, ← adjoint_inner_left, hRa,
      inner_self_eq_norm_sq_to_K]
    first
      | (rw [← RCLike.ofReal_pow, RCLike.ofReal_re])
      | (norm_cast)
      | simp
  simp only [hdiag]
  exact hasSum_re_diag ρ hρ

lemma hasSum_trace (X ρ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ) :
    HasSum (fun i => basisDiagonal referenceBasis (X * ρ) i)
      (∑' j, ⟪CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j),
        X (CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j))⟫_ℂ) := by
  obtain ⟨hRpos, hRa, hRR, hsumR⟩ := sqrt_facts ρ hρ
  set R := CFC.sqrt ρ with hR
  set b := (referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) with hb
  have hXR : Summable (fun i => ‖(X * R) (b i)‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun i => ?_)
      (hsumR.summable.mul_left (‖X‖ ^ 2))
    rw [ContinuousLinearMap.mul_apply, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (X.le_opNorm _) 2
  have hadj : adjoint (X * R) = R * adjoint X := by
    rw [mul_def, adjoint_comp, hRa, ← mul_def]
  have hA : Summable (fun i => ‖(R * adjoint X) (b i)‖ ^ 2) := by
    have := hs_adjoint b (X * R) hXR
    rwa [hadj] at this
  have h := hasSum_swap b (R * adjoint X) R hA hsumR.summable
  have hadj2 : adjoint (R * adjoint X) = X * R := by
    rw [mul_def, adjoint_comp, hRa, adjoint_adjoint, ← mul_def]
  rw [hRa, hadj2] at h
  refine h.congr_fun (fun i => ?_)
  calc basisDiagonal referenceBasis (X * ρ) i = ⟪b i, X (R (R (b i)))⟫_ℂ := by
        rw [basisDiagonal, ← hRR]; rfl
    _ = ⟪adjoint X (b i), R (R (b i))⟫_ℂ := (adjoint_inner_left X (R (R (b i))) (b i)).symm
    _ = ⟪adjoint R (adjoint X (b i)), R (b i)⟫_ℂ :=
        (adjoint_inner_left R (R (b i)) (adjoint X (b i))).symm
    _ = ⟪(R * adjoint X) (b i), R (b i)⟫_ℂ := by rw [hRa]; rfl

lemma summable_inner_trace (X ρ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ) :
    Summable (fun j => ⟪CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j),
        X (CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j))⟫_ℂ) := by
  obtain ⟨-, -, -, hsumR⟩ := sqrt_facts ρ hρ
  refine Summable.of_norm_bounded (hsumR.summable.mul_left ‖X‖) (fun j => ?_)
  refine (norm_inner_le_norm _ _).trans ?_
  have := X.le_opNorm (CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j))
  nlinarith [norm_nonneg (CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j))]

lemma tr_bounds (X ρ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ) (hX : 0 ≤ X)
    (hX1 : ∀ x, RCLike.re ⟪x, X x⟫_ℂ ≤ ‖x‖ ^ 2) : 0 ≤ tr (X * ρ) ∧ tr (X * ρ) ≤ 1 := by
  obtain ⟨-, -, -, hsumR⟩ := sqrt_facts ρ hρ
  have h := hasSum_trace X ρ hρ
  have hs := (summable_inner_trace X ρ hρ).hasSum
  have hre := hs.mapL Complex.reCLM
  have htr : tr (X * ρ) = ∑' j, Complex.reCLM
      ⟪CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j),
        X (CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j))⟫_ℂ := by
    unfold tr basisOperatorTrace
    rw [h.tsum_eq, hre.tsum_eq]
    rfl
  have hpos : ∀ j, 0 ≤ Complex.reCLM
      ⟪CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j),
        X (CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j))⟫_ℂ :=
    fun j => ((nonneg_iff_isPositive X).1 hX).re_inner_nonneg_right _
  refine ⟨?_, ?_⟩
  · rw [htr]; exact tsum_nonneg hpos
  · rw [htr, ← hsumR.tsum_eq]
    exact hre.summable.tsum_le_tsum (fun j => hX1 _) hsumR.summable

lemma tr_sub (X ρ σ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ)
    (hσ : HayashiHoeffding.IsDensityOp σ) :
    tr (X * (ρ - σ)) = tr (X * ρ) - tr (X * σ) := by
  have h := (hasSum_trace X ρ hρ).sub (hasSum_trace X σ hσ)
  have h' : HasSum (fun i => basisDiagonal referenceBasis (X * (ρ - σ)) i)
      ((∑' j, ⟪CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j),
        X (CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j))⟫_ℂ) -
       (∑' j, ⟪CFC.sqrt σ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j),
        X (CFC.sqrt σ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j))⟫_ℂ)) := by
    refine h.congr_fun (fun i => ?_)
    simp only [basisDiagonal, mul_sub, ContinuousLinearMap.sub_apply, inner_sub_right]
  unfold tr basisOperatorTrace
  rw [h'.tsum_eq, (hasSum_trace X ρ hρ).tsum_eq, (hasSum_trace X σ hσ).tsum_eq, Complex.sub_re]

lemma tr_finsupp (c : (H →L[ℂ] H) →₀ ℝ) (ρ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ) :
    tr ((c.sum fun E a => a • E) * ρ) = c.sum (fun E a => a * tr (E * ρ)) := by
  unfold Finsupp.sum
  have h := hasSum_sum (s := c.support) (fun E _ => (hasSum_trace E ρ hρ).mul_left ((c E : ℝ) : ℂ))
  have h' : HasSum (fun i => basisDiagonal referenceBasis ((∑ E ∈ c.support, c E • E) * ρ) i)
      (∑ E ∈ c.support, ((c E : ℝ) : ℂ) *
        ∑' j, ⟪CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j),
          E (CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j))⟫_ℂ) := by
    refine h.congr_fun (fun i => ?_)
    simp only [basisDiagonal, ContinuousLinearMap.mul_apply, ContinuousLinearMap.coe_sum',
      Finset.sum_apply, ContinuousLinearMap.smul_apply, inner_sum]
    apply Finset.sum_congr rfl
    intro E _
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
    first | rfl | norm_cast | simp
  unfold tr basisOperatorTrace
  rw [h'.tsum_eq, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro E _
  dsimp only
  rw [Complex.re_ofReal_mul, (hasSum_trace E ρ hρ).tsum_eq]

end TraceDensity

section Conv

/-- Re-expanding decoding coefficients through a representation of each operator. -/
def convP (rep : (H →L[ℂ] H) → ((H →L[ℂ] H) →₀ ℝ)) (p : (H →L[ℂ] H) →₀ ℝ) :
    (H →L[ℂ] H) →₀ ℝ :=
  p.sum (fun E a => a • rep E)

lemma convP_apply (rep : (H →L[ℂ] H) → ((H →L[ℂ] H) →₀ ℝ)) (p : (H →L[ℂ] H) →₀ ℝ)
    (X : H →L[ℂ] H) : convP rep p X = p.sum (fun E a => a * rep E X) := by
  unfold convP
  rw [Finsupp.sum_apply]
  rfl

lemma convP_nonneg (rep : (H →L[ℂ] H) → ((H →L[ℂ] H) →₀ ℝ)) (p : (H →L[ℂ] H) →₀ ℝ)
    (hrep : ∀ E X, 0 ≤ rep E X) (hp : ∀ E, 0 ≤ p E) (X : H →L[ℂ] H) : 0 ≤ convP rep p X := by
  rw [convP_apply]
  exact Finset.sum_nonneg (fun E _ => mul_nonneg (hp E) (hrep E X))

lemma convP_support (rep : (H →L[ℂ] H) → ((H →L[ℂ] H) →₀ ℝ)) (p : (H →L[ℂ] H) →₀ ℝ)
    (G : Set (H →L[ℂ] H)) (hsupp : ∀ E ∈ p.support, ((rep E).support : Set (H →L[ℂ] H)) ⊆ G) :
    ((convP rep p).support : Set (H →L[ℂ] H)) ⊆ G := by
  classical
  intro X hX
  unfold convP at hX
  have := Finsupp.support_sum hX
  obtain ⟨E, hE, hXE⟩ := Finset.mem_biUnion.1 this
  exact hsupp E hE (Finsupp.support_smul hXE)

lemma tr_convP (rep : (H →L[ℂ] H) → ((H →L[ℂ] H) →₀ ℝ)) (p : (H →L[ℂ] H) →₀ ℝ)
    (ρ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ)
    (hrep : ∀ E ∈ p.support, E = (rep E).sum (fun X a => a • X)) :
    (convP rep p).sum (fun X c => c * tr (X * ρ)) = p.sum (fun E c => c * tr (E * ρ)) := by
  classical
  unfold convP
  rw [Finsupp.sum_sum_index (fun _ => zero_mul _) (fun _ c1 c2 => add_mul c1 c2 _)]
  apply Finsupp.sum_congr
  intro E hE
  rw [Finsupp.sum_smul_index (fun _ => zero_mul _)]
  have htr : tr (E * ρ) = (rep E).sum (fun X a => a * tr (X * ρ)) := by
    have := tr_finsupp (rep E) ρ hρ
    rw [← hrep E hE] at this
    exact this
  rw [htr, Finsupp.mul_sum]
  apply Finsupp.sum_congr
  intro X _
  ring

end Conv

section Triv

lemma isSetSemiring_meas (Ω : Type*) [MeasurableSpace Ω] :
    IsSetSemiring {s : Set Ω | MeasurableSet s} :=
  (⟨MeasurableSet.empty, fun _ _ hs ht => hs.union ht, fun _ _ hs ht => hs.diff ht⟩ :
    IsSetRing {s : Set Ω | MeasurableSet s}).isSetSemiring

/-- A decoding operation with all coefficients zero. -/
def trivDec (O : Set (H →L[ℂ] H)) (Ω : Type) [MeasurableSpace Ω] : DecodingOp O Ω where
  S := {s | MeasurableSet s}
  semiAlg := ⟨isSetSemiring_meas Ω, MeasurableSet.univ⟩
  generates := MeasurableSpace.generateFrom_measurableSet
  disjUnion := fun _ hA _ hB _ => MeasurableSet.union hA hB
  p := fun _ => 0
  p_nonneg := fun _ _ => le_refl _
  p_support := fun _ => by simp

lemma decodable_of_exact (M' : Set (OpMeasure H)) (O : Set (H →L[ℂ] H))
    (hex : ExactlyDecodable M' O) (ε : ℝ) (hε : 0 < ε) : Decodable M' O ε := by
  classical
  refine ⟨fun N _ => if h : (∃ D : DecodingOp O N.Ω, ∀ ρ : DensityOp H, D.error N ρ.1 = 0)
    then h.choose else trivDec O N.Ω, fun ρ => ?_⟩
  have : (fun k : ℕ => ⨆ N ∈ M', ((fun N (_ : ℕ) => if h : (∃ D : DecodingOp O N.Ω,
      ∀ ρ : DensityOp H, D.error N ρ.1 = 0) then h.choose else trivDec O N.Ω) N k).error N ρ.1) =
      fun _ => 0 := by
    funext k
    apply le_antisymm _ bot_le
    apply iSup₂_le
    intro N hN
    simp only
    rw [dif_pos (hex N hN)]
    exact le_of_eq ((hex N hN).choose_spec ρ)
  rw [this, limsup_const]
  exact ENNReal.ofReal_pos.2 hε

end Triv

section Main

lemma mapDomain_nonneg (f : (H →L[ℂ] H) → (H →L[ℂ] H)) (v : (H →L[ℂ] H) →₀ ℝ)
    (hv : ∀ X, 0 ≤ v X) (Y : H →L[ℂ] H) : 0 ≤ Finsupp.mapDomain f v Y := by
  classical
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  apply Finset.sum_nonneg
  intro X _
  dsimp only
  rw [Finsupp.single_apply]
  split_ifs
  · exact hv X
  · exact le_refl _

lemma conj_nonneg (P X : H →L[ℂ] H) (hPa : adjoint P = P) (hX : 0 ≤ X) : 0 ≤ P * X * P := by
  have h := ((nonneg_iff_isPositive X).1 hX).adjoint_conj P
  rw [hPa] at h
  exact (nonneg_iff_isPositive _).2 (by simpa [mul_def, ContinuousLinearMap.comp_assoc] using h)

lemma sum_conj (P : H →L[ℂ] H) (c : (H →L[ℂ] H) →₀ ℝ) :
    P * (c.sum fun X a => a • X) * P = c.sum (fun X a => a • (P * X * P)) := by
  unfold Finsupp.sum
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro X _
  rw [mul_smul_comm, smul_mul_assoc]

lemma V_mono (V : ℕ → Submodule ℂ H) (hV : ∀ d, V d ≤ V (d + 1)) {a b : ℕ} (h : a ≤ b) :
    V a ≤ V b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hV _)

/-- Converting a decoding operation through representations of its operators. -/
def convDec {O0 : Set (H →L[ℂ] H)} {Ω : Type} [MeasurableSpace Ω] (D0 : DecodingOp O0 Ω)
    (rep : (H →L[ℂ] H) → ((H →L[ℂ] H) →₀ ℝ)) (O : Set (H →L[ℂ] H))
    (hrep : ∀ E X, 0 ≤ rep E X)
    (hs : ∀ F, ∀ E ∈ (D0.p F).support, ((rep E).support : Set (H →L[ℂ] H)) ⊆ O) :
    DecodingOp O Ω where
  S := D0.S
  semiAlg := D0.semiAlg
  generates := D0.generates
  disjUnion := D0.disjUnion
  p := fun F => convP rep (D0.p F)
  p_nonneg := fun F X => convP_nonneg _ _ hrep (D0.p_nonneg F) X
  p_support := fun F => convP_support _ _ _ (hs F)

lemma convDec_error {O0 : Set (H →L[ℂ] H)} (N : OpMeasure H) (D0 : DecodingOp O0 N.Ω)
    (rep : (H →L[ℂ] H) → ((H →L[ℂ] H) →₀ ℝ)) (O : Set (H →L[ℂ] H))
    (hrep : ∀ E X, 0 ≤ rep E X)
    (hs : ∀ F, ∀ E ∈ (D0.p F).support, ((rep E).support : Set (H →L[ℂ] H)) ⊆ O)
    (ρ : DensityOp H) (hrepE : ∀ F, ∀ E ∈ (D0.p F).support, E = (rep E).sum (fun X a => a • X)) :
    (convDec D0 rep O hrep hs).error N ρ.1 = D0.error N ρ.1 := by
  have h : ∀ F, (convDec D0 rep O hrep hs).output ρ.1 F = D0.output ρ.1 F :=
    fun F => tr_convP rep (D0.p F) ρ.1 ρ.2 (hrepE F)
  unfold DecodingOp.error
  simp only [h]
  rfl

/-- A decoding operation on the algebra of all measurable sets. -/
def measDec (O : Set (H →L[ℂ] H)) (Ω : Type) [MeasurableSpace Ω]
    (p : Set Ω → (H →L[ℂ] H) →₀ ℝ) (hp : ∀ F E, 0 ≤ p F E)
    (hs : ∀ F, ((p F).support : Set (H →L[ℂ] H)) ⊆ O) : DecodingOp O Ω where
  S := {s | MeasurableSet s}
  semiAlg := ⟨isSetSemiring_meas Ω, MeasurableSet.univ⟩
  generates := MeasurableSpace.generateFrom_measurableSet
  disjUnion := fun _ hA _ hB _ => MeasurableSet.union hA hB
  p := p
  p_nonneg := hp
  p_support := hs

lemma measDec_error_zero (O : Set (H →L[ℂ] H)) (N : OpMeasure H)
    (p : Set N.Ω → (H →L[ℂ] H) →₀ ℝ) (hp : ∀ F E, 0 ≤ p F E)
    (hs : ∀ F, ((p F).support : Set (H →L[ℂ] H)) ⊆ O) (ρ : DensityOp H)
    (hout : ∀ F, MeasurableSet F → (p F).sum (fun E c => c * tr (E * ρ.1)) = tr (N.eff F * ρ.1)) :
    (measDec O N.Ω p hp hs).error N ρ.1 = 0 := by
  apply le_antisymm _ bot_le
  apply iSup₂_le
  intro F hF
  have h := hout F hF
  show ENNReal.ofReal |(p F).sum (fun E c => c * tr (E * ρ.1)) - tr (N.eff F * ρ.1)| ≤ 0
  rw [h, sub_self, abs_zero, ENNReal.ofReal_zero]

end Main

end Cor8Aux

open AgainstProb Cor8Aux ContinuousLinearMap

theorem entropy_of_efficient {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : Set (POVM H)) (hE : Efficient M) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      AsymptoticEntropyAtMost M (fun n => (2 : ℝ) ^ (δ n * 2 ^ n)) := by
  classical
  obtain ⟨V, P, Md, hV, hVfd, hP, hMeq, -, hcons, C, k, hG⟩ := hE
  choose G hGpos hGcard hGrep using hG
  have hGfin : ∀ d (hd : 1 ≤ d), (G d hd).Finite := by
    intro d hd
    by_contra hinf
    have h1 : (G d hd).encard = ⊤ := Set.encard_eq_top_iff.2 hinf
    have h2 := hGcard d hd
    rw [h1] at h2
    simp at h2
    exact (ENNReal.mul_ne_top (ENNReal.natCast_ne_top C)
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top d))) h2
  set Gf : ℕ → Finset (H →L[ℂ] H) := fun d => if hd : 1 ≤ d then (hGfin d hd).toFinset else ∅
    with hGf
  have hGf_mem : ∀ d (hd : 1 ≤ d) X, X ∈ Gf d ↔ X ∈ G d hd := by
    intro d hd X; simp [hGf, hd]
  have hGf_pos : ∀ d X, X ∈ Gf d → 0 ≤ X := by
    intro d X hX
    by_cases hd : 1 ≤ d
    · exact hGpos d hd X ((hGf_mem d hd X).1 hX)
    · simp [hGf, hd] at hX
  have hGf_card : ∀ d, 1 ≤ d → (Gf d).card ≤ C * d ^ k := by
    intro d hd
    have h2 := hGcard d hd
    rw [(hGfin d hd).encard_eq_coe_toFinset_card] at h2
    have h3 : (((hGfin d hd).toFinset.card : ℕ) : ℝ≥0∞) ≤ ((C * d ^ k : ℕ) : ℝ≥0∞) := by
      push_cast; exact_mod_cast h2
    have h4 : (hGfin d hd).toFinset.card ≤ C * d ^ k := by exact_mod_cast h3
    simpa [hGf, hd] using h4
  -- representations of effects
  set rep : ℕ → (H →L[ℂ] H) → ((H →L[ℂ] H) →₀ ℝ) := fun d E =>
    if h : 1 ≤ d ∧ E ∈ effectsOf (Md d) then (hGrep d h.1 E h.2).choose else 0 with hrep
  have hrep_nonneg : ∀ d E X, 0 ≤ rep d E X := by
    intro d E X
    simp only [hrep]
    split_ifs with h
    · exact (hGrep d h.1 E h.2).choose_spec.1 X
    · exact le_refl _
  have hrep_supp : ∀ d (hd : 1 ≤ d) E, E ∈ effectsOf (Md d) →
      ((rep d E).support : Set (H →L[ℂ] H)) ⊆ G d hd := by
    intro d hd E hE
    simp only [hrep, dif_pos (And.intro hd hE)]
    exact (hGrep d hd E hE).choose_spec.2.1
  have hrep_eq : ∀ d (hd : 1 ≤ d) E, E ∈ effectsOf (Md d) → E = (rep d E).sum (fun X a => a • X) := by
    intro d hd E hE
    simp only [hrep, dif_pos (And.intro hd hE)]
    exact (hGrep d hd E hE).choose_spec.2.2
  -- the decoding sets
  set On : ℕ → Finset (H →L[ℂ] H) := fun n => Gf (2 ^ n) ∪
    (Finset.Ico 1 (2 ^ n)).biUnion (fun D => (Gf D).image (fun X => P (2 ^ n) * X * P (2 ^ n)))
    with hOn
  have hPa : ∀ d, adjoint (P d) = P d := fun d => isSelfAdjoint_iff'.1 (hP d).1.isSelfAdjoint
  have hGf_sub : ∀ n, Gf (2 ^ n) ⊆ On n := fun n => Finset.subset_union_left
  have himg_sub : ∀ n D, 1 ≤ D → D < 2 ^ n → ∀ X ∈ Gf D, P (2 ^ n) * X * P (2 ^ n) ∈ On n := by
    intro n D hD hDd X hX
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.2 ⟨D, Finset.mem_Ico.2 ⟨hD, hDd⟩, Finset.mem_image.2 ⟨X, hX, rfl⟩⟩
  -- exact decodability at level `n`
  have hexact : ∀ n, ExactlyDecodable (restrictSet (P (2 ^ n)) M) (↑(On n) : Set (H →L[ℂ] H)) := by
    intro n N' hN'
    obtain ⟨N, hN, rfl⟩ := hN'
    rw [hMeq] at hN
    obtain ⟨D, hD1, hND⟩ := Set.mem_iUnion₂.1 hN
    have hD1' : 1 ≤ D := hD1
    set d := 2 ^ n with hd
    have hd1 : 1 ≤ d := Nat.one_le_two_pow
    by_cases hDd : d ≤ D
    · obtain ⟨Dop0, hDop0⟩ := hcons d D hd1 hDd (N.toOpMeasure.restrict (P d)) ⟨N, hND, rfl⟩
      have hs : ∀ F, ∀ E ∈ (Dop0.p F).support,
          ((rep d E).support : Set (H →L[ℂ] H)) ⊆ (↑(On n) : Set (H →L[ℂ] H)) := by
        intro F E hE X hX
        have hEe : E ∈ effectsOf (Md d) := Dop0.p_support F hE
        have hXG := hrep_supp d hd1 E hEe hX
        exact hGf_sub n ((hGf_mem d hd1 X).2 hXG)
      refine ⟨convDec Dop0 (rep d) _ (hrep_nonneg d) hs, fun ρ => ?_⟩
      rw [convDec_error _ Dop0 (rep d) _ (hrep_nonneg d) hs ρ
        (fun F E hE => hrep_eq d hd1 E (Dop0.p_support F hE))]
      exact hDop0 ρ
    · push_neg at hDd
      let f : (H →L[ℂ] H) → (H →L[ℂ] H) := fun X => P d * X * P d
      let p : Set N.Ω → (H →L[ℂ] H) →₀ ℝ := fun F =>
        if MeasurableSet F then (rep D (N.eff F)).mapDomain f else 0
      have hp : ∀ F X, 0 ≤ p F X := by
        intro F X
        simp only [p]
        split_ifs
        · exact mapDomain_nonneg f _ (hrep_nonneg D _) X
        · exact le_refl _
      have hs : ∀ F, ((p F).support : Set (H →L[ℂ] H)) ⊆ (↑(On n) : Set (H →L[ℂ] H)) := by
        intro F
        simp only [p]
        split_ifs with hF
        · intro Y hY
          have h1 := Finsupp.mapDomain_support hY
          obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 h1
          have hEe : N.eff F ∈ effectsOf (Md D) := ⟨N, hND, F, hF, rfl⟩
          have hXG := hrep_supp D hD1' (N.eff F) hEe hX
          exact himg_sub n D hD1' hDd X ((hGf_mem D hD1' X).2 hXG)
        · simp
      refine ⟨measDec _ N.Ω p hp hs, fun ρ => ?_⟩
      apply measDec_error_zero _ (N.toOpMeasure.restrict (P d)) p hp hs ρ
      intro F hF
      have hEe : N.eff F ∈ effectsOf (Md D) := ⟨N, hND, F, hF, rfl⟩
      show (p F).sum (fun E c => c * tr (E * ρ.1)) = tr ((P d * N.eff F * P d) * ρ.1)
      simp only [p]
      split_ifs with h
      · rw [← tr_finsupp _ ρ.1 ρ.2]
        congr 2
        rw [Finsupp.sum_mapDomain_index (fun b => zero_smul ℝ b)
          (fun b m1 m2 => add_smul m1 m2 b)]
        conv_rhs => rw [hrep_eq D hD1' (N.eff F) hEe]
        rw [sum_conj]
      · exact (h hF).elim
  have hcard : ∀ n, (On n).card ≤ C * (2 ^ n) ^ (k + 1) := by
    intro n
    set d := 2 ^ n with hd
    have hd1 : 1 ≤ d := Nat.one_le_two_pow
    have h1 : (On n).card ≤ (Gf d).card + ∑ D ∈ Finset.Ico 1 d,
        ((Gf D).image (fun X => P d * X * P d)).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    have h2 : ∑ D ∈ Finset.Ico 1 d, ((Gf D).image (fun X => P d * X * P d)).card ≤
        ∑ _D ∈ Finset.Ico 1 d, C * d ^ k := by
      apply Finset.sum_le_sum
      intro D hD
      obtain ⟨hD1, hDd⟩ := Finset.mem_Ico.1 hD
      calc ((Gf D).image (fun X => P d * X * P d)).card ≤ (Gf D).card := Finset.card_image_le
        _ ≤ C * D ^ k := hGf_card D hD1
        _ ≤ C * d ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hDd.le _)
    rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul] at h2
    have h3 := hGf_card d hd1
    have h4 : C * d ^ k + (d - 1) * (C * d ^ k) = C * d ^ (k + 1) := by
      rw [add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hd1]
      ring
    omega
  set δ : ℕ → ℝ := fun n => (Real.logb 2 (C + 1) + n * (k + 1)) / 2 ^ n with hδ
  refine ⟨δ, ?_, fun n => P (2 ^ n), ?_, fun n => 1 / ((n : ℝ) + 1),
    tendsto_one_div_add_atTop_nhds_zero_nat,
    fun n => ⟨↑(On n), ?_, ?_, decodable_of_exact _ _ (hexact n) _ (by positivity)⟩⟩
  · have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ 1 / 2 ^ n) atTop (𝓝 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num)
    have h2 : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h3 := (h2.const_mul (Real.logb 2 (C + 1))).add (h1.const_mul ((k : ℝ) + 1))
    rw [show Real.logb 2 (C + 1) * 0 + ((k : ℝ) + 1) * 0 = 0 by ring] at h3
    refine h3.congr (fun n => ?_)
    simp only [hδ]
    rw [one_div_pow, pow_one]
    field_simp
    try ring
  · refine ⟨fun n => (hP _).1, fun n => ?_, fun n => ?_⟩
    · rw [(hP _).2, (hP _).2]
      exact V_mono V hV (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))
    · rw [(hP _).2]
      exact ⟨(hVfd _ Nat.one_le_two_pow).1, by rw [(hVfd _ Nat.one_le_two_pow).2]⟩
  · intro X hX
    rcases Finset.mem_union.1 hX with h | h
    · exact hGf_pos _ X h
    · obtain ⟨D, -, hXD⟩ := Finset.mem_biUnion.1 h
      obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hXD
      exact conj_nonneg _ Y (hPa _) (hGf_pos D Y hY)
  · rw [Set.encard_coe_eq_coe_finsetCard]
    have hval : (2 : ℝ) ^ (δ n * 2 ^ n) = (C + 1) * 2 ^ (n * (k + 1)) := by
      have e1 : δ n * 2 ^ n = Real.logb 2 (C + 1) + (n * (k + 1) : ℕ) := by
        simp only [hδ]; push_cast; field_simp
      rw [e1, Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
        (by positivity), Real.rpow_natCast]
    dsimp only
    rw [hval]
    have hc : ((On n).card : ℝ) ≤ (C + 1) * 2 ^ (n * (k + 1)) := by
      have := hcard n
      have h' : ((On n).card : ℝ) ≤ (C : ℝ) * (2 ^ n) ^ (k + 1) := by exact_mod_cast this
      rw [← pow_mul] at h'
      have : (0 : ℝ) ≤ 2 ^ (n * (k + 1)) := by positivity
      nlinarith
    have : (((On n).card : ℕ∞) : ℝ≥0∞) = ENNReal.ofReal ((On n).card : ℝ) := by
      simp
    rw [this]
    exact ENNReal.ofReal_le_ofReal hc

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (M : Set (POVM H)) (hM : Efficient M) :
    ¬ Robust M := by
  obtain ⟨δ, hδ, hE⟩ := entropy_of_efficient M hM
  exact AgainstProb.theorem_6 M δ hδ hE
