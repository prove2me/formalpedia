-- Prove2me | solution 1 for RFRidge.Basic.proposition_9
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T20:00:00.462694+00:00
-- url     : https://prove2.me/submissions/4b2f8da1-6a47-4359-b62d-9bc508afeb9f

import Mathlib

open Filter Topology
open scoped ComplexOrder InnerProductSpace NNReal

namespace Heinz2732Aux

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

lemma isStrictlyPositive_algebraMap_pos {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {c : ℝ} (hc : 0 < c) :
    IsStrictlyPositive (algebraMap ℝ A c) := by
  refine ⟨?_, ?_⟩
  · rw [Algebra.algebraMap_eq_smul_one]
    exact smul_nonneg hc.le zero_le_one
  · refine isUnit_iff_exists.mpr ⟨algebraMap ℝ A c⁻¹, ?_, ?_⟩
    · rw [← map_mul, mul_inv_cancel₀ hc.ne', map_one]
    · rw [← map_mul, inv_mul_cancel₀ hc.ne', map_one]

lemma norm_unitary_le_one {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) : ‖U‖ ≤ 1 := by
  by_cases hnt : Nontrivial E
  · haveI : Nontrivial (E →L[ℂ] E) := inferInstance
    rw [CStarRing.norm_of_mem_unitary hU]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have h0 : U = 0 := Subsingleton.elim _ _
    simp [h0]

lemma exp_smul_log_eq_rpow (B : E →L[ℂ] E) (hB : IsStrictlyPositive B) (t : ℝ) :
    NormedSpace.exp (t • CFC.log B) = B ^ t := by
  have ht : IsSelfAdjoint (t • CFC.log B) :=
    IsSelfAdjoint.smul (isSelfAdjoint_iff.mpr (star_trivial t)) IsSelfAdjoint.log
  rw [← CFC.real_exp_eq_normedSpace_exp ht]
  have hcont_log : ContinuousOn Real.log (spectrum ℝ B) := by
    apply ContinuousOn.log continuousOn_id
    intro x hx
    exact ne_of_gt (hB.spectrum_pos hx)
  have step1 : (t • CFC.log B) = cfc (fun x : ℝ => t * Real.log x) B := by
    rw [CFC.log, ← cfc_const_mul t Real.log B hcont_log]
  rw [step1]
  have hcont2 : ContinuousOn (fun x : ℝ => t * Real.log x) (spectrum ℝ B) :=
    continuousOn_const.mul hcont_log
  rw [← cfc_comp' Real.exp (fun x : ℝ => t * Real.log x) B
      (hg := (by fun_prop : ContinuousOn Real.exp ((fun x : ℝ => t * Real.log x) '' spectrum ℝ B)))
      (hf := hcont2) (ha := hB.nonneg.isSelfAdjoint)]
  rw [CFC.rpow_eq_cfc_real hB.nonneg]
  apply cfc_congr
  intro x hx
  have hxpos : 0 < x := hB.spectrum_pos hx
  simp only []
  rw [Real.rpow_def_of_pos hxpos]
  congr 1
  ring

lemma skew_of_re_eq_zero (L : E →L[ℂ] E) (hL : IsSelfAdjoint L) (w : ℂ) (hw : w.re = 0) :
    w • L ∈ skewAdjoint (E →L[ℂ] E) := by
  rw [skewAdjoint.mem_iff, star_smul, hL]
  have hconj : star w = -w := by
    rw [Complex.star_def]
    apply Complex.ext <;> simp [hw]
  rw [hconj]
  simp [neg_smul]

lemma exp_split (L : E →L[ℂ] E) (z : ℂ) :
    NormedSpace.exp (z • L)
      = NormedSpace.exp ((z.re : ℂ) • L) * NormedSpace.exp (((z.im * Complex.I : ℂ)) • L) := by
  have hcomm : Commute ((z.re : ℂ) • L) (((z.im * Complex.I : ℂ)) • L) := by
    rw [Commute, SemiconjBy, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm]
  have heq : z • L = ((z.re : ℂ) • L) + (((z.im * Complex.I : ℂ)) • L) := by
    rw [← add_smul]
    congr 1
    apply Complex.ext <;> simp
  letI : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [heq, NormedSpace.exp_add_of_commute hcomm]

lemma norm_exp_le_one_of_re_eq_zero (L : E →L[ℂ] E) (hL : IsSelfAdjoint L) (w : ℂ)
    (hw : w.re = 0) : ‖NormedSpace.exp (w • L)‖ ≤ 1 := by
  have hu : NormedSpace.exp (w • L) ∈ unitary (E →L[ℂ] E) := by
    letI : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
    exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (skew_of_re_eq_zero L hL w hw)
  exact norm_unitary_le_one hu

lemma differentiable_family (T : E →L[ℂ] F) (L : E →L[ℂ] E) :
    Differentiable ℂ (fun z : ℂ => T.comp (NormedSpace.exp (z • L))) := by
  have hexp : Differentiable ℂ (NormedSpace.exp : (E →L[ℂ] E) → (E →L[ℂ] E)) := by
    intro x
    exact (NormedSpace.exp_analytic (𝕂 := ℂ) x).differentiableAt
  have h2 : Differentiable ℂ (fun z : ℂ => NormedSpace.exp (z • L)) :=
    hexp.comp (differentiable_id.smul_const L)
  have h3 : (fun z : ℂ => T.comp (NormedSpace.exp (z • L)))
      = (fun U : E →L[ℂ] E => T.comp U) ∘ (fun z : ℂ => NormedSpace.exp (z • L)) := rfl
  rw [h3]
  apply Differentiable.comp _ h2
  intro U
  exact ((ContinuousLinearMap.compL ℂ E E F) T).differentiableAt

/-- Heinz inequality for a strictly positive `B`. -/
lemma heinz_strictlyPositive (T : E →L[ℂ] F) (B : E →L[ℂ] E) (hB : IsStrictlyPositive B)
    (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    ‖T.comp (B ^ σ)‖ ≤ ‖T‖ ^ (1 - σ) * ‖T.comp B‖ ^ σ := by
  set L : E →L[ℂ] E := CFC.log B with hLdef
  have hL : IsSelfAdjoint L := IsSelfAdjoint.log
  set f : ℂ → (E →L[ℂ] F) := fun z => T.comp (NormedSpace.exp (z • L)) with hfdef
  have hd : DiffContOnCl ℂ f (Complex.HadamardThreeLines.verticalStrip 0 1) :=
    (differentiable_family T L).diffContOnCl
  -- boundary bounds
  have hre_exp : ∀ z : ℂ, NormedSpace.exp ((z.re : ℂ) • L) = B ^ z.re := by
    intro z
    have hcoe : ((z.re : ℂ) • L) = z.re • L := by simp
    rw [hcoe, exp_smul_log_eq_rpow B hB z.re]
  have hnorm_exp_le : ∀ z : ℂ, z.re ∈ Set.Icc (0 : ℝ) 1 →
      ‖NormedSpace.exp (z • L)‖ ≤ max 1 ‖B‖ := by
    intro z hz
    rw [exp_split L z]
    have him : ‖NormedSpace.exp (((z.im * Complex.I : ℂ)) • L)‖ ≤ 1 := by
      apply norm_exp_le_one_of_re_eq_zero L hL
      simp
    have hre : ‖NormedSpace.exp ((z.re : ℂ) • L)‖ ≤ max 1 ‖B‖ := by
      rw [hre_exp z]
      rcases eq_or_lt_of_le hz.1 with h0 | hpos
      · -- z.re = 0
        have : z.re = 0 := by linarith [hz.1, h0]
        rw [this, CFC.rpow_zero B hB.nonneg]
        by_cases hnt : Nontrivial E
        · haveI : Nontrivial (E →L[ℂ] E) := inferInstance
          rw [norm_one]
          exact le_max_left _ _
        · rw [not_nontrivial_iff_subsingleton] at hnt
          have h0' : (1 : E →L[ℂ] E) = 0 := Subsingleton.elim _ _
          simp [h0']
      · rw [CFC.norm_rpow B hpos]
        rcases le_total (1:ℝ) ‖B‖ with hB1 | hB1
        · refine (Real.rpow_le_rpow_of_exponent_le hB1 hz.2).trans ?_
          rw [Real.rpow_one]
          exact le_max_right _ _
        · refine (Real.rpow_le_one (norm_nonneg B) hB1 hz.1).trans (le_max_left _ _)
    calc ‖NormedSpace.exp ((z.re : ℂ) • L) * NormedSpace.exp (((z.im * Complex.I : ℂ)) • L)‖
        ≤ ‖NormedSpace.exp ((z.re : ℂ) • L)‖ * ‖NormedSpace.exp (((z.im * Complex.I : ℂ)) • L)‖ :=
          norm_mul_le _ _
      _ ≤ (max 1 ‖B‖) * 1 := by
          apply mul_le_mul hre him (norm_nonneg _) (by positivity : (0:ℝ) ≤ max 1 ‖B‖)
      _ = max 1 ‖B‖ := mul_one _
  have hBdd : BddAbove ((norm ∘ f) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨‖T‖ * max 1 ‖B‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [Function.comp_apply]
    have hzre : z.re ∈ Set.Icc (0 : ℝ) 1 := hz
    calc ‖f z‖ ≤ ‖T‖ * ‖NormedSpace.exp (z • L)‖ := ContinuousLinearMap.opNorm_comp_le T _
      _ ≤ ‖T‖ * max 1 ‖B‖ :=
          mul_le_mul_of_nonneg_left (hnorm_exp_le z hzre) (norm_nonneg T)
  have ha0 : ∀ z ∈ Complex.re ⁻¹' {0}, ‖f z‖ ≤ ‖T‖ := by
    intro z hz
    have hz0 : z.re = 0 := hz
    calc ‖f z‖ ≤ ‖T‖ * ‖NormedSpace.exp (z • L)‖ := ContinuousLinearMap.opNorm_comp_le T _
      _ ≤ ‖T‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_exp_le_one_of_re_eq_zero L hL z hz0) (norm_nonneg T)
      _ = ‖T‖ := mul_one _
  have hb1 : ∀ z ∈ Complex.re ⁻¹' {1}, ‖f z‖ ≤ ‖T.comp B‖ := by
    intro z hz
    have hz1 : z.re = 1 := hz
    have hsplit : NormedSpace.exp (z • L) = B * NormedSpace.exp (((z - 1 : ℂ)) • L) := by
      have hcomm : Commute ((1 : ℂ) • L) (((z - 1 : ℂ)) • L) := by
        rw [Commute, SemiconjBy, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm]
      have heq : z • L = ((1 : ℂ) • L) + (((z - 1 : ℂ)) • L) := by
        rw [← add_smul]
        congr 1
        simp
      letI : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
      rw [heq, NormedSpace.exp_add_of_commute hcomm]
      congr 1
      have hcoe : ((1 : ℂ) • L) = (1 : ℝ) • L := by simp
      rw [hcoe, exp_smul_log_eq_rpow B hB 1, CFC.rpow_one B hB.nonneg]
    have hskew : ‖NormedSpace.exp (((z - 1 : ℂ)) • L)‖ ≤ 1 := by
      apply norm_exp_le_one_of_re_eq_zero L hL
      simp [hz1]
    have hmul : B * NormedSpace.exp (((z - 1 : ℂ)) • L)
        = B.comp (NormedSpace.exp (((z - 1 : ℂ)) • L)) := by
      rw [ContinuousLinearMap.mul_def]
    calc ‖f z‖ = ‖(T.comp B).comp (NormedSpace.exp (((z - 1 : ℂ)) • L))‖ := by
          simp only [hfdef, hsplit, hmul, ContinuousLinearMap.comp_assoc]
      _ ≤ ‖T.comp B‖ * ‖NormedSpace.exp (((z - 1 : ℂ)) • L)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖T.comp B‖ * 1 := mul_le_mul_of_nonneg_left hskew (norm_nonneg _)
      _ = ‖T.comp B‖ := mul_one _
  have hzσ : (σ : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
    show (σ : ℂ).re ∈ Set.Icc (0 : ℝ) 1
    simp [hσ0, hσ1]
  have hEval : f (σ : ℂ) = T.comp (B ^ σ) := by
    simp only [hfdef]
    congr 1
    have hcoe : ((σ : ℂ) • L) = σ • L := by simp
    rw [hcoe, exp_smul_log_eq_rpow B hB σ]
  have hHad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' f
    hzσ hd hBdd ha0 hb1
  rw [hEval] at hHad
  simpa using hHad

lemma rpow_tendsto_comp (T : E →L[ℂ] F) (A : E →L[ℂ] E) (hA : 0 ≤ A)
    {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun ε : ℝ => T.comp ((A + algebraMap ℝ (E →L[ℂ] E) ε) ^ σ)) (𝓝[>] (0 : ℝ))
      (𝓝 (T.comp (A ^ σ))) := by
  have hB_tend : Tendsto (fun ε : ℝ => A + algebraMap ℝ (E →L[ℂ] E) ε) (𝓝[>] (0 : ℝ)) (𝓝 A) := by
    have h1 : Tendsto (fun ε : ℝ => (A : E →L[ℂ] E) + algebraMap ℝ (E →L[ℂ] E) ε)
        (𝓝[>] (0 : ℝ)) (𝓝 (A + algebraMap ℝ (E →L[ℂ] E) 0)) :=
      (tendsto_const_nhds (x := A)).add
        (((continuous_algebraMap ℝ (E →L[ℂ] E)).tendsto 0).mono_left nhdsWithin_le_nhds)
    simpa using h1
  -- continuity of ^σ on nonnegative operators via nnrpow
  obtain ⟨p, hp⟩ : ∃ p : ℝ≥0, (p : ℝ) = σ := ⟨⟨σ, hσ.le⟩, rfl⟩
  have hcont : ContinuousOn (fun a : E →L[ℂ] E => a ^ p) {a | 0 ≤ a} :=
    CFC.continuousOn_nnrpow p
  have hmem : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      A + algebraMap ℝ (E →L[ℂ] E) ε ∈ {a : E →L[ℂ] E | 0 ≤ a} := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hpos : IsStrictlyPositive (A + algebraMap ℝ (E →L[ℂ] E) ε) :=
      (isStrictlyPositive_algebraMap_pos hε).nonneg_add hA
    exact hpos.nonneg
  have hrpow_tend : Tendsto (fun ε : ℝ => (A + algebraMap ℝ (E →L[ℂ] E) ε) ^ p)
      (𝓝[>] (0 : ℝ)) (𝓝 (A ^ p)) :=
    (hcont A hA).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hB_tend hmem)
  have hcomp_tend : Tendsto (fun ε : ℝ => T.comp ((A + algebraMap ℝ (E →L[ℂ] E) ε) ^ p))
      (𝓝[>] (0 : ℝ)) (𝓝 (T.comp (A ^ p))) :=
    (((ContinuousLinearMap.compL ℂ E E F) T).continuous.tendsto _).comp hrpow_tend
  have hp_pos : (0 : ℝ≥0) < p := NNReal.coe_pos.mp (hp.symm ▸ hσ)
  have e1 : ∀ ε : ℝ, (A + algebraMap ℝ (E →L[ℂ] E) ε) ^ p
      = (A + algebraMap ℝ (E →L[ℂ] E) ε) ^ σ := by
    intro ε
    rw [CFC.nnrpow_eq_rpow hp_pos, hp]
  have e2 : A ^ p = A ^ σ := by
    rw [CFC.nnrpow_eq_rpow hp_pos, hp]
  simp only [e1, e2] at hcomp_tend
  exact hcomp_tend

theorem heinz (T : E →L[ℂ] F) (A : E →L[ℂ] E) (hA : 0 ≤ A) (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    ‖T.comp (A ^ σ)‖ ≤ ‖T‖ ^ (1 - σ) * ‖T.comp A‖ ^ σ := by
  rcases eq_or_lt_of_le hσ0 with rfl | hσpos
  · -- σ = 0
    simp only [CFC.rpow_zero A hA]
    have hT1 : T.comp (1 : E →L[ℂ] E) = T := by ext x; simp
    rw [hT1]
    simp
  · -- 0 < σ
    have hLHS : Tendsto (fun ε : ℝ => ‖T.comp ((A + algebraMap ℝ (E →L[ℂ] E) ε) ^ σ)‖)
        (𝓝[>] (0 : ℝ)) (𝓝 ‖T.comp (A ^ σ)‖) :=
      (rpow_tendsto_comp T A hA hσpos).norm
    have hB_tend : Tendsto (fun ε : ℝ => A + algebraMap ℝ (E →L[ℂ] E) ε) (𝓝[>] (0 : ℝ)) (𝓝 A) := by
      have h1 : Tendsto (fun ε : ℝ => (A : E →L[ℂ] E) + algebraMap ℝ (E →L[ℂ] E) ε)
          (𝓝[>] (0 : ℝ)) (𝓝 (A + algebraMap ℝ (E →L[ℂ] E) 0)) :=
        (tendsto_const_nhds (x := A)).add
          (((continuous_algebraMap ℝ (E →L[ℂ] E)).tendsto 0).mono_left nhdsWithin_le_nhds)
      simpa using h1
    have hTA_tend : Tendsto (fun ε : ℝ => ‖T.comp (A + algebraMap ℝ (E →L[ℂ] E) ε)‖)
        (𝓝[>] (0 : ℝ)) (𝓝 ‖T.comp A‖) :=
      ((((ContinuousLinearMap.compL ℂ E E F) T).continuous.tendsto _).comp hB_tend).norm
    have hrpow_norm_tend : Tendsto (fun ε : ℝ => ‖T.comp (A + algebraMap ℝ (E →L[ℂ] E) ε)‖ ^ σ)
        (𝓝[>] (0 : ℝ)) (𝓝 (‖T.comp A‖ ^ σ)) := by
      have hcont : ContinuousOn (fun x : ℝ => x ^ σ) (Set.Ici 0) :=
        continuousOn_id.rpow_const fun r hr => by
          rcases eq_or_lt_of_le (Set.mem_Ici.mp hr) with rfl | hpos
          · exact Or.inr hσpos.le
          · exact Or.inl hpos.ne'
      have ht : Tendsto (fun x : ℝ => x ^ σ) (𝓝[Set.Ici (0:ℝ)] ‖T.comp A‖) (𝓝 (‖T.comp A‖ ^ σ)) :=
        hcont.continuousWithinAt (norm_nonneg _)
      exact ht.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hTA_tend
          (Filter.Eventually.of_forall fun ε => norm_nonneg _))
    have hRHS : Tendsto (fun ε : ℝ => ‖T‖ ^ (1 - σ) * ‖T.comp (A + algebraMap ℝ (E →L[ℂ] E) ε)‖ ^ σ)
        (𝓝[>] (0 : ℝ)) (𝓝 (‖T‖ ^ (1 - σ) * ‖T.comp A‖ ^ σ)) :=
      tendsto_const_nhds.mul hrpow_norm_tend
    refine le_of_tendsto_of_tendsto hLHS hRHS ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hBsp : IsStrictlyPositive (A + algebraMap ℝ (E →L[ℂ] E) ε) :=
      (isStrictlyPositive_algebraMap_pos hε).nonneg_add hA
    exact heinz_strictlyPositive T _ hBsp σ hσ0 hσ1

end Heinz2732Aux

namespace RFRidge.Basic

theorem proposition_9 {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : E →L[ℂ] F) (A : E →L[ℂ] E) (hA : 0 ≤ A) (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    ‖T ∘L A ^ σ‖ ≤ ‖T‖ ^ (1 - σ) * ‖T ∘L A‖ ^ σ :=
  Heinz2732Aux.heinz T A hA σ hσ0 hσ1

end RFRidge.Basic

theorem solution {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : E →L[ℂ] F) (A : E →L[ℂ] E) (hA : 0 ≤ A) (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    ‖T ∘L A ^ σ‖ ≤ ‖T‖ ^ (1 - σ) * ‖T ∘L A‖ ^ σ :=
  RFRidge.Basic.proposition_9 T A hA σ hσ0 hσ1

#print axioms solution

