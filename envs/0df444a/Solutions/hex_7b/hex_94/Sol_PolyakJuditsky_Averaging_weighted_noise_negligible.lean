-- Prove2me | solution 1 for PolyakJuditsky.Averaging.weighted_noise_negligible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:17:26.215814+00:00
-- url     : https://prove2.me/submissions/d1866c13-93c3-446e-84bc-8d56be5b2781

import Mathlib
import Definitions.hex_33.hex_28.Def_PolyakJuditsky_Averaging_Model
import Definitions.hex_c5.hex_70.Def_PolyakJuditsky_Averaging_Assumptions
open MeasureTheory ProbabilityTheory Filter Topology
namespace PJ_F5
open PolyakJuditsky.Averaging
theorem matApply_eq {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    matApply M v = Matrix.toEuclideanCLM (𝕜 := ℝ) M v := rfl
theorem norm_clm_le {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M v‖ ≤ matNorm M * ‖v‖ :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm v
theorem matNorm_nonneg {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : 0 ≤ matNorm M := by
  unfold matNorm; exact norm_nonneg _
theorem sq_norm_integrable {N : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    {f : Ω → EuclideanSpace ℝ (Fin N)} (hf : MemLp f 2 P) : Integrable (fun ω => ‖f ω‖ ^ 2) P :=
  (memLp_two_iff_integrable_sq_norm hf.1).1 hf
theorem integrable_inner_of_memLp {N : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    {f g : Ω → EuclideanSpace ℝ (Fin N)} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω => inner ℝ (f ω) (g ω)) P := by
  refine ((sq_norm_integrable hf).add (sq_norm_integrable hg)).mono' (hf.1.inner hg.1)
    (ae_of_all _ fun ω => ?_)
  have h1 := abs_real_inner_le_norm (f ω) (g ω)
  rw [Real.norm_eq_abs]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖), norm_nonneg (f ω), norm_nonneg (g ω)]
theorem sum_sq_orth {N : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin N))
    (hm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (u k)) (hL : ∀ k, MemLp (u k) 2 P)
    (hmds : ∀ k, P[u k | ℱ k] =ᵐ[P] 0) :
    ∀ n, ∫ ω, ‖∑ k ∈ Finset.range n, u k ω‖ ^ 2 ∂P
      = ∑ k ∈ Finset.range n, ∫ ω, ‖u k ω‖ ^ 2 ∂P := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    set S : Ω → EuclideanSpace ℝ (Fin N) := fun ω => ∑ k ∈ Finset.range n, u k ω with hS
    have hSL : MemLp S 2 P := memLp_finsetSum _ (fun k _ => hL k)
    have hSm : StronglyMeasurable[ℱ n] S := by
      refine Finset.stronglyMeasurable_fun_sum _ (fun k hk => (hm k).mono (ℱ.mono ?_))
      have := Finset.mem_range.1 hk; omega
    have hint : Integrable (fun ω => innerSL ℝ (S ω) (u n ω)) P := by
      simpa [innerSL_apply_apply] using integrable_inner_of_memLp hSL (hL n)
    have hzero : ∫ ω, inner ℝ (S ω) (u n ω) ∂P = 0 := by
      have h1 := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hSm hint
        ((hL n).integrable one_le_two)
      have h2 : ∫ ω, (P[fun ω => innerSL ℝ (S ω) (u n ω) | ℱ n]) ω ∂P
          = ∫ ω, innerSL ℝ (S ω) (u n ω) ∂P := integral_condExp (ℱ.le n)
      have h4 : P[fun ω => innerSL ℝ (S ω) (u n ω) | ℱ n] =ᵐ[P] fun _ => (0 : ℝ) := by
        refine h1.trans ?_
        filter_upwards [hmds n] with ω hω
        simp [hω]
      have h3 : ∫ ω, (P[fun ω => innerSL ℝ (S ω) (u n ω) | ℱ n]) ω ∂P = 0 := by
        rw [integral_congr_ae h4]; simp
      have h5 := h2.symm.trans h3
      simpa [innerSL_apply_apply] using h5
    have hexp : ∀ ω, ‖∑ k ∈ Finset.range (n + 1), u k ω‖ ^ 2
        = ‖S ω‖ ^ 2 + 2 * inner ℝ (S ω) (u n ω) + ‖u n ω‖ ^ 2 := by
      intro ω; rw [Finset.sum_range_succ]; exact norm_add_sq_real _ _
    simp_rw [hexp]
    have hA := sq_norm_integrable hSL
    have hB := (integrable_inner_of_memLp hSL (hL n)).const_mul 2
    have hC := sq_norm_integrable (hL n)
    rw [integral_add (f := fun ω => ‖S ω‖ ^ 2 + 2 * inner ℝ (S ω) (u n ω))
        (g := fun ω => ‖u n ω‖ ^ 2) (hA.add hB) hC,
      integral_add (f := fun ω => ‖S ω‖ ^ 2) (g := fun ω => 2 * inner ℝ (S ω) (u n ω)) hA hB,
      integral_const_mul, hzero, Finset.sum_range_succ, ← ih]
    simp [hS]
noncomputable def trunc {N : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ m0) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin N)) (C : ℝ) (k : ℕ) :
    Ω → EuclideanSpace ℝ (Fin N) :=
  Set.indicator {ω | P[fun ω' => ‖ξ (k + 1) ω'‖ ^ 2 | ℱ k] ω ≤ C} (ξ (k + 1))
section trunc
variable {N : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin N))
    (hadapt : Adapted ℱ ξ) (hL2 : ∀ t, MemLp (ξ t) 2 P)
    (hmds : ∀ t, P[ξ (t + 1) | ℱ t] =ᵐ[P] 0) (C : ℝ)
include hadapt hL2 hmds
theorem truncSet_meas (k : ℕ) :
    MeasurableSet[ℱ k] {ω | P[fun ω' => ‖ξ (k + 1) ω'‖ ^ 2 | ℱ k] ω ≤ C} :=
  measurableSet_le stronglyMeasurable_condExp.measurable measurable_const
theorem trunc_sm (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (trunc P ℱ ξ C k) :=
  ((hadapt (k + 1)).stronglyMeasurable).indicator
    (ℱ.mono (Nat.le_succ k) _ (truncSet_meas P ℱ ξ hadapt hL2 hmds C k))
theorem trunc_memLp (k : ℕ) : MemLp (trunc P ℱ ξ C k) 2 P :=
  (hL2 (k + 1)).indicator (ℱ.le k _ (truncSet_meas P ℱ ξ hadapt hL2 hmds C k))
theorem trunc_mds (k : ℕ) : P[trunc P ℱ ξ C k | ℱ k] =ᵐ[P] 0 := by
  refine (condExp_indicator ((hL2 (k + 1)).integrable one_le_two)
    (truncSet_meas P ℱ ξ hadapt hL2 hmds C k)).trans ?_
  filter_upwards [hmds k] with ω hω
  by_cases h : ω ∈ {ω | P[fun ω' => ‖ξ (k + 1) ω'‖ ^ 2 | ℱ k] ω ≤ C}
  · rw [Set.indicator_of_mem h, hω]
  · rw [Set.indicator_of_notMem h]; rfl
theorem trunc_sq_le (hC : 0 ≤ C) (k : ℕ) : ∫ ω, ‖trunc P ℱ ξ C k ω‖ ^ 2 ∂P ≤ C := by
  have hsm := truncSet_meas P ℱ ξ hadapt hL2 hmds C k
  have hgi : Integrable (fun ω => ‖ξ (k + 1) ω‖ ^ 2) P := sq_norm_integrable (hL2 (k + 1))
  have heq : (fun ω => ‖trunc P ℱ ξ C k ω‖ ^ 2) =
      Set.indicator {ω | P[fun ω' => ‖ξ (k + 1) ω'‖ ^ 2 | ℱ k] ω ≤ C}
        (fun ω => ‖ξ (k + 1) ω‖ ^ 2) := by
    funext ω
    unfold trunc
    by_cases h : ω ∈ {ω | P[fun ω' => ‖ξ (k + 1) ω'‖ ^ 2 | ℱ k] ω ≤ C}
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]; simp
  set s := {ω | P[fun ω' => ‖ξ (k + 1) ω'‖ ^ 2 | ℱ k] ω ≤ C} with hs
  set g : Ω → ℝ := fun ω => ‖ξ (k + 1) ω‖ ^ 2 with hg
  rw [heq, ← integral_condExp (ℱ.le k), integral_congr_ae (condExp_indicator hgi hsm)]
  calc ∫ ω, s.indicator (P[g | ℱ k]) ω ∂P ≤ ∫ ω, C ∂P := by
        refine integral_mono (integrable_condExp.indicator (ℱ.le k _ hsm)) (integrable_const C)
          (fun ω => ?_)
        by_cases h : ω ∈ s
        · rw [Set.indicator_of_mem h]; exact h
        · rw [Set.indicator_of_notMem h]; exact hC
    _ = C := by simp
end trunc
theorem sum_Ico_shift {E : Type*} [AddCommMonoid E] (f : ℕ → E) (t : ℕ) :
    ∑ j ∈ Finset.Ico 1 t, f j = ∑ k ∈ Finset.range (t - 1), f (k + 1) := by
  rw [Finset.sum_Ico_eq_sum_range]
  exact Finset.sum_congr rfl (fun k _ => by rw [add_comm])
theorem cheb {N : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → EuclideanSpace ℝ (Fin N)) (hY : Integrable (fun ω => ‖Y ω‖ ^ 2) P)
    (ε : ℝ) (hε : 0 < ε) :
    P {ω | ε ≤ dist (Y ω) 0} ≤ ENNReal.ofReal ((∫ ω, ‖Y ω‖ ^ 2 ∂P) / ε ^ 2) := by
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := P) (ae_of_all _ fun ω => by positivity) hY
    (ε ^ 2)
  have hε2 : 0 < ε ^ 2 := by positivity
  have hsub : {ω | ε ≤ dist (Y ω) 0} ⊆ {ω | ε ^ 2 ≤ ‖Y ω‖ ^ 2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, dist_zero_right] at hω ⊢
    exact pow_le_pow_left₀ hε.le hω 2
  calc P {ω | ε ≤ dist (Y ω) 0} ≤ P {ω | ε ^ 2 ≤ ‖Y ω‖ ^ 2} := measure_mono hsub
    _ = ENNReal.ofReal (P.real {ω | ε ^ 2 ≤ ‖Y ω‖ ^ 2}) := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [le_div_iff₀ hε2]; linarith
section uu
variable {N : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin N))
    (hadapt : Adapted ℱ ξ) (hL2 : ∀ t, MemLp (ξ t) 2 P)
    (hmds : ∀ t, P[ξ (t + 1) | ℱ t] =ᵐ[P] 0) (C : ℝ)
    (W : ℕ → ℕ → Matrix (Fin N) (Fin N) ℝ)
include hadapt hL2 hmds
theorem truncSum_sq_le (hC : 0 ≤ C) (t : ℕ) :
    ∫ ω, ‖∑ k ∈ Finset.range (t - 1),
      Matrix.toEuclideanCLM (𝕜 := ℝ) (W (k + 1) t) (trunc P ℱ ξ C k ω)‖ ^ 2 ∂P
      ≤ ∑ k ∈ Finset.range (t - 1), matNorm (W (k + 1) t) ^ 2 * C := by
  set u : ℕ → Ω → EuclideanSpace ℝ (Fin N) := fun k ω =>
    Matrix.toEuclideanCLM (𝕜 := ℝ) (W (k + 1) t) (trunc P ℱ ξ C k ω) with hu
  have hm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (u k) := fun k =>
    (ContinuousLinearMap.continuous _).comp_stronglyMeasurable
      (trunc_sm P ℱ ξ hadapt hL2 hmds C k)
  have hL : ∀ k, MemLp (u k) 2 P := fun k =>
    (trunc_memLp P ℱ ξ hadapt hL2 hmds C k).continuousLinearMap_comp _
  have hmd : ∀ k, P[u k | ℱ k] =ᵐ[P] 0 := by
    intro k
    have h1 := ((Matrix.toEuclideanCLM (𝕜 := ℝ) (W (k + 1) t)).comp_condExp_comm (m := ℱ k)
      (μ := P) ((trunc_memLp P ℱ ξ hadapt hL2 hmds C k).integrable one_le_two)).symm
    refine h1.trans ?_
    filter_upwards [trunc_mds P ℱ ξ hadapt hL2 hmds C k] with ω hω
    simp [hω]
  rw [sum_sq_orth P ℱ u hm hL hmd (t - 1)]
  refine Finset.sum_le_sum (fun k _ => ?_)
  calc ∫ ω, ‖u k ω‖ ^ 2 ∂P
      ≤ ∫ ω, matNorm (W (k + 1) t) ^ 2 * ‖trunc P ℱ ξ C k ω‖ ^ 2 ∂P := by
        refine integral_mono (sq_norm_integrable (hL k))
          ((sq_norm_integrable (trunc_memLp P ℱ ξ hadapt hL2 hmds C k)).const_mul _)
          (fun ω => ?_)
        have h := norm_clm_le (W (k + 1) t) (trunc P ℱ ξ C k ω)
        have h0 := norm_nonneg (u k ω)
        simp only [hu] at h0 ⊢
        rw [← mul_pow]
        exact pow_le_pow_left₀ h0 h 2
    _ = matNorm (W (k + 1) t) ^ 2 * ∫ ω, ‖trunc P ℱ ξ C k ω‖ ^ 2 ∂P := integral_const_mul _ _
    _ ≤ matNorm (W (k + 1) t) ^ 2 * C :=
        mul_le_mul_of_nonneg_left (trunc_sq_le P ℱ ξ hadapt hL2 hmds C hC k) (by positivity)
end uu
end PJ_F5
open PolyakJuditsky.Averaging PJ_F5 in
theorem solution {N : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin N))
    (hadapt : Adapted ℱ ξ) (hL2 : ∀ t, MemLp (ξ t) 2 P)
    (hmds : ∀ t, P[ξ (t + 1) | ℱ t] =ᵐ[P] 0)
    (hbdd : ∀ᵐ ω ∂P, ∃ M : ℝ, ∀ t, P[fun ω' => ‖ξ (t + 1) ω'‖ ^ 2 | ℱ t] ω ≤ M)
    (W : ℕ → ℕ → Matrix (Fin N) (Fin N) ℝ) (K : ℝ)
    (hW : ∀ j t, 1 ≤ j → j < t → matNorm (W j t) ≤ K)
    (hWavg : Tendsto (fun t : ℕ => (t : ℝ)⁻¹ * ∑ j ∈ Finset.Ico 1 t, matNorm (W j t))
      atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun (t : ℕ) (ω : Ω) => (Real.sqrt t)⁻¹ • ∑ j ∈ Finset.Ico 1 t, matApply (W j t) (ξ j ω))
      atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ2 : (0 : ENNReal) < δ / 2 := ENNReal.half_pos hδ.ne'
  set Bad : ℕ → Set Ω := fun n =>
    ⋃ k, {ω | (n : ℝ) < P[fun ω' => ‖ξ (k + 1) ω'‖ ^ 2 | ℱ k] ω} with hBad
  have hBadm : ∀ n, MeasurableSet (Bad n) := fun n => MeasurableSet.iUnion fun k =>
    measurableSet_lt measurable_const (stronglyMeasurable_condExp.mono (ℱ.le k)).measurable
  have hanti : Antitone Bad := by
    intro n m hnm ω hω
    simp only [hBad, Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
    obtain ⟨k, hk⟩ := hω
    exact ⟨k, lt_of_le_of_lt (by exact_mod_cast hnm) hk⟩
  have hinter : P (⋂ n, Bad n) = 0 := by
    rw [ae_iff] at hbdd
    refine measure_mono_null (fun ω hω => ?_) hbdd
    simp only [Set.mem_ofPred_eq, not_exists, not_forall, not_le]
    intro M
    obtain ⟨n, hn⟩ := exists_nat_ge M
    have := Set.mem_iInter.1 hω n
    simp only [hBad, Set.mem_iUnion, Set.mem_ofPred_eq] at this
    obtain ⟨k, hk⟩ := this
    exact ⟨k, lt_of_le_of_lt hn hk⟩
  have htend := tendsto_measure_iInter_atTop (μ := P) (fun n => (hBadm n).nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [hinter] at htend
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hδ2)).exists
  simp only [Function.comp_apply] at hn
  have hC : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  set K' : ℝ := max K 0 with hK'
  set XT : ℕ → Ω → EuclideanSpace ℝ (Fin N) := fun t ω => (Real.sqrt t)⁻¹ •
    ∑ k ∈ Finset.range (t - 1),
      Matrix.toEuclideanCLM (𝕜 := ℝ) (W (k + 1) t) (trunc P ℱ ξ (n : ℝ) k ω) with hXT
  have hXTb : ∀ t : ℕ, P {ω | ε ≤ dist (XT t ω) 0} ≤ ENNReal.ofReal ((n : ℝ) * K' *
      ((t : ℝ)⁻¹ * ∑ j ∈ Finset.Ico 1 t, matNorm (W j t)) / ε ^ 2) := by
    intro t
    set Sm : Ω → EuclideanSpace ℝ (Fin N) := fun ω => ∑ k ∈ Finset.range (t - 1),
      Matrix.toEuclideanCLM (𝕜 := ℝ) (W (k + 1) t) (trunc P ℱ ξ (n : ℝ) k ω) with hSm
    have hSmL : MemLp Sm 2 P := memLp_finsetSum _ (fun k _ =>
      (trunc_memLp P ℱ ξ hadapt hL2 hmds (n : ℝ) k).continuousLinearMap_comp _)
    have hnormeq : ∀ ω, ‖XT t ω‖ ^ 2 = (t : ℝ)⁻¹ * ‖Sm ω‖ ^ 2 := by
      intro ω
      simp only [hXT, hSm, norm_smul, mul_pow, Real.norm_eq_abs, abs_inv,
        abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg t)]
    have hint : Integrable (fun ω => ‖XT t ω‖ ^ 2) P := by
      simp_rw [hnormeq]; exact (sq_norm_integrable hSmL).const_mul _
    refine (cheb P (XT t) hint ε hε).trans (ENNReal.ofReal_le_ofReal ?_)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    simp_rw [hnormeq]
    rw [integral_const_mul]
    have h1 := truncSum_sq_le P ℱ ξ hadapt hL2 hmds (n : ℝ) W hC t
    have h2 : ∑ k ∈ Finset.range (t - 1), matNorm (W (k + 1) t) ^ 2 * (n : ℝ)
        ≤ (n : ℝ) * K' * ∑ j ∈ Finset.Ico 1 t, matNorm (W j t) := by
      rw [sum_Ico_shift, Finset.mul_sum]
      refine Finset.sum_le_sum (fun k hk => ?_)
      have hk' := Finset.mem_range.1 hk
      have hw := hW (k + 1) t (by omega) (by omega)
      have h0 := matNorm_nonneg (W (k + 1) t)
      have h3 : matNorm (W (k + 1) t) ^ 2 ≤ K' * matNorm (W (k + 1) t) := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (le_trans hw (le_max_left _ _)) h0
      have h4 := mul_le_mul_of_nonneg_right h3 hC
      linarith
    calc (t : ℝ)⁻¹ * ∫ ω, ‖Sm ω‖ ^ 2 ∂P
        ≤ (t : ℝ)⁻¹ * ((n : ℝ) * K' * ∑ j ∈ Finset.Ico 1 t, matNorm (W j t)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = (n : ℝ) * K' * ((t : ℝ)⁻¹ * ∑ j ∈ Finset.Ico 1 t, matNorm (W j t)) := by ring
  have hlim : Tendsto (fun t : ℕ => ENNReal.ofReal ((n : ℝ) * K' *
      ((t : ℝ)⁻¹ * ∑ j ∈ Finset.Ico 1 t, matNorm (W j t)) / ε ^ 2)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have := (hWavg.const_mul ((n : ℝ) * K')).div_const (ε ^ 2)
    simpa using this
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hlim) (δ / 2) hδ2] with t ht
  have hsub : {ω | ε ≤ dist ((Real.sqrt t)⁻¹ • ∑ j ∈ Finset.Ico 1 t, matApply (W j t) (ξ j ω))
      ((fun _ => (0 : EuclideanSpace ℝ (Fin N))) ω)} ⊆ Bad n ∪ {ω | ε ≤ dist (XT t ω) 0} := by
    intro ω hω
    by_cases hb : ω ∈ Bad n
    · exact Or.inl hb
    · right
      have hall : ∀ k, P[fun ω' => ‖ξ (k + 1) ω'‖ ^ 2 | ℱ k] ω ≤ (n : ℝ) := by
        intro k; by_contra hk; push Not at hk; exact hb (Set.mem_iUnion.2 ⟨k, hk⟩)
      have heq : (Real.sqrt t)⁻¹ • ∑ j ∈ Finset.Ico 1 t, matApply (W j t) (ξ j ω) = XT t ω := by
        simp only [hXT]
        rw [sum_Ico_shift]
        congr 1
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [matApply_eq]
        congr 1
        unfold trunc
        exact (Set.indicator_of_mem (s := {ω | P[fun ω' => ‖ξ (k + 1) ω'‖ ^ 2 | ℱ k] ω ≤ (n : ℝ)})
          (hall k) (ξ (k + 1))).symm
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [← heq]; exact hω
  calc _ ≤ P (Bad n ∪ {ω | ε ≤ dist (XT t ω) 0}) := measure_mono hsub
    _ ≤ P (Bad n) + P {ω | ε ≤ dist (XT t ω) 0} := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hn.le ((hXTb t).trans ht)
    _ = δ := ENNReal.add_halves δ
