-- Prove2me | solution 1 for NonlinSSD.Optimality.eq_23_24_measure_multiplier
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:57:13.811469+00:00
-- url     : https://prove2.me/submissions/4978e113-2e9b-4960-a113-ad4a7c32ddcd

import Mathlib
import Definitions.hex_05.hex_30.Def_NonlinSSD_Optimality_Basic

open MeasureTheory NonlinSSD.Optimality


theorem A2324_rmk (a b : ℝ) (φ : C(Set.Icc a b, ℝ) →L[ℝ] ℝ)
    (hφ : ∀ g : C(Set.Icc a b, ℝ), (∀ η, 0 ≤ g η) → 0 ≤ φ g) :
    ∃ μ : Measure ℝ, μ Set.univ < ⊤ ∧ μ (Set.Icc a b)ᶜ = 0 ∧
      ∀ (g : C(Set.Icc a b, ℝ)) (h : ℝ → ℝ), (∀ η : Set.Icc a b, g η = h η) →
        ∫ η in Set.Icc a b, h η ∂μ = φ g := by
  let Λ : CompactlySupportedContinuousMap (Set.Icc a b) ℝ →ₚ[ℝ] ℝ :=
  { toFun g := φ ⟨g, g.continuous⟩
    map_add' g g' := by
      rw [← map_add]; rfl
    map_smul' c g := by
      rw [RingHom.id_apply, ← map_smul]; rfl
    monotone' g g' hgg' := by
      have := hφ (⟨g', g'.continuous⟩ - ⟨g, g.continuous⟩) (fun η => by
        simp only [ContinuousMap.sub_apply, ContinuousMap.coe_mk, sub_nonneg]
        exact hgg' η)
      rw [map_sub] at this
      simpa using this }
  set ν := RealRMK.rieszMeasure Λ
  have hme : MeasurableEmbedding (Subtype.val : Set.Icc a b → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  refine ⟨ν.map Subtype.val, ?_, ?_, fun g h hgh => ?_⟩
  · rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ]
    exact measure_lt_top _ _
  · rw [Measure.map_apply measurable_subtype_coe measurableSet_Icc.compl]
    have : (Subtype.val : Set.Icc a b → ℝ) ⁻¹' (Set.Icc a b)ᶜ = ∅ := by
      ext x; simp [x.2]
    rw [this, measure_empty]
  · have hsupp : ∀ᵐ x ∂(ν.map Subtype.val), x ∈ Set.Icc a b := by
      exact (ae_map_iff measurable_subtype_coe.aemeasurable measurableSet_Icc).2
        (ae_of_all _ (fun x => x.2))
    rw [Measure.restrict_eq_self_of_ae_mem hsupp, hme.integral_map]
    have := RealRMK.integral_rieszMeasure Λ
      (CompactlySupportedContinuousMap.continuousMapEquiv g)
    simp_rw [← hgh]
    exact this


theorem A2324_sep {T ι : Type*} [Fintype ι] {K : ι → Type*} [∀ i, TopologicalSpace (K i)]
    [∀ i, CompactSpace (K i)]
    (InC : T → Prop) (f : T → ℝ) (gs : T → (∀ i, C(K i, ℝ)))
    (hconv : ∀ t1 t2, InC t1 → InC t2 → ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t = 1 →
      ∃ t3, InC t3 ∧ s * f t1 + t * f t2 ≤ f t3 ∧
        ∀ i η, s * gs t1 i η + t * gs t2 i η ≤ gs t3 i η)
    (th : T) (hth : InC th) (hthf : ∀ i η, 0 ≤ gs th i η)
    (hopt : ∀ t, InC t → (∀ i η, 0 ≤ gs t i η) → f t ≤ f th)
    (hslater : ∃ tt, InC tt ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ i η, ε ≤ gs tt i η) :
    ∃ φ : (∀ i, C(K i, ℝ)) →L[ℝ] ℝ,
      (∀ g : (∀ i, C(K i, ℝ)), (∀ i η, 0 ≤ g i η) → 0 ≤ φ g) ∧
      (∀ t, InC t → f t + φ (gs t) ≤ f th) ∧ φ (gs th) = 0 := by
  classical
  let A : Set (ℝ × (∀ i, C(K i, ℝ))) := {p | ∃ t, InC t ∧ p.1 ≤ f t - f th ∧ ∀ i η, p.2 i η ≤ gs t i η}
  let B : Set (ℝ × (∀ i, C(K i, ℝ))) := {p | 0 < p.1 ∧ ∃ ε > 0, ∀ i η, ε ≤ p.2 i η}
  have hAconv : Convex ℝ A := by
    rintro p ⟨t1, hX1, h1, h1'⟩ q ⟨t2, hX2, h2, h2'⟩ s t hs ht hst
    obtain ⟨t3, h3, hf3, hg3⟩ := hconv t1 t2 hX1 hX2 s t hs ht hst
    refine ⟨t3, h3, ?_, fun i η => ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      have e : f th = s * f th + t * f th := by rw [← add_mul, hst, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left h1 hs, mul_le_mul_of_nonneg_left h2 ht]
    · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
        ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
      have e1 := h1' i η
      have e2 := h2' i η
      nlinarith [mul_le_mul_of_nonneg_left e1 hs, mul_le_mul_of_nonneg_left e2 ht, hg3 i η]
  have hBconv : Convex ℝ B := by
    rintro p ⟨hp1, εp, hεp, hp2⟩ q ⟨hq1, εq, hεq, hq2⟩ s t hs ht hst
    refine ⟨?_, min εp εq, lt_min hεp hεq, fun i η => ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left (min_le_left p.1 q.1) hs,
        mul_le_mul_of_nonneg_left (min_le_right p.1 q.1) ht, lt_min hp1 hq1]
    · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
        ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
      have a1 := hp2 i η
      have a2 := hq2 i η
      have e : min εp εq = s * min εp εq + t * min εp εq := by rw [← add_mul, hst, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left (le_trans (min_le_left εp εq) a1) hs,
        mul_le_mul_of_nonneg_left (le_trans (min_le_right εp εq) a2) ht]
  have hBopen : IsOpen B := by
    rw [Metric.isOpen_iff]
    rintro p ⟨hp1, ε, hε, hp2⟩
    refine ⟨min p.1 (ε / 2), lt_min hp1 (by linarith), fun q hq => ?_⟩
    rw [Metric.mem_ball] at hq
    have hq' := lt_of_lt_of_le hq (min_le_left _ _)
    have hq'' := lt_of_lt_of_le hq (min_le_right _ _)
    rw [Prod.dist_eq] at hq' hq''
    have d1 : dist q.1 p.1 < p.1 := lt_of_le_of_lt (le_max_left _ _) hq'
    have d2 : dist q.2 p.2 < ε / 2 := lt_of_le_of_lt (le_max_right _ _) hq''
    refine ⟨?_, ε / 2, by linarith, fun i η => ?_⟩
    · rw [Real.dist_eq] at d1
      have := neg_abs_le (q.1 - p.1)
      linarith
    · have d2' := lt_of_le_of_lt (dist_le_pi_dist q.2 p.2 i) d2
      have d3 := lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := q.2 i) (g := p.2 i) η) d2'
      rw [Real.dist_eq] at d3
      have := neg_abs_le (q.2 i η - p.2 i η)
      have := hp2 i η
      linarith
  have hdisj : Disjoint B A := by
    rw [Set.disjoint_left]
    rintro p ⟨hp1, ε, hε, hp2⟩ ⟨t, hX, h1, h2⟩
    have := hopt t hX (fun i η => le_trans (le_trans hε.le (hp2 i η)) (h2 i η))
    linarith
  obtain ⟨Ψ, u, hB, hA⟩ := geometric_hahn_banach_open hBconv hBopen hAconv hdisj
  set v : ℝ := -u with hv
  let lam : ℝ := -Ψ ((1 : ℝ), (0 : ∀ i, C(K i, ℝ)))
  let φ : (∀ i, C(K i, ℝ)) →L[ℝ] ℝ :=
    -(Ψ.comp (ContinuousLinearMap.inr ℝ ℝ (∀ i, C(K i, ℝ))))
  have hdec : ∀ p : ℝ × (∀ i, C(K i, ℝ)), -Ψ p = p.1 * lam + φ p.2 := by
    intro p
    have hp : p = p.1 • ((1 : ℝ), (0 : ∀ i, C(K i, ℝ))) + ((0 : ℝ), p.2) := by
      refine Prod.ext ?_ ?_ <;> simp
    have hinr : (ContinuousLinearMap.inr ℝ ℝ (∀ i, C(K i, ℝ))) p.2 = ((0 : ℝ), p.2) := rfl
    conv_lhs => rw [hp]
    rw [map_add, map_smul]
    simp only [φ, lam, smul_eq_mul, ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply,
      hinr]
    ring
  have hA' : ∀ p ∈ A, p.1 * lam + φ p.2 ≤ v := by
    intro p hp
    rw [← hdec]
    have := hA p hp
    linarith
  have hB' : ∀ p ∈ B, v < p.1 * lam + φ p.2 := by
    intro p hp
    rw [← hdec]
    have := hB p hp
    linarith
  have hv0 : 0 ≤ v := by
    have := hA' (0, 0) ⟨th, hth, by simp, fun i η => by simpa using hthf i η⟩
    simpa using this
  have hlam : 0 ≤ lam := by
    by_contra hneg
    push Not at hneg
    have hmem : ((-((v + 1) / -lam) : ℝ), (0 : ∀ i, C(K i, ℝ))) ∈ A := by
      refine ⟨th, hth, ?_, fun i η => by simpa using hthf i η⟩
      have : 0 ≤ (v + 1) / -lam := div_nonneg (by linarith) (by linarith)
      simp only [sub_self]
      linarith
    have := hA' _ hmem
    simp only [map_zero, add_zero] at this
    have hl : lam ≠ 0 := hneg.ne
    have e : -((v + 1) / -lam) * lam = v + 1 := by
      field_simp
    linarith
  have hφpos : ∀ g : (∀ i, C(K i, ℝ)), (∀ i η, 0 ≤ g i η) → 0 ≤ φ g := by
    intro g hg
    by_contra hneg
    push Not at hneg
    have hmem : ((0 : ℝ), -(((v + 1) / -φ g) • g)) ∈ A := by
      refine ⟨th, hth, by simp, fun i η => ?_⟩
      have : 0 ≤ (v + 1) / -φ g := div_nonneg (by linarith) (by linarith)
      simp only [Pi.neg_apply, Pi.smul_apply, ContinuousMap.neg_apply, ContinuousMap.smul_apply,
        smul_eq_mul]
      have := mul_nonneg this (hg i η)
      linarith [hthf i η]
    have := hA' _ hmem
    simp only [zero_mul, zero_add, map_neg, map_smul, smul_eq_mul] at this
    have hl : φ g ≠ 0 := hneg.ne
    have e : (v + 1) / -φ g * φ g = -(v + 1) := by
      field_simp
    linarith
  have hφ1 : 0 ≤ φ 1 := hφpos 1 (fun i η => by simp)
  have hv : v = 0 := by
    by_contra hne
    have hvpos : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hne)
    set t : ℝ := v / (lam + φ 1 + 1) with ht
    have hden : 0 < lam + φ 1 + 1 := by linarith
    have htpos : 0 < t := div_pos hvpos hden
    have hmem : (t, t • (1 : ∀ i, C(K i, ℝ))) ∈ B :=
      ⟨htpos, t, htpos, fun i η => by simp⟩
    have := hB' _ hmem
    simp only [map_smul, smul_eq_mul] at this
    have e : t * (lam + φ 1 + 1) = v := by
      rw [ht]; field_simp
    nlinarith
  have hlampos : 0 < lam := by
    rcases hlam.lt_or_eq with h | h
    · exact h
    exfalso
    have h11 : ((1 : ℝ), (1 : ∀ i, C(K i, ℝ))) ∈ B :=
      ⟨one_pos, 1, one_pos, fun i η => by simp⟩
    have hb := hB' _ h11
    rw [← h] at hb
    simp only [mul_zero, zero_add] at hb
    obtain ⟨tt, htt, ε, hε, hεle⟩ := hslater
    have hmem : (f tt - f th, gs tt) ∈ A := ⟨tt, htt, le_rfl, fun i η => le_rfl⟩
    have ha := hA' _ hmem
    rw [← h] at ha
    simp only [mul_zero, zero_add] at ha
    have hpos := hφpos (gs tt - ε • 1) (fun i η => by
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, ContinuousMap.sub_apply,
        ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one]
      exact sub_nonneg.mpr (hεle i η))
    simp only [map_sub, map_smul, smul_eq_mul] at hpos
    nlinarith
  refine ⟨lam⁻¹ • φ, fun g hg => ?_, fun t ht => ?_, ?_⟩
  · simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hlam) (hφpos g hg)
  · have hmem : (f t - f th, gs t) ∈ A := ⟨t, ht, le_rfl, fun i η => le_rfl⟩
    have ha := hA' _ hmem
    rw [hv] at ha
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    have e : φ (gs t) = lam * (lam⁻¹ * φ (gs t)) := by field_simp
    rw [e] at ha
    nlinarith
  · have hmem : (f th - f th, gs th) ∈ A := ⟨th, hth, le_rfl, fun i η => le_rfl⟩
    have ha := hA' _ hmem
    rw [hv, sub_self, zero_mul, zero_add] at ha
    have hge := hφpos (gs th) hthf
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    have : φ (gs th) = 0 := le_antisymm ha hge
    rw [this, mul_zero]


theorem A2324_shift (c : ℝ) (f : ℝ → ℝ) (S : Set ℝ) :
    ∫ u in S, f u = ∫ t in (fun t : ℝ => t + c) ⁻¹' S, f (t + c) := by
  have A : MeasurableEmbedding (fun t : ℝ => t + c) :=
    (Homeomorph.addRight c).isClosedEmbedding.measurableEmbedding
  have h := A.setIntegral_map (μ := volume) f S
  rw [map_add_right_eq_self] at h
  exact h

theorem A2324_F2_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : Integrable X μ) (x : ℝ) :
    F2 μ X x = ∫ ω, max (x - X ω) 0 ∂μ := by
  have hi : Integrable (fun ω => max (x - X ω) 0) μ := ((integrable_const x).sub hX).pos_part
  rw [F2, hi.integral_eq_integral_meas_le (Filter.Eventually.of_forall fun ω => le_max_right _ _),
    A2324_shift x (fun ξ => μ.real {ω | X ω ≤ ξ}) (Set.Iic x), Set.preimage_add_const_Iic,
    sub_self]
  have h2 := integral_comp_neg_Ioi (0 : ℝ) (fun s => μ.real {ω | X ω ≤ s + x})
  rw [neg_zero] at h2
  rw [← h2]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [measureReal_def]
  congr 2
  ext ω
  simp only [Set.mem_setOf_eq, le_max_iff]
  have ht' : 0 < t := ht
  constructor
  · intro h; left; linarith
  · rintro (h | h)
    · linarith
    · linarith

theorem A2324_pt (l a b η : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    max (η - (l * a + (1 - l) * b)) 0 ≤ l * max (η - a) 0 + (1 - l) * max (η - b) 0 := by
  have h1 : 0 ≤ 1 - l := by linarith
  have ha := le_max_left (η - a) 0
  have hb := le_max_left (η - b) 0
  have ha0 := le_max_right (η - a) 0
  have hb0 := le_max_right (η - b) 0
  apply max_le
  · nlinarith [mul_le_mul_of_nonneg_left ha hl0, mul_le_mul_of_nonneg_left hb h1]
  · nlinarith [mul_nonneg hl0 ha0, mul_nonneg h1 hb0]

theorem A2324_F2_convex {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X₁ X₂ : Ω → ℝ) (h1 : Integrable X₁ P) (h2 : Integrable X₂ P) (s t : ℝ) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hst : s + t = 1) (η : ℝ) :
    F2 P (fun ω => s * X₁ ω + t * X₂ ω) η ≤ s * F2 P X₁ η + t * F2 P X₂ η := by
  have ht' : t = 1 - s := by linarith
  subst ht'
  have hc : Integrable (fun ω => s * X₁ ω + (1 - s) * X₂ ω) P :=
    (h1.const_mul s).add (h2.const_mul _)
  rw [A2324_F2_eq P _ hc, A2324_F2_eq P _ h1, A2324_F2_eq P _ h2]
  have i1 : Integrable (fun ω => max (η - X₁ ω) 0) P := ((integrable_const η).sub h1).pos_part
  have i2 : Integrable (fun ω => max (η - X₂ ω) 0) P := ((integrable_const η).sub h2).pos_part
  have ic : Integrable (fun ω => max (η - (s * X₁ ω + (1 - s) * X₂ ω)) 0) P :=
    ((integrable_const η).sub hc).pos_part
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul s) (i2.const_mul _)]
  exact integral_mono ic ((i1.const_mul s).add (i2.const_mul _))
    (fun ω => A2324_pt s (X₁ ω) (X₂ ω) η hs (by linarith))

theorem A2324_F2_continuous {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : Integrable X P) : Continuous (fun η => F2 P X η) := by
  have hi : ∀ η : ℝ, Integrable (fun ω => max (η - X ω) 0) P := fun η =>
    ((integrable_const η).sub hX).pos_part
  have h : LipschitzWith 1 (fun η => F2 P X η) := by
    refine LipschitzWith.of_dist_le_mul fun η η' => ?_
    rw [A2324_F2_eq P _ hX, A2324_F2_eq P _ hX, Real.dist_eq, ← integral_sub (hi η) (hi η')]
    calc |∫ ω, (max (η - X ω) 0 - max (η' - X ω) 0) ∂P|
        ≤ ∫ ω, |max (η - X ω) 0 - max (η' - X ω) 0| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, |η - η'| ∂P := by
          refine integral_mono ((hi η).sub (hi η')).abs (integrable_const _) (fun ω => ?_)
          have := abs_max_sub_max_le_abs (η - X ω) (η' - X ω) 0
          rwa [sub_sub_sub_cancel_right] at this
      _ = (1 : NNReal) * dist η η' := by simp [Real.dist_eq]
  exact h.continuous

theorem solution
    {Ω 𝒵 : Type*} [MeasurableSpace Ω]
    [AddCommGroup 𝒵] [Module ℝ 𝒵] [TopologicalSpace 𝒵]
    [IsTopologicalAddGroup 𝒵] [ContinuousSMul ℝ 𝒵]
    [LocallyConvexSpace ℝ 𝒵] [T2Space 𝒵]
    [TopologicalSpace.SeparableSpace 𝒵]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    (pr : Problem Ω 𝒵 P m) (z : 𝒵) (X : Fin m → Ω → ℝ)
    (hdom : pr.UniformDominance) (hopt : pr.IsOptimal z X) :
    ∃ μ : Fin m → Measure ℝ,
      (∀ i, μ i Set.univ < ⊤) ∧
      (∀ i, μ i (Set.Icc (pr.a i) (pr.b i))ᶜ = 0) ∧
      pr.InC z X ∧
      (∀ z' X', pr.InC z' X' →
        pr.Lambda z' X' μ ≤ pr.Lambda z X μ) ∧
      ∀ i, (∫ η in Set.Icc (pr.a i) (pr.b i),
        (F2 P (pr.Y i) η - F2 P (X i) η) ∂μ i) = 0 := by
  classical
  let gfun : ∀ i : Fin m, (Ω → ℝ) → C(Set.Icc (pr.a i) (pr.b i), ℝ) := fun i W =>
    if h : Continuous (fun η => F2 P (pr.Y i) η - F2 P W η) then
      ⟨fun η => F2 P (pr.Y i) η - F2 P W η, h.comp continuous_subtype_val⟩ else 0
  have hgfun : ∀ i (W : Ω → ℝ), Integrable W P → ∀ η : Set.Icc (pr.a i) (pr.b i),
      gfun i W η = F2 P (pr.Y i) η - F2 P W η := by
    intro i W hW η
    have hc : Continuous (fun η => F2 P (pr.Y i) η - F2 P W η) :=
      (A2324_F2_continuous P _ (pr.Y_integrable i)).sub (A2324_F2_continuous P _ hW)
    simp only [gfun, dif_pos hc, ContinuousMap.coe_mk]
  let InC' : 𝒵 × (Fin m → Ω → ℝ) → Prop := fun t => pr.InC t.1 t.2
  let f : 𝒵 × (Fin m → Ω → ℝ) → ℝ := fun t => ∫ ω, pr.H t.1 ω ∂P
  let gs : 𝒵 × (Fin m → Ω → ℝ) → ∀ i, C(Set.Icc (pr.a i) (pr.b i), ℝ) :=
    fun t i => gfun i (t.2 i)
  have hconv : ∀ t1 t2, InC' t1 → InC' t2 → ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t = 1 →
      ∃ t3, InC' t3 ∧ s * f t1 + t * f t2 ≤ f t3 ∧
        ∀ i η, s * gs t1 i η + t * gs t2 i η ≤ gs t3 i η := by
    rintro ⟨z1, X1⟩ ⟨z2, X2⟩ ⟨hz1, hi1, hle1⟩ ⟨hz2, hi2, hle2⟩ s t hs ht hst
    have hi3 : ∀ i, Integrable (fun ω => s * X1 i ω + t * X2 i ω) P := fun i =>
      ((hi1 i).const_mul s).add ((hi2 i).const_mul t)
    refine ⟨(s • z1 + t • z2, fun i ω => s * X1 i ω + t * X2 i ω),
      ⟨pr.Z_convex hz1 hz2 hs ht hst, hi3, fun i => ?_⟩, ?_, fun i η => ?_⟩
    · filter_upwards [hle1 i, hle2 i, pr.G_sample i] with ω h1 h2 hc
      have := hc.1.2 (Set.mem_univ z1) (Set.mem_univ z2) hs ht hst
      simp only [smul_eq_mul] at this
      nlinarith [mul_le_mul_of_nonneg_left h1 hs, mul_le_mul_of_nonneg_left h2 ht]
    · simp only [f]
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((pr.H_integrable z1).const_mul s) ((pr.H_integrable z2).const_mul t)]
      refine integral_mono_ae (((pr.H_integrable z1).const_mul s).add
        ((pr.H_integrable z2).const_mul t)) (pr.H_integrable _) ?_
      filter_upwards [pr.H_sample] with ω hc
      have := hc.1.2 (Set.mem_univ z1) (Set.mem_univ z2) hs ht hst
      simp only [smul_eq_mul] at this
      simpa using this
    · simp only [gs]
      rw [hgfun i _ (hi1 i), hgfun i _ (hi2 i), hgfun i _ (hi3 i)]
      have hcv := A2324_F2_convex P (X1 i) (X2 i) (hi1 i) (hi2 i) s t hs ht hst (η : ℝ)
      have e : F2 P (pr.Y i) η = s * F2 P (pr.Y i) η + t * F2 P (pr.Y i) η := by
        rw [← add_mul, hst, one_mul]
      linarith
  have hXi : ∀ i, Integrable (X i) P := hopt.1.2.1
  have hth : InC' (z, X) := ⟨hopt.1.1, hopt.1.2.1, hopt.1.2.2.2⟩
  have hthf : ∀ i η, 0 ≤ gs (z, X) i η := by
    intro i η
    simp only [gs]
    rw [hgfun i _ (hXi i)]
    exact sub_nonneg.2 (hopt.1.2.2.1 i η η.2)
  have hopt' : ∀ t, InC' t → (∀ i η, 0 ≤ gs t i η) → f t ≤ f (z, X) := by
    rintro ⟨z', X'⟩ ⟨hz', hi', hle'⟩ hg
    refine hopt.2 z' X' ⟨hz', hi', fun i η hη => ?_, hle'⟩
    have := hg i ⟨η, hη⟩
    simp only [gs] at this
    rw [hgfun i _ (hi' i)] at this
    simp only at this
    linarith
  have hslater : ∃ tt, InC' tt ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ i η, ε ≤ gs tt i η := by
    obtain ⟨zt, hzt, hε⟩ := hdom
    choose εs hεs hle using hε
    obtain ⟨ε, hε0, hεle⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ εs i := by
      by_cases hm : Nonempty (Fin m)
      · obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ εs Finset.univ_nonempty
        exact ⟨εs i0, hεs i0, fun i => hi0 i (Finset.mem_univ i)⟩
      · exact ⟨1, one_pos, fun i => absurd ⟨i⟩ hm⟩
    refine ⟨(zt, fun i => pr.G i zt), ⟨hzt, fun i => pr.G_integrable i zt,
      fun i => Filter.EventuallyLE.refl _ _⟩, ε, hε0, fun i η => ?_⟩
    simp only [gs]
    rw [hgfun i _ (pr.G_integrable i zt)]
    exact le_trans (hεle i) (hle i η η.2)
  obtain ⟨φ, hφpos, hφmax, hφ0⟩ :=
    A2324_sep InC' f gs hconv (z, X) hth hthf hopt' hslater
  let φi : ∀ i : Fin m, C(Set.Icc (pr.a i) (pr.b i), ℝ) →L[ℝ] ℝ := fun i =>
    φ.comp (ContinuousLinearMap.single ℝ (fun i => C(Set.Icc (pr.a i) (pr.b i), ℝ)) i)
  have hφipos : ∀ i (g : C(Set.Icc (pr.a i) (pr.b i), ℝ)), (∀ η, 0 ≤ g η) → 0 ≤ φi i g := by
    intro i g hg
    refine hφpos _ (fun j η => ?_)
    by_cases hj : j = i
    · subst hj
      simp [hg η]
    · simp [hj]
  have hdecomp : ∀ g : ∀ i, C(Set.Icc (pr.a i) (pr.b i), ℝ), φ g = ∑ i, φi i (g i) := by
    intro g
    exact (ContinuousLinearMap.sum_comp_single (L := φ) (v := g)).symm
  choose μ hμfin hμsupp hμint using fun i => A2324_rmk (pr.a i) (pr.b i) (φi i) (hφipos i)
  have hint : ∀ i (W : Ω → ℝ), Integrable W P →
      (∫ η in Set.Icc (pr.a i) (pr.b i), (F2 P (pr.Y i) η - F2 P W η) ∂μ i) = φi i (gfun i W) :=
    fun i W hW => hμint i (gfun i W) _ (hgfun i W hW)
  have hΛ : ∀ z' X', pr.InC z' X' → pr.Lambda z' X' μ = f (z', X') + φ (gs (z', X')) := by
    intro z' X' hC
    unfold Problem.Lambda
    rw [hdecomp]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => hint i (X' i) (hC.2.1 i))
  refine ⟨μ, hμfin, hμsupp, hth, fun z' X' hC => ?_, fun i => ?_⟩
  · rw [hΛ z' X' hC, hΛ z X hth, hφ0, add_zero]
    exact hφmax (z', X') hC
  · rw [hint i (X i) (hXi i)]
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ φi j (gs (z, X) j) := fun j _ =>
      hφipos j _ (hthf j)
    have hsum := hφ0
    rw [hdecomp] at hsum
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum i (Finset.mem_univ i)
