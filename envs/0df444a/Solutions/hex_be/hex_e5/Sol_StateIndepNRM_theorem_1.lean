-- Prove2me | solution 1 for StateIndepNRM.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-17T16:52:52.252475+00:00
-- url     : https://prove2.me/submissions/25d5fb22-afa3-42dc-b705-5781969b2114

import Mathlib
import Definitions.hex_99.hex_ea.Def_StateIndepNRM_mtsPolicy
import Theorems.hex_8a.hex_e0.Thm_StateIndepNRM_eq_1
import Theorems.hex_43.hex_5e.Thm_StateIndepNRM_instance_bound

open MeasureTheory ProbabilityTheory Set StateIndepNRM
open scoped NNReal Classical

private lemma measurable_of_Iic_m {Ω α : Type*} (m : MeasurableSpace Ω)
    [TopologicalSpace α] [LinearOrder α] [OrderTopology α] [SecondCountableTopology α]
    [MeasurableSpace α] [BorelSpace α] {f : Ω → α}
    (h : ∀ a, MeasurableSet[m] (f ⁻¹' Iic a)) : Measurable[m] f := by
  let _ : MeasurableSpace Ω := m
  exact measurable_of_Iic h

private lemma stronglyMeasurable_of_measurable_m {Ω α : Type*} (m : MeasurableSpace Ω)
    [TopologicalSpace α] [TopologicalSpace.PseudoMetrizableSpace α] [SecondCountableTopology α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {f : Ω → α}
    (hf : Measurable[m] f) : StronglyMeasurable[m] f := by
  let _ : MeasurableSpace Ω := m
  exact hf.stronglyMeasurable

private lemma measurable_of_tendsto_m {Ω α : Type*} (m : MeasurableSpace Ω)
    [TopologicalSpace α] [TopologicalSpace.PseudoMetrizableSpace α]
    [MeasurableSpace α] [BorelSpace α]
    {f : ℕ → Ω → α} {g : Ω → α} (hf : ∀ n, Measurable[m] (f n))
    (hg : Filter.Tendsto f Filter.atTop (nhds g)) : Measurable[m] g := by
  let _ : MeasurableSpace Ω := m
  exact measurable_of_tendsto_metrizable hf hg

/-! ### Scaling helpers -/

private lemma scale_revRate_smul {M N : ℕ} (I : Instance M N) {k : ℕ} (hk : 1 ≤ k)
    (t : ℝ) (x : Fin N → ℝ) :
    (I.scale k).revRate t ((k : ℝ) • x) = (k : ℝ) * I.revRate t x := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold Instance.revRate
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (if I.inPiece j t then (k : ℝ) * I.R j ((k : ℝ)⁻¹ • (k : ℝ) • x) else 0) =
    (k : ℝ) * (if I.inPiece j t then I.R j x else 0)
  rw [inv_smul_smul₀ hk0 x]
  split_ifs <;> ring

private lemma scale_revRate_eq {M N : ℕ} (I : Instance M N) {k : ℕ}
    (t : ℝ) (x : Fin N → ℝ) :
    (I.scale k).revRate t x = (k : ℝ) * I.revRate t ((k : ℝ)⁻¹ • x) := by
  unfold Instance.revRate
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (if I.inPiece j t then (k : ℝ) * I.R j ((k : ℝ)⁻¹ • x) else 0) =
    (k : ℝ) * (if I.inPiece j t then I.R j ((k : ℝ)⁻¹ • x) else 0)
  split_ifs <;> ring

private lemma scale_isDetOptimal {M N : ℕ} (I : Instance M N) (l : ℝ → Fin N → ℝ)
    (hl : IsDetOptimal I l) {k : ℕ} (hk : 1 ≤ k) :
    IsDetOptimal (I.scale k) (scaledRate k l) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hfeas : IsDetFeasible (I.scale k) (scaledRate k l) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact hl.feasible.measurable.const_smul (k : ℝ)
    · intro t ht
      rcases hl.feasible.mem t ht with ⟨j, hj, hmem⟩
      exact ⟨j, hj, ⟨l t, hmem, rfl⟩⟩
    · intro n
      simpa [scaledRate, Instance.scale] using (hl.feasible.integrable n).const_mul (k : ℝ)
    · have heq : (fun t => (I.scale k).revRate t (scaledRate k l t)) =
          fun t => (k : ℝ) * I.revRate t (l t) :=
        funext fun t => scale_revRate_smul I hk t (l t)
      rw [heq]
      exact hl.feasible.rev_integrable.const_mul (k : ℝ)
    · intro m
      have hcap := hl.feasible.capacity m
      have hmul := mul_le_mul_of_nonneg_left hcap hk_pos.le
      have hlhs : ∑ n, (I.scale k).a m n * ∫ t in (0 : ℝ)..(I.scale k).T, scaledRate k l t n =
          (k : ℝ) * ∑ n, I.a m n * ∫ t in (0 : ℝ)..I.T, l t n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        change I.a m n * ∫ t in (0 : ℝ)..I.T, (k : ℝ) * l t n =
          (k : ℝ) * (I.a m n * ∫ t in (0 : ℝ)..I.T, l t n)
        rw [intervalIntegral.integral_const_mul]
        ring
      rw [hlhs]
      simpa [Instance.scale] using hmul
  refine ⟨hfeas, ?_⟩
  intro l' hl'
  let lu : ℝ → Fin N → ℝ := fun t => (k : ℝ)⁻¹ • l' t
  have hlu_feas : IsDetFeasible I lu := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact hl'.measurable.const_smul (k : ℝ)⁻¹
    · intro t ht
      rcases hl'.mem t ht with ⟨j, hj, ⟨y, hy, hyeq⟩⟩
      refine ⟨j, hj, ?_⟩
      change (k : ℝ)⁻¹ • l' t ∈ I.Λ j
      rw [← hyeq, inv_smul_smul₀ hk0]
      exact hy
    · intro n
      simpa [lu, Instance.scale] using (hl'.integrable n).const_mul (k : ℝ)⁻¹
    · have heq : (fun t => I.revRate t (lu t)) =
          fun t => (k : ℝ)⁻¹ * (I.scale k).revRate t (l' t) := by
        ext t
        rw [scale_revRate_eq I t (l' t), inv_mul_cancel_left₀ hk0]
      rw [heq]
      exact hl'.rev_integrable.const_mul (k : ℝ)⁻¹
    · intro m
      have hcap := hl'.capacity m
      have hmul := mul_le_mul_of_nonneg_left hcap (inv_nonneg.mpr hk_pos.le)
      have hlhs : ∑ n, I.a m n * ∫ t in (0 : ℝ)..I.T, lu t n =
          (k : ℝ)⁻¹ * ∑ n, (I.scale k).a m n * ∫ t in (0 : ℝ)..(I.scale k).T, l' t n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        change I.a m n * ∫ t in (0 : ℝ)..I.T, (k : ℝ)⁻¹ * l' t n =
          (k : ℝ)⁻¹ * (I.a m n * ∫ t in (0 : ℝ)..I.T, l' t n)
        rw [intervalIntegral.integral_const_mul]
        ring
      rw [hlhs]
      calc (k : ℝ)⁻¹ * ∑ n, (I.scale k).a m n * ∫ t in (0 : ℝ)..(I.scale k).T, l' t n
          ≤ (k : ℝ)⁻¹ * ((I.scale k).b m : ℝ) := hmul
        _ = (I.b m : ℝ) := by
            change (k : ℝ)⁻¹ * ((k * I.b m : ℕ) : ℝ) = (I.b m : ℝ)
            rw [Nat.cast_mul, inv_mul_cancel_left₀ hk0]
  have hdet' : detValue (I.scale k) l' = (k : ℝ) * detValue I lu := by
    unfold detValue
    change ∫ t in (0 : ℝ)..I.T, (I.scale k).revRate t (l' t) =
      (k : ℝ) * ∫ t in (0 : ℝ)..I.T, I.revRate t (lu t)
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => scale_revRate_eq I t (l' t)
  have hdet_scaled : detValue (I.scale k) (scaledRate k l) = (k : ℝ) * detValue I l := by
    unfold detValue
    change ∫ t in (0 : ℝ)..I.T, (I.scale k).revRate t (scaledRate k l t) =
      (k : ℝ) * ∫ t in (0 : ℝ)..I.T, I.revRate t (l t)
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => scale_revRate_smul I hk t (l t)
  rw [hdet', hdet_scaled]
  exact mul_le_mul_of_nonneg_left (hl.optimal lu hlu_feas) hk_pos.le

/-! ### Stopping-time helpers -/

private lemma revRate_zero {M N : ℕ} (I : Instance M N) (t : ℝ) : I.revRate t 0 = 0 := by
  unfold Instance.revRate
  simp [I.R_zero]

private lemma stockoutTime_mem_Icc {N : ℕ} {Ω : Type} {T : ℝ} (hT : 0 < T)
    (l : ℝ → Fin N → ℝ) (X : Fin N → ℝ → Ω → ℕ) (ω : Ω) :
    stockoutTime T l X ω ∈ Icc 0 T := by
  unfold stockoutTime
  set S : Set ℝ := {t ∈ Icc 0 T | ∃ n, fluidStock T l n ≤ X n t ω} ∪ {T}
  have hT_mem : T ∈ S := Or.inr rfl
  have hbdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro t (⟨ht, _⟩ | rfl)
    · exact ht.1
    · exact hT.le
  refine ⟨le_csInf ⟨T, hT_mem⟩ ?_, csInf_le hbdd hT_mem⟩
  rintro t (⟨ht, _⟩ | rfl)
  · exact ht.1
  · exact hT.le

private lemma stockoutTime_le_iff {N : ℕ} {Ω : Type} {T : ℝ} (hT : 0 < T)
    (l : ℝ → Fin N → ℝ) (X : Fin N → ℝ → Ω → ℕ)
    (hpath : ∀ n ω, IsCountingPath T (fun t => X n t ω))
    (ω : Ω) {u : ℝ} (hu : u ∈ Ico 0 T) :
    stockoutTime T l X ω ≤ u ↔ ∃ n, fluidStock T l n ≤ X n u ω := by
  unfold stockoutTime
  set S : Set ℝ := {t ∈ Icc 0 T | ∃ n, fluidStock T l n ≤ X n t ω} ∪ {T}
  have hbdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro t (⟨ht, _⟩ | rfl)
    · exact ht.1
    · exact hT.le
  constructor
  · intro hle
    have hrc : ∀ n : Fin N, ∃ δ > 0, ∀ t, u ≤ t → t < u + δ → X n t ω = X n u ω := by
      intro n
      have hcont := (hpath n ω).rightCont u hu
      have hev : {t | X n t ω = X n u ω} ∈ nhdsWithin u (Ici u) :=
        hcont.eventually (discreteTopology_iff_singleton_mem_nhds.mp inferInstance (X n u ω))
      rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨δ, hδ, hball⟩
      refine ⟨δ, hδ, fun t hut hlt => hball ⟨?_, hut⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hut)]
      linarith
    choose δ hδ_pos hδ_eq using hrc
    let F : Finset ℝ := insert (T - u) (Finset.univ.image δ)
    have hF_ne : F.Nonempty := ⟨T - u, Finset.mem_insert_self _ _⟩
    let ε : ℝ := F.inf' hF_ne id
    have hε_pos : 0 < ε := by
      rw [Finset.lt_inf'_iff]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact sub_pos.mpr hu.2
      · rcases Finset.mem_image.mp hy' with ⟨n, _, rfl⟩
        exact hδ_pos n
    have hε_le_Tu : ε ≤ T - u := Finset.inf'_le id (Finset.mem_insert_self _ _)
    have hε_le_δ : ∀ n, ε ≤ δ n := fun n =>
      Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem δ (Finset.mem_univ n)))
    have hlt_inf : sInf S < u + ε := lt_of_le_of_lt hle (by linarith)
    obtain ⟨t, htS, ht_lt⟩ := (csInf_lt_iff hbdd ⟨T, Or.inr rfl⟩).mp hlt_inf
    rcases htS with ⟨ht_Icc, n, hn⟩ | rfl
    · refine ⟨n, ?_⟩
      by_cases htu : t ≤ u
      · exact le_trans hn ((hpath n ω).mono ht_Icc ⟨hu.1, hu.2.le⟩ htu)
      · have hut : u ≤ t := le_of_not_ge htu
        have ht_lt_δ : t < u + δ n := lt_of_lt_of_le ht_lt (by linarith [hε_le_δ n])
        rwa [hδ_eq n t hut ht_lt_δ] at hn
    · linarith
  · rintro ⟨n, hn⟩
    exact csInf_le hbdd (Or.inl ⟨⟨hu.1, hu.2.le⟩, n, hn⟩)

private lemma measurableSet_stockoutTime_le {N : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {T : ℝ} (hT : 0 < T) (l : ℝ → Fin N → ℝ)
    (𝓕 : Filtration (Icc (0 : ℝ) T) mΩ) (X : Fin N → ℝ → Ω → ℕ)
    (P : Measure Ω) (hX : IsPoissonDemand T l 𝓕 X P)
    (u : Icc (0 : ℝ) T) :
    MeasurableSet[𝓕 u] {ω | stockoutTime T l X ω ≤ (u : ℝ)} := by
  by_cases huT : (u : ℝ) = T
  · have huniv : {ω | stockoutTime T l X ω ≤ (u : ℝ)} = univ := by
      ext ω
      simp only [mem_ofPred_eq, mem_univ, iff_true, huT]
      exact (stockoutTime_mem_Icc hT l X ω).2
    rw [huniv]
    exact MeasurableSet.univ
  · have hu : (u : ℝ) ∈ Ico 0 T := ⟨u.2.1, lt_of_le_of_ne u.2.2 huT⟩
    have hset : {ω | stockoutTime T l X ω ≤ (u : ℝ)} =
        ⋃ n : Fin N, {ω | fluidStock T l n ≤ X n u ω} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion]
      exact stockoutTime_le_iff hT l X hX.path ω hu
    rw [hset]
    refine MeasurableSet.iUnion fun n => ?_
    exact (hX.adapted n u).measurable measurableSet_Ici

private lemma measurable_stockoutTime_min {N : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {T : ℝ} (hT : 0 < T) (l : ℝ → Fin N → ℝ)
    (𝓕 : Filtration (Icc (0 : ℝ) T) mΩ) (X : Fin N → ℝ → Ω → ℕ)
    (P : Measure Ω) (hX : IsPoissonDemand T l 𝓕 X P)
    (t : Icc (0 : ℝ) T) :
    Measurable[𝓕 t] (fun ω => min (stockoutTime T l X ω) (t : ℝ)) := by
  refine measurable_of_Iic_m (𝓕 t) fun u => ?_
  by_cases hu0 : u < 0
  · have hempty : (fun ω => min (stockoutTime T l X ω) (t : ℝ)) ⁻¹' Iic u = ∅ := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le, lt_min_iff]
      exact ⟨lt_of_lt_of_le hu0 (stockoutTime_mem_Icc hT l X ω).1, lt_of_lt_of_le hu0 t.2.1⟩
    rw [hempty]
    exact @MeasurableSet.empty Ω (𝓕 t)
  · push Not at hu0
    by_cases hut : (t : ℝ) ≤ u
    · have huniv : (fun ω => min (stockoutTime T l X ω) (t : ℝ)) ⁻¹' Iic u = univ := by
        ext ω
        simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
        exact le_trans (min_le_right _ _) hut
      rw [huniv]
      exact @MeasurableSet.univ Ω (𝓕 t)
    · push Not at hut
      let u' : Icc (0 : ℝ) T := ⟨u, hu0, le_trans hut.le t.2.2⟩
      have hset : (fun ω => min (stockoutTime T l X ω) (t : ℝ)) ⁻¹' Iic u =
          {ω | stockoutTime T l X ω ≤ (u' : ℝ)} := by
        ext ω
        simp only [mem_preimage, mem_Iic, mem_ofPred_eq, min_le_iff, u']
        exact ⟨fun h => h.elim id (fun hle => absurd hle (not_le.mpr hut)), Or.inl⟩
      rw [hset]
      exact 𝓕.mono (Subtype.mk_le_mk.mpr hut.le) _
        (measurableSet_stockoutTime_le hT l 𝓕 X P hX u')

private lemma measurable_stockoutTime {N : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {T : ℝ} (hT : 0 < T) (l : ℝ → Fin N → ℝ)
    (𝓕 : Filtration (Icc (0 : ℝ) T) mΩ) (X : Fin N → ℝ → Ω → ℕ)
    (P : Measure Ω) (hX : IsPoissonDemand T l 𝓕 X P) :
    Measurable (stockoutTime T l X) := by
  let tT : Icc (0 : ℝ) T := ⟨T, hT.le, le_rfl⟩
  have heq : stockoutTime T l X = fun ω => min (stockoutTime T l X ω) (tT : ℝ) := by
    ext ω
    exact (min_eq_left (stockoutTime_mem_Icc hT l X ω).2).symm
  rw [heq]
  exact (measurable_stockoutTime_min hT l 𝓕 X P hX tT).mono (𝓕.le tT) le_rfl

/-! ### Poisson moment & tail helpers -/

private lemma one_sub_one_add_mul_exp_neg_le_sq (x : ℝ) (hx : 0 ≤ x) :
    1 - (1 + x) * Real.exp (-x) ≤ x ^ 2 := by
  let φ : ℝ → ℝ := fun u => u ^ 2 / 2 - (1 - (1 + u) * Real.exp (-u))
  have hderiv : ∀ u : ℝ, HasDerivAt φ (u * (1 - Real.exp (-u))) u := by
    intro u
    have h1 : HasDerivAt (fun v : ℝ => v ^ 2 / 2) u u := by
      have := (hasDerivAt_pow 2 u).div_const 2
      simpa [mul_comm] using this
    have h2 : HasDerivAt (fun v : ℝ => (1 + v) * Real.exp (-v)) (-u * Real.exp (-u)) u := by
      have ha : HasDerivAt (fun v : ℝ => 1 + v) 1 u := (hasDerivAt_id u).const_add 1
      have hb : HasDerivAt (fun v : ℝ => Real.exp (-v)) (Real.exp (-u) * (-1)) u :=
        (hasDerivAt_neg u).exp
      have hc := ha.mul hb
      have heq : 1 * Real.exp (-u) + (1 + u) * (Real.exp (-u) * -1) = -u * Real.exp (-u) := by ring
      rwa [heq] at hc
    have h3 : HasDerivAt (fun v : ℝ => 1 - (1 + v) * Real.exp (-v)) (u * Real.exp (-u)) u := by
      have hc := (hasDerivAt_const u (1 : ℝ)).sub h2
      have heq : 0 - -u * Real.exp (-u) = u * Real.exp (-u) := by ring
      rwa [heq] at hc
    have h4 := h1.sub h3
    have heq : u - u * Real.exp (-u) = u * (1 - Real.exp (-u)) := by ring
    rwa [heq] at h4
  have hmono : MonotoneOn φ (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ => (hderiv u).continuousAt.continuousWithinAt)
      (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    rw [interior_Ici] at hu
    rw [(hderiv u).deriv]
    have hexp : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.out])
    exact mul_nonneg (le_of_lt hu.out) (sub_nonneg.mpr hexp)
  have h0 : φ 0 ≤ φ x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hsq : 0 ≤ x ^ 2 := sq_nonneg x
  simp only [φ] at h0 hφ0
  linarith

private lemma poissonMeasure_ge_two_le_sq (r : ℝ≥0) :
    (poissonMeasure r).real {j : ℕ | 2 ≤ j} ≤ (r : ℝ) ^ 2 := by
  have hcompl : {j : ℕ | 2 ≤ j} = ({0, 1} : Set ℕ)ᶜ := by
    ext j
    simp only [mem_ofPred_eq, mem_compl_iff, mem_insert_iff, mem_singleton_iff]
    omega
  have hdisj : Disjoint ({0} : Set ℕ) ({1} : Set ℕ) := by simp
  have hpair : ({0, 1} : Set ℕ) = {0} ∪ {1} := rfl
  have hmeas_pair : MeasurableSet ({0, 1} : Set ℕ) := MeasurableSet.of_discrete
  have h0 : (poissonMeasure r) {0} = ENNReal.ofReal (Real.exp (-(r : ℝ))) := by
    rw [poissonMeasure_singleton]; simp
  have h1 : (poissonMeasure r) {1} = ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ)) := by
    rw [poissonMeasure_singleton]; simp
  have hpair_meas : (poissonMeasure r) {0, 1} =
      ENNReal.ofReal ((1 + (r : ℝ)) * Real.exp (-(r : ℝ))) := by
    rw [hpair, measure_union hdisj (measurableSet_singleton 1), h0, h1,
      ← ENNReal.ofReal_add (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) r.coe_nonneg)]
    congr 1
    ring
  have hcompl_real : (poissonMeasure r).real {j : ℕ | 2 ≤ j} =
      1 - (1 + (r : ℝ)) * Real.exp (-(r : ℝ)) := by
    rw [hcompl, Measure.real, prob_compl_eq_one_sub hmeas_pair, hpair_meas]
    have hle : ENNReal.ofReal ((1 + (r : ℝ)) * Real.exp (-(r : ℝ))) ≤ 1 := by
      rw [← hpair_meas]
      exact prob_le_one
    rw [ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_ofReal (mul_nonneg (by positivity) (Real.exp_nonneg _))]
  rw [hcompl_real]
  exact one_sub_one_add_mul_exp_neg_le_sq (r : ℝ) r.coe_nonneg

private lemma poissonMeasure_integrable_and_mean (r : ℝ≥0) :
    Integrable (fun j : ℕ => (j : ℝ)) (poissonMeasure r) ∧
      ∫ j : ℕ, (j : ℝ) ∂(poissonMeasure r) = (r : ℝ) := by
  have hhasSum : HasSum
      (fun j : ℕ => Real.exp (-(r : ℝ)) * (r : ℝ) ^ j / (j.factorial : ℝ) * (j : ℝ)) (r : ℝ) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
    have h1 := (hasSum_one_poissonMeasure r).mul_left (r : ℝ)
    rw [mul_one] at h1
    refine h1.congr_fun fun k => ?_
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp
  refine ⟨?_, ?_⟩
  · rw [integrable_poissonMeasure_iff]
    refine hhasSum.summable.congr fun j => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg j)]
  · rw [integral_poissonMeasure]
    simpa only [smul_eq_mul] using hhasSum.tsum_eq

/-! ### Unit jumps almost surely for Poisson demand -/

private lemma poisson_hasUnitJumps_ae {N : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {T : ℝ} (hT : 0 < T) (l : ℝ → Fin N → ℝ)
    (𝓕 : Filtration (Icc (0 : ℝ) T) mΩ) (X : Fin N → ℝ → Ω → ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : IsPoissonDemand T l 𝓕 X P) (n : Fin N) :
    ∀ᵐ ω ∂P, HasUnitJumps T (fun t => X n t ω) := by
  let B : Set Ω := {ω | ¬ HasUnitJumps T (fun t => X n t ω)}
  change P B = 0
  let F : ℝ → ℝ := fun u => ∫ v in (0 : ℝ)..u, l v n
  have hl_int : IntervalIntegrable (fun v => l v n) volume 0 T := hX.rate_integrable n
  have hF_cont : ContinuousOn F (Icc 0 T) := by
    have hint_Icc : IntegrableOn (fun v => l v n) (uIcc 0 T) volume := by
      rw [uIcc_of_le hT.le]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp hl_int
    have hc := intervalIntegral.continuousOn_primitive_interval hint_Icc
    rwa [uIcc_of_le hT.le] at hc
  have hF_uc : UniformContinuousOn F (Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hF_cont
  have hFT_nonneg : 0 ≤ F T :=
    intervalIntegral.integral_nonneg hT.le fun v hv => hX.rate_nonneg v hv n
  -- Show P B ≤ ENNReal.ofReal ε for every ε > 0
  have hle_eps : ∀ ε > 0, P B ≤ ENNReal.ofReal ε := by
    intro ε hε
    let δ0 : ℝ := ε / (F T + 1)
    have hδ0 : 0 < δ0 := div_pos hε (by linarith)
    rw [Metric.uniformContinuousOn_iff] at hF_uc
    obtain ⟨η, hη_pos, hη⟩ := hF_uc δ0 hδ0
    obtain ⟨m, hm⟩ := exists_nat_gt (T / η)
    have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hstep_lt : T / (m + 1 : ℕ) < η := by
      rw [div_lt_iff₀ hm1_pos]
      have h1 : T < (m : ℝ) * η := (div_lt_iff₀ hη_pos).mp hm
      push_cast
      nlinarith
    let u : ℕ → ℝ := fun j => (j : ℝ) / ((m + 1 : ℕ) : ℝ) * T
    have hu_mem : ∀ j ≤ m + 1, u j ∈ Icc 0 T := by
      intro j hj
      refine ⟨by positivity, ?_⟩
      have hle1 : (j : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one hm1_pos]
        exact_mod_cast hj
      nlinarith
    have hu_le : ∀ j : ℕ, u j ≤ u (j + 1) := by
      intro j
      simp only [u]
      gcongr
      exact Nat.le_succ j
    -- B ⊆ ⋃ j ∈ Finset.range (m + 1), {ω | 2 ≤ X n (u (j + 1)) ω - X n (u j) ω}
    have hB_sub : B ⊆ ⋃ j ∈ Finset.range (m + 1),
        {ω | 2 ≤ X n (u (j + 1)) ω - X n (u j) ω} := by
      intro ω hω
      simp only [B, mem_ofPred_eq, HasUnitJumps, not_forall, not_exists, not_and, not_le] at hω
      rcases hω with ⟨t, ht, hjump⟩
      -- Choose j = ⌈t / T * (m + 1)⌉₊ - 1
      have ht_pos : 0 < t := ht.1
      have ht_div_pos : 0 < t / T * ((m + 1 : ℕ) : ℝ) := by positivity
      have ht_div_le : t / T * ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        have h1 : t / T ≤ 1 := (div_le_one hT).mpr ht.2
        nlinarith
      let c : ℕ := ⌈t / T * ((m + 1 : ℕ) : ℝ)⌉₊
      have hc_pos : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr (by
        intro hc0
        have hce : t / T * ((m + 1 : ℕ) : ℝ) ≤ (c : ℝ) := Nat.le_ceil _
        rw [hc0, Nat.cast_zero] at hce
        linarith)
      have hc_le : c ≤ m + 1 := Nat.ceil_le.mpr ht_div_le
      let j : ℕ := c - 1
      have hj_lt : j < m + 1 := by omega
      have hj1 : j + 1 = c := by omega
      have huj_lt : u j < t := by
        have hlt_ceil : (j : ℝ) < t / T * ((m + 1 : ℕ) : ℝ) := by
          have : j < c := by omega
          exact (Nat.lt_ceil).mp this
        simp only [u]
        have h1 : (j : ℝ) * T < t * ((m + 1 : ℕ) : ℝ) := by
          have := (mul_lt_mul_iff_left₀ hT).mpr hlt_ceil
          field_simp at this ⊢
          linarith
        rw [div_mul_eq_mul_div, div_lt_iff₀ hm1_pos]
        exact h1
      have ht_le_uj1 : t ≤ u (j + 1) := by
        have hle_ceil : t / T * ((m + 1 : ℕ) : ℝ) ≤ (c : ℝ) := Nat.le_ceil _
        simp only [u, hj1]
        rw [div_mul_eq_mul_div, le_div_iff₀ hm1_pos]
        have := (mul_le_mul_iff_left₀ hT).mpr hle_ceil
        field_simp at this ⊢
        linarith
      have hgt := hjump (u j) ⟨(hu_mem j (by omega)).1, huj_lt⟩
      have hmono := (hX.path n ω).mono ⟨ht.1.le, ht.2⟩ (hu_mem (j + 1) (by omega)) ht_le_uj1
      refine mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
      simp only [mem_ofPred_eq]
      omega
    -- Bound P of the finite union
    have hterm_bound : ∀ j ∈ Finset.range (m + 1),
        P {ω | 2 ≤ X n (u (j + 1)) ω - X n (u j) ω} ≤
          ENNReal.ofReal (δ0 * (F (u (j + 1)) - F (u j))) := by
      intro j hj
      have hj_lt : j < m + 1 := Finset.mem_range.mp hj
      have huj_mem := hu_mem j (by omega)
      have huj1_mem := hu_mem (j + 1) (by omega)
      let μ_real : ℝ := ∫ v in u j..u (j + 1), l v n
      have hμ_eq : μ_real = F (u (j + 1)) - F (u j) := by
        have ha : IntervalIntegrable (fun v => l v n) volume 0 (u j) :=
          hl_int.mono_set (uIcc_subset_uIcc_left (by simpa [uIcc_of_le hT.le] using huj_mem))
        have hb : IntervalIntegrable (fun v => l v n) volume (u j) (u (j + 1)) :=
          hl_int.mono_set (by
            rw [uIcc_of_le (hu_le j), uIcc_of_le hT.le]
            exact fun v hv => ⟨le_trans huj_mem.1 hv.1, le_trans hv.2 huj1_mem.2⟩)
        linarith [intervalIntegral.integral_add_adjacent_intervals ha hb]
      have hμ_nonneg : 0 ≤ μ_real :=
        intervalIntegral.integral_nonneg (hu_le j) fun v hv =>
          hX.rate_nonneg v ⟨le_trans huj_mem.1 hv.1, le_trans hv.2 huj1_mem.2⟩ n
      have hμ_le_δ0 : μ_real ≤ δ0 := by
        have hdist : dist (u (j + 1)) (u j) < η := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hu_le j))]
          have hdiff : u (j + 1) - u j = T / ((m + 1 : ℕ) : ℝ) := by
            simp only [u]; push_cast; ring
          rw [hdiff]
          exact hstep_lt
        have hFdist := hη (u (j + 1)) huj1_mem (u j) huj_mem hdist
        rw [Real.dist_eq, ← hμ_eq, abs_of_nonneg hμ_nonneg] at hFdist
        exact hFdist.le
      let r : ℝ≥0 := Real.toNNReal μ_real
      have hr_coe : (r : ℝ) = μ_real := Real.coe_toNNReal μ_real hμ_nonneg
      have hlaw := hX.increment_law n ⟨u j, huj_mem⟩ ⟨u (j + 1), huj1_mem⟩ (hu_le j)
      have hmeas_inc : Measurable (fun ω => X n (u (j + 1)) ω - X n (u j) ω) := by
        have h1 : Measurable (fun ω => X n (u (j + 1)) ω) :=
          ((hX.adapted n ⟨u (j + 1), huj1_mem⟩).mono (𝓕.le _)).measurable
        have h2 : Measurable (fun ω => X n (u j) ω) :=
          ((hX.adapted n ⟨u j, huj_mem⟩).mono (𝓕.le _)).measurable
        exact h1.sub h2
      have hP_eq : P {ω | 2 ≤ X n (u (j + 1)) ω - X n (u j) ω} =
          poissonMeasure r {k : ℕ | 2 ≤ k} := by
        have hpre : {ω | 2 ≤ X n (u (j + 1)) ω - X n (u j) ω} =
            (fun ω => X n (u (j + 1)) ω - X n (u j) ω) ⁻¹' {k : ℕ | 2 ≤ k} := rfl
        rw [hpre, ← Measure.map_apply hmeas_inc MeasurableSet.of_discrete, hlaw]
      rw [hP_eq, ← ENNReal.ofReal_toReal (measure_ne_top (poissonMeasure r) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq := poissonMeasure_ge_two_le_sq r
      rw [Measure.real, hr_coe] at hsq
      have hsq_le : μ_real ^ 2 ≤ δ0 * μ_real := by nlinarith
      have hfin : (poissonMeasure r {k : ℕ | 2 ≤ k}).toReal ≤ δ0 * μ_real :=
        le_trans hsq hsq_le
      rwa [hμ_eq] at hfin
    have hsum_eq : ∑ j ∈ Finset.range (m + 1), δ0 * (F (u (j + 1)) - F (u j)) = δ0 * F T := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun j => F (u j)) (m + 1)]
      have hu0 : u 0 = 0 := by simp [u]
      have hum : u (m + 1) = T := by
        simp only [u]
        rw [div_self hm1_pos.ne', one_mul]
      simp [hu0, hum, F]
    calc P B
        ≤ P (⋃ j ∈ Finset.range (m + 1), {ω | 2 ≤ X n (u (j + 1)) ω - X n (u j) ω}) :=
          measure_mono hB_sub
      _ ≤ ∑ j ∈ Finset.range (m + 1), P {ω | 2 ≤ X n (u (j + 1)) ω - X n (u j) ω} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ j ∈ Finset.range (m + 1), ENNReal.ofReal (δ0 * (F (u (j + 1)) - F (u j))) :=
          Finset.sum_le_sum hterm_bound
      _ = ENNReal.ofReal (∑ j ∈ Finset.range (m + 1), δ0 * (F (u (j + 1)) - F (u j))) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro j hj
          have hj_lt : j < m + 1 := Finset.mem_range.mp hj
          have huj_mem := hu_mem j (by omega)
          have huj1_mem := hu_mem (j + 1) (by omega)
          have ha : IntervalIntegrable (fun v => l v n) volume 0 (u j) :=
            hl_int.mono_set (uIcc_subset_uIcc_left (by simpa [uIcc_of_le hT.le] using huj_mem))
          have hb : IntervalIntegrable (fun v => l v n) volume (u j) (u (j + 1)) :=
            hl_int.mono_set (by
              rw [uIcc_of_le (hu_le j), uIcc_of_le hT.le]
              exact fun v hv => ⟨le_trans huj_mem.1 hv.1, le_trans hv.2 huj1_mem.2⟩)
          have hdiff : F (u (j + 1)) - F (u j) = ∫ v in u j..u (j + 1), l v n := by
            linarith [intervalIntegral.integral_add_adjacent_intervals ha hb]
          rw [hdiff]
          exact mul_nonneg hδ0.le (intervalIntegral.integral_nonneg (hu_le j) fun v hv =>
            hX.rate_nonneg v ⟨le_trans huj_mem.1 hv.1, le_trans hv.2 huj1_mem.2⟩ n)
      _ = ENNReal.ofReal (δ0 * F T) := by rw [hsum_eq]
      _ ≤ ENNReal.ofReal ε := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : δ0 * F T = ε * (F T / (F T + 1)) := by simp only [δ0]; ring
          rw [this]
          have hfrac : F T / (F T + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          nlinarith
  have hreal0 : (P B).toReal = 0 := by
    apply le_antisymm _ ENNReal.toReal_nonneg
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle_eps ε hε)
    rwa [ENNReal.toReal_ofReal hε.le] at h1
  exact (ENNReal.toReal_eq_zero_iff (P B)).mp hreal0 |>.resolve_right (measure_ne_top P B)

/-! ### Admissibility of the MTS policy -/

private lemma mtsPolicy_isAdmissible {M N : ℕ} (I : Instance M N) (l : ℝ → Fin N → ℝ)
    (hl : IsDetFeasible I l)
    {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration (Icc (0 : ℝ) I.T) mΩ) (X : Fin N → ℝ → Ω → ℕ)
    (hX : IsPoissonDemand I.T l 𝓕 X P) :
    IsAdmissible I P (mtsPolicy I.T l 𝓕 X) := by
  let τ : Ω → ℝ := stockoutTime I.T l X
  have hτ_mem : ∀ ω, τ ω ∈ Icc 0 I.T := stockoutTime_mem_Icc I.T_pos l X
  have hτ_meas : Measurable τ := measurable_stockoutTime I.T_pos l 𝓕 X P hX
  -- Common helper: adaptedness of stopped sales X n (min t (τ ω)) ω
  have hX_adapted : ∀ n, StronglyAdapted 𝓕
      (fun (t : Icc (0 : ℝ) I.T) ω => X n (min (t : ℝ) (τ ω)) ω) := by
    intro n t
    refine stronglyMeasurable_of_measurable_m (𝓕 t) ?_
    -- Dyadic ceiling approximation from the right on [0, t]
    let σ : Ω → ℝ := fun ω => min (τ ω) (t : ℝ)
    have hσ_eq : ∀ ω, min (t : ℝ) (τ ω) = σ ω := fun ω => min_comm _ _
    simp_rw [hσ_eq]
    have hσ_meas : Measurable[𝓕 t] σ := measurable_stockoutTime_min I.T_pos l 𝓕 X P hX t
    have hσ_mem : ∀ ω, σ ω ∈ Icc 0 (t : ℝ) := fun ω =>
      ⟨le_min (hτ_mem ω).1 t.2.1, min_le_right _ _⟩
    let step : ℕ → Ω → ℕ := fun m ω =>
      let j : ℕ := ⌊(2 : ℝ) ^ m * σ ω⌋₊
      X n (min (t : ℝ) (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)) ω
    have hstep_meas : ∀ m : ℕ, Measurable[𝓕 t] (step m) := by
      intro m
      let Nmax : ℕ := ⌊(2 : ℝ) ^ m * (t : ℝ)⌋₊ + 1
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hj_lt : ∀ ω, ⌊(2 : ℝ) ^ m * σ ω⌋₊ < Nmax := by
        intro ω
        have hle : ⌊(2 : ℝ) ^ m * σ ω⌋₊ ≤ ⌊(2 : ℝ) ^ m * (t : ℝ)⌋₊ :=
          Nat.floor_mono (mul_le_mul_of_nonneg_left (hσ_mem ω).2 hpow_pos.le)
        omega
      have hj_meas : Measurable[𝓕 t] (fun ω => ⌊(2 : ℝ) ^ m * σ ω⌋₊) := by
        refine measurable_of_Iic_m (𝓕 t) fun k => ?_
        have hpre : (fun ω => ⌊(2 : ℝ) ^ m * σ ω⌋₊) ⁻¹' Iic k =
            (fun ω => (2 : ℝ) ^ m * σ ω) ⁻¹' Iio ((k + 1 : ℕ) : ℝ) := by
          ext ω
          simp only [mem_preimage, mem_Iic, mem_Iio]
          rw [← Nat.lt_add_one_iff, Nat.floor_lt (mul_nonneg hpow_pos.le (hσ_mem ω).1)]
        rw [hpre]
        exact (measurable_const.mul hσ_meas) measurableSet_Iio
      intro s _
      have hsingle : ∀ a : ℕ, MeasurableSet[𝓕 t] (step m ⁻¹' {a}) := by
        intro a
        have hpre : step m ⁻¹' {a} =
            ⋃ j ∈ Finset.range Nmax,
              ({ω | ⌊(2 : ℝ) ^ m * σ ω⌋₊ = j} ∩
                {ω | X n (min (t : ℝ) (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)) ω = a}) := by
          ext ω
          simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq,
            Finset.mem_range, exists_prop, step]
          constructor
          · intro h
            exact ⟨⌊(2 : ℝ) ^ m * σ ω⌋₊, hj_lt ω, rfl, h⟩
          · rintro ⟨j, _, rfl, h⟩
            exact h
        rw [hpre]
        refine MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ => ?_
        refine MeasurableSet.inter (hj_meas (measurableSet_singleton j)) ?_
        let u : ℝ := min (t : ℝ) (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)
        have hu_mem : u ∈ Icc 0 I.T :=
          ⟨le_min t.2.1 (by positivity), le_trans (min_le_left _ _) t.2.2⟩
        have hu_le : (⟨u, hu_mem⟩ : Icc (0 : ℝ) I.T) ≤ t := Subtype.mk_le_mk.mpr (min_le_left _ _)
        have hXu : Measurable[𝓕 t] (fun ω => X n u ω) :=
          ((hX.adapted n ⟨u, hu_mem⟩).mono (𝓕.mono hu_le)).measurable
        exact hXu (measurableSet_singleton a)
      have hs_eq : step m ⁻¹' s = ⋃ a ∈ s, step m ⁻¹' {a} := by
        ext ω; simp
      rw [hs_eq]
      exact MeasurableSet.biUnion s.to_countable fun a _ => hsingle a
    have htend : ∀ ω, Filter.Tendsto (fun m => step m ω) Filter.atTop (nhds (X n (σ ω) ω)) := by
      intro ω
      by_cases hst : σ ω = (t : ℝ)
      · have hconst : ∀ m, step m ω = X n (σ ω) ω := by
          intro m
          have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
          have hgt : (t : ℝ) < (((⌊(2 : ℝ) ^ m * (t : ℝ)⌋₊ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) := by
            rw [lt_div_iff₀ hpow_pos, mul_comm]
            exact_mod_cast Nat.lt_floor_add_one ((2 : ℝ) ^ m * (t : ℝ))
          simp only [step, hst, min_eq_left hgt.le]
        simp_rw [hconst]
        exact tendsto_const_nhds
      · have hlt : σ ω < (t : ℝ) := lt_of_le_of_ne (hσ_mem ω).2 hst
        have hIco : σ ω ∈ Ico 0 I.T := ⟨(hσ_mem ω).1, lt_of_lt_of_le hlt t.2.2⟩
        have hcont := (hX.path n ω).rightCont (σ ω) hIco
        have hev : {u | X n u ω = X n (σ ω) ω} ∈ nhdsWithin (σ ω) (Ici (σ ω)) :=
          hcont.eventually (discreteTopology_iff_singleton_mem_nhds.mp inferInstance _)
        rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨δ, hδ, hball⟩
        obtain ⟨M0, hM0⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
        refine tendsto_atTop_of_eventually_const (i₀ := M0) fun m hm => ?_
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        let u : ℝ := min (t : ℝ) (((⌊(2 : ℝ) ^ m * σ ω⌋₊ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)
        have hge : σ ω ≤ u := by
          refine le_min hlt.le ?_
          rw [le_div_iff₀ hpow_pos, mul_comm]
          exact_mod_cast (Nat.lt_floor_add_one ((2 : ℝ) ^ m * σ ω)).le
        have hdiff_lt : u - σ ω < δ := by
          have h1 : (((⌊(2 : ℝ) ^ m * σ ω⌋₊ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) - σ ω ≤ 1 / (2 : ℝ) ^ m := by
            have hfl : ((⌊(2 : ℝ) ^ m * σ ω⌋₊ : ℝ)) ≤ (2 : ℝ) ^ m * σ ω :=
              Nat.floor_le (mul_nonneg hpow_pos.le (hσ_mem ω).1)
            push_cast
            rw [sub_le_iff_le_add, div_le_iff₀ hpow_pos]
            have : (1 / (2 : ℝ) ^ m + σ ω) * (2 : ℝ) ^ m = 1 + (2 : ℝ) ^ m * σ ω := by
              field_simp
            linarith
          have h2 : (1 : ℝ) / (2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ M0 := by
            rw [one_div_pow]
            gcongr
            norm_num
          have h3 : u ≤ (((⌊(2 : ℝ) ^ m * σ ω⌋₊ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) := min_le_right _ _
          linarith
        exact hball ⟨by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
          exact hdiff_lt, hge⟩
    exact measurable_of_tendsto_m (𝓕 t) hstep_meas (tendsto_pi_nhds.mpr htend)
  -- Common helper: unit jumps a.s. for all products
  have hunit_all : ∀ᵐ ω ∂P, ∀ n : Fin N, HasUnitJumps I.T (fun t => X n t ω) :=
    ae_all_iff.mpr fun n => poisson_hasUnitJumps_ae I.T_pos l 𝓕 X P hX n
  -- Assemble all 9 fields of IsAdmissible
  refine ⟨?_, ?_, ?_, hX_adapted, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. lam_prog
    intro t
    refine stronglyMeasurable_of_measurable_m
      (Prod.instMeasurableSpace (m₁ := inferInstance) (m₂ := 𝓕 t)) ?_
    let σ : Ω → ℝ := fun ω => min (τ ω) (t : ℝ)
    have hσ_meas : Measurable[𝓕 t] σ := measurable_stockoutTime_min I.T_pos l 𝓕 X P hX t
    have hcond_eq : (fun p : Iic t × Ω => if (p.1.1 : ℝ) ≤ τ p.2 then l p.1.1 else 0) =
        fun p : Iic t × Ω => if (p.1.1 : ℝ) ≤ σ p.2 then l p.1.1 else 0 := by
      ext ⟨⟨s, hs⟩, ω⟩ n
      have hst : (s : ℝ) ≤ (t : ℝ) := hs
      have hiff : (s : ℝ) ≤ τ ω ↔ (s : ℝ) ≤ σ ω := by
        simp only [σ, le_min_iff]
        exact ⟨fun h => ⟨h, hst⟩, fun h => h.1⟩
      simp only [hiff]
    change Measurable[Prod.instMeasurableSpace (m₁ := inferInstance) (m₂ := 𝓕 t)]
      (fun p : Iic t × Ω => if (p.1.1 : ℝ) ≤ τ p.2 then l p.1.1 else 0)
    rw [hcond_eq]
    have hfst : Measurable[Prod.instMeasurableSpace (m₁ := inferInstance) (m₂ := 𝓕 t)]
        (fun p : Iic t × Ω => (p.1.1 : ℝ)) :=
      measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_fst)
    have hsnd : Measurable[Prod.instMeasurableSpace (m₁ := inferInstance) (m₂ := 𝓕 t)]
        (fun p : Iic t × Ω => σ p.2) :=
      hσ_meas.comp measurable_snd
    have hS : MeasurableSet[Prod.instMeasurableSpace (m₁ := inferInstance) (m₂ := 𝓕 t)]
        {p : Iic t × Ω | (p.1.1 : ℝ) ≤ σ p.2} := by
      have : {p : Iic t × Ω | (p.1.1 : ℝ) ≤ σ p.2} =
          (fun p : Iic t × Ω => σ p.2 - (p.1.1 : ℝ)) ⁻¹' Ici 0 := by
        ext p; simp [sub_nonneg]
      rw [this]
      exact (hsnd.sub hfst) measurableSet_Ici
    exact Measurable.ite hS (hl.measurable.comp hfst) measurable_const
  · -- 2. lam_mem
    intro t ht ω
    change (if t ≤ τ ω then l t else 0) ∈ I.rateSet t
    split_ifs
    · exact hl.mem t ht
    · rcases hl.mem t ht with ⟨j, hj, _⟩
      exact ⟨j, hj, I.zero_mem j⟩
  · -- 3. lam_pathInt
    intro n
    refine Filter.Eventually.of_forall fun ω => ?_
    have hτ := hτ_mem ω
    let f : ℝ → ℝ := fun s => (if s ≤ τ ω then l s else 0) n
    have hf1_eq : EqOn f (fun s => l s n) (Ioc 0 (τ ω)) := fun s hs => by
      simp [f, hs.2]
    have hf2_eq : EqOn f (fun _ => 0) (Ioc (τ ω) I.T) := fun s hs => by
      have hgt : ¬ s ≤ τ ω := not_le.mpr hs.1
      simp [f, hgt]
    have hint_sub : IntervalIntegrable (fun s => l s n) volume 0 (τ ω) :=
      (hl.integrable n).mono_set
        (uIcc_subset_uIcc_left (by simpa [uIcc_of_le I.T_pos.le] using hτ))
    have hint1 : IntervalIntegrable f volume 0 (τ ω) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.1] at hint_sub ⊢
      exact hint_sub.congr_fun hf1_eq.symm measurableSet_Ioc
    have hint2 : IntervalIntegrable f volume (τ ω) I.T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.2]
      exact integrableOn_zero.congr_fun hf2_eq.symm measurableSet_Ioc
    exact hint1.trans hint2
  · -- 5. X_path
    intro n
    refine Filter.Eventually.of_forall fun ω => ?_
    refine ⟨?_, ?_, ?_⟩
    · change X n (min 0 (τ ω)) ω = 0
      rw [min_eq_left (hτ_mem ω).1]
      exact (hX.path n ω).zero
    · intro s hs t ht hst
      have hs' : min s (τ ω) ∈ Icc 0 I.T :=
        ⟨le_min hs.1 (hτ_mem ω).1, le_trans (min_le_left _ _) hs.2⟩
      have ht' : min t (τ ω) ∈ Icc 0 I.T :=
        ⟨le_min ht.1 (hτ_mem ω).1, le_trans (min_le_left _ _) ht.2⟩
      exact (hX.path n ω).mono hs' ht' (min_le_min_right _ hst)
    · intro t ht
      change ContinuousWithinAt (fun s => X n (min s (τ ω)) ω) (Ici t) t
      by_cases hlt : t < τ ω
      · have hcont := (hX.path n ω).rightCont t ht
        have heq : (fun s => X n (min s (τ ω)) ω) =ᶠ[nhdsWithin t (Ici t)]
            fun s => X n s ω := by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s hs
          have hs' : s < τ ω := hs
          simp [min_eq_left hs'.le]
        exact hcont.congr_of_eventuallyEq heq (by simp [min_eq_left hlt.le])
      · push Not at hlt
        have heq : (fun s => X n (min s (τ ω)) ω) =ᶠ[nhdsWithin t (Ici t)]
            fun _ => X n (τ ω) ω := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          simp [min_eq_right (le_trans hlt hs)]
        exact continuousWithinAt_const.congr_of_eventuallyEq heq (by simp [min_eq_right hlt])
  · -- 6. X_unitJumps
    intro n
    filter_upwards [hunit_all] with ω hunit
    intro t ht
    change ∃ s ∈ Ico 0 t, X n (min t (τ ω)) ω ≤ X n (min s (τ ω)) ω + 1
    by_cases hτ0 : τ ω = 0
    · refine ⟨0, ⟨le_rfl, ht.1⟩, ?_⟩
      rw [hτ0, min_eq_right ht.1.le, min_self]
      omega
    · have hτ_pos : 0 < τ ω := lt_of_le_of_ne (hτ_mem ω).1 (Ne.symm hτ0)
      let u : ℝ := min t (τ ω)
      have hu_Ioc : u ∈ Ioc 0 I.T := ⟨lt_min ht.1 hτ_pos, le_trans (min_le_left _ _) ht.2⟩
      obtain ⟨s, hs, hle⟩ := hunit n u hu_Ioc
      refine ⟨s, ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩, ?_⟩
      have hs_lt_τ : s < τ ω := lt_of_lt_of_le hs.2 (min_le_right _ _)
      simpa [u, min_eq_left hs_lt_τ.le] using hle
  · -- 7. compensator (stopped compensated Poisson process is a martingale)
    intro n
    let F : ℝ → ℝ := fun u => ∫ v in (0 : ℝ)..u, l v n
    have hl_int : IntervalIntegrable (fun v => l v n) volume 0 I.T := hl.integrable n
    have hF_cont : ContinuousOn F (Icc 0 I.T) := by
      have hint_Icc : IntegrableOn (fun v => l v n) (uIcc 0 I.T) volume := by
        rw [uIcc_of_le I.T_pos.le]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le I.T_pos.le).mp hl_int
      have hc := intervalIntegral.continuousOn_primitive_interval hint_Icc
      rwa [uIcc_of_le I.T_pos.le] at hc
    -- Rewrite compensator integral as F (min t (τ ω))
    have hcomp_eq : ∀ (t : Icc (0 : ℝ) I.T) (ω : Ω),
        ∫ v in (0 : ℝ)..(t : ℝ), (if v ≤ τ ω then l v else 0) n = F (min (t : ℝ) (τ ω)) := by
      intro t ω
      by_cases htτ : (t : ℝ) ≤ τ ω
      · rw [min_eq_left htτ]
        dsimp only [F]
        rw [intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le t.2.1]
        exact setIntegral_congr_fun measurableSet_Ioc fun v hv => by
          simp [le_trans hv.2 htτ]
      · push Not at htτ
        rw [min_eq_right htτ.le]
        let f : ℝ → ℝ := fun v => (if v ≤ τ ω then l v else 0) n
        have hf1_eq : EqOn f (fun v => l v n) (Ioc 0 (τ ω)) := fun v hv => by simp [f, hv.2]
        have hf2_eq : EqOn f (fun _ => 0) (Ioc (τ ω) (t : ℝ)) := fun v hv => by
          simp [f, not_le.mpr hv.1]
        have hint_sub : IntervalIntegrable (fun v => l v n) volume 0 (τ ω) :=
          hl_int.mono_set (uIcc_subset_uIcc_left (by simpa [uIcc_of_le I.T_pos.le] using hτ_mem ω))
        have hint1 : IntervalIntegrable f volume 0 (τ ω) := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hτ_mem ω).1] at hint_sub ⊢
          exact hint_sub.congr_fun hf1_eq.symm measurableSet_Ioc
        have hint2 : IntervalIntegrable f volume (τ ω) (t : ℝ) := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htτ.le]
          exact integrableOn_zero.congr_fun hf2_eq.symm measurableSet_Ioc
        change ∫ v in (0 : ℝ)..(t : ℝ), f v = F (τ ω)
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
        have h1 : ∫ v in (0 : ℝ)..(τ ω), f v = F (τ ω) := by
          dsimp only [F]
          rw [intervalIntegral.integral_of_le (hτ_mem ω).1, intervalIntegral.integral_of_le (hτ_mem ω).1]
          exact setIntegral_congr_fun measurableSet_Ioc hf1_eq
        have h2 : ∫ v in (τ ω)..(t : ℝ), f v = 0 := by
          rw [intervalIntegral.integral_of_le htτ.le, setIntegral_congr_fun measurableSet_Ioc hf2_eq,
            integral_zero]
        rw [h1, h2, add_zero]
    let M : ℝ → Ω → ℝ := fun u ω => (X n u ω : ℝ) - F u
    let Mstop : Icc (0 : ℝ) I.T → Ω → ℝ := fun t ω => M (min (t : ℝ) (τ ω)) ω
    have hproc_eq :
        (fun (t : Icc (0 : ℝ) I.T) ω =>
          ((mtsPolicy I.T l 𝓕 X).X n t ω : ℝ) -
            ∫ s in (0 : ℝ)..(t : ℝ), (mtsPolicy I.T l 𝓕 X).lam s ω n) = Mstop := by
      ext t ω
      change (X n (min (t : ℝ) (τ ω)) ω : ℝ) -
          ∫ v in (0 : ℝ)..(t : ℝ), (if v ≤ τ ω then l v else 0) n = M (min (t : ℝ) (τ ω)) ω
      rw [hcomp_eq t ω]
    rw [hproc_eq]
    -- Integrability of X n T (as dominating function)
    have hXT_int : Integrable (fun ω => (X n I.T ω : ℝ)) P := by
      have hlaw := hX.increment_law n ⟨0, le_rfl, I.T_pos.le⟩ ⟨I.T, I.T_pos.le, le_rfl⟩ I.T_pos.le
      have hsub : (fun ω => X n I.T ω - X n 0 ω) = fun ω => X n I.T ω := by
        ext ω; simp [(hX.path n ω).zero]
      rw [hsub] at hlaw
      have hmeas_XT : Measurable (fun ω => X n I.T ω) :=
        ((hX.adapted n ⟨I.T, I.T_pos.le, le_rfl⟩).mono (𝓕.le _)).measurable
      have hint_po := (poissonMeasure_integrable_and_mean (Real.toNNReal (F I.T))).1
      rw [← hlaw] at hint_po
      exact hint_po.comp_measurable hmeas_XT
    have hFT_nonneg : 0 ≤ F I.T :=
      intervalIntegral.integral_nonneg I.T_pos.le fun v hv => hX.rate_nonneg v hv n
    have hM_bound : ∀ u ∈ Icc 0 I.T, ∀ ω, ‖M u ω‖ ≤ (X n I.T ω : ℝ) + F I.T := by
      intro u hu ω
      have hXu : (X n u ω : ℝ) ≤ (X n I.T ω : ℝ) :=
        Nat.cast_le.mpr ((hX.path n ω).mono hu ⟨I.T_pos.le, le_rfl⟩ hu.2)
      have hFu_nonneg : 0 ≤ F u :=
        intervalIntegral.integral_nonneg hu.1 fun v hv =>
          hX.rate_nonneg v ⟨hv.1, le_trans hv.2 hu.2⟩ n
      have hFu_le : F u ≤ F I.T := by
        have ha : IntervalIntegrable (fun v => l v n) volume 0 u :=
          hl_int.mono_set (uIcc_subset_uIcc_left (by simpa [uIcc_of_le I.T_pos.le] using hu))
        have hb : IntervalIntegrable (fun v => l v n) volume u I.T :=
          hl_int.mono_set (uIcc_subset_uIcc_right (by simpa [uIcc_of_le I.T_pos.le] using hu))
        have hpos : 0 ≤ ∫ v in u..I.T, l v n :=
          intervalIntegral.integral_nonneg hu.2 fun v hv =>
            hX.rate_nonneg v ⟨le_trans hu.1 hv.1, hv.2⟩ n
        linarith [intervalIntegral.integral_add_adjacent_intervals ha hb]
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (X n u ω)], by linarith⟩
    -- Adaptedness of Mstop
    have hMstop_adapted : StronglyAdapted 𝓕 Mstop := by
      intro t
      have h1 : StronglyMeasurable[𝓕 t] (fun ω => (X n (min (t : ℝ) (τ ω)) ω : ℝ)) :=
        stronglyMeasurable_of_measurable_m (𝓕 t)
          (continuous_of_discreteTopology.measurable.comp (hX_adapted n t).measurable)
      have h2 : StronglyMeasurable[𝓕 t] (fun ω => F (min (t : ℝ) (τ ω))) := by
        let σ_sub : Ω → Icc (0 : ℝ) I.T := fun ω =>
          ⟨min (τ ω) (t : ℝ), ⟨le_min (hτ_mem ω).1 t.2.1, le_trans (min_le_right _ _) t.2.2⟩⟩
        have hσ_meas : Measurable[𝓕 t] σ_sub :=
          (measurable_stockoutTime_min I.T_pos l 𝓕 X P hX t).subtype_mk
        have hF_sub_cont : Continuous (fun u : Icc (0 : ℝ) I.T => F u.1) :=
          continuousOn_iff_continuous_domRestrict.mp hF_cont
        have heq : (fun ω => F (min (t : ℝ) (τ ω))) = fun ω => F (σ_sub ω).1 := by
          ext ω; simp [σ_sub, min_comm]
        rw [heq]
        exact stronglyMeasurable_of_measurable_m (𝓕 t)
          (hF_sub_cont.measurable.comp hσ_meas)
      exact h1.sub h2
    have hMstop_int : ∀ t : Icc (0 : ℝ) I.T, Integrable (Mstop t) P := by
      intro t
      refine Integrable.mono' (hXT_int.add (integrable_const (F I.T)))
        ((hMstop_adapted t).mono (𝓕.le t)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => ?_)
      exact hM_bound (min (t : ℝ) (τ ω))
        ⟨le_min t.2.1 (hτ_mem ω).1, le_trans (min_le_left _ _) t.2.2⟩ ω
    -- Increment orthogonality: for u ≤ v in [0, T] and B ∈ 𝓕 u, ∫_B (M v - M u) dP = 0
    have hinc_zero : ∀ (u v : Icc (0 : ℝ) I.T), u ≤ v →
        ∀ B : Set Ω, MeasurableSet[𝓕 u] B →
          ∫ ω in B, (M v ω - M u ω) ∂P = 0 := by
      intro u v huv B hB
      let Y : Ω → ℕ := fun ω => X n v ω - X n u ω
      let μ_real : ℝ := ∫ w in (u : ℝ)..(v : ℝ), l w n
      have hμ_eq : μ_real = F v - F u := by
        have ha : IntervalIntegrable (fun w => l w n) volume 0 u :=
          hl_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le I.T_pos.le]; exact u.2))
        have hb : IntervalIntegrable (fun w => l w n) volume u v :=
          hl_int.mono_set (by
            have huv' : (u : ℝ) ≤ (v : ℝ) := huv
            rw [uIcc_of_le huv', uIcc_of_le I.T_pos.le]
            exact fun w hw => ⟨le_trans u.2.1 hw.1, le_trans hw.2 v.2.2⟩)
        linarith [intervalIntegral.integral_add_adjacent_intervals ha hb]
      have hμ_nonneg : 0 ≤ μ_real :=
        intervalIntegral.integral_nonneg huv fun w hw =>
          hX.rate_nonneg w ⟨le_trans u.2.1 hw.1, le_trans hw.2 v.2.2⟩ n
      let r : ℝ≥0 := Real.toNNReal μ_real
      have hr_coe : (r : ℝ) = μ_real := Real.coe_toNNReal μ_real hμ_nonneg
      have hdiff_eq : ∀ ω, M v ω - M u ω = (Y ω : ℝ) - μ_real := by
        intro ω
        have hle : X n u ω ≤ X n v ω := (hX.path n ω).mono u.2 v.2 huv
        have hcast : ((X n v ω - X n u ω : ℕ) : ℝ) = (X n v ω : ℝ) - (X n u ω : ℝ) :=
          Nat.cast_sub hle
        simp only [M, Y, hcast, hμ_eq]
        ring
      have hmeas_Y : Measurable Y :=
        (((hX.adapted n v).mono (𝓕.le v)).measurable).sub
          (((hX.adapted n u).mono (𝓕.le u)).measurable)
      have hlaw : P.map Y = poissonMeasure r := hX.increment_law n u v huv
      have hY_int : Integrable (fun ω => (Y ω : ℝ)) P := by
        have := (poissonMeasure_integrable_and_mean r).1
        rw [← hlaw] at this
        exact this.comp_measurable hmeas_Y
      have hY_mean : ∫ ω, (Y ω : ℝ) ∂P = μ_real := by
        have h1 := (poissonMeasure_integrable_and_mean r).2
        rw [← hlaw, integral_map hmeas_Y.aemeasurable
          (Measurable.of_discrete).aestronglyMeasurable] at h1
        rwa [hr_coe] at h1
      let Z : Ω → ℝ := fun ω => (Y ω : ℝ) - μ_real
      let indB : Ω → ℝ := B.indicator (fun _ => (1 : ℝ))
      have hZ_eq : (fun ω => M v ω - M u ω) = Z := funext hdiff_eq
      have hB_mΩ : MeasurableSet B := 𝓕.le u B hB
      have hZ_indep : IndepFun Z indB P := by
        have hind := hX.increment_indep n u v huv
        rw [IndepFun_iff_Indep]
        have hcomap_Z : MeasurableSpace.comap Z inferInstance ≤ MeasurableSpace.comap Y ⊤ := by
          intro s hs
          rcases hs with ⟨t, _, rfl⟩
          exact ⟨(fun k : ℕ => (k : ℝ) - μ_real) ⁻¹' t, trivial, rfl⟩
        have hcomap_ind : MeasurableSpace.comap indB inferInstance ≤ 𝓕 u := by
          have hind_meas : Measurable[𝓕 u] indB := measurable_const.indicator hB
          exact hind_meas.comap_le
        exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hind hcomap_ind) hcomap_Z
      have hZ_aesm : AEStronglyMeasurable Z P := (hY_int.sub (integrable_const μ_real)).aestronglyMeasurable
      have hind_aesm : AEStronglyMeasurable indB P := (measurable_const.indicator hB_mΩ).aestronglyMeasurable
      rw [hZ_eq, ← integral_indicator hB_mΩ]
      have hmul_eq : B.indicator Z = fun ω => Z ω * indB ω := by
        ext ω; by_cases h : ω ∈ B <;> simp [indB, h]
      rw [hmul_eq, hZ_indep.integral_fun_mul_eq_mul_integral hZ_aesm hind_aesm]
      have hZ_mean : ∫ ω, Z ω ∂P = 0 := by
        simp only [Z]
        rw [integral_sub hY_int (integrable_const μ_real), hY_mean]
        simp
      rw [hZ_mean, zero_mul]
    -- Now prove Martingale Mstop 𝓕 P
    refine ⟨hMstop_adapted, fun i j hij => ?_⟩
    refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le i) (hMstop_int j)
      (fun A _ _ => (hMstop_int i).integrableOn) ?_
      (StronglyMeasurable.aestronglyMeasurable (hMstop_adapted i))).symm
    intro A hA _
    -- Goal: ∫ ω in A, Mstop i ω ∂P = ∫ ω in A, Mstop j ω ∂P
    by_cases heq : i = j
    · subst heq; rfl
    · have hlt : (i : ℝ) < (j : ℝ) := lt_of_le_of_ne hij (fun h => heq (Subtype.ext h))
      let s : ℝ := (i : ℝ)
      let t : ℝ := (j : ℝ)
      have hs_Ico : s ∈ Ico 0 I.T := ⟨i.2.1, lt_of_lt_of_le hlt j.2.2⟩
      have hle_s_meas : MeasurableSet[𝓕 i] {ω | τ ω ≤ s} :=
        measurableSet_stockoutTime_le I.T_pos l 𝓕 X P hX i
      let A1 : Set Ω := A ∩ {ω | τ ω ≤ s}
      let A2 : Set Ω := A ∩ {ω | s < τ ω}
      have hA1_meas : MeasurableSet A1 := 𝓕.le i _ (hA.inter hle_s_meas)
      have hA2_Fi : MeasurableSet[𝓕 i] A2 := by
        have : {ω | s < τ ω} = {ω | τ ω ≤ s}ᶜ := by ext ω; simp [not_le]
        rw [show A2 = A ∩ {ω | τ ω ≤ s}ᶜ by simp [A2, this]]
        exact hA.inter hle_s_meas.compl
      have hA2_meas : MeasurableSet A2 := 𝓕.le i _ hA2_Fi
      have hA_union : A = A1 ∪ A2 := by
        ext ω
        simp only [A1, A2, mem_union, mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun h => (le_or_gt (τ ω) s).imp (fun h1 => ⟨h, h1⟩) (fun h2 => ⟨h, h2⟩),
          fun h => h.elim And.left And.left⟩
      have hA_disj : Disjoint A1 A2 := by
        refine disjoint_left.mpr fun ω h1 h2 =>
          not_lt.mpr (show τ ω ≤ s from h1.2) (show s < τ ω from h2.2)
      rw [hA_union,
        setIntegral_union hA_disj hA2_meas (hMstop_int i).integrableOn (hMstop_int i).integrableOn,
        setIntegral_union hA_disj hA2_meas (hMstop_int j).integrableOn (hMstop_int j).integrableOn]
      have hA1_eq : ∫ ω in A1, Mstop i ω ∂P = ∫ ω in A1, Mstop j ω ∂P := by
        refine setIntegral_congr_fun hA1_meas fun ω hω => ?_
        have hτs : τ ω ≤ s := hω.2
        have hτt : τ ω ≤ t := le_trans hτs hlt.le
        simp [Mstop, s, t, min_eq_right hτs, min_eq_right hτt]
      rw [hA1_eq]
      congr 1
      -- Reduce to ∫ ω in A2, (Mstop j ω - Mstop i ω) ∂P = 0
      suffices hdiff0 : ∫ ω in A2, (Mstop j ω - Mstop i ω) ∂P = 0 by
        have hsub : ∫ ω in A2, (Mstop j ω - Mstop i ω) ∂P =
            (∫ ω in A2, Mstop j ω ∂P) - ∫ ω in A2, Mstop i ω ∂P :=
          integral_sub (hMstop_int j).integrableOn (hMstop_int i).integrableOn
        linarith
      -- Discretize [s, t] into (m + 1) equal subintervals
      let u : ℕ → ℕ → ℝ := fun m r => s + (r : ℝ) / ((m + 1 : ℕ) : ℝ) * (t - s)
      have hu_mem : ∀ m r, r ≤ m + 1 → u m r ∈ Icc 0 I.T := by
        intro m r hr
        have hm1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
        have hfrac_nonneg : 0 ≤ (r : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
        have hfrac_le : (r : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one hm1]; exact_mod_cast hr
        refine ⟨?_, ?_⟩
        · have : 0 ≤ (r : ℝ) / ((m + 1 : ℕ) : ℝ) * (t - s) :=
            mul_nonneg hfrac_nonneg (sub_nonneg.mpr hlt.le)
          linarith [i.2.1]
        · have : (r : ℝ) / ((m + 1 : ℕ) : ℝ) * (t - s) ≤ t - s := by nlinarith
          linarith [j.2.2]
      have hu_strictMono : ∀ m, StrictMono (u m) := by
        intro m r1 r2 hr
        simp only [u]
        have hm1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
        have hts : 0 < t - s := sub_pos.mpr hlt
        gcongr
      let g : ℕ → Ω → ℝ := fun m ω =>
        ∑ r ∈ Finset.range (m + 1),
          ({ω' | u m r < τ ω'}.indicator (fun ω' => M (u m (r + 1)) ω' - M (u m r) ω')) ω
      -- Helper: on A2, g m ω telescopes to M (u m r*) ω - M s ω
      have hg_telescope : ∀ m ω, ω ∈ A2 →
          ∃ r ≤ m, u m r < τ ω ∧ (r = m ∨ τ ω ≤ u m (r + 1)) ∧
            g m ω = M (u m (r + 1)) ω - M s ω := by
        intro m ω hω
        have hτ_gt_s : s < τ ω := hω.2
        -- Find largest r ≤ m with u m r < τ ω
        let S : Finset ℕ := (Finset.range (m + 1)).filter (fun r => u m r < τ ω)
        have h0_mem : 0 ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_range]
          exact ⟨Nat.succ_pos m, by simpa [u] using hτ_gt_s⟩
        let r0 : ℕ := S.max' ⟨0, h0_mem⟩
        have hr0_mem : r0 ∈ S := Finset.max'_mem S ⟨0, h0_mem⟩
        have hr0_le : r0 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hr0_mem).1)
        have hr0_lt : u m r0 < τ ω := (Finset.mem_filter.mp hr0_mem).2
        have hr0_max : r0 = m ∨ τ ω ≤ u m (r0 + 1) := by
          by_cases hrm : r0 = m
          · exact Or.inl hrm
          · refine Or.inr ?_
            by_contra hnot
            push Not at hnot
            have hmem1 : r0 + 1 ∈ S := by
              simp only [S, Finset.mem_filter, Finset.mem_range]
              exact ⟨by omega, hnot⟩
            have hle1 : r0 + 1 ≤ r0 := Finset.le_max' S (r0 + 1) hmem1
            omega
        have hiff : ∀ r ∈ Finset.range (m + 1), u m r < τ ω ↔ r ∈ Finset.range (r0 + 1) := by
          intro r hr
          constructor
          · intro hlt_r
            have hmem_r : r ∈ S := Finset.mem_filter.mpr ⟨hr, hlt_r⟩
            have hle_r : r ≤ r0 := Finset.le_max' S r hmem_r
            exact Finset.mem_range.mpr (by omega)
          · intro hr_lt
            have hle_r : r ≤ r0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_lt)
            exact lt_of_le_of_lt ((hu_strictMono m).monotone hle_r) hr0_lt
        refine ⟨r0, hr0_le, hr0_lt, hr0_max, ?_⟩
        have hsum_eq : g m ω =
            ∑ r ∈ Finset.range (r0 + 1), (M (u m (r + 1)) ω - M (u m r) ω) := by
          simp only [g, Set.indicator_apply, mem_ofPred_eq]
          rw [← Finset.sum_filter (p := fun r => u m r < τ ω)]
          have hfilter_eq : (Finset.range (m + 1)).filter (fun r => u m r < τ ω) =
              Finset.range (r0 + 1) := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_range]
            constructor
            · intro ⟨hr, hlt_r⟩
              exact Finset.mem_range.mp ((hiff r (Finset.mem_range.mpr hr)).mp hlt_r)
            · intro hr
              have hr' : r < m + 1 := by omega
              exact ⟨hr', (hiff r (Finset.mem_range.mpr hr')).mpr (Finset.mem_range.mpr hr)⟩
          rw [hfilter_eq]
        rw [hsum_eq, Finset.sum_range_sub (fun r => M (u m r) ω) (r0 + 1)]
        have hu0 : u m 0 = s := by simp [u]
        rw [hu0]
      -- Each g m has integral 0 over A2
      have hg_int_zero : ∀ m, ∫ ω in A2, g m ω ∂P = 0 := by
        intro m
        have hterm_int : ∀ r ∈ Finset.range (m + 1),
            IntegrableOn (fun ω =>
              ({ω' | u m r < τ ω'}.indicator (fun ω' => M (u m (r + 1)) ω' - M (u m r) ω')) ω)
              A2 P := by
          intro r hr
          have hr_lt : r < m + 1 := Finset.mem_range.mp hr
          let ur : Icc (0 : ℝ) I.T := ⟨u m r, hu_mem m r (by omega)⟩
          let ur1 : Icc (0 : ℝ) I.T := ⟨u m (r + 1), hu_mem m (r + 1) (by omega)⟩
          have hmeas_set : MeasurableSet {ω' | u m r < τ ω'} :=
            hτ_meas measurableSet_Ioi
          have hmeas_M : ∀ (w : Icc (0 : ℝ) I.T), Measurable (fun ω => M w ω) := fun w =>
            (continuous_of_discreteTopology.measurable.comp
              ((hX.adapted n w).mono (𝓕.le w)).measurable).sub measurable_const
          have hint_diff : Integrable (fun ω => M ur1 ω - M ur ω) P := by
            refine Integrable.mono' ((hXT_int.add (integrable_const (F I.T))).const_mul 2)
              ((hmeas_M ur1).sub (hmeas_M ur)).aestronglyMeasurable
              (Filter.Eventually.of_forall fun ω => ?_)
            have b1 := hM_bound ur1 ur1.2 ω
            have b2 := hM_bound ur ur.2 ω
            have htri := norm_sub_le (M ur1 ω) (M ur ω)
            change ‖M ur1 ω - M ur ω‖ ≤ 2 * ((X n I.T ω : ℝ) + F I.T)
            linarith
          exact (hint_diff.indicator hmeas_set).integrableOn
        have hsum_int : ∫ ω in A2, g m ω ∂P =
            ∑ r ∈ Finset.range (m + 1),
              ∫ ω in A2, ({ω' | u m r < τ ω'}.indicator
                (fun ω' => M (u m (r + 1)) ω' - M (u m r) ω')) ω ∂P :=
          integral_finsetSum _ hterm_int
        rw [hsum_int]
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr_lt : r < m + 1 := Finset.mem_range.mp hr
        let ur : Icc (0 : ℝ) I.T := ⟨u m r, hu_mem m r (by omega)⟩
        let ur1 : Icc (0 : ℝ) I.T := ⟨u m (r + 1), hu_mem m (r + 1) (by omega)⟩
        have hle_ur : ur ≤ ur1 := Subtype.mk_le_mk.mpr ((hu_strictMono m) (Nat.lt_succ_self r)).le
        have hi_le_ur : i ≤ ur := by
          refine Subtype.mk_le_mk.mpr ?_
          have : u m 0 ≤ u m r := (hu_strictMono m).monotone (Nat.zero_le r)
          simpa [u, s, ur] using this
        have hgt_ur_meas : MeasurableSet[𝓕 ur] {ω' | u m r < τ ω'} := by
          have : {ω' | u m r < τ ω'} = {ω' | τ ω' ≤ (ur : ℝ)}ᶜ := by
            ext ω'; simp [ur, not_le]
          rw [this]
          exact (measurableSet_stockoutTime_le I.T_pos l 𝓕 X P hX ur).compl
        have hgt_ur_mΩ : MeasurableSet {ω' | u m r < τ ω'} := 𝓕.le ur _ hgt_ur_meas
        rw [setIntegral_indicator hgt_ur_mΩ]
        exact hinc_zero ur ur1 hle_ur (A2 ∩ {ω' | u m r < τ ω'})
          ((𝓕.mono hi_le_ur _ hA2_Fi).inter hgt_ur_meas)
      -- Dominated convergence on P.restrict A2
      have hmeas_g : ∀ m, AEStronglyMeasurable (g m) (P.restrict A2) := by
        intro m
        have hg_eq : g m = ∑ r ∈ Finset.range (m + 1),
            {ω' | u m r < τ ω'}.indicator (fun ω' => M (u m (r + 1)) ω' - M (u m r) ω') := by
          ext ω; simp [g]
        rw [hg_eq]
        refine Finset.aestronglyMeasurable_sum _ fun r hr => ?_
        have hr_lt : r < m + 1 := Finset.mem_range.mp hr
        let ur : Icc (0 : ℝ) I.T := ⟨u m r, hu_mem m r (by omega)⟩
        let ur1 : Icc (0 : ℝ) I.T := ⟨u m (r + 1), hu_mem m (r + 1) (by omega)⟩
        have hmeas_M : ∀ (w : Icc (0 : ℝ) I.T), Measurable (fun ω => M w ω) := fun w =>
          (continuous_of_discreteTopology.measurable.comp
            ((hX.adapted n w).mono (𝓕.le w)).measurable).sub measurable_const
        exact (((hmeas_M ur1).sub (hmeas_M ur)).indicator (hτ_meas measurableSet_Ioi)).aestronglyMeasurable
      have hdom_int : Integrable (fun ω => 2 * ((X n I.T ω : ℝ) + F I.T)) (P.restrict A2) :=
        ((hXT_int.add (integrable_const (F I.T))).const_mul 2).integrableOn
      have hbound_g : ∀ m, ∀ᵐ ω ∂(P.restrict A2), ‖g m ω‖ ≤ 2 * ((X n I.T ω : ℝ) + F I.T) := by
        intro m
        refine (ae_restrict_mem hA2_meas).mono fun ω hω => ?_
        obtain ⟨r, hr_le, _, _, htel⟩ := hg_telescope m ω hω
        rw [htel]
        have b1 := hM_bound (u m (r + 1)) (hu_mem m (r + 1) (by omega)) ω
        have b2 := hM_bound s i.2 ω
        have htri := norm_sub_le (M (u m (r + 1)) ω) (M s ω)
        linarith
      have hlim_g : ∀ᵐ ω ∂(P.restrict A2),
          Filter.Tendsto (fun m => g m ω) Filter.atTop (nhds (Mstop j ω - Mstop i ω)) := by
        refine (ae_restrict_mem hA2_meas).mono fun ω hω => ?_
        have hτ_gt_s : s < τ ω := hω.2
        have hMi : Mstop i ω = M s ω := by simp [Mstop, s, min_eq_left hτ_gt_s.le]
        rw [hMi]
        by_cases ht_le : t ≤ τ ω
        · have hMj : Mstop j ω = M t ω := by simp [Mstop, t, min_eq_left ht_le]
          rw [hMj]
          have hconst : ∀ m, g m ω = M t ω - M s ω := by
            intro m
            obtain ⟨r, hr_le, _, hr_max, htel⟩ := hg_telescope m ω hω
            have hrm : r = m := by
              rcases hr_max with h | hle
              · exact h
              · by_contra hne
                have hr_lt : r + 1 < m + 1 := by omega
                have hlt_t : u m (r + 1) < u m (m + 1) := hu_strictMono m hr_lt
                have hum : u m (m + 1) = t := by
                  simp only [u]
                  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                  rw [div_self hm1, one_mul]; ring
                linarith
            have hum : u m (m + 1) = t := by
              simp only [u]
              have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              rw [div_self hm1, one_mul]; ring
            rw [htel, hrm, hum]
          simp_rw [hconst]
          exact tendsto_const_nhds
        · push Not at ht_le
          have hMj : Mstop j ω = M (τ ω) ω := by simp [Mstop, t, min_eq_right ht_le.le]
          rw [hMj]
          have hτ_Ico : τ ω ∈ Ico 0 I.T := ⟨(hτ_mem ω).1, lt_of_lt_of_le ht_le j.2.2⟩
          -- Right-continuity of M · ω at τ ω
          have hX_cont : ContinuousWithinAt (fun v => (X n v ω : ℝ)) (Ici (τ ω)) (τ ω) :=
            continuous_of_discreteTopology.continuousAt.comp_continuousWithinAt
              ((hX.path n ω).rightCont (τ ω) hτ_Ico)
          have hF_c : ContinuousWithinAt F (Ici (τ ω)) (τ ω) := by
            have hc := hF_cont (τ ω) (hτ_mem ω)
            refine hc.mono_of_mem_nhdsWithin ?_
            have hsub : Ico (τ ω) I.T ⊆ Icc 0 I.T := fun v hv => ⟨le_trans (hτ_mem ω).1 hv.1, hv.2.le⟩
            exact Filter.mem_of_superset (Ico_mem_nhdsGE hτ_Ico.2) hsub
          have hM_cont : ContinuousWithinAt (fun v => M v ω - M s ω) (Ici (τ ω)) (τ ω) :=
            (hX_cont.sub hF_c).sub continuousWithinAt_const
          -- Choose sequence v m = u m (r_m + 1) converging to τ ω in nhdsWithin (τ ω) (Ici (τ ω))
          have hchoose : ∀ m, ∃ v, g m ω = M v ω - M s ω ∧
              τ ω ≤ v ∧ v < τ ω + (t - s) / ((m + 1 : ℕ) : ℝ) := by
            intro m
            obtain ⟨r, hr_le, hr_lt, hr_max, htel⟩ := hg_telescope m ω hω
            have hτ_le_v : τ ω ≤ u m (r + 1) := by
              rcases hr_max with hrm | hle
              · rw [hrm]
                have hum : u m (m + 1) = t := by
                  simp only [u]
                  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                  rw [div_self hm1, one_mul]; ring
                rw [hum]; exact ht_le.le
              · exact hle
            have hstep : u m (r + 1) - u m r = (t - s) / ((m + 1 : ℕ) : ℝ) := by
              simp only [u]; push_cast; ring
            exact ⟨u m (r + 1), htel, hτ_le_v, by linarith⟩
          choose v hv_eq hv_ge hv_lt using hchoose
          simp_rw [hv_eq]
          refine hM_cont.tendsto.comp ?_
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Filter.Eventually.of_forall hv_ge⟩
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (show Filter.Tendsto (fun m : ℕ => τ ω + (t - s) / ((m + 1 : ℕ) : ℝ))
              Filter.atTop (nhds (τ ω)) by
              have h0 : Filter.Tendsto (fun m : ℕ => (t - s) / ((m + 1 : ℕ) : ℝ))
                  Filter.atTop (nhds 0) :=
                tendsto_const_nhds.div_atTop
                  (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
              simpa using tendsto_const_nhds.add h0)
            hv_ge (fun m => (hv_lt m).le)
      have htend_int := tendsto_integral_of_dominated_convergence
        (fun ω => 2 * ((X n I.T ω : ℝ) + F I.T)) hmeas_g hdom_int hbound_g hlim_g
      simp_rw [hg_int_zero] at htend_int
      exact tendsto_nhds_unique htend_int tendsto_const_nhds
  · -- 8. capacity
    filter_upwards [hunit_all] with ω hunit
    have hX_le_stock : ∀ n : Fin N, X n (min I.T (τ ω)) ω ≤ fluidStock I.T l n := by
      intro n
      rw [min_eq_right (hτ_mem ω).2]
      by_contra hgt
      push Not at hgt
      by_cases hτ0 : τ ω = 0
      · rw [hτ0, (hX.path n ω).zero] at hgt
        omega
      · have hτ_pos : 0 < τ ω := lt_of_le_of_ne (hτ_mem ω).1 (Ne.symm hτ0)
        obtain ⟨s, hs, hle⟩ := hunit n (τ ω) ⟨hτ_pos, (hτ_mem ω).2⟩
        have hle' : X n (τ ω) ω ≤ X n s ω + 1 := hle
        have hstock_le : fluidStock I.T l n ≤ X n s ω := by omega
        have hs_Ico : s ∈ Ico 0 I.T := ⟨hs.1, lt_of_lt_of_le hs.2 (hτ_mem ω).2⟩
        have hτ_le_s : τ ω ≤ s :=
          (stockoutTime_le_iff I.T_pos l X hX.path ω hs_Ico).mpr ⟨n, hstock_le⟩
        linarith [hs.2]
    intro m
    calc ∑ n, I.a m n * ((mtsPolicy I.T l 𝓕 X).X n I.T ω : ℝ)
        ≤ ∑ n, I.a m n * (fluidStock I.T l n : ℝ) := by
          refine Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ (I.a_nonneg m n)
          exact Nat.cast_le.mpr (hX_le_stock n)
      _ ≤ ∑ n, I.a m n * ∫ t in (0 : ℝ)..I.T, l t n := by
          refine Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ (I.a_nonneg m n)
          exact Nat.floor_le (intervalIntegral.integral_nonneg I.T_pos.le fun t ht =>
            hX.rate_nonneg t ht n)
      _ ≤ (I.b m : ℝ) := hl.capacity m
  · -- 9. revenue_integrable
    let μT : Measure ℝ := volume.restrict (Ioc 0 I.T)
    have hrev_eq : (fun p : ℝ × Ω => I.revRate p.1 ((mtsPolicy I.T l 𝓕 X).lam p.1 p.2)) =
        {p : ℝ × Ω | p.1 ≤ τ p.2}.indicator (fun p : ℝ × Ω => I.revRate p.1 (l p.1)) := by
      ext ⟨t, ω⟩
      change I.revRate t (if t ≤ τ ω then l t else 0) = _
      by_cases h : t ≤ τ ω <;> simp [h, revRate_zero]
    rw [hrev_eq]
    have hS_meas : MeasurableSet {p : ℝ × Ω | p.1 ≤ τ p.2} := by
      have : {p : ℝ × Ω | p.1 ≤ τ p.2} = (fun p : ℝ × Ω => τ p.2 - p.1) ⁻¹' Ici 0 := by
        ext p; simp [sub_nonneg]
      rw [this]
      exact ((hτ_meas.comp measurable_snd).sub measurable_fst) measurableSet_Ici
    have hrev_int_T : Integrable (fun t => I.revRate t (l t)) μT :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le I.T_pos.le).mp hl.rev_integrable
    have hprod_int : Integrable (fun p : ℝ × Ω => I.revRate p.1 (l p.1)) (μT.prod P) :=
      hrev_int_T.comp_fst P
    exact hprod_int.indicator hS_meas

/-! ### Main Theorem 1 -/

theorem solution {M N : ℕ} (I : Instance M N) (l : ℝ → Fin N → ℝ) (hl : IsDetOptimal I l)
    (lo : Fin N → ℝ) (hlo : ∀ n, 0 < lo n)
    (hlol : ∀ n, ∀ t ∈ Icc 0 I.T, lo n ≤ l t n)
    (rBar : ℝ) (hrBar : 0 < rBar)
    (hrl : ∀ t ∈ Icc 0 I.T, I.revRate t (l t) ≤ rBar)
    {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : ℕ → Filtration (Icc (0 : ℝ) I.T) mΩ) (X : ℕ → Fin N → ℝ → Ω → ℕ)
    (hX : ∀ k, 1 ≤ k → IsPoissonDemand I.T (scaledRate k l) (𝓕 k) (X k) P) :
    (∀ k, 1 ≤ k → IsAdmissible (I.scale k) P (mtsPolicy I.T (scaledRate k l) (𝓕 k) (X k))) ∧
    (∀ k, 1 ≤ k →
      optimalRevenue (I.scale k) - mtsRevenue (I.scale k) (scaledRate k l) P (𝓕 k) (X k) ≤
        (rBar * ∑ n, Real.sqrt (Real.pi * ∫ t in (0 : ℝ)..I.T, l t n) / (Real.sqrt 2 * lo n)) *
          Real.sqrt k + ∑ n, rBar / lo n) ∧
    (fun k : ℕ =>
      optimalRevenue (I.scale k) - mtsRevenue (I.scale k) (scaledRate k l) P (𝓕 k) (X k))
      =O[Filter.atTop] (fun k : ℕ => Real.sqrt k) := by
  have hpart1 : ∀ k, 1 ≤ k →
      IsAdmissible (I.scale k) P (mtsPolicy I.T (scaledRate k l) (𝓕 k) (X k)) := by
    intro k hk
    have hopt_k := scale_isDetOptimal I l hl hk
    exact mtsPolicy_isAdmissible (I.scale k) (scaledRate k l) hopt_k.feasible P (𝓕 k) (X k) (hX k hk)
  have hpart2 : ∀ k, 1 ≤ k →
      optimalRevenue (I.scale k) - mtsRevenue (I.scale k) (scaledRate k l) P (𝓕 k) (X k) ≤
        (rBar * ∑ n, Real.sqrt (Real.pi * ∫ t in (0 : ℝ)..I.T, l t n) / (Real.sqrt 2 * lo n)) *
          Real.sqrt k + ∑ n, rBar / lo n := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hopt_k := scale_isDetOptimal I l hl hk
    let lo_k : Fin N → ℝ := fun n => (k : ℝ) * lo n
    have hlo_k : ∀ n, 0 < lo_k n := fun n => mul_pos hk_pos (hlo n)
    have hlol_k : ∀ n, ∀ t ∈ Icc 0 (I.scale k).T, lo_k n ≤ scaledRate k l t n := fun n t ht =>
      mul_le_mul_of_nonneg_left (hlol n t ht) hk_pos.le
    let rBar_k : ℝ := (k : ℝ) * rBar
    have hrBar_k : 0 < rBar_k := mul_pos hk_pos hrBar
    have hrl_k : ∀ t ∈ Icc 0 (I.scale k).T, (I.scale k).revRate t (scaledRate k l t) ≤ rBar_k := by
      intro t ht
      change (I.scale k).revRate t ((k : ℝ) • l t) ≤ rBar_k
      rw [scale_revRate_smul I hk t (l t)]
      exact mul_le_mul_of_nonneg_left (hrl t ht) hk_pos.le
    have hib := StateIndepNRM.instance_bound (I.scale k) (scaledRate k l) hopt_k
      lo_k hlo_k hlol_k rBar_k hrBar_k hrl_k P (𝓕 k) (X k) (hX k hk)
    refine le_trans hib ?_
    rw [Finset.mul_sum]
    have hterm1 :
        ∑ n, rBar_k * (Real.sqrt (Real.pi * fluidStock I.T (scaledRate k l) n) /
          (Real.sqrt 2 * lo_k n)) ≤
          (rBar * ∑ n, Real.sqrt (Real.pi * ∫ t in (0 : ℝ)..I.T, l t n) / (Real.sqrt 2 * lo n)) *
            Real.sqrt k := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun n _ => ?_
      have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..I.T, l t n :=
        intervalIntegral.integral_nonneg I.T_pos.le fun t ht => (hlo n).le.trans (hlol n t ht)
      have hstock_le : (fluidStock I.T (scaledRate k l) n : ℝ) ≤
          (k : ℝ) * ∫ t in (0 : ℝ)..I.T, l t n := by
        have heq : ∫ t in (0 : ℝ)..I.T, scaledRate k l t n =
            (k : ℝ) * ∫ t in (0 : ℝ)..I.T, l t n := by
          change ∫ t in (0 : ℝ)..I.T, (k : ℝ) * l t n = _
          rw [intervalIntegral.integral_const_mul]
        unfold fluidStock
        rw [heq]
        exact Nat.floor_le (mul_nonneg hk_pos.le hint_nonneg)
      have hsqrt_le : Real.sqrt (Real.pi * fluidStock I.T (scaledRate k l) n) ≤
          Real.sqrt (Real.pi * ∫ t in (0 : ℝ)..I.T, l t n) * Real.sqrt k := by
        calc Real.sqrt (Real.pi * fluidStock I.T (scaledRate k l) n)
            ≤ Real.sqrt (Real.pi * ((k : ℝ) * ∫ t in (0 : ℝ)..I.T, l t n)) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hstock_le Real.pi_pos.le)
          _ = Real.sqrt ((Real.pi * ∫ t in (0 : ℝ)..I.T, l t n) * (k : ℝ)) := by ring_nf
          _ = Real.sqrt (Real.pi * ∫ t in (0 : ℝ)..I.T, l t n) * Real.sqrt k :=
              Real.sqrt_mul (mul_nonneg Real.pi_pos.le hint_nonneg) _
      have hlo_pos : 0 < lo n := hlo n
      have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hcancel : rBar_k * (Real.sqrt (Real.pi * fluidStock I.T (scaledRate k l) n) /
          (Real.sqrt 2 * lo_k n)) =
          rBar * (Real.sqrt (Real.pi * fluidStock I.T (scaledRate k l) n) /
            (Real.sqrt 2 * lo n)) := by
        simp only [rBar_k, lo_k]
        field_simp
      rw [hcancel]
      have hmul := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hsqrt_le (mul_pos hsqrt2_pos hlo_pos).le) hrBar.le
      calc rBar * (Real.sqrt (Real.pi * fluidStock I.T (scaledRate k l) n) /
            (Real.sqrt 2 * lo n))
          ≤ rBar * (Real.sqrt (Real.pi * ∫ t in (0 : ℝ)..I.T, l t n) * Real.sqrt k /
              (Real.sqrt 2 * lo n)) := hmul
        _ = rBar * (Real.sqrt (Real.pi * ∫ t in (0 : ℝ)..I.T, l t n) /
              (Real.sqrt 2 * lo n)) * Real.sqrt k := by ring
    have hterm2 : ∑ n, rBar_k * (1 / lo_k n) = ∑ n, rBar / lo n := by
      refine Finset.sum_congr rfl fun n _ => ?_
      have hlo_pos : 0 < lo n := hlo n
      simp only [rBar_k, lo_k]
      field_simp
    have hsplit : ∑ n, rBar_k *
        (Real.sqrt (Real.pi * fluidStock I.T (scaledRate k l) n) / (Real.sqrt 2 * lo_k n) +
          1 / lo_k n) =
        (∑ n, rBar_k * (Real.sqrt (Real.pi * fluidStock I.T (scaledRate k l) n) /
          (Real.sqrt 2 * lo_k n))) + ∑ n, rBar_k * (1 / lo_k n) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => mul_add _ _ _
    change ∑ n, rBar_k *
        (Real.sqrt (Real.pi * fluidStock I.T (scaledRate k l) n) / (Real.sqrt 2 * lo_k n) +
          1 / lo_k n) ≤ _
    linarith [hsplit, hterm1, hterm2]
  have hpart3 :
      (fun k : ℕ =>
        optimalRevenue (I.scale k) - mtsRevenue (I.scale k) (scaledRate k l) P (𝓕 k) (X k))
      =O[Filter.atTop] (fun k : ℕ => Real.sqrt k) := by
    let C1 : ℝ := rBar * ∑ n, Real.sqrt (Real.pi * ∫ t in (0 : ℝ)..I.T, l t n) / (Real.sqrt 2 * lo n)
    let C2 : ℝ := ∑ n, rBar / lo n
    have hC2_nonneg : 0 ≤ C2 := Finset.sum_nonneg fun n _ => div_nonneg hrBar.le (hlo n).le
    rw [Asymptotics.isBigO_iff]
    refine ⟨C1 + C2, Filter.eventually_atTop.mpr ⟨1, fun k hk => ?_⟩⟩
    have hopt_k := scale_isDetOptimal I l hl hk
    have hbdd : BddAbove (valueSet (I.scale k)) := (StateIndepNRM.eq_1 (I.scale k) (scaledRate k l) hopt_k).2.1
    have hmem : mtsRevenue (I.scale k) (scaledRate k l) P (𝓕 k) (X k) ∈ valueSet (I.scale k) :=
      ⟨Ω, mΩ, P, inferInstance, mtsPolicy I.T (scaledRate k l) (𝓕 k) (X k), hpart1 k hk, rfl⟩
    have hnonneg : 0 ≤ optimalRevenue (I.scale k) -
        mtsRevenue (I.scale k) (scaledRate k l) P (𝓕 k) (X k) :=
      sub_nonneg.mpr (le_csSup hbdd hmem)
    have hub := hpart2 k hk
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt k := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg k)]
      exact_mod_cast hk
    rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith
  exact ⟨hpart1, hpart2, hpart3⟩
