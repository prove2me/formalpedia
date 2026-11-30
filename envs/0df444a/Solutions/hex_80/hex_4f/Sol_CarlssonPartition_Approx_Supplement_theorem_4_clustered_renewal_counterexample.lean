-- Prove2me | solution 1 for CarlssonPartition.Approx.Supplement.theorem_4_clustered_renewal_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:49:08.951767+00:00
-- url     : https://prove2.me/submissions/3883724f-d1b4-4b58-ae8c-decf791fa61f

import Mathlib
import Definitions.hex_6e.hex_9f.Def_CarlssonPartition_Approx_Supplement_LightTraffic
set_option maxHeartbeats 0

noncomputable section

open CarlssonPartition
open CarlssonPartition.Approx
open CarlssonPartition.Approx.Supplement

open MeasureTheory Filter
open scoped ENNReal

/-- Theorem 4's full renewal-domain claim fails without a condition controlling the
arrival-law family as λ→0. The counterexample keeps ordinary homogeneous unit service,
positive speed, two vehicles, capacity one and a nondegenerate compact planar region.
Both districts have demand probability one half, avoiding empty or null districts.
The lower bound applies even to physically valid anticipative dedicated executions;
the upper witness must be an actual causal, stationary flexible routing realization.
Neither performance bound is a premise. -/
theorem solution
    (M : Model) (hStanding : M.Standing)
    (hm : M.spatial.m = 2) (hv : M.spatial.v = 1) (hq : M.spatial.q = 1)
    (hs : M.spatial.sbar = 1)
    (hsmall : M.spatial.R ⊆ Metric.closedBall M.spatial.x0 (1 / 100 : ℝ))
    (hservice : ∀ x ∈ M.spatial.R, M.service.law x = Measure.dirac (1 : ℝ)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (A : M.InputFamily Ω)
      (Rs : Fin M.spatial.m → Set CarlssonPartition.Equitable.Plane),
      M.spatial.IsPartition Rs ∧
      (∀ i, M.spatial.pr (Rs i) = (1 / 2 : ℝ)) ∧
      (∀ lam : LightRate, (A.atLight lam).renewal.gapLaw = clusteredGapLaw lam.val) ∧
      ∀ᶠ lam : LightRate in lightTraffic,
        (∃ π : PolicyRealization (A.atLight lam).renewal ℝ M.spatial.m,
          π.Admissible M.spatial.x0 M.spatial.v M.spatial.q ∧
          π.cost ≤ (6 / 5 : ℝ≥0∞)) ∧
        (∀ E : Execution (A.atLight lam).renewal M.spatial.m,
          E.Valid M.spatial.x0 M.spatial.v M.spatial.q →
          E.StationaryCosts → E.DedicatedTo Rs →
          (5 / 4 : ℝ≥0∞) ≤ E.meanDelivery) := by
            set_option maxHeartbeats 10000000 in
              set_option synthInstance.maxHeartbeats 1000000 in
                exact (by
                  classical
                  have hsp : M.spatial.Standing := hStanding.1
                  have hR : MeasurableSet M.spatial.R := hsp.1.measurableSet
                  have hfint : IntegrableOn M.spatial.f M.spatial.R := by
                    by_contra hn
                    have hz := integral_undef hn
                    rw [hsp.2.2.2.2.2.1] at hz
                    norm_num at hz
                  have hfpos : 0 ≤ᵐ[volume.restrict M.spatial.R] M.spatial.f := by
                    filter_upwards [ae_restrict_mem hR] with x hx
                    exact hsp.2.2.2.1 x hx
                  have hlocprob : IsProbabilityMeasure (locationLaw M.spatial) := by
                    constructor
                    rw [locationLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
                    rw [← ofReal_integral_eq_lintegral_ofReal hfint hfpos, hsp.2.2.2.2.2.1]
                    norm_num
                  letI := hlocprob
                  haveI : NullSingletonClass (locationLaw M.spatial) := by
                    dsimp [locationLaw]
                    infer_instance
                  have hmass : ∀ D : Set CarlssonPartition.Equitable.Plane, MeasurableSet D →
                      D ⊆ M.spatial.R → locationLaw M.spatial D = ENNReal.ofReal (M.spatial.pr D) := by
                    intro D hD hsub
                    rw [locationLaw, withDensity_apply _ hD, Measure.restrict_restrict hD,
                      Set.inter_eq_left.mpr hsub]
                    exact (ofReal_integral_eq_lintegral_ofReal (hfint.mono_set hsub)
                      (ae_restrict_of_forall_mem hD (fun x hx => hsp.2.2.2.1 x (hsub hx)))).symm
                  have hsplit : ∃ D : Set CarlssonPartition.Equitable.Plane,
                      MeasurableSet D ∧ D ⊆ M.spatial.R ∧ locationLaw M.spatial D = 1 / 2 := by
                    obtain ⟨e, he⟩ := exists_measurableEmbedding_real CarlssonPartition.Equitable.Plane
                    let ν := Measure.map e (locationLaw M.spatial)
                    haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map he.measurable.aemeasurable
                    haveI : NullSingletonClass ν := by
                      constructor
                      intro x
                      rw [show ν = Measure.map e (locationLaw M.spatial) from rfl,
                        Measure.map_apply he.measurable (measurableSet_singleton x)]
                      apply Set.Subsingleton.measure_zero
                      intro a ha b hb
                      apply he.injective
                      exact (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm
                    have hc : Continuous (ProbabilityTheory.cdf ν) := by
                      rw [continuous_iff_continuousAt]
                      intro x
                      rw [(ProbabilityTheory.monotone_cdf ν).continuousAt_iff_leftLim_eq_rightLim,
                        (ProbabilityTheory.cdf ν).rightLim_eq]
                      have hz := (ProbabilityTheory.cdf ν).measure_singleton x
                      rw [ProbabilityTheory.measure_cdf, measure_singleton] at hz
                      have hle := ENNReal.ofReal_eq_zero.mp hz.symm
                      have hge := (ProbabilityTheory.monotone_cdf ν).leftLim_le (le_refl x)
                      linarith
                    obtain ⟨a, ha⟩ := ((ProbabilityTheory.tendsto_cdf_atBot ν).eventually
                      (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).exists
                    obtain ⟨b, hb⟩ := ((ProbabilityTheory.tendsto_cdf_atTop ν).eventually
                      (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))).exists
                    obtain ⟨c, hc⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨a, ha.le⟩ ⟨b, hb.le⟩
                    refine ⟨M.spatial.R ∩ e ⁻¹' Set.Iic c, hR.inter (he.measurable measurableSet_Iic),
                      Set.inter_subset_left, ?_⟩
                    have hfull : ∀ᵐ x ∂locationLaw M.spatial, x ∈ M.spatial.R := by
                      apply (withDensity_absolutelyContinuous _ _).ae_le
                      exact ae_restrict_mem hR
                    calc
                      locationLaw M.spatial (M.spatial.R ∩ e ⁻¹' Set.Iic c) =
                          locationLaw M.spatial (e ⁻¹' Set.Iic c) := by
                        apply measure_congr
                        filter_upwards [hfull] with x hx
                        apply propext
                        change (x ∈ M.spatial.R ∧ e x ≤ c) ↔ e x ≤ c
                        exact and_iff_right hx
                      _ = ν (Set.Iic c) := (Measure.map_apply he.measurable measurableSet_Iic).symm
                      _ = ENNReal.ofReal (ProbabilityTheory.cdf ν c) := (ProbabilityTheory.ofReal_cdf ν c).symm
                      _ = 1 / 2 := by rw [hc]; norm_num [ENNReal.ofReal_div_of_pos]
                  obtain ⟨D, hD, hDR, hDm⟩ := hsplit
                  have hRm : locationLaw M.spatial M.spatial.R = 1 := by
                    rw [hmass _ hR (Set.Subset.refl _), CarlssonPartition.Approx.Instance.pr,
                      hsp.2.2.2.2.2.1]
                    norm_num
                  have hDc : locationLaw M.spatial (M.spatial.R \ D) = 1 / 2 := by
                    rw [measure_sdiff hDR hD.nullMeasurableSet (by simp), hRm, hDm]
                    norm_num
                  let Rs : Fin M.spatial.m → Set CarlssonPartition.Equitable.Plane :=
                    fun i => if i.val = 0 then D else M.spatial.R \ D
                  have hRsmeas : ∀ i, MeasurableSet (Rs i) := by
                    intro i
                    dsimp [Rs]
                    split_ifs
                    · exact hD
                    · exact hR.diff hD
                  have hRssub : ∀ i, Rs i ⊆ M.spatial.R := by
                    intro i
                    dsimp [Rs]
                    split_ifs
                    · exact hDR
                    · exact Set.diff_subset
                  have hRsp : M.spatial.IsPartition Rs := by
                    refine ⟨fun i => (hRsmeas i).nullMeasurableSet, ?_, ?_⟩
                    · intro i j hij
                      have hi := i.isLt
                      have hj := j.isLt
                      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
                      dsimp [Rs]
                      split_ifs with hi0 hj0 hj0
                      · omega
                      · exact (Set.disjoint_sdiff_right).aedisjoint
                      · exact (Set.disjoint_sdiff_left).aedisjoint
                      · omega
                    · apply Set.Subset.antisymm
                      · exact Set.iUnion_subset fun i => hRssub i
                      · intro x hx
                        by_cases hxD : x ∈ D
                        · apply Set.mem_iUnion.mpr
                          refine ⟨⟨0, by omega⟩, ?_⟩
                          simpa [Rs] using hxD
                        · apply Set.mem_iUnion.mpr
                          refine ⟨⟨1, by omega⟩, ?_⟩
                          simpa [Rs] using And.intro hx hxD
                  have hRshalf : ∀ i, M.spatial.pr (Rs i) = 1 / 2 := by
                    intro i
                    have hmi : locationLaw M.spatial (Rs i) = 1 / 2 := by
                      dsimp [Rs]
                      split_ifs
                      · exact hDm
                      · exact hDc
                    have hnonneg : 0 ≤ M.spatial.pr (Rs i) := by
                      exact integral_nonneg_of_ae
                        (ae_restrict_of_forall_mem (hRsmeas i) (fun x hx => hsp.2.2.2.1 x (hRssub i hx)))
                    rw [hmass _ (hRsmeas i) (hRssub i)] at hmi
                    have heq := congrArg ENNReal.toReal hmi
                    simpa [ENNReal.toReal_ofReal hnonneg] using heq
                  have hgap : ∀ lam : ℝ, 0 < lam →
                      IsProbabilityMeasure (clusteredGapLaw lam) ∧
                      clusteredGapLaw lam (Set.Ioi 0) = 1 ∧
                      Integrable (fun x : ℝ => x) (clusteredGapLaw lam) ∧
                      (∫ x : ℝ, x ∂clusteredGapLaw lam) = lam⁻¹ := by
                    intro lam hlam
                    by_cases hl : lam < 1
                    · have hb : 0 < 2 / lam - 1 / 4 := by
                        have hh : (2 : ℝ) < 2 / lam := (lt_div_iff₀ hlam).mpr (by linarith)
                        linarith
                      have hia : Integrable (fun x : ℝ => x)
                          ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 / 4 : ℝ)) :=
                        (integrable_dirac (by simp)).smul_measure (by norm_num)
                      have hib : Integrable (fun x : ℝ => x)
                          ((1 / 2 : ℝ≥0∞) • Measure.dirac (2 / lam - 1 / 4)) :=
                        (integrable_dirac (by simp)).smul_measure (by norm_num)
                      rw [clusteredGapLaw, if_pos hl]
                      refine ⟨⟨?_⟩, ?_, hia.add_measure hib, ?_⟩
                      · simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
                        norm_num only [one_div]
                        exact ENNReal.inv_two_add_inv_two
                      · simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply',
                          measurableSet_Ioi, Set.mem_Ioi, hb, show (0 : ℝ) < 1 / 4 by norm_num,
                          Set.indicator_of_mem, smul_eq_mul, mul_one]
                        norm_num only [one_div, smul_eq_mul, Pi.one_apply, mul_one]
                        exact ENNReal.inv_two_add_inv_two
                      · rw [integral_add_measure hia hib, integral_smul_measure, integral_smul_measure]
                        simp only [integral_dirac, smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one,
                          ENNReal.toReal_ofNat]
                        field_simp
                        <;> ring
                    · rw [clusteredGapLaw, if_neg hl]
                      refine ⟨inferInstance, ?_, integrable_dirac (by simp), ?_⟩
                      · simp [Measure.dirac_apply', measurableSet_Ioi, inv_pos.mpr hlam]
                      · simp
                  have hlocsupport : ∀ᵐ x ∂locationLaw M.spatial, x ∈ M.spatial.R := by
                    apply (withDensity_absolutelyContinuous _ _).ae_le
                    exact ae_restrict_mem hR
                  have horder : M.orderLaw = (locationLaw M.spatial).prod (Measure.dirac (1 : NNReal)) := by
                    letI := M.service.probability
                    have hk : M.service.law =ᵐ[locationLaw M.spatial]
                        ProbabilityTheory.Kernel.const _ (Measure.dirac (1 : ℝ)) := by
                      filter_upwards [hlocsupport] with x hx
                      exact hservice x hx
                    unfold Model.orderLaw ServiceMarks.jointLaw
                    rw [Measure.compProd_congr hk, Measure.compProd_const]
                    change Measure.map (Prod.map id Real.toNNReal)
                      ((locationLaw M.spatial).prod (Measure.dirac (1 : ℝ))) = _
                    rw [← Measure.map_prod_map _ _ measurable_id measurable_real_toNNReal]
                    simp
                  haveI : IsProbabilityMeasure M.orderLaw := by rw [horder]; infer_instance
                  let S : (ℤ → ℝ) → ℤ → ℝ := fun a n =>
                    (∑ k ∈ Finset.Ico 0 n, a k) - ∑ k ∈ Finset.Ico n 0, a k
                  have hSz : ∀ a, S a 0 = 0 := by simp [S]
                  have hSstep : ∀ a n, S a (n + 1) = S a n + a n := by
                    intro a n
                    by_cases hn : 0 ≤ n
                    · have he : Finset.Ico (0 : ℤ) (n + 1) = insert n (Finset.Ico 0 n) := by
                        simpa using (Finset.insert_Ico_right_eq_Ico_succ hn).symm
                      have hn1 : 0 ≤ n + 1 := by omega
                      simp only [S, he, Finset.Ico_eq_empty_of_le hn,
                        Finset.Ico_eq_empty_of_le hn1, Finset.sum_empty, sub_zero]
                      rw [Finset.sum_insert (by simp)]
                      ring
                    · have hn' : n < 0 := by omega
                      have hn1 : n + 1 ≤ 0 := by omega
                      have he : Finset.Ico n (0 : ℤ) = insert n (Finset.Ico (n + 1) 0) := by
                        simpa using (Finset.insert_Ico_succ_left_eq_Ico hn').symm
                      simp only [S, he, Finset.Ico_eq_empty_of_le hn'.le,
                        Finset.Ico_eq_empty_of_le hn1, Finset.sum_empty, zero_sub]
                      rw [Finset.sum_insert (by simp)]
                      ring
                  have hSshift : ∀ (a : ℤ → ℝ) (k n : ℤ),
                      S (fun j => a (j + k)) n = S a (n + k) - S a k := by
                    intro a k n
                    induction n using Int.induction_on with
                    | zero => simp [hSz]
                    | succ n ih =>
                      rw [hSstep, ih]
                      rw [show (n : ℤ) + 1 + k = (n + k) + 1 by ring, hSstep]
                      ring
                    | pred n ih =>
                      have h1 := hSstep (fun j => a (j + k)) (-(n : ℤ) - 1)
                      have h2 := hSstep a (-(n : ℤ) - 1 + k)
                      simp only [sub_add_cancel] at h1
                      rw [show -(n : ℤ) - 1 + k + 1 = -(n : ℤ) + k by ring] at h2
                      linarith
                  have hSmono : ∀ (a : ℤ → ℝ), (∀ n, 0 < a n) → StrictMono (S a) := by
                    intro a ha
                    apply strictMono_int_of_lt_succ
                    intro n
                    rw [hSstep]
                    exact lt_add_of_pos_right _ (ha n)
                  have hSbounds : ∀ (a : ℤ → ℝ) (δ : ℝ), (∀ n, δ ≤ a n) →
                      (∀ n : ℤ, 0 ≤ n → δ * n ≤ S a n) ∧
                      (∀ n : ℤ, n ≤ 0 → S a n ≤ δ * n) := by
                    intro a δ ha
                    have hmon : Monotone (fun n : ℤ => S a n - δ * (n : ℝ)) := by
                      apply monotone_int_of_le_succ
                      intro n
                      rw [hSstep]
                      push_cast
                      linarith [ha n]
                    constructor
                    · intro n hn
                      have hh := hmon hn
                      dsimp only at hh
                      rw [hSz] at hh
                      norm_num at hh
                      linarith
                    · intro n hn
                      have hh := hmon hn
                      dsimp only at hh
                      rw [hSz] at hh
                      norm_num at hh
                      linarith
                  have hSlim : ∀ (a : ℤ → ℝ) (δ : ℝ), 0 < δ → (∀ n, δ ≤ a n) →
                      Tendsto (S a) atTop atTop ∧ Tendsto (S a) atBot atBot := by
                    intro a δ hδ ha
                    obtain ⟨hpos, hneg⟩ := hSbounds a δ ha
                    constructor
                    · apply tendsto_atTop.2
                      intro b
                      obtain ⟨N, hN⟩ := exists_int_gt (max 0 (b / δ))
                      refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
                      have hN0 : 0 ≤ N := by exact_mod_cast (le_max_left (0 : ℝ) (b / δ)).trans hN.le
                      have hn0 : 0 ≤ n := le_trans hN0 hn
                      apply le_trans _ (hpos n hn0)
                      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
                      have hh : b / δ < (N : ℝ) := (le_max_right 0 (b / δ)).trans_lt hN
                      have hh' := (div_lt_iff₀ hδ).mp hh
                      nlinarith
                    · apply tendsto_atBot.2
                      intro b
                      obtain ⟨N, hN⟩ := exists_int_lt (min 0 (b / δ))
                      refine Filter.eventually_atBot.2 ⟨N, fun n hn => ?_⟩
                      have hN0 : N ≤ 0 := by exact_mod_cast hN.le.trans (min_le_left (0 : ℝ) (b / δ))
                      have hn0 : n ≤ 0 := le_trans hn hN0
                      apply le_trans (hneg n hn0)
                      have hn' : (n : ℝ) ≤ N := by exact_mod_cast hn
                      have hh : (N : ℝ) < b / δ := hN.trans_le (min_le_right 0 (b / δ))
                      have hh' := (lt_div_iff₀ hδ).mp hh
                      nlinarith
                  have hSlocate : ∀ (a : ℤ → ℝ) (δ : ℝ), 0 < δ → (∀ n, δ ≤ a n) →
                      ∀ t : ℝ, ∃! k : ℤ, S a k ≤ t ∧ t < S a (k + 1) := by
                    intro a δ hδ ha t
                    have hmono := hSmono a (fun n => hδ.trans_le (ha n))
                    obtain ⟨htop, hbot⟩ := hSlim a δ hδ ha
                    obtain ⟨b, hb⟩ := (htop.eventually (eventually_gt_atTop t)).exists
                    obtain ⟨c, hc⟩ := (hbot.eventually (eventually_lt_atBot t)).exists
                    obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd
                      (P := fun k => S a k ≤ t)
                      ⟨b, fun n hn => (hmono.lt_iff_lt.mp (hn.trans_lt hb)).le⟩ ⟨c, hc.le⟩
                    have hk1 : t < S a (k + 1) := by
                      by_contra! hh
                      have := hmax (k + 1) hh
                      omega
                    refine ⟨k, ⟨hk, hk1⟩, ?_⟩
                    intro l hl
                    by_contra hne
                    rcases lt_or_gt_of_ne hne with hlt | hgt
                    · have hle : l + 1 ≤ k := by omega
                      exact (not_lt_of_ge (hmono.monotone hle)) (hk.trans_lt hl.2)
                    · have hle : k + 1 ≤ l := by omega
                      exact (not_lt_of_ge (hmono.monotone hle)) (hl.1.trans_lt hk1)
                  let τ : {lam : ℝ // 0 < lam} → Bool → ℝ := fun lam b =>
                    if lam.val < 1 then if b then (1 / 4 : ℝ) else 2 / lam.val - 1 / 4
                    else lam.val⁻¹
                  let δ : {lam : ℝ // 0 < lam} → ℝ := fun lam =>
                    if lam.val < 1 then 1 / 4 else lam.val⁻¹
                  have hδpos : ∀ lam, 0 < δ lam := by
                    intro lam
                    dsimp [δ]
                    split_ifs
                    · norm_num
                    · exact inv_pos.mpr lam.property
                  have hτlower : ∀ lam b, δ lam ≤ τ lam b := by
                    intro lam b
                    dsimp [τ, δ]
                    split_ifs with hl hb
                    · exact le_rfl
                    · have hh : (2 : ℝ) < 2 / lam.val :=
                        (lt_div_iff₀ lam.property).mpr (by linarith)
                      linarith
                    · exact le_rfl
                  have hτmeas : ∀ lam, Measurable (τ lam) := fun lam => measurable_of_countable _
                  let B := ℤ → Bool × (CarlssonPartition.Equitable.Plane × NNReal)
                  let Ω := B × {u : ℝ // u ∈ Set.Ico (0 : ℝ) 1}
                  let G : {lam : ℝ // 0 < lam} → B → ℤ → ℝ := fun lam s n => τ lam (s n).1
                  have hGpos : ∀ lam s n, 0 < G lam s n := fun lam s n =>
                    (hδpos lam).trans_le (hτlower lam (s n).1)
                  let K : {lam : ℝ // 0 < lam} → B → ℝ → ℤ := fun lam s t =>
                    Classical.choose (hSlocate (G lam s) (δ lam) (hδpos lam)
                      (fun n => hτlower lam (s n).1) t)
                  have hKspec : ∀ lam s t,
                      S (G lam s) (K lam s t) ≤ t ∧ t < S (G lam s) (K lam s t + 1) := by
                    intro lam s t
                    exact (Classical.choose_spec (hSlocate (G lam s) (δ lam) (hδpos lam)
                      (fun n => hτlower lam (s n).1) t)).1
                  have hKunique : ∀ lam s t k, S (G lam s) k ≤ t → t < S (G lam s) (k + 1) →
                      K lam s t = k := by
                    intro lam s t k hk hk1
                    exact ((Classical.choose_spec (hSlocate (G lam s) (δ lam) (hδpos lam)
                      (fun n => hτlower lam (s n).1) t)).2 k ⟨hk, hk1⟩).symm
                  have hSmeas : ∀ lam n, Measurable (fun s : B => S (G lam s) n) := by
                    intro lam n
                    dsimp only [S]
                    apply Measurable.sub
                    · apply Finset.measurable_sum
                      intro i hi
                      exact (hτmeas lam).comp ((measurable_pi_apply i).fst)
                    · apply Finset.measurable_sum
                      intro i hi
                      exact (hτmeas lam).comp ((measurable_pi_apply i).fst)
                  have hKmeas : ∀ lam, Measurable (fun p : B × ℝ => K lam p.1 p.2) := by
                    intro lam
                    apply measurable_to_countable'
                    intro k
                    have heq : {p : B × ℝ | K lam p.1 p.2 = k} =
                        {p : B × ℝ | S (G lam p.1) k ≤ p.2 ∧ p.2 < S (G lam p.1) (k + 1)} := by
                      ext p
                      constructor
                      · intro h
                        rw [← h]
                        exact hKspec lam p.1 p.2
                      · intro h
                        exact hKunique lam p.1 p.2 k h.1 h.2
                    change MeasurableSet {p : B × ℝ | K lam p.1 p.2 = k}
                    rw [heq]
                    exact (measurableSet_le ((hSmeas lam k).comp measurable_fst) measurable_snd).inter
                      (measurableSet_lt measurable_snd ((hSmeas lam (k + 1)).comp measurable_fst))
                  let sh : ℤ → B → B := fun k s n => s (n + k)
                  have hGsh : ∀ lam k s, G lam (sh k s) = fun n => G lam s (n + k) := by
                    intros; rfl
                  have hSsh : ∀ lam k s n,
                      S (G lam (sh k s)) n = S (G lam s) (n + k) - S (G lam s) k := by
                    intro lam k s n
                    rw [hGsh]
                    exact hSshift (G lam s) k n
                  have hKsh : ∀ lam k s z,
                      K lam (sh k s) (z - S (G lam s) k) = K lam s z - k := by
                    intro lam k s z
                    apply hKunique
                    · rw [hSsh]
                      convert (sub_le_sub_right (hKspec lam s z).1 (S (G lam s) k)) using 1 <;>
                        congr 2 <;> omega
                    · rw [hSsh]
                      convert (sub_lt_sub_right (hKspec lam s z).2 (S (G lam s) k)) using 1 <;>
                        congr 2 <;> omega
                  let H : {lam : ℝ // 0 < lam} → Ω → ℝ := fun lam ω =>
                    G lam ω.1 0 * ω.2.val
                  have hHrange : ∀ lam ω, 0 ≤ H lam ω ∧ H lam ω < G lam ω.1 0 := by
                    intro lam ω
                    exact ⟨mul_nonneg (hGpos lam ω.1 0).le ω.2.property.1,
                      (mul_lt_mul_of_pos_left ω.2.property.2 (hGpos lam ω.1 0)).trans_eq (mul_one _)⟩
                  have hΩext : ∀ lam (ω ω' : Ω), ω.1 = ω'.1 → H lam ω = H lam ω' → ω = ω' := by
                    intro lam ω ω' hs hh
                    apply Prod.ext hs
                    apply Subtype.ext
                    dsimp [H] at hh
                    rw [hs] at hh
                    exact (mul_left_cancel₀ (hGpos lam ω'.1 0).ne' hh)
                  let θfun : {lam : ℝ // 0 < lam} → ℝ → Ω → Ω := fun lam t ω =>
                    let k := K lam ω.1 (H lam ω + t)
                    (sh k ω.1, ⟨(H lam ω + t - S (G lam ω.1) k) / G lam ω.1 k, by
                      have hh := hKspec lam ω.1 (H lam ω + t)
                      rw [hSstep] at hh
                      exact ⟨div_nonneg (sub_nonneg.mpr hh.1) (hGpos lam ω.1 k).le,
                        (div_lt_one (hGpos lam ω.1 k)).mpr (by linarith [hh.2])⟩⟩)
                  have hθfst : ∀ lam t ω, (θfun lam t ω).1 = sh (K lam ω.1 (H lam ω + t)) ω.1 := by
                    intros; rfl
                  have hθH : ∀ lam t ω, H lam (θfun lam t ω) =
                      H lam ω + t - S (G lam ω.1) (K lam ω.1 (H lam ω + t)) := by
                    intro lam t ω
                    dsimp [H, θfun, G, sh]
                    rw [zero_add]
                    exact mul_div_cancel₀ _ (hGpos lam ω.1 (K lam ω.1 (H lam ω + t))).ne'
                  have hKzero : ∀ lam ω, K lam ω.1 (H lam ω) = 0 := by
                    intro lam ω
                    apply hKunique
                    · simpa [hSz] using (hHrange lam ω).1
                    · have hh := hSstep (G lam ω.1) 0
                      norm_num [hSz] at hh
                      simpa [hh] using (hHrange lam ω).2
                  have hθzero : ∀ lam, θfun lam 0 = id := by
                    intro lam
                    funext ω
                    apply hΩext lam
                    · simp only [hθfst, add_zero, hKzero]
                      funext n
                      simp [sh]
                    · simp only [hθH, add_zero, hKzero, hSz, sub_zero]
                      rfl
                  have hθadd : ∀ lam s t, θfun lam (s + t) = θfun lam s ∘ θfun lam t := by
                    intro lam s t
                    funext ω
                    let k := K lam ω.1 (H lam ω + t)
                    let l := K lam ω.1 (H lam ω + (s + t))
                    have hkl : K lam (θfun lam t ω).1 (H lam (θfun lam t ω) + s) = l - k := by
                      rw [hθfst, hθH]
                      dsimp only [k, l]
                      rw [show H lam ω + t - S (G lam ω.1) (K lam ω.1 (H lam ω + t)) + s =
                        (H lam ω + (s + t)) - S (G lam ω.1) (K lam ω.1 (H lam ω + t)) by ring]
                      exact hKsh _ _ _ _
                    apply hΩext lam
                    · change (θfun lam (s + t) ω).1 = (θfun lam s (θfun lam t ω)).1
                      rw [hθfst, hθfst, hkl, hθfst]
                      change sh l ω.1 = sh (l - k) (sh k ω.1)
                      funext n
                      dsimp only [sh]
                      exact congrArg ω.1 (by ring)
                    · change H lam (θfun lam (s + t) ω) = H lam (θfun lam s (θfun lam t ω))
                      rw [hθH, hθH, hkl, hθfst, hSsh, hθH]
                      change H lam ω + (s + t) - S (G lam ω.1) l =
                        H lam ω + t - S (G lam ω.1) k + s -
                          (S (G lam ω.1) (l - k + k) - S (G lam ω.1) k)
                      rw [sub_add_cancel]
                      ring
                  have hselectMeas : ∀ {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
                      (f : ℤ → X → Y) (k : X → ℤ), (∀ n, Measurable (f n)) → Measurable k →
                      Measurable (fun x => f (k x) x) := by
                    intro X Y _ _ f k hf hk D hD
                    have heq : (fun x => f (k x) x) ⁻¹' D =
                        ⋃ n : ℤ, k ⁻¹' {n} ∩ (f n ⁻¹' D) := by
                      ext x
                      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
                      constructor
                      · intro hx
                        exact ⟨k x, rfl, hx⟩
                      · rintro ⟨n, hn, hx⟩
                        simpa [hn] using hx
                    rw [heq]
                    exact MeasurableSet.iUnion fun n => (hk (measurableSet_singleton n)).inter (hf n hD)
                  have hHmeas : ∀ lam, Measurable (H lam) := by
                    intro lam
                    exact ((hτmeas lam).comp (((measurable_pi_apply 0).comp measurable_fst).fst)).mul
                      (measurable_subtype_coe.comp measurable_snd)
                  have hθmeas : ∀ lam, Measurable (fun p : ℝ × Ω => θfun lam p.1 p.2) := by
                    intro lam
                    let ki : ℝ × Ω → ℤ := fun p => K lam p.2.1 (H lam p.2 + p.1)
                    have hki : Measurable ki := by
                      change Measurable ((fun p : B × ℝ => K lam p.1 p.2) ∘
                        (fun p : ℝ × Ω => (p.2.1, H lam p.2 + p.1)))
                      apply (hKmeas lam).comp
                      exact (measurable_snd.fst.prodMk (((hHmeas lam).comp measurable_snd).add measurable_fst))
                    have hbase : Measurable (fun p : ℝ × Ω => sh (ki p) p.2.1) := by
                      apply hselectMeas (fun k p => sh k p.2.1) ki _ hki
                      intro k
                      apply measurable_pi_iff.mpr
                      intro n
                      exact (measurable_pi_apply (n + k)).comp measurable_snd.fst
                    have hg : Measurable (fun p : ℝ × Ω => G lam p.2.1 (ki p)) := by
                      apply hselectMeas (fun k p => G lam p.2.1 k) ki _ hki
                      intro k
                      exact (hτmeas lam).comp (((measurable_pi_apply k).comp measurable_snd.fst).fst)
                    have hsum : Measurable (fun p : ℝ × Ω => S (G lam p.2.1) (ki p)) := by
                      apply hselectMeas (fun k p => S (G lam p.2.1) k) ki _ hki
                      intro k
                      exact (hSmeas lam k).comp measurable_snd.fst
                    have hphase : Measurable (fun p : ℝ × Ω =>
                        (H lam p.2 + p.1 - S (G lam p.2.1) (ki p)) / G lam p.2.1 (ki p)) :=
                      ((((hHmeas lam).comp measurable_snd).add measurable_fst).sub hsum).div hg
                    exact hbase.prodMk hphase.subtype_mk
                  let θ : {lam : ℝ // 0 < lam} → PalmQueueing.Palm.Flow Ω := fun lam =>
                    { toFun := θfun lam
                      measurable_uncurry := hθmeas lam
                      measurable' := fun t => (hθmeas lam).comp (measurable_const.prodMk measurable_id)
                      map_zero := hθzero lam
                      map_add := hθadd lam }
                  let T : {lam : ℝ // 0 < lam} → ℤ → Ω → ℝ := fun lam n ω =>
                    S (G lam ω.1) n - H lam ω
                  have hTone : ∀ a, S a 1 = a 0 := by
                    intro a
                    have hh := hSstep a 0
                    simpa [hSz] using hh
                  let N : {lam : ℝ // 0 < lam} → PalmQueueing.Palm.PointProcess Ω := fun lam =>
                    { T := T lam
                      measurable_T := fun n => ((hSmeas lam n).comp measurable_fst).sub (hHmeas lam)
                      strictMono := fun ω i j hij => sub_lt_sub_right (hSmono _ (hGpos lam ω.1) hij) _
                      zero_le := fun ω => by dsimp [T]; rw [hSz]; linarith [(hHrange lam ω).1]
                      lt_one := fun ω => by dsimp [T]; rw [hTone]; linarith [(hHrange lam ω).2]
                      tendsto_atTop := fun ω => by
                        simpa only [T, sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-H lam ω)
                          (hSlim (G lam ω.1) (δ lam) (hδpos lam) (fun n => hτlower lam (ω.1 n).1)).1
                      tendsto_atBot := fun ω => by
                        simpa only [T, sub_eq_add_neg] using tendsto_atBot_add_const_right atBot (-H lam ω)
                          (hSlim (G lam ω.1) (δ lam) (hδpos lam) (fun n => hτlower lam (ω.1 n).1)).2 }
                  have hTshift : ∀ lam t ω n, T lam n (θ lam t ω) =
                      T lam (n + K lam ω.1 (H lam ω + t)) ω - t := by
                    intro lam t ω n
                    change S (G lam (θfun lam t ω).1) n - H lam (θfun lam t ω) = _
                    rw [hθfst, hSsh, hθH]
                    dsimp only [T]
                    ring
                  have hNcompat : ∀ lam, (N lam).Compatible (θ lam) := by
                    intro lam t ω C hC
                    have hmap : (N lam).count (θ lam t ω) =
                        Measure.map (fun s : ℝ => s - t) ((N lam).count ω) := by
                      unfold PalmQueueing.Palm.PointProcess.count
                      rw [Measure.map_sum (f := fun s : ℝ => s - t) (by fun_prop)]
                      simp only [Measure.map_dirac]
                      change Measure.sum (fun n => Measure.dirac (T lam n (θ lam t ω))) =
                        Measure.sum (fun n => Measure.dirac (T lam n ω - t))
                      simp_rw [hTshift]
                      exact Measure.sum_comp_equiv (Equiv.addRight (K lam ω.1 (H lam ω + t)))
                        (fun n : ℤ => Measure.dirac (T lam n ω - t))
                    rw [hmap, Measure.map_apply (f := fun s : ℝ => s - t) (by fun_prop) hC]
                  let mark : ℤ → Ω → CarlssonPartition.Equitable.Plane × NNReal := fun n ω => (ω.1 n).2
                  have hmarkmeas : ∀ n, Measurable (mark n) := by
                    intro n
                    exact ((measurable_pi_apply n).comp measurable_fst).snd
                  have hArrivalShift : ∀ lam ω k,
                      θ lam (T lam k ω) ω = (sh k ω.1, ⟨0, by norm_num⟩) := by
                    intro lam ω k
                    have hk : K lam ω.1 (H lam ω + T lam k ω) = k := by
                      apply hKunique
                      · dsimp [T]; linarith
                      · dsimp [T]
                        rw [hSstep]
                        linarith [hGpos lam ω.1 k]
                    apply hΩext lam
                    · rw [show (θ lam (T lam k ω) ω).1 =
                          sh (K lam ω.1 (H lam ω + T lam k ω)) ω.1 from rfl, hk]
                    · change H lam (θfun lam (T lam k ω) ω) = _
                      rw [hθH, hk]
                      dsimp [H, T]
                      ring
                  have hmarksShift : ∀ lam, PalmQueueing.Palm.IsMarkSequence (θ lam) (N lam) mark := by
                    intro lam
                    refine ⟨hmarkmeas, ?_⟩
                    intro n k ω
                    change mark n (θ lam (T lam k ω) ω) = mark (n + k) ω
                    rw [hArrivalShift]
                  let β : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
                    (1 / 2 : ℝ≥0∞) • Measure.dirac false
                  haveI : IsProbabilityMeasure β := by
                    constructor
                    simp only [β, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, one_div]
                    exact ENNReal.inv_two_add_inv_two
                  let μ : Measure B := Measure.infinitePi (fun _ : ℤ => β.prod M.orderLaw)
                  haveI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
                  have hshmeas : ∀ k, Measurable (sh k) := by
                    intro k
                    exact measurable_pi_iff.mpr fun n => measurable_pi_apply (n + k)
                  have hμsh : ∀ k, MeasurePreserving (sh k) μ μ := by
                    intro k
                    refine ⟨hshmeas k, ?_⟩
                    have he : ⇑(MeasurableEquiv.piCongrLeft (fun _ : ℤ => Bool ×
                        (CarlssonPartition.Equitable.Plane × NNReal)) (Equiv.addRight (-k))) = sh k := by
                      funext s n
                      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft, sh]
                    rw [← he]
                    exact Measure.infinitePi_map_piCongrLeft (fun _ : ℤ => β.prod M.orderLaw) (Equiv.addRight (-k))
                  have hτlaw : ∀ lam, Measure.map (τ lam) β = clusteredGapLaw lam.val := by
                    intro lam
                    dsimp only [β]
                    rw [Measure.map_add _ _ (hτmeas lam),
                      Measure.map_smul, Measure.map_smul, Measure.map_dirac, Measure.map_dirac]
                    dsimp [τ, clusteredGapLaw]
                    split_ifs
                    · simp
                    · simp [← add_smul, ENNReal.inv_two_add_inv_two]
                  let ι : B → Ω := fun s => (s, ⟨0, by norm_num⟩)
                  have hιmeas : Measurable ι := measurable_id.prodMk measurable_const
                  let P0 : Measure Ω := Measure.map ι μ
                  haveI : IsProbabilityMeasure P0 := Measure.isProbabilityMeasure_map hιmeas.aemeasurable
                  let Dstrip : {lam : ℝ // 0 < lam} → Set (B × ℝ) := fun lam =>
                    {z | 0 ≤ z.2 ∧ z.2 < G lam z.1 0}
                  have hGmeas : ∀ lam n, Measurable (fun s : B => G lam s n) := by
                    intro lam n
                    exact (hτmeas lam).comp (measurable_pi_apply n).fst
                  have hDstrip : ∀ lam, MeasurableSet (Dstrip lam) := by
                    intro lam
                    exact (measurableSet_le measurable_const measurable_snd).inter
                      (measurableSet_lt measurable_snd ((hGmeas lam 0).comp measurable_fst))
                  let Q : {lam : ℝ // 0 < lam} → B × ℝ → Ω := fun lam z =>
                    if h : z ∈ Dstrip lam then
                      (z.1, ⟨z.2 / G lam z.1 0,
                        div_nonneg h.1 (hGpos lam z.1 0).le, (div_lt_one (hGpos lam z.1 0)).mpr h.2⟩)
                    else ι z.1
                  have hQmeas : ∀ lam, Measurable (Q lam) := by
                    intro lam
                    let f : Dstrip lam → Ω := fun z => (z.val.1, ⟨z.val.2 / G lam z.val.1 0,
                      div_nonneg z.property.1 (hGpos lam z.val.1 0).le,
                      (div_lt_one (hGpos lam z.val.1 0)).mpr z.property.2⟩)
                    let g : {z : B × ℝ // z ∉ Dstrip lam} → Ω := fun z => ι z.val.1
                    have hf : Measurable f := (measurable_fst.comp measurable_subtype_coe).prodMk
                      ((measurable_snd.comp measurable_subtype_coe).div
                        ((hGmeas lam 0).comp (measurable_fst.comp measurable_subtype_coe))).subtype_mk
                    have hg : Measurable g := hιmeas.comp (measurable_fst.comp measurable_subtype_coe)
                    exact Measurable.dite (f := f) (g := g) hf hg (hDstrip lam)
                  have hQfst : ∀ lam z, (Q lam z).1 = z.1 := by
                    intro lam z
                    dsimp [Q, ι]
                    split_ifs <;> rfl
                  have hQH : ∀ lam z, z ∈ Dstrip lam → H lam (Q lam z) = z.2 := by
                    intro lam z hz
                    dsimp [Q]
                    rw [dif_pos hz]
                    dsimp [H]
                    exact mul_div_cancel₀ z.2 (hGpos lam z.1 0).ne'
                  let V : Measure (B × ℝ) := μ.prod volume
                  let P : {lam : ℝ // 0 < lam} → Measure Ω := fun lam =>
                    ENNReal.ofReal lam.val • Measure.map (Q lam) (V.restrict (Dstrip lam))
                  let F : ℝ → B × ℝ → B × ℝ := fun t z => (z.1, z.2 + t)
                  let J : {lam : ℝ // 0 < lam} → ℝ → B × ℝ → B × ℝ := fun lam t z =>
                    (sh 1 z.1, z.2 + t - G lam z.1 0)
                  have hFmp : ∀ t, MeasurePreserving (F t) V V := by
                    intro t
                    exact (MeasurePreserving.id μ).skew_product (measurable_snd.add_const t)
                      (Filter.Eventually.of_forall fun _ => (measurePreserving_add_right volume t).map_eq)
                  have hJmp : ∀ lam t, MeasurePreserving (J lam t) V V := by
                    intro lam t
                    change MeasurePreserving (fun z : B × ℝ =>
                      (sh 1 z.1, z.2 + t - G lam z.1 0)) (μ.prod volume) (μ.prod volume)
                    apply (hμsh 1).skew_product (g := fun s h => h + t - G lam s 0)
                      ((measurable_snd.add_const t).sub ((hGmeas lam 0).comp measurable_fst))
                    apply Filter.Eventually.of_forall
                    intro s
                    simpa only [sub_eq_add_neg, add_assoc] using
                      (measurePreserving_add_right volume (t - G lam s 0)).map_eq
                  let Cband : {lam : ℝ // 0 < lam} → ℝ → Set (B × ℝ) := fun lam t =>
                    {z | t ≤ z.2 ∧ z.2 < G lam z.1 0}
                  let Eband : ℝ → Set (B × ℝ) := fun t => {z | 0 ≤ z.2 ∧ z.2 < t}
                  let Aband : {lam : ℝ // 0 < lam} → ℝ → Set (B × ℝ) := fun lam t => F t ⁻¹' Cband lam t
                  let Bband : {lam : ℝ // 0 < lam} → ℝ → Set (B × ℝ) := fun lam t => J lam t ⁻¹' Eband t
                  have hCband : ∀ lam t, MeasurableSet (Cband lam t) := by
                    intro lam t
                    exact (measurableSet_le measurable_const measurable_snd).inter
                      (measurableSet_lt measurable_snd ((hGmeas lam 0).comp measurable_fst))
                  have hEband : ∀ t, MeasurableSet (Eband t) := by
                    intro t
                    exact (measurableSet_le measurable_const measurable_snd).inter
                      (measurableSet_lt measurable_snd measurable_const)
                  have hAband : ∀ lam t, MeasurableSet (Aband lam t) := by
                    intro lam t
                    exact (hFmp t).measurable (hCband lam t)
                  have hBband : ∀ lam t, MeasurableSet (Bband lam t) := by
                    intro lam t
                    exact (hJmp lam t).measurable (hEband t)
                  have hbands : ∀ lam t, 0 ≤ t → t ≤ δ lam →
                      Aband lam t ∪ Bband lam t = Dstrip lam ∧ Disjoint (Aband lam t) (Bband lam t) ∧
                      Cband lam t ∪ Eband t = Dstrip lam ∧ Disjoint (Cband lam t) (Eband t) := by
                    intro lam t ht htδ
                    refine ⟨?_, ?_, ?_, ?_⟩
                    · ext z
                      have htg := htδ.trans (hτlower lam (z.1 0).1)
                      change ((t ≤ z.2 + t ∧ z.2 + t < G lam z.1 0) ∨
                        (0 ≤ z.2 + t - G lam z.1 0 ∧ z.2 + t - G lam z.1 0 < t)) ↔
                          (0 ≤ z.2 ∧ z.2 < G lam z.1 0)
                      constructor
                      · rintro (h | h) <;> constructor <;> linarith
                      · intro h
                        by_cases hh : z.2 + t < G lam z.1 0
                        · exact Or.inl ⟨by linarith, hh⟩
                        · exact Or.inr ⟨by linarith, by linarith⟩
                    · apply Set.disjoint_left.mpr
                      intro z hz hz'
                      change t ≤ z.2 + t ∧ z.2 + t < G lam z.1 0 at hz
                      change 0 ≤ z.2 + t - G lam z.1 0 ∧ z.2 + t - G lam z.1 0 < t at hz'
                      linarith [hz.2, hz'.1]
                    · ext z
                      have htg := htδ.trans (hτlower lam (z.1 0).1)
                      change ((t ≤ z.2 ∧ z.2 < G lam z.1 0) ∨ (0 ≤ z.2 ∧ z.2 < t)) ↔
                        (0 ≤ z.2 ∧ z.2 < G lam z.1 0)
                      constructor
                      · rintro (h | h) <;> constructor <;> linarith
                      · intro h
                        by_cases hh : z.2 < t
                        · exact Or.inr ⟨h.1, hh⟩
                        · exact Or.inl ⟨by linarith, h.2⟩
                    · apply Set.disjoint_left.mpr
                      intro z hz hz'
                      exact not_lt_of_ge hz.1 hz'.2
                  have hθQA : ∀ lam t, 0 ≤ t → t ≤ δ lam → ∀ z ∈ Aband lam t,
                      θ lam t (Q lam z) = Q lam (F t z) := by
                    intro lam t ht htδ z hz
                    obtain ⟨hAB, _, hCE, _⟩ := hbands lam t ht htδ
                    have hzD : z ∈ Dstrip lam := hAB ▸ Or.inl hz
                    have hFzD : F t z ∈ Dstrip lam := hCE ▸ Or.inl hz
                    have hk : K lam (Q lam z).1 (H lam (Q lam z) + t) = 0 := by
                      rw [hQfst, hQH lam z hzD]
                      apply hKunique
                      · rw [hSz]
                        have hh := hzD.1
                        linarith
                      · rw [zero_add, hTone]
                        exact hz.2
                    apply hΩext lam
                    · change (θfun lam t (Q lam z)).1 = (Q lam (F t z)).1
                      rw [hθfst, hk, hQfst, hQfst]
                      funext n
                      simp [sh, F]
                    · change H lam (θfun lam t (Q lam z)) = H lam (Q lam (F t z))
                      rw [hθH, hk, hSz, hQH lam z hzD, hQH lam (F t z) hFzD]
                      simp [F]
                  have hθQB : ∀ lam t, 0 ≤ t → t ≤ δ lam → ∀ z ∈ Bband lam t,
                      θ lam t (Q lam z) = Q lam (J lam t z) := by
                    intro lam t ht htδ z hz
                    obtain ⟨hAB, _, hCE, _⟩ := hbands lam t ht htδ
                    have hzD : z ∈ Dstrip lam := hAB ▸ Or.inr hz
                    have hJzD : J lam t z ∈ Dstrip lam := hCE ▸ Or.inr hz
                    have hk : K lam (Q lam z).1 (H lam (Q lam z) + t) = 1 := by
                      rw [hQfst, hQH lam z hzD]
                      apply hKunique
                      · rw [hTone]
                        have hh := hz.1
                        change 0 ≤ z.2 + t - G lam z.1 0 at hh
                        linarith
                      · have hh := hSstep (G lam z.1) 1
                        rw [hTone] at hh
                        rw [hh]
                        have htg := htδ.trans (hτlower lam (z.1 1).1)
                        linarith [hzD.2]
                    apply hΩext lam
                    · change (θfun lam t (Q lam z)).1 = (Q lam (J lam t z)).1
                      rw [hθfst, hk, hQfst, hQfst]
                    · change H lam (θfun lam t (Q lam z)) = H lam (Q lam (J lam t z))
                      rw [hθH, hk, hTone, hQH lam z hzD, hQH lam (J lam t z) hJzD, hQfst]
                  have hPsmall : ∀ lam t, 0 ≤ t → t ≤ δ lam → Measure.map (θ lam t) (P lam) = P lam := by
                    intro lam t ht htδ
                    obtain ⟨hAB, hdAB, hCE, hdCE⟩ := hbands lam t ht htδ
                    have hA : Measure.map (θ lam t ∘ Q lam) (V.restrict (Aband lam t)) =
                        Measure.map (Q lam) (V.restrict (Cband lam t)) := by
                      rw [← (hFmp t |>.restrict_preimage (hCband lam t)).map_eq,
                        Measure.map_map (hQmeas lam) (hFmp t).measurable]
                      apply Measure.map_congr
                      filter_upwards [ae_restrict_mem (hAband lam t)] with z hz
                      exact hθQA lam t ht htδ z hz
                    have hB : Measure.map (θ lam t ∘ Q lam) (V.restrict (Bband lam t)) =
                        Measure.map (Q lam) (V.restrict (Eband t)) := by
                      rw [← (hJmp lam t |>.restrict_preimage (hEband t)).map_eq,
                        Measure.map_map (hQmeas lam) (hJmp lam t).measurable]
                      apply Measure.map_congr
                      filter_upwards [ae_restrict_mem (hBband lam t)] with z hz
                      exact hθQB lam t ht htδ z hz
                    dsimp only [P]
                    rw [Measure.map_smul, Measure.map_map ((θ lam).measurable' t) (hQmeas lam)]
                    congr 1
                    calc
                      Measure.map (θ lam t ∘ Q lam) (V.restrict (Dstrip lam)) =
                          Measure.map (θ lam t ∘ Q lam) (V.restrict (Aband lam t) + V.restrict (Bband lam t)) := by
                        rw [← Measure.restrict_union hdAB (hBband lam t), hAB]
                      _ = Measure.map (Q lam) (V.restrict (Cband lam t)) +
                          Measure.map (Q lam) (V.restrict (Eband t)) := by
                        rw [Measure.map_add _ _ (((θ lam).measurable' t).comp (hQmeas lam)), hA, hB]
                      _ = Measure.map (Q lam) (V.restrict (Dstrip lam)) := by
                        rw [← Measure.map_add _ _ (hQmeas lam), ← Measure.restrict_union hdCE (hEband t), hCE]
                  have hbitlaw : ∀ n : ℤ, Measure.map (fun s : B => (s n).1) μ = β := by
                    intro n
                    calc
                      Measure.map (fun s : B => (s n).1) μ =
                          Measure.map Prod.fst (Measure.map (fun s : B => s n) μ) := by
                        rw [Measure.map_map measurable_fst (measurable_pi_apply n)]
                        rfl
                      _ = β := by
                        rw [show Measure.map (fun s : B => s n) μ = β.prod M.orderLaw from
                          Measure.infinitePi_map_eval _ n]
                        simp
                  have hGlaw : ∀ lam n, Measure.map (fun s : B => G lam s n) μ = clusteredGapLaw lam.val := by
                    intro lam n
                    calc
                      Measure.map (fun s : B => G lam s n) μ =
                          Measure.map (τ lam) (Measure.map (fun s : B => (s n).1) μ) := by
                        rw [Measure.map_map (hτmeas lam) (measurable_pi_apply n).fst]
                        rfl
                      _ = clusteredGapLaw lam.val := by rw [hbitlaw, hτlaw]
                  have hGlin : ∀ lam n, (∫⁻ s : B, ENNReal.ofReal (G lam s n) ∂μ) =
                      ENNReal.ofReal lam.val⁻¹ := by
                    intro lam n
                    letI := (hgap lam.val lam.property).1
                    rw [← lintegral_map ENNReal.measurable_ofReal (hGmeas lam n), hGlaw]
                    have hnon : 0 ≤ᵐ[clusteredGapLaw lam.val] (fun x : ℝ => x) := by
                      have hh : ∀ᵐ x ∂clusteredGapLaw lam.val, x ∈ Set.Ioi 0 := by
                        exact (mem_ae_iff_prob_eq_one (measurableSet_Ioi)).mpr (hgap lam.val lam.property).2.1
                      filter_upwards [hh] with x hx using hx.le
                    rw [← ofReal_integral_eq_lintegral_ofReal (hgap lam.val lam.property).2.2.1 hnon,
                      (hgap lam.val lam.property).2.2.2]
                  have hPprob : ∀ lam, IsProbabilityMeasure (P lam) := by
                    intro lam
                    constructor
                    dsimp only [P]
                    rw [Measure.smul_apply, Measure.map_apply (hQmeas lam) MeasurableSet.univ,
                      Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
                    change ENNReal.ofReal lam.val * (μ.prod volume) (Dstrip lam) = 1
                    rw [Measure.prod_apply (hDstrip lam)]
                    have heq : (fun s : B => volume (Prod.mk s ⁻¹' Dstrip lam)) =
                        fun s : B => ENNReal.ofReal (G lam s 0) := by
                      funext s
                      change volume (Set.Ico (0 : ℝ) (G lam s 0)) = _
                      simp
                    rw [heq, hGlin, ← ENNReal.ofReal_mul lam.property.le]
                    rw [mul_inv_cancel₀ lam.property.ne']
                    simp
                  have hPinvariant : ∀ lam, (θ lam).Invariant (P lam) := by
                    intro lam
                    have hnonneg : ∀ t : ℝ, 0 ≤ t → Measure.map (θ lam t) (P lam) = P lam := by
                      intro t ht
                      obtain ⟨n, hn⟩ := exists_nat_gt (t / δ lam)
                      have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg ht (hδpos lam).le) hn
                      let r : ℝ := t / n
                      have hr0 : 0 ≤ r := div_nonneg ht hn0.le
                      have hrδ : r ≤ δ lam := by
                        dsimp [r]
                        apply (div_le_iff₀ hn0).mpr
                        have hh := (div_lt_iff₀ (hδpos lam)).mp hn
                        nlinarith
                      have hall : ∀ j : ℕ, Measure.map (θ lam ((j : ℝ) * r)) (P lam) = P lam := by
                        intro j
                        induction j with
                        | zero => simp [(θ lam).map_zero]
                        | succ j ih =>
                          rw [Nat.cast_succ, add_mul, one_mul, (θ lam).map_add,
                            ← Measure.map_map ((θ lam).measurable' ((j : ℝ) * r)) ((θ lam).measurable' r),
                            hPsmall lam r hr0 hrδ, ih]
                      have heq : (n : ℝ) * r = t := by
                        dsimp [r]
                        exact mul_div_cancel₀ _ hn0.ne'
                      simpa only [heq] using hall n
                    intro t
                    by_cases ht : 0 ≤ t
                    · exact hnonneg t ht
                    · have hm := hnonneg (-t) (by linarith)
                      calc
                        Measure.map (θ lam t) (P lam) = Measure.map (θ lam t) (Measure.map (θ lam (-t)) (P lam)) :=
                          congrArg (Measure.map (θ lam t)) hm.symm
                        _ = Measure.map (θ lam 0) (P lam) := by
                          rw [Measure.map_map ((θ lam).measurable' t) ((θ lam).measurable' (-t)),
                            ← (θ lam).map_add, add_neg_cancel]
                        _ = P lam := by rw [(θ lam).map_zero, Measure.map_id]
                  let reward : {lam : ℝ // 0 < lam} → Set Ω → ℝ → Ω → ℝ≥0∞ := fun lam A t ω =>
                    ∑' n : ℤ, Set.indicator (Set.Ioc (0 : ℝ) t) (fun _ => (1 : ℝ≥0∞)) (T lam n ω) *
                      Set.indicator A (fun _ => (1 : ℝ≥0∞)) (θ lam (T lam n ω) ω)
                  have hrewardMeas : ∀ lam A, MeasurableSet A → ∀ t, Measurable (reward lam A t) := by
                    intro lam A hA t
                    apply Measurable.ennreal_tsum
                    intro n
                    exact ((measurable_const.indicator measurableSet_Ioc).comp ((N lam).measurable_T n)).mul
                      ((measurable_const.indicator hA).comp ((θ lam).measurable_uncurry.comp
                        (((N lam).measurable_T n).prodMk measurable_id)))
                  have hrewardSmall : ∀ lam t, 0 < t → t ≤ δ lam → ∀ A z, z ∈ Dstrip lam →
                      reward lam A t (Q lam z) =
                        Set.indicator (Bband lam t)
                          (fun z => Set.indicator A (fun _ => (1 : ℝ≥0∞)) (ι (sh 1 z.1))) z := by
                    intro lam t ht htδ A z hz
                    have h2 : t < T lam 2 (Q lam z) := by
                      dsimp only [T]
                      rw [hQfst, hQH lam z hz]
                      have hh := hSstep (G lam z.1) 1
                      rw [hTone] at hh
                      norm_num only at hh
                      rw [hh]
                      have htg := htδ.trans (hτlower lam (z.1 1).1)
                      linarith [hz.2]
                    have hvanish : ∀ n : ℤ, n ≠ 1 →
                        Set.indicator (Set.Ioc (0 : ℝ) t) (fun _ => (1 : ℝ≥0∞)) (T lam n (Q lam z)) = 0 := by
                      intro n hn
                      apply Set.indicator_of_notMem
                      by_cases hn0 : n ≤ 0
                      · have hh := ((N lam).strictMono (Q lam z)).monotone hn0
                        have hh0 := (N lam).zero_le (Q lam z)
                        change T lam n (Q lam z) ≤ T lam 0 (Q lam z) at hh
                        intro hm
                        exact not_lt_of_ge (hh.trans hh0) hm.1
                      · have hn2 : 2 ≤ n := by omega
                        have hh := ((N lam).strictMono (Q lam z)).monotone hn2
                        change T lam 2 (Q lam z) ≤ T lam n (Q lam z) at hh
                        intro hm
                        exact not_lt_of_ge hm.2 (h2.trans_le hh)
                    dsimp only [reward]
                    rw [tsum_eq_single (1 : ℤ) (fun n hn => by rw [hvanish n hn, zero_mul])]
                    rw [hArrivalShift, hQfst]
                    have hT1 : T lam 1 (Q lam z) = G lam z.1 0 - z.2 := by
                      dsimp only [T]
                      rw [hQfst, hQH lam z hz, hTone]
                    rw [hT1]
                    by_cases hB : z ∈ Bband lam t
                    · rw [Set.indicator_of_mem hB]
                      have hmem : G lam z.1 0 - z.2 ∈ Set.Ioc (0 : ℝ) t := by
                        have hh := hB.1
                        change 0 ≤ z.2 + t - G lam z.1 0 at hh
                        exact ⟨by linarith [hz.2], by linarith⟩
                      rw [Set.indicator_of_mem hmem, one_mul]
                    · rw [Set.indicator_of_notMem hB]
                      have hnot : G lam z.1 0 - z.2 ∉ Set.Ioc (0 : ℝ) t := by
                        intro hh
                        apply hB
                        change 0 ≤ z.2 + t - G lam z.1 0 ∧ z.2 + t - G lam z.1 0 < t
                        constructor <;> linarith [hh.2, hz.2]
                      rw [Set.indicator_of_notMem hnot, zero_mul]
                  have hPalmSmall : ∀ lam A, MeasurableSet A → ∀ t, 0 < t → t ≤ δ lam →
                      (∫⁻ ω, reward lam A t ω ∂P lam) = ENNReal.ofReal (lam.val * t) * P0 A := by
                    intro lam A hA t ht htδ
                    let f : B × ℝ → ℝ≥0∞ := fun z => Set.indicator A (fun _ => (1 : ℝ≥0∞)) (ι z.1)
                    have hf : Measurable f := (measurable_const.indicator hA).comp (hιmeas.comp measurable_fst)
                    have hBD : Bband lam t ⊆ Dstrip lam := by
                      intro z hz
                      exact (hbands lam t ht.le htδ).1 ▸ Or.inr hz
                    have hmapJ := (hJmp lam t).restrict_preimage (hEband t)
                    have hint : (∫⁻ z, reward lam A t (Q lam z) ∂V.restrict (Dstrip lam)) =
                        ∫⁻ z, f z ∂V.restrict (Eband t) := by
                      calc
                        (∫⁻ z, reward lam A t (Q lam z) ∂V.restrict (Dstrip lam)) =
                            ∫⁻ z, Set.indicator (Bband lam t) (f ∘ J lam t) z ∂V.restrict (Dstrip lam) := by
                          apply lintegral_congr_ae
                          filter_upwards [ae_restrict_mem (hDstrip lam)] with z hz
                          exact hrewardSmall lam t ht htδ A z hz
                        _ = ∫⁻ z, f (J lam t z) ∂V.restrict (Bband lam t) := by
                          rw [lintegral_indicator (hBband lam t), Measure.restrict_restrict (hBband lam t),
                            Set.inter_eq_left.mpr hBD]
                          rfl
                        _ = ∫⁻ z, f z ∂V.restrict (Eband t) := hmapJ.lintegral_comp hf
                    have hEprod : Eband t = Set.univ ×ˢ Set.Ico (0 : ℝ) t := by ext z; simp [Eband]
                    have hprod : (∫⁻ z, f z ∂V.restrict (Eband t)) = ENNReal.ofReal t * P0 A := by
                      rw [hEprod, show V = μ.prod volume from rfl, ← Measure.prod_restrict,
                        Measure.restrict_univ, lintegral_prod f hf.aemeasurable]
                      simp only [f, lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
                        Real.volume_Ico, sub_zero]
                      rw [lintegral_mul_const (f := fun x : B => Set.indicator A (fun _ => (1 : ℝ≥0∞)) (ι x)) _ ((measurable_const.indicator hA).comp hιmeas)]
                      have hi : (∫⁻ s : B, Set.indicator A (fun _ => (1 : ℝ≥0∞)) (ι s) ∂μ) = P0 A := by
                        rw [← lintegral_map (measurable_const.indicator hA) hιmeas]
                        simp [lintegral_indicator, hA, P0]
                      rw [hi, mul_comm]
                    dsimp only [P]
                    rw [lintegral_smul_measure, lintegral_map (hrewardMeas lam A hA t) (hQmeas lam), hint, hprod]
                    rw [smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul lam.property.le]
                  have hIocAdd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ a : ℝ,
                      Set.indicator (Set.Ioc (0 : ℝ) (s + t)) (fun _ => (1 : ℝ≥0∞)) a =
                        Set.indicator (Set.Ioc (0 : ℝ) s) (fun _ => (1 : ℝ≥0∞)) a +
                        Set.indicator (Set.Ioc (0 : ℝ) t) (fun _ => (1 : ℝ≥0∞)) (a - s) := by
                    intro s t hs ht a
                    by_cases ha : 0 < a
                    · by_cases has : a ≤ s
                      · have h1 : a ∈ Set.Ioc (0 : ℝ) s := ⟨ha, has⟩
                        have h2 : a ∈ Set.Ioc (0 : ℝ) (s + t) := ⟨ha, by linarith⟩
                        have h3 : a - s ∉ Set.Ioc (0 : ℝ) t := by rintro ⟨hh, _⟩; linarith
                        simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_notMem h3]
                      · have h1 : a ∉ Set.Ioc (0 : ℝ) s := fun h => has h.2
                        by_cases hab : a ≤ s + t
                        · have h2 : a ∈ Set.Ioc (0 : ℝ) (s + t) := ⟨ha, hab⟩
                          have h3 : a - s ∈ Set.Ioc (0 : ℝ) t := ⟨by linarith, by linarith⟩
                          simp [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Set.indicator_of_mem h3]
                        · have h2 : a ∉ Set.Ioc (0 : ℝ) (s + t) := fun h => hab h.2
                          have h3 : a - s ∉ Set.Ioc (0 : ℝ) t := by rintro ⟨_, hh⟩; linarith
                          simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem h3]
                    · have h1 : a ∉ Set.Ioc (0 : ℝ) s := fun h => ha h.1
                      have h2 : a ∉ Set.Ioc (0 : ℝ) (s + t) := fun h => ha h.1
                      have h3 : a - s ∉ Set.Ioc (0 : ℝ) t := by rintro ⟨hh, _⟩; linarith
                      simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem h3]
                  have hrewardAdd : ∀ lam A s t, 0 ≤ s → 0 ≤ t → ∀ ω,
                      reward lam A (s + t) ω = reward lam A s ω + reward lam A t (θ lam s ω) := by
                    intro lam A s t hs ht ω
                    let k := K lam ω.1 (H lam ω + s)
                    have hpath : ∀ n, θ lam (T lam n (θ lam s ω)) (θ lam s ω) =
                        θ lam (T lam (n + k) ω) ω := by
                      intro n
                      rw [hTshift]
                      change (θ lam (T lam (n + k) ω - s) ∘ θ lam s) ω = _
                      rw [← (θ lam).map_add, sub_add_cancel]
                    have hreindex : reward lam A t (θ lam s ω) = ∑' n : ℤ,
                        Set.indicator (Set.Ioc (0 : ℝ) t) (fun _ => (1 : ℝ≥0∞)) (T lam n ω - s) *
                          Set.indicator A (fun _ => (1 : ℝ≥0∞)) (θ lam (T lam n ω) ω) := by
                      dsimp only [reward]
                      simp_rw [hpath, hTshift]
                      exact (Equiv.addRight k).tsum_eq (fun n : ℤ =>
                      Set.indicator (Set.Ioc (0 : ℝ) t) (fun _ => (1 : ℝ≥0∞)) (T lam n ω - s) *
                        Set.indicator A (fun _ => (1 : ℝ≥0∞)) (θ lam (T lam n ω) ω))
                    rw [hreindex]
                    dsimp only [reward]
                    rw [← ENNReal.tsum_add]
                    apply tsum_congr
                    intro n
                    rw [hIocAdd s t hs ht, add_mul]
                  have hrewardMeanAdd : ∀ lam A, MeasurableSet A → ∀ s t, 0 ≤ s → 0 ≤ t →
                      (∫⁻ ω, reward lam A (s + t) ω ∂P lam) =
                        (∫⁻ ω, reward lam A s ω ∂P lam) + (∫⁻ ω, reward lam A t ω ∂P lam) := by
                    intro lam A hA s t hs ht
                    simp_rw [hrewardAdd lam A s t hs ht]
                    rw [lintegral_add_left (hrewardMeas lam A hA s)]
                    rw [(show MeasurePreserving (θ lam s) (P lam) (P lam) from
                      ⟨(θ lam).measurable' s, hPinvariant lam s⟩).lintegral_comp (hrewardMeas lam A hA t)]
                  have hPalm : ∀ lam, PalmQueueing.Palm.IsPalmProbability (θ lam) (N lam) (P lam) P0 lam.val := by
                    intro lam
                    refine ⟨inferInstance, ?_⟩
                    intro A hA t ht
                    obtain ⟨n, hn⟩ := exists_nat_gt (t / δ lam)
                    have hn0 : (0 : ℝ) < n := (div_pos ht (hδpos lam)).trans hn
                    let r : ℝ := t / n
                    have hr0 : 0 < r := div_pos ht hn0
                    have hrδ : r ≤ δ lam := by
                      dsimp [r]
                      apply (div_le_iff₀ hn0).mpr
                      have hh := (div_lt_iff₀ (hδpos lam)).mp hn
                      nlinarith
                    have hall : ∀ j : ℕ, (∫⁻ ω, reward lam A ((j : ℝ) * r) ω ∂P lam) =
                        ENNReal.ofReal (lam.val * ((j : ℝ) * r)) * P0 A := by
                      intro j
                      induction j with
                      | zero => simp [reward]
                      | succ j ih =>
                        rw [Nat.cast_succ, add_mul, one_mul,
                          hrewardMeanAdd lam A hA ((j : ℝ) * r) r (mul_nonneg (Nat.cast_nonneg _) hr0.le) hr0.le,
                          ih, hPalmSmall lam A hA r hr0 hrδ, mul_add,
                          ENNReal.ofReal_add (mul_nonneg lam.property.le
                            (mul_nonneg (Nat.cast_nonneg _) hr0.le)) (mul_nonneg lam.property.le hr0.le), add_mul]
                    have heq : (n : ℝ) * r = t := by dsimp [r]; exact mul_div_cancel₀ _ hn0.ne'
                    have hh := hall n
                    rw [heq] at hh
                    exact hh.symm
                  have hIntensity : ∀ lam, PalmQueueing.Palm.IsIntensity (N lam) (P lam) lam.val := by
                    intro lam
                    refine ⟨lam.property, ?_⟩
                    have hh := (hPalm lam).2 Set.univ MeasurableSet.univ 1 (by norm_num)
                    have heq : (fun ω => reward lam Set.univ 1 ω) =
                        fun ω => (N lam).count ω (Set.Ioc (0 : ℝ) 1) := by
                      funext ω
                      simp only [reward, Set.indicator_univ, Pi.one_apply, mul_one,
                        PalmQueueing.Palm.PointProcess.count, Measure.sum_apply _ measurableSet_Ioc,
                        Measure.dirac_apply' _ measurableSet_Ioc]
                      rfl
                    simp only [mul_one, measure_univ] at hh
                    change ENNReal.ofReal lam.val = ∫⁻ ω, reward lam Set.univ 1 ω ∂P lam at hh
                    rw [heq] at hh
                    exact hh
                  let palm : {lam : ℝ // 0 < lam} → PalmQueueing.Palm.PalmSetting Ω := fun lam =>
                    { θ := θ lam
                      N := N lam
                      P := P lam
                      P0 := P0
                      lam := lam.val
                      isProb := hPprob lam
                      invariant := hPinvariant lam
                      compatible := hNcompat lam
                      intensity := hIntensity lam
                      palm := hPalm lam }
                  have hseqMeas : ∀ lam, Measurable (fun ω : Ω => fun n : ℤ =>
                      (T lam (n + 1) ω - T lam n ω, mark n ω)) := by
                    intro lam
                    apply measurable_pi_iff.mpr
                    intro n
                    exact (((N lam).measurable_T (n + 1)).sub ((N lam).measurable_T n)).prodMk (hmarkmeas n)
                  have hjointlaw : ∀ lam, Measure.map
                      (fun z : Bool × (CarlssonPartition.Equitable.Plane × NNReal) => (τ lam z.1, z.2))
                      (β.prod M.orderLaw) = (clusteredGapLaw lam.val).prod M.orderLaw := by
                    intro lam
                    change Measure.map (Prod.map (τ lam) id) (β.prod M.orderLaw) = _
                    rw [← Measure.map_prod_map β M.orderLaw (hτmeas lam) measurable_id, hτlaw, Measure.map_id]
                  have hseqLaw : ∀ lam, Measure.map (fun ω : Ω => fun n : ℤ =>
                      (T lam (n + 1) ω - T lam n ω, mark n ω)) P0 =
                        letI := (hgap lam.val lam.property).1
                        Measure.infinitePi (fun _ : ℤ => (clusteredGapLaw lam.val).prod M.orderLaw) := by
                    intro lam
                    letI := (hgap lam.val lam.property).1
                    dsimp only [P0]
                    rw [Measure.map_map (hseqMeas lam) hιmeas]
                    have heq : (fun ω : Ω => fun n : ℤ =>
                        (T lam (n + 1) ω - T lam n ω, mark n ω)) ∘ ι =
                          fun s : B => fun n : ℤ => (τ lam (s n).1, (s n).2) := by
                      funext s n
                      apply Prod.ext
                      · change (S (G lam s) (n + 1) - G lam s 0 * 0) -
                          (S (G lam s) n - G lam s 0 * 0) = τ lam (s n).1
                        rw [hSstep]
                        dsimp only [G]
                        ring
                      · rfl
                    rw [heq]
                    change Measure.map (fun s : B => fun n : ℤ => (τ lam (s n).1, (s n).2))
                      (Measure.infinitePi (fun _ : ℤ => β.prod M.orderLaw)) = _
                    have hf : ∀ n : ℤ, Measurable (fun z : Bool ×
                        (CarlssonPartition.Equitable.Plane × NNReal) => (τ lam z.1, z.2)) :=
                      fun _ => ((hτmeas lam).comp measurable_fst).prodMk measurable_snd
                    rw [Measure.infinitePi_map_pi (fun _ : ℤ => β.prod M.orderLaw) hf]
                    simp_rw [hjointlaw]
                  have hAtArrival : ∀ lam, ∀ᵐ ω ∂P0, T lam 0 ω = 0 := by
                    intro lam
                    change ∀ᵐ ω ∂Measure.map ι μ, T lam 0 ω = 0
                    apply (ae_map_iff hιmeas.aemeasurable
                      (measurableSet_eq_fun ((N lam).measurable_T 0) measurable_const)).mpr
                    filter_upwards [] with s
                    change T lam 0 (ι s) = 0
                    simp [T, H, ι, hSz]
                  let renewal : {lam : ℝ // 0 < lam} →
                      MarkedRenewal Ω (CarlssonPartition.Equitable.Plane × NNReal) := fun lam =>
                    { palm := palm lam
                      mark := mark
                      marks_shift := hmarksShift lam
                      gapLaw := clusteredGapLaw lam.val
                      markLaw := M.orderLaw
                      gap_probability := (hgap lam.val lam.property).1
                      mark_probability := inferInstance
                      gap_positive := (hgap lam.val lam.property).2.1
                      gap_integrable := (hgap lam.val lam.property).2.2.1
                      gap_mean := (hgap lam.val lam.property).2.2.2
                      at_arrival := hAtArrival lam
                      measurable_sequence := hseqMeas lam
                      renewal_law := hseqLaw lam }
                  let A : M.InputFamily Ω :=
                    { input := fun lam => { renewal := renewal lam, mark_law := rfl }
                      intensity := fun _ => rfl }
                  let alpha : ℝ → ℝ → ℝ := fun d t =>
                    max 0 (min 1 (min (100 * (t - d)) (100 * (d + 51 / 50 - t))))
                  let pos : ℝ → CarlssonPartition.Equitable.Plane → ℝ → CarlssonPartition.Equitable.Plane :=
                    fun d x t => M.spatial.x0 + alpha d t • (x - M.spatial.x0)
                  have halphaLip : ∀ d, LipschitzWith 100 (alpha d) := by
                    intro d
                    have hf : LipschitzWith 100 (fun t : ℝ => 100 * (t - d)) := by
                      apply LipschitzWith.of_dist_le_mul
                      intro x y
                      norm_num only [NNReal.coe_ofNat, Real.dist_eq]
                      rw [show 100 * (x - d) - 100 * (y - d) = 100 * (x - y) by ring, abs_mul]
                      norm_num
                    have hg : LipschitzWith 100 (fun t : ℝ => 100 * (d + 51 / 50 - t)) := by
                      apply LipschitzWith.of_dist_le_mul
                      intro x y
                      norm_num only [NNReal.coe_ofNat, Real.dist_eq]
                      rw [show 100 * (d + 51 / 50 - x) - 100 * (d + 51 / 50 - y) =
                        -100 * (x - y) by ring, abs_mul]
                      norm_num
                    simpa only [alpha, max_self, max_eq_right (show (0 : NNReal) ≤ 100 by norm_num)] using
                      (LipschitzWith.const (0 : ℝ)).max ((LipschitzWith.const (1 : ℝ)).min (hf.min hg))
                  have hposLip : ∀ d x, x ∈ M.spatial.R → LipschitzWith 1 (pos d x) := by
                    intro d x hx
                    apply LipschitzWith.of_dist_le_mul
                    intro a b
                    have hsmallx : ‖x - M.spatial.x0‖ ≤ (1 / 100 : ℝ) := by
                      simpa only [Metric.mem_closedBall, dist_eq_norm] using hsmall hx
                    have ha := (halphaLip d).dist_le_mul a b
                    norm_num only [NNReal.coe_ofNat, Real.dist_eq] at ha
                    have heq : pos d x a - pos d x b = (alpha d a - alpha d b) • (x - M.spatial.x0) := by
                      dsimp only [pos]
                      module
                    rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs]
                    norm_num only [NNReal.coe_one, one_mul]
                    have h1 := mul_le_mul_of_nonneg_right ha (norm_nonneg (x - M.spatial.x0))
                    have h2 := mul_le_mul_of_nonneg_left hsmallx (mul_nonneg (show (0 : ℝ) ≤ 100 by norm_num)
                      (dist_nonneg (x := a) (y := b)))
                    rw [Real.dist_eq] at h2
                    rw [Real.dist_eq]
                    nlinarith
                  have halphaStart : ∀ d, alpha d d = 0 := by intro d; norm_num [alpha]
                  have halphaEnd : ∀ d, alpha d (d + 51 / 50) = 0 := by intro d; norm_num [alpha]
                  have halphaService : ∀ d s, s ∈ Set.Icc (d + 1 / 100) (d + 1 / 100 + 1) → alpha d s = 1 := by
                    intro d s hs'
                    have h1 : 1 ≤ 100 * (s - d) := by linarith [hs'.1]
                    have h2 : 1 ≤ 100 * (d + 51 / 50 - s) := by linarith [hs'.2]
                    dsimp only [alpha]
                    rw [min_eq_left (le_min h1 h2)]
                    norm_num
                  let trip : (ℤ → Request CarlssonPartition.Equitable.Plane) → ℤ → ℝ →
                      DepotTour CarlssonPartition.Equitable.Plane := fun r j d =>
                    { orders := [j]
                      departure := d
                      returned := d + 51 / 50
                      start := fun _ => d + 1 / 100
                      position := pos d (r j).location }
                  have htripFeas : ∀ r j d, (r j).arrival ≤ d → (r j).location ∈ M.spatial.R →
                      (r j).duration = 1 → (trip r j d).Feasible M.spatial.x0 M.spatial.v M.spatial.q r := by
                    intro r j d har hx hd
                    refine ⟨by simp [trip], by simp [trip], by simp [trip, hq], by dsimp [trip]; linarith,
                      ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · intro k hk
                      simpa [trip] using (show (r k).arrival ≤ d from by
                        have hh : k = j := by simpa [trip] using hk
                        simpa [hh] using har)
                    · simp [trip, pos, halphaStart]
                    · simp [trip, pos, halphaEnd]
                    · simpa only [hv, Real.toNNReal_one] using (hposLip d (r j).location hx).lipschitzOnWith
                    · intro i
                      change Fin 1 at i
                      have hi : i = 0 := Subsingleton.elim _ _
                      subst i
                      simp only [trip, List.get_cons_zero, hd, NNReal.coe_one]
                      refine ⟨by linarith, by linarith, ?_⟩
                      intro s hs'
                      dsimp only [pos]
                      rw [halphaService d s hs', one_smul]
                      abel
                    · intro i k hik
                      change Fin 1 at i k
                      have hi : i = k := Subsingleton.elim _ _
                      subst k
                      exact (lt_irrefl i hik).elim
                  let W : (ℤ → Request CarlssonPartition.Equitable.Plane) → ℤ → ℝ≥0∞ := fun r j =>
                    ⨆ k : ℕ, ENNReal.ofReal ((r (j - 2 * (k : ℤ))).arrival + (51 / 50 : ℝ) * k - (r j).arrival)
                  let dep : (ℤ → Request CarlssonPartition.Equitable.Plane) → ℤ → ℝ := fun r j =>
                    (r j).arrival + (W r j).toReal
                  let driver : ℤ → Fin M.spatial.m := fun j =>
                    ⟨(j % 2).toNat, by
                      have h1 := Int.emod_nonneg j (show (2 : ℤ) ≠ 0 by norm_num)
                      have h2 := Int.emod_lt_of_pos j (show (0 : ℤ) < 2 by norm_num)
                      omega⟩
                  let run : (ℤ → Request CarlssonPartition.Equitable.Plane) → RoutingSchedule CarlssonPartition.Equitable.Plane M.spatial.m :=
                    fun r => { tour := fun i j => if i = driver j ∧ W r j ≠ ⊤ then some (trip r j (dep r j)) else none }
                  have hrunTour : ∀ r i j t, (run r).tour i j = some t ↔
                      i = driver j ∧ W r j ≠ ⊤ ∧ t = trip r j (dep r j) := by
                    intro r i j t
                    dsimp only [run]
                    split_ifs with h
                    · simp only [Option.some.injEq]
                      exact ⟨fun ht => ⟨h.1, h.2, ht.symm⟩, fun hh => hh.2.2.symm⟩
                    · simp only [Option.noConfusion, false_iff]
                      exact fun hh => h ⟨hh.1, hh.2.1⟩
                  have hdepArrival : ∀ r j, (r j).arrival ≤ dep r j := by
                    intro r j
                    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
                  have hrunWaiting : ∀ r j, (run r).waiting r j = W r j + ENNReal.ofReal (1 / 100 : ℝ) := by
                    intro r j
                    by_cases hW : W r j = ⊤
                    · rw [hW, top_add]
                      apply top_unique
                      apply le_iInf
                      intro i
                      apply le_iInf
                      intro n
                      apply le_iInf
                      intro t
                      apply le_iInf
                      intro ht
                      obtain ⟨_, hn, rfl⟩ := (hrunTour r i n t).mp ht
                      apply le_iInf
                      intro a
                      apply le_iInf
                      intro ha
                      have hj : n = j := by simpa [trip] using ha
                      exact (hn (hj ▸ hW)).elim
                    · have hv' : (trip r j (dep r j)).orders.get ⟨0, by simp [trip]⟩ = j := by simp [trip]
                      have ht : (run r).tour (driver j) j = some (trip r j (dep r j)) :=
                        (hrunTour r _ _ _).mpr ⟨rfl, hW, rfl⟩
                      have heq : ENNReal.ofReal ((trip r j (dep r j)).start ⟨0, by simp [trip]⟩ - (r j).arrival) =
                          W r j + ENNReal.ofReal (1 / 100 : ℝ) := by
                        change ENNReal.ofReal ((r j).arrival + (W r j).toReal + 1 / 100 - (r j).arrival) = _
                        rw [show (r j).arrival + (W r j).toReal + 1 / 100 - (r j).arrival =
                          (W r j).toReal + 1 / 100 by ring,
                          ENNReal.ofReal_add ENNReal.toReal_nonneg (by norm_num), ENNReal.ofReal_toReal hW]
                      apply le_antisymm
                      · exact iInf_le_of_le (driver j) (iInf_le_of_le j (iInf_le_of_le (trip r j (dep r j))
                          (iInf_le_of_le ht (iInf_le_of_le ⟨0, by simp [trip]⟩ (iInf_le_of_le hv' heq.le)))))
                      · apply le_iInf
                        intro i
                        apply le_iInf
                        intro n
                        apply le_iInf
                        intro t
                        apply le_iInf
                        intro ht'
                        obtain ⟨_, _, rfl⟩ := (hrunTour r i n t).mp ht'
                        apply le_iInf
                        intro a
                        apply le_iInf
                        intro ha
                        have hj : n = j := by simpa [trip] using ha
                        subst n
                        change Fin 1 at a
                        have ha0 : a = ⟨0, by simp [trip]⟩ := Subsingleton.elim _ _
                        subst a
                        exact heq.ge
                  have hhistory : ∀ (r r' : ℤ → Request CarlssonPartition.Equitable.Plane) t,
                      arrivalHistory r t = arrivalHistory r' t → ∀ j, (r j).arrival ≤ t →
                        (r' j).arrival = (r j).arrival ∧ (r' j).location = (r j).location := by
                    intro r r' t heq j hj
                    have hz : (j, (r j).arrival, (r j).location) ∈ arrivalHistory r t := ⟨hj, rfl, rfl⟩
                    rw [heq] at hz
                    exact ⟨hz.2.1.symm, hz.2.2.symm⟩
                  have hWpast : ∀ (r r' : ℤ → Request CarlssonPartition.Equitable.Plane) t,
                      IsRequestStream r → arrivalHistory r t = arrivalHistory r' t →
                        ∀ j, (r j).arrival ≤ t → W r j = W r' j ∧ dep r j = dep r' j ∧
                          trip r j (dep r j) = trip r' j (dep r' j) := by
                    intro r r' t hr heq j hj
                    have harr := (hhistory r r' t heq j hj).1
                    have hloc := (hhistory r r' t heq j hj).2
                    have hw : W r j = W r' j := by
                      apply iSup_congr
                      intro k
                      have hp : (r (j - 2 * (k : ℤ))).arrival ≤ t :=
                        (hr.1.monotone (by omega)).trans hj
                      rw [(hhistory r r' t heq (j - 2 * (k : ℤ)) hp).1, harr]
                    have hd : dep r j = dep r' j := by dsimp only [dep]; rw [harr, hw]
                    refine ⟨hw, hd, ?_⟩
                    dsimp only [trip]
                    rw [hd, hloc]
                  have hrunPast : ∀ (r r' : ℤ → Request CarlssonPartition.Equitable.Plane) t,
                      IsRequestStream r → arrivalHistory r t = arrivalHistory r' t →
                        ∀ i j u, (run r).tour i j = some u → u.departure ≤ t → (run r').tour i j = some u := by
                    intro r r' t hr heq i j u hu hdep
                    obtain ⟨hi, hW, rfl⟩ := (hrunTour r i j u).mp hu
                    have hj : (r j).arrival ≤ t := (hdepArrival r j).trans hdep
                    obtain ⟨hw, hd, ht⟩ := hWpast r r' t hr heq j hj
                    apply (hrunTour r' i j _).mpr
                    exact ⟨hi, hw ▸ hW, ht⟩
                  have hrunStartGe : ∀ r i n u, (run r).tour i n = some u → ∀ a : Fin u.orders.length,
                      u.departure ≤ u.start a := by
                    intro r i n u hu a
                    obtain ⟨_, _, rfl⟩ := (hrunTour r i n u).mp hu
                    dsimp only [trip]
                    linarith
                  have hrunReturnGe : ∀ r i n u, (run r).tour i n = some u → u.departure ≤ u.returned := by
                    intro r i n u hu
                    obtain ⟨_, _, rfl⟩ := (hrunTour r i n u).mp hu
                    dsimp only [trip]
                    linarith
                  have hrunEventsPast : ∀ r r' t, IsRequestStream r → IsRequestStream r' →
                      arrivalHistory r t = arrivalHistory r' t →
                        ∀ e s, s ≤ t → ((run r).Occurs e s ↔ (run r').Occurs e s) := by
                    intro r r' t hr hr' heq e s hs'
                    have hforward : ∀ (a b : ℤ → Request CarlssonPartition.Equitable.Plane),
                        IsRequestStream a → arrivalHistory a t = arrivalHistory b t →
                        (run a).Occurs e s → (run b).Occurs e s := by
                      intro a b ha hab he
                      cases e with
                      | load i orders =>
                        obtain ⟨n, u, hu, hd, ho⟩ := he
                        exact ⟨n, u, hrunPast a b t ha hab i n u hu (hd.le.trans hs'), hd, ho⟩
                      | start i j =>
                        obtain ⟨n, u, hu, k, hj, hk⟩ := he
                        refine ⟨n, u, hrunPast a b t ha hab i n u hu ?_, k, hj, hk⟩
                        exact (hrunStartGe a i n u hu k).trans (hk.le.trans hs')
                      | returned i =>
                        obtain ⟨n, u, hu, hret⟩ := he
                        exact ⟨n, u, hrunPast a b t ha hab i n u hu
                          ((hrunReturnGe a i n u hu).trans (hret.le.trans hs')), hret⟩
                    exact ⟨hforward r r' hr heq, hforward r' r hr' heq.symm⟩
                  have hrunOccPast : ∀ r r' t, IsRequestStream r → IsRequestStream r' →
                      arrivalHistory r t = arrivalHistory r' t →
                        ∀ i s x, s ≤ t → ((run r).Occupies i s x ↔ (run r').Occupies i s x) := by
                    intro r r' t hr hr' heq i s x hs'
                    constructor
                    · rintro ⟨n, u, hu, hs, hx⟩
                      exact ⟨n, u, hrunPast r r' t hr heq i n u hu (hs.1.trans hs'), hs, hx⟩
                    · rintro ⟨n, u, hu, hs, hx⟩
                      exact ⟨n, u, hrunPast r' r t hr' heq.symm i n u hu (hs.1.trans hs'), hs, hx⟩
                  let rule : RoutingRule CarlssonPartition.Equitable.Plane ℝ M.spatial.m :=
                    { run := fun r _ => run r
                      stage := fun _ _ _ _ => 0 }
                  have hcausal : rule.Nonanticipative := by
                    intro r r' u t n hr hr' heq _
                    refine ⟨?_, ?_, ?_⟩
                    · intro e s hs'
                      exact hrunEventsPast r r' t hr hr' heq e s hs'.le
                    · intro e k hk
                      exact and_congr (hrunEventsPast r r' t hr hr' heq e t le_rfl) Iff.rfl
                    · exact hrunOccPast r r' t hr hr' heq
                  have hWterm : ∀ r j (k : ℕ), ENNReal.ofReal ((r (j - 2 * (k : ℤ))).arrival +
                      (51 / 50 : ℝ) * k - (r j).arrival) ≤ W r j := by
                    intro r j k
                    exact le_iSup (fun k : ℕ => ENNReal.ofReal
                      ((r (j - 2 * (k : ℤ))).arrival + (51 / 50 : ℝ) * k - (r j).arrival)) k
                  have hdepStep : ∀ r j (n : ℕ), W r (j + 2 * (n : ℤ)) ≠ ⊤ →
                      dep r j + (51 / 50 : ℝ) * n ≤ dep r (j + 2 * (n : ℤ)) := by
                    intro r j n hn
                    let b : ℝ := (W r (j + 2 * (n : ℤ))).toReal +
                      (r (j + 2 * (n : ℤ))).arrival - (r j).arrival - (51 / 50 : ℝ) * n
                    have hb : ∀ k : ℕ, (r (j - 2 * (k : ℤ))).arrival + (51 / 50 : ℝ) * k - (r j).arrival ≤ b := by
                      intro k
                      have hh := (ENNReal.ofReal_le_iff_le_toReal hn).mp (hWterm r (j + 2 * (n : ℤ)) (k + n))
                      rw [Nat.cast_add, show j + 2 * (n : ℤ) - 2 * ((k : ℤ) + n) = j - 2 * (k : ℤ) by ring] at hh
                      push_cast at hh
                      dsimp only [b]
                      nlinarith
                    have hb0 : 0 ≤ b := by simpa using hb 0
                    have hw : W r j ≤ ENNReal.ofReal b := iSup_le fun k => ENNReal.ofReal_le_ofReal (hb k)
                    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hw
                    rw [ENNReal.toReal_ofReal hb0] at hh
                    dsimp only [b] at hh
                    dsimp only [dep]
                    linarith
                  have hrunNonoverlap : ∀ r i n k u w, n ≠ k →
                      (run r).tour i n = some u → (run r).tour i k = some w →
                        u.returned ≤ w.departure ∨ w.returned ≤ u.departure := by
                    intro r i n k u w hnk hu hw
                    obtain ⟨hi, hWn, rfl⟩ := (hrunTour r i n u).mp hu
                    obtain ⟨hi', hWk, rfl⟩ := (hrunTour r i k w).mp hw
                    have hmod : n % 2 = k % 2 := by
                      have hh := congrArg Fin.val (hi.symm.trans hi')
                      dsimp only [driver] at hh
                      have hn0 := Int.emod_nonneg n (show (2 : ℤ) ≠ 0 by norm_num)
                      have hk0 := Int.emod_nonneg k (show (2 : ℤ) ≠ 0 by norm_num)
                      omega
                    have hforward : ∀ j l : ℤ, j < l → j % 2 = l % 2 → W r l ≠ ⊤ →
                        dep r j + 51 / 50 ≤ dep r l := by
                      intro j l hjl hmod' hWl
                      obtain ⟨a, ha, heq⟩ : ∃ a : ℕ, 1 ≤ a ∧ j + 2 * (a : ℤ) = l := by
                        refine ⟨((l - j) / 2).toNat, ?_, ?_⟩ <;> omega
                      rw [← heq] at hWl ⊢
                      have hh := hdepStep r j a hWl
                      have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
                      calc
                        dep r j + 51 / 50 = dep r j + (51 / 50 : ℝ) * 1 := by ring
                        _ ≤ dep r j + (51 / 50 : ℝ) * a :=
                          add_le_add (le_refl (dep r j)) (mul_le_mul_of_nonneg_left ha'
                            (show (0 : ℝ) ≤ 51 / 50 by norm_num))
                        _ ≤ dep r (j + 2 * (a : ℤ)) := hh
                    dsimp only [trip]
                    rcases lt_or_gt_of_ne hnk with h | h
                    · exact Or.inl (hforward n k h hmod hWk)
                    · exact Or.inr (hforward k n h hmod.symm hWn)
                  have hrunFeasible : ∀ r, (∀ j, W r j ≠ ⊤) →
                      (∀ j, (r j).location ∈ M.spatial.R ∧ (r j).duration = 1) →
                        (run r).Feasible M.spatial.x0 M.spatial.v M.spatial.q r := by
                    intro r hW hgood
                    refine ⟨?_, hrunNonoverlap r, ?_, ?_⟩
                    · intro i j u hu
                      obtain ⟨_, _, rfl⟩ := (hrunTour r i j u).mp hu
                      exact htripFeas r j (dep r j) (hdepArrival r j) (hgood j).1 (hgood j).2
                    · intro j
                      refine ⟨(driver j, j), ?_, ?_⟩
                      · exact ⟨trip r j (dep r j), (hrunTour r _ _ _).mpr ⟨rfl, hW j, rfl⟩, by simp [trip]⟩
                      · intro slot hslot
                        obtain ⟨u, hu, hj⟩ := hslot
                        obtain ⟨hi, _, rfl⟩ := (hrunTour r slot.1 slot.2 u).mp hu
                        have hn : slot.2 = j := (show j = slot.2 from by simpa [trip] using hj).symm
                        apply Prod.ext
                        · simpa [hn] using hi
                        · exact hn
                    · intro a b
                      let Sslots : Set (Fin M.spatial.m × ℤ) := {slot | ∃ u,
                        (run r).tour slot.1 slot.2 = some u ∧ u.departure ∈ Set.Icc a b}
                      let f : Fin M.spatial.m × ℤ → Fin M.spatial.m × ℤ := fun slot =>
                        (slot.1, Int.floor (dep r slot.2))
                      have himage : f '' Sslots ⊆ Set.univ ×ˢ Set.Icc (Int.floor a) (Int.floor b) := by
                        rintro z ⟨slot, hs', rfl⟩
                        obtain ⟨u, hu, hab⟩ := hs'
                        obtain ⟨_, _, rfl⟩ := (hrunTour r slot.1 slot.2 u).mp hu
                        exact ⟨Set.mem_univ _, Int.floor_mono hab.1, Int.floor_mono hab.2⟩
                      have hfin : (f '' Sslots).Finite :=
                        (Set.finite_univ.prod (Set.finite_Icc (Int.floor a) (Int.floor b))).subset himage
                      apply hfin.of_finite_image
                      intro x hx y hy hxy
                      change (x.1, Int.floor (dep r x.2)) = (y.1, Int.floor (dep r y.2)) at hxy
                      have hxy' : x.1 = y.1 ∧ Int.floor (dep r x.2) = Int.floor (dep r y.2) := Prod.mk.inj hxy
                      obtain ⟨hi, hf⟩ := hxy'
                      apply Prod.ext hi
                      by_contra hn
                      obtain ⟨u, hu, _⟩ := hx
                      obtain ⟨w, hw, _⟩ := hy
                      rw [← hi] at hw
                      have hno := hrunNonoverlap r x.1 x.2 y.2 u w hn hu hw
                      obtain ⟨_, _, rfl⟩ := (hrunTour r x.1 x.2 u).mp hu
                      obtain ⟨_, _, rfl⟩ := (hrunTour r x.1 y.2 w).mp hw
                      have hxl := Int.floor_le (dep r x.2)
                      have hxu := Int.lt_floor_add_one (dep r x.2)
                      have hyl := Int.floor_le (dep r y.2)
                      have hyu := Int.lt_floor_add_one (dep r y.2)
                      rw [hf] at hxl hxu
                      dsimp only [trip] at hno
                      rcases hno with h | h <;> linarith
                  have hWmeas : ∀ lam j, Measurable (fun ω : Ω => W ((renewal lam).request ω) j) := by
                    intro lam j
                    apply Measurable.iSup
                    intro k
                    exact ENNReal.measurable_ofReal.comp
                      ((((N lam).measurable_T (j - 2 * (k : ℤ))).add_const ((51 / 50 : ℝ) * k)).sub
                        ((N lam).measurable_T j))
                  have hdepMeas : ∀ lam j, Measurable (fun ω : Ω => dep ((renewal lam).request ω) j) := by
                    intro lam j
                    exact ((N lam).measurable_T j).add (ENNReal.measurable_toReal.comp (hWmeas lam j))
                  have hposMeas : ∀ lam j, Measurable (fun z : ℝ × Ω =>
                      pos (dep ((renewal lam).request z.2) j) ((renewal lam).request z.2 j).location z.1) := by
                    intro lam j
                    have hd : Measurable (fun z : ℝ × Ω => dep ((renewal lam).request z.2) j) :=
                      (hdepMeas lam j).comp measurable_snd
                    have hx : Measurable (fun z : ℝ × Ω => ((renewal lam).request z.2 j).location) :=
                      (hmarkmeas j).fst.comp measurable_snd
                    dsimp only [pos, alpha]
                    exact measurable_const.add
                      ((measurable_const.max (measurable_const.min
                        ((measurable_const.mul (measurable_fst.sub hd)).min
                          (measurable_const.mul ((hd.add_const (51 / 50 : ℝ)).sub measurable_fst))))).smul
                        (hx.sub measurable_const))
                  have hrunExists : ∀ r i j (F : DepotTour CarlssonPartition.Equitable.Plane → Prop),
                      (∃ u, (run r).tour i j = some u ∧ F u) ↔
                        (i = driver j ∧ W r j ≠ ⊤) ∧ F (trip r j (dep r j)) := by
                    intro r i j F
                    constructor
                    · rintro ⟨u, hu, hF⟩
                      obtain ⟨hi, hW, rfl⟩ := (hrunTour r i j u).mp hu
                      exact ⟨⟨hi, hW⟩, hF⟩
                    · rintro ⟨⟨hi, hW⟩, hF⟩
                      exact ⟨trip r j (dep r j), (hrunTour r i j _).mpr ⟨hi, hW, rfl⟩, hF⟩
                  let Eflex : ∀ lam, Execution (renewal lam) M.spatial.m := fun lam =>
                    { schedule := fun ω => run ((renewal lam).request ω) }
                  have hEventsMeas : ∀ lam, (Eflex lam).MeasurableEvents := by
                    intro lam i j
                    have hc : MeasurableSet {ω : Ω | i = driver j ∧ W ((renewal lam).request ω) j ≠ ⊤} :=
                      MeasurableSet.const _ |>.inter (measurableSet_eq_fun (hWmeas lam j) measurable_const).compl
                    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
                    · have heq : {ω | (run ((renewal lam).request ω)).tour i j ≠ none} =
                          {ω : Ω | i = driver j ∧ W ((renewal lam).request ω) j ≠ ⊤} := by
                        ext ω
                        change (if i = driver j ∧ W ((renewal lam).request ω) j ≠ ⊤ then
                          some (trip ((renewal lam).request ω) j (dep ((renewal lam).request ω) j)) else none) ≠ none ↔
                            i = driver j ∧ W ((renewal lam).request ω) j ≠ ⊤
                        by_cases h : i = driver j ∧ W ((renewal lam).request ω) j ≠ ⊤
                        · rw [if_pos h]
                          exact ⟨fun _ => h, fun _ => Option.some_ne_none _⟩
                        · rw [if_neg h]
                          exact ⟨fun hh => (hh rfl).elim, fun hh => (h hh).elim⟩
                      change MeasurableSet {ω | (run ((renewal lam).request ω)).tour i j ≠ none}
                      rw [heq]
                      exact hc
                    · intro B hB
                      change MeasurableSet {ω | ∃ u, (run ((renewal lam).request ω)).tour i j = some u ∧ u.departure ∈ B}
                      simp_rw [hrunExists]
                      exact hc.inter (hdepMeas lam j hB)
                    · intro B hB
                      change MeasurableSet {ω | ∃ u, (run ((renewal lam).request ω)).tour i j = some u ∧ u.returned ∈ B}
                      simp_rw [hrunExists]
                      exact hc.inter (((hdepMeas lam j).add_const (51 / 50 : ℝ)) hB)
                    · intro orders
                      change MeasurableSet {ω | ∃ u, (run ((renewal lam).request ω)).tour i j = some u ∧ u.orders = orders}
                      simp_rw [hrunExists]
                      change MeasurableSet {ω : Ω | (i = driver j ∧ W ((renewal lam).request ω) j ≠ ⊤) ∧ [j] = orders}
                      exact hc.inter (MeasurableSet.const _)
                    · intro k B hB
                      change MeasurableSet {ω | ∃ u, (run ((renewal lam).request ω)).tour i j = some u ∧
                        ∃ a : Fin u.orders.length, u.orders.get a = k ∧ u.start a ∈ B}
                      simp_rw [hrunExists]
                      have heq : {ω : Ω | (i = driver j ∧ W ((renewal lam).request ω) j ≠ ⊤) ∧
                          ∃ a : Fin (trip ((renewal lam).request ω) j (dep ((renewal lam).request ω) j)).orders.length,
                            (trip ((renewal lam).request ω) j (dep ((renewal lam).request ω) j)).orders.get a = k ∧
                            (trip ((renewal lam).request ω) j (dep ((renewal lam).request ω) j)).start a ∈ B} =
                        {ω : Ω | (i = driver j ∧ W ((renewal lam).request ω) j ≠ ⊤) ∧
                          j = k ∧ dep ((renewal lam).request ω) j + 1 / 100 ∈ B} := by
                        ext ω
                        simp [trip, Fin.exists_fin_one]
                      rw [heq]
                      exact hc.inter ((MeasurableSet.const _).inter (((hdepMeas lam j).add_const (1 / 100 : ℝ)) hB))
                    · intro B hB
                      change MeasurableSet {z : ℝ × Ω | ∃ u,
                        (run ((renewal lam).request z.2)).tour i j = some u ∧ u.position z.1 ∈ B}
                      simp_rw [hrunExists]
                      exact (measurable_snd hc).inter (hposMeas lam j hB)
                  let πflex : ∀ lam, PolicyRealization (renewal lam) ℝ M.spatial.m := fun lam =>
                    { rule := rule
                      seed := fun _ => 0
                      seed_measurable := measurable_const
                      independent_time := by
                        letI := hPprob lam
                        exact ProbabilityTheory.indepFun_const_left _ _
                      independent_palm := ProbabilityTheory.indepFun_const_left _ _ }
                  have hπexec : ∀ lam, (πflex lam).execution = Eflex lam := by intro lam; rfl
                  have hTarrival : ∀ lam ω k n, T lam n (θ lam (T lam k ω) ω) =
                      T lam (n + k) ω - T lam k ω := by
                    intro lam ω k n
                    rw [hArrivalShift]
                    change S (G lam (sh k ω.1)) n - G lam (sh k ω.1) 0 * 0 = _
                    rw [hSsh]
                    dsimp only [T]
                    ring
                  have hWarrival : ∀ lam ω k,
                      W ((renewal lam).request (θ lam (T lam k ω) ω)) 0 = W ((renewal lam).request ω) k := by
                    intro lam ω k
                    dsimp only [W]
                    apply iSup_congr
                    intro n
                    change ENNReal.ofReal (T lam (0 - 2 * (n : ℤ)) (θ lam (T lam k ω) ω) +
                        (51 / 50 : ℝ) * n - T lam 0 (θ lam (T lam k ω) ω)) = _
                    rw [hTarrival, hTarrival, zero_add,
                      show (0 : ℤ) - 2 * (n : ℤ) + k = k - 2 * (n : ℤ) by ring]
                    change ENNReal.ofReal (_ + _ - _) = ENNReal.ofReal
                      (T lam (k - 2 * (n : ℤ)) ω + (51 / 50 : ℝ) * n - T lam k ω)
                    congr 1
                    ring
                  have hDurationArrival : ∀ lam ω k,
                      ((renewal lam).request (θ lam (T lam k ω) ω) 0).duration = ((renewal lam).request ω k).duration := by
                    intro lam ω k
                    change (mark 0 (θ lam (T lam k ω) ω)).2 = (mark k ω).2
                    have hh := (hmarksShift lam).2 0 k ω
                    simpa only [zero_add] using congrArg Prod.snd hh
                  have hFlexStationary : ∀ lam, (Eflex lam).StationaryCosts := by
                    intro lam k
                    filter_upwards [] with ω
                    constructor
                    · change (run ((renewal lam).request (θ lam (T lam k ω) ω))).waiting
                        ((renewal lam).request (θ lam (T lam k ω) ω)) 0 =
                          (run ((renewal lam).request ω)).waiting ((renewal lam).request ω) k
                      rw [hrunWaiting, hrunWaiting, hWarrival]
                    · change (run ((renewal lam).request (θ lam (T lam k ω) ω))).delivery
                        ((renewal lam).request (θ lam (T lam k ω) ω)) 0 =
                          (run ((renewal lam).request ω)).delivery ((renewal lam).request ω) k
                      dsimp only [RoutingSchedule.delivery]
                      rw [hrunWaiting, hrunWaiting, hWarrival, hDurationArrival]
                  have hFlexCostMeas : ∀ lam j,
                      AEMeasurable ((Eflex lam).waiting j) P0 ∧ AEMeasurable ((Eflex lam).delivery j) P0 := by
                    intro lam j
                    have hw : Measurable ((Eflex lam).waiting j) := by
                      change Measurable (fun ω => (run ((renewal lam).request ω)).waiting ((renewal lam).request ω) j)
                      simp_rw [hrunWaiting]
                      exact (hWmeas lam j).add_const _
                    refine ⟨hw.aemeasurable, ?_⟩
                    change AEMeasurable (fun ω => (Eflex lam).waiting j ω + (((mark j ω).2 : NNReal) : ℝ≥0∞)) P0
                    apply Measurable.aemeasurable
                    have hd := (hmarkmeas j).snd
                    fun_prop
                  have hUpperIf : ∀ lam,
                      (∀ᵐ ω ∂P lam, (∀ j, W ((renewal lam).request ω) j ≠ ⊤) ∧
                        ∀ j, ((renewal lam).request ω j).location ∈ M.spatial.R ∧
                          ((renewal lam).request ω j).duration = 1) →
                      (∀ᵐ ω ∂P0, (∀ j, W ((renewal lam).request ω) j ≠ ⊤) ∧
                        ∀ j, ((renewal lam).request ω j).location ∈ M.spatial.R ∧
                          ((renewal lam).request ω j).duration = 1) →
                      (∫⁻ ω, W ((renewal lam).request ω) 0 ∂P0) ≤ ENNReal.ofReal (52 / 275 : ℝ) →
                      ∃ π : PolicyRealization (renewal lam) ℝ M.spatial.m,
                        π.Admissible M.spatial.x0 M.spatial.v M.spatial.q ∧ π.cost ≤ (6 / 5 : ℝ≥0∞) := by
                    intro lam htime hpalm hb
                    refine ⟨πflex lam, ⟨hcausal, ?_, ?_⟩, ?_⟩
                    · rw [hπexec]
                      refine ⟨hEventsMeas lam, ?_, ?_, hFlexCostMeas lam⟩
                      · filter_upwards [htime] with ω hω
                        exact hrunFeasible _ hω.1 hω.2
                      · filter_upwards [hpalm] with ω hω
                        exact hrunFeasible _ hω.1 hω.2
                    · rw [hπexec]
                      exact hFlexStationary lam
                    · change (Eflex lam).meanDelivery ≤ (6 / 5 : ℝ≥0∞)
                      have heq : (Eflex lam).meanDelivery =
                          (∫⁻ ω, W ((renewal lam).request ω) 0 ∂P0) + ENNReal.ofReal (1 / 100 : ℝ) + 1 := by
                        change (∫⁻ ω, (Eflex lam).delivery 0 ω ∂P0) = _
                        calc
                          (∫⁻ ω, (Eflex lam).delivery 0 ω ∂P0) =
                              ∫⁻ ω, W ((renewal lam).request ω) 0 + ENNReal.ofReal (1 / 100 : ℝ) + 1 ∂P0 := by
                            apply lintegral_congr_ae
                            filter_upwards [hpalm] with ω hω
                            change (run ((renewal lam).request ω)).waiting ((renewal lam).request ω) 0 +
                              (((renewal lam).request ω 0).duration : ℝ≥0∞) = _
                            rw [hrunWaiting, (hω.2 0).2]
                            rfl
                          _ = _ := by rw [lintegral_add_left ((hWmeas lam 0).add_const _),
                            lintegral_add_left (hWmeas lam 0)]; simp
                      rw [heq]
                      calc
                        (∫⁻ ω, W ((renewal lam).request ω) 0 ∂P0) + ENNReal.ofReal (1 / 100 : ℝ) + 1 ≤
                            ENNReal.ofReal (52 / 275 : ℝ) + ENNReal.ofReal (1 / 100 : ℝ) + 1 :=
                          add_le_add (add_le_add hb (le_refl _)) (le_refl _)
                        _ = ENNReal.ofReal ((52 / 275 : ℝ) + 1 / 100 + 1) := by
                          rw [ENNReal.ofReal_add (by norm_num) (by norm_num),
                            ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_one]
                        _ ≤ ENNReal.ofReal (6 / 5 : ℝ) := ENNReal.ofReal_le_ofReal (by norm_num)
                        _ = (6 / 5 : ℝ≥0∞) := by norm_num [ENNReal.ofReal_div_of_pos]
                  let stepLaw : Measure ℤ := ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac 1 +
                    ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac (-2)
                  haveI : IsProbabilityMeasure stepLaw := by
                    constructor
                    simp only [stepLaw, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
                    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
                    norm_num
                  let walkLaw : Measure (ℕ → ℤ) := Measure.infinitePi (fun _ : ℕ => stepLaw)
                  haveI : IsProbabilityMeasure walkLaw := by dsimp only [walkLaw]; infer_instance
                  let tailWalk : (ℕ → ℤ) → ℕ → ℤ := fun s n => s (n + 1)
                  have htailWalkMeas : Measurable tailWalk := measurable_pi_iff.mpr fun n => measurable_pi_apply (n + 1)
                  have htailWalkLaw : Measure.map tailWalk walkLaw = walkLaw :=
                    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => stepLaw)
                      (f := fun n : ℕ => n + 1) (by intro a b hab; change a + 1 = b + 1 at hab; omega)
                  have hheadTailIndep : ProbabilityTheory.IndepFun (fun s : ℕ → ℤ => s 0) tailWalk walkLaw := by
                    have hi : ProbabilityTheory.iIndepFun (fun n (s : ℕ → ℤ) => s n) walkLaw :=
                      ProbabilityTheory.iIndepFun_infinitePi (fun _ => measurable_id)
                    have hh := ProbabilityTheory.indep_iSup_of_disjoint
                      (m := fun n : ℕ => MeasurableSpace.comap (fun s : ℕ → ℤ => s n) inferInstance)
                      (fun n => (measurable_iff_comap_le.mp (measurable_pi_apply n))) hi
                      (S := {0}) (T := Set.Ioi 0) (by simp)
                    apply ProbabilityTheory.indep_of_indep_of_le hh
                    · exact le_iSup_of_le 0 (le_iSup_of_le (Set.mem_singleton 0) le_rfl)
                    · change MeasurableSpace.comap tailWalk (MeasurableSpace.pi) ≤ _
                      simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
                      apply iSup_le
                      intro n
                      exact le_iSup_of_le (n + 1) (le_iSup_of_le (show n + 1 ∈ Set.Ioi (0 : ℕ) from Nat.succ_pos n) le_rfl)
                  have hheadTailLaw : Measure.map (fun s : ℕ → ℤ => (s 0, tailWalk s)) walkLaw =
                      stepLaw.prod walkLaw := by
                    rw [ProbabilityTheory.IndepFun.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable htailWalkMeas.aemeasurable hheadTailIndep,
                      htailWalkLaw]
                    rw [show Measure.map (fun s : ℕ → ℤ => s 0) walkLaw = stepLaw from Measure.infinitePi_map_eval _ 0]
                  let Hit : ℕ → ℤ → (ℕ → ℤ) → Prop := fun n =>
                    Nat.rec (fun k _ => k ≤ 0)
                      (fun _ prev k s => k ≤ 0 ∨ prev (k - s 0) (tailWalk s)) n
                  have hHitSound : ∀ n k s, Hit n k s ↔ ∃ j : ℕ, j ≤ n ∧ k ≤ ∑ i ∈ Finset.range j, s i := by
                    intro n
                    induction n with
                    | zero => intro k s; simp [Hit]
                    | succ n ih =>
                      intro k s
                      simp only [Hit]
                      constructor
                      · rintro (hk | hh)
                        · exact ⟨0, by omega, by simpa using hk⟩
                        · obtain ⟨j, hj, hk⟩ := (ih _ _).mp hh
                          refine ⟨j + 1, by omega, ?_⟩
                          rw [Finset.sum_range_succ']
                          change k ≤ (∑ i ∈ Finset.range j, s (i + 1)) + s 0
                          change k - s 0 ≤ ∑ i ∈ Finset.range j, s (i + 1) at hk
                          omega
                      · rintro ⟨j, hj, hk⟩
                        cases j with
                        | zero => exact Or.inl (by simpa using hk)
                        | succ j =>
                          apply Or.inr
                          apply (ih _ _).mpr
                          refine ⟨j, by omega, ?_⟩
                          rw [Finset.sum_range_succ'] at hk
                          change k - s 0 ≤ ∑ i ∈ Finset.range j, s (i + 1)
                          omega
                  have hHitMeas : ∀ n k, MeasurableSet {s : ℕ → ℤ | Hit n k s} := by
                    intro n k
                    have heq : {s : ℕ → ℤ | Hit n k s} =
                        ⋃ j : ℕ, ⋃ (_ : j ≤ n), {s : ℕ → ℤ | k ≤ ∑ i ∈ Finset.range j, s i} := by
                      ext s
                      simp only [Set.mem_setOf_eq, Set.mem_iUnion, hHitSound, exists_prop]
                    rw [heq]
                    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
                      measurableSet_le measurable_const (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i))
                  have hHitRec : ∀ n (k : ℕ), walkLaw {s | Hit (n + 1) ((k + 1 : ℕ) : ℤ) s} =
                      ENNReal.ofReal (1 / 4 : ℝ) * walkLaw {s | Hit n k s} +
                        ENNReal.ofReal (3 / 4 : ℝ) * walkLaw {s | Hit n ((k + 3 : ℕ) : ℤ) s} := by
                    intro n k
                    let f : ℤ × (ℕ → ℤ) → ℝ≥0∞ := fun z =>
                      Set.indicator {s | Hit n (((k + 1 : ℕ) : ℤ) - z.1) s} (fun _ => (1 : ℝ≥0∞)) z.2
                    have hf : Measurable f := by
                      apply hselectMeas (fun a (z : ℤ × (ℕ → ℤ)) =>
                        Set.indicator {s | Hit n (((k + 1 : ℕ) : ℤ) - a) s} (fun _ => (1 : ℝ≥0∞)) z.2)
                        (fun z : ℤ × (ℕ → ℤ) => z.1) _ measurable_fst
                      intro a
                      exact (measurable_const.indicator (hHitMeas n _)).comp measurable_snd
                    calc
                      walkLaw {s | Hit (n + 1) ((k + 1 : ℕ) : ℤ) s} =
                          ∫⁻ s, Set.indicator {s | Hit (n + 1) ((k + 1 : ℕ) : ℤ) s} (fun _ => (1 : ℝ≥0∞)) s ∂walkLaw := by
                        simp [lintegral_indicator, hHitMeas]
                      _ = ∫⁻ z, f z ∂stepLaw.prod walkLaw := by
                        rw [← hheadTailLaw, lintegral_map hf ((measurable_pi_apply 0).prodMk htailWalkMeas)]
                        apply lintegral_congr
                        intro s
                        have hk : ¬ ((k + 1 : ℕ) : ℤ) ≤ 0 := by omega
                        dsimp only [f]
                        by_cases hh : Hit n (((k + 1 : ℕ) : ℤ) - s 0) (tailWalk s)
                        · have hmem : Hit (n + 1) ((k + 1 : ℕ) : ℤ) s := Or.inr hh
                          rw [Set.indicator_of_mem (s := {q : ℕ → ℤ | Hit (n + 1) ((k + 1 : ℕ) : ℤ) q}) hmem,
                            Set.indicator_of_mem (s := {q : ℕ → ℤ | Hit n (((k + 1 : ℕ) : ℤ) - s 0) q}) hh]
                        · have hnot : ¬ Hit (n + 1) ((k + 1 : ℕ) : ℤ) s := by
                            intro h
                            change ((k + 1 : ℕ) : ℤ) ≤ 0 ∨ Hit n (((k + 1 : ℕ) : ℤ) - s 0) (tailWalk s) at h
                            exact h.elim hk hh
                          rw [Set.indicator_of_notMem (s := {q : ℕ → ℤ | Hit (n + 1) ((k + 1 : ℕ) : ℤ) q}) hnot,
                            Set.indicator_of_notMem (s := {q : ℕ → ℤ | Hit n (((k + 1 : ℕ) : ℤ) - s 0) q}) hh]
                      _ = _ := by
                        rw [lintegral_prod f hf.aemeasurable]
                        dsimp only [stepLaw]
                        rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
                          lintegral_dirac, lintegral_dirac]
                        have heq1 : ((k + 1 : ℕ) : ℤ) - 1 = k := by omega
                        have heq2 : ((k + 1 : ℕ) : ℤ) - -2 = k + 3 := by omega
                        simp only [f, heq1, heq2, smul_eq_mul]
                        simp [lintegral_indicator, hHitMeas]
                  let rho : ℝ := 4 / 15
                  have hrho0 : 0 ≤ rho := by norm_num [rho]
                  have hHitBound : ∀ n (k : ℕ), walkLaw {s | Hit n k s} ≤ ENNReal.ofReal (rho ^ k) := by
                    intro n
                    induction n with
                    | zero =>
                      intro k
                      cases k with
                      | zero => simp [Hit]
                      | succ k =>
                        have hk : ¬ ((k + 1 : ℕ) : ℤ) ≤ 0 := by omega
                        have hset : {s : ℕ → ℤ | Hit 0 ((k + 1 : ℕ) : ℤ) s} = ∅ := by
                          ext s
                          change (((k + 1 : ℕ) : ℤ) ≤ 0) ↔ False
                          exact iff_false_intro hk
                        rw [hset, measure_empty]
                        exact bot_le
                    | succ n ih =>
                      intro k
                      cases k with
                      | zero => simp [Hit]
                      | succ k =>
                        rw [hHitRec]
                        calc
                          _ ≤ ENNReal.ofReal (1 / 4 : ℝ) * ENNReal.ofReal (rho ^ k) +
                              ENNReal.ofReal (3 / 4 : ℝ) * ENNReal.ofReal (rho ^ (k + 3)) :=
                            by
                            gcongr
                            · exact ih k
                            · exact ih (k + 3)
                          _ = ENNReal.ofReal ((1 / 4 : ℝ) * rho ^ k + (3 / 4 : ℝ) * rho ^ (k + 3)) := by
                            rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (pow_nonneg hrho0 _))
                                (mul_nonneg (by norm_num) (pow_nonneg hrho0 _)),
                              ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
                          _ ≤ ENNReal.ofReal (rho ^ (k + 1)) := by
                            apply ENNReal.ofReal_le_ofReal
                            calc
                              _ = rho ^ k * ((1 / 4 : ℝ) + (3 / 4 : ℝ) * rho ^ 3) := by rw [pow_add]; ring
                              _ ≤ rho ^ k * rho := mul_le_mul_of_nonneg_left (by norm_num [rho]) (pow_nonneg hrho0 _)
                              _ = _ := (pow_succ rho k).symm
                  let Ever : ℕ → Set (ℕ → ℤ) := fun k => ⋃ n : ℕ, {s | Hit n k s}
                  have hEverMeas : ∀ k, MeasurableSet (Ever k) := fun k => MeasurableSet.iUnion fun n => hHitMeas n k
                  have hEverBound : ∀ k, walkLaw (Ever k) ≤ ENNReal.ofReal (rho ^ k) := by
                    intro k
                    have hmon : Monotone (fun n : ℕ => {s : ℕ → ℤ | Hit n k s}) := by
                      intro n m hnm s hs'
                      obtain ⟨j, hj, hk⟩ := (hHitSound n k s).mp hs'
                      exact (hHitSound m k s).mpr ⟨j, hj.trans hnm, hk⟩
                    rw [show Ever k = ⋃ n : ℕ, {s | Hit n k s} from rfl, hmon.measure_iUnion]
                    exact iSup_le fun n => hHitBound n k
                  let walkMax : (ℕ → ℤ) → ℝ≥0∞ := fun s =>
                    ⨆ n : ℕ, ENNReal.ofReal ((∑ i ∈ Finset.range n, s i : ℤ) : ℝ)
                  have hwalkMaxMeas : Measurable walkMax := by
                    apply Measurable.iSup
                    intro n
                    exact ENNReal.measurable_ofReal.comp
                      ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)))
                  have hwalkMaxBound : ∀ s, walkMax s ≤ ∑' k : ℕ,
                      Set.indicator (Ever (k + 1)) (fun _ => (1 : ℝ≥0∞)) s := by
                    intro s
                    apply iSup_le
                    intro n
                    let z : ℤ := ∑ i ∈ Finset.range n, s i
                    by_cases hz : z ≤ 0
                    · have heq : ENNReal.ofReal ((∑ i ∈ Finset.range n, s i : ℤ) : ℝ) = 0 :=
                        ENNReal.ofReal_eq_zero.mpr (by change (z : ℝ) ≤ 0; exact_mod_cast hz)
                      rw [heq]
                      exact bot_le
                    · have hz0 : 0 ≤ z := by omega
                      have hzcast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
                      have hsum : (∑ k ∈ Finset.range z.toNat,
                          Set.indicator (Ever (k + 1)) (fun _ => (1 : ℝ≥0∞)) s) = (z.toNat : ℝ≥0∞) := by
                        calc
                          _ = ∑ k ∈ Finset.range z.toNat, (1 : ℝ≥0∞) := by
                            apply Finset.sum_congr rfl
                            intro k hk
                            apply Set.indicator_of_mem
                            apply Set.mem_iUnion.mpr
                            refine ⟨n, (hHitSound n ((k + 1 : ℕ) : ℤ) s).mpr ⟨n, le_rfl, ?_⟩⟩
                            have hk' := Finset.mem_range.mp hk
                            change ((k + 1 : ℕ) : ℤ) ≤ z
                            omega
                          _ = _ := by simp
                      calc
                        ENNReal.ofReal ((∑ i ∈ Finset.range n, s i : ℤ) : ℝ) = (z.toNat : ℝ≥0∞) := by
                          change ENNReal.ofReal (z : ℝ) = _
                          have hzreal : (z : ℝ) = (z.toNat : ℝ) := by exact_mod_cast hzcast.symm
                          rw [hzreal]
                          simp only [ENNReal.ofReal_natCast]
                        _ = _ := hsum.symm
                        _ ≤ _ := ENNReal.sum_le_tsum _
                  have hwalkMaxMean : (∫⁻ s, walkMax s ∂walkLaw) ≤ ENNReal.ofReal (4 / 11 : ℝ) := by
                    calc
                      (∫⁻ s, walkMax s ∂walkLaw) ≤
                          ∫⁻ s, ∑' k : ℕ, Set.indicator (Ever (k + 1)) (fun _ => (1 : ℝ≥0∞)) s ∂walkLaw :=
                        lintegral_mono hwalkMaxBound
                      _ = ∑' k : ℕ, walkLaw (Ever (k + 1)) := by
                        rw [lintegral_tsum (fun k => (measurable_const.indicator (hEverMeas (k + 1))).aemeasurable)]
                        congr 1
                        funext k
                        simp [lintegral_indicator, hEverMeas]
                      _ ≤ ∑' k : ℕ, ENNReal.ofReal (rho ^ (k + 1)) := ENNReal.tsum_le_tsum fun k => hEverBound (k + 1)
                      _ = ENNReal.ofReal (4 / 11 : ℝ) := by
                        simp_rw [ENNReal.ofReal_pow hrho0, pow_succ]
                        rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
                        have hsub : (1 : ℝ≥0∞) - ENNReal.ofReal rho = ENNReal.ofReal (1 - rho) := by
                          rw [ENNReal.ofReal_sub 1 hrho0, ENNReal.ofReal_one]
                        rw [hsub, ← ENNReal.ofReal_inv_of_pos (by norm_num [rho]),
                          ← ENNReal.ofReal_mul (by positivity : 0 ≤ (1 - rho)⁻¹)]
                        norm_num [rho]
                  have htwoValues : ∀ {X : Type} [MeasurableSpace X] (η : Measure X) (C : Set X),
                      MeasurableSet C → ∀ a b : ℤ,
                        Measure.map (fun x => if x ∈ C then a else b) η = η C • Measure.dirac a + η Cᶜ • Measure.dirac b := by
                    intro X _ η C hC a b
                    have hf : Measurable (fun x : X => if x ∈ C then a else b) :=
                      Measurable.ite hC measurable_const measurable_const
                    calc
                      _ = Measure.map (fun x => if x ∈ C then a else b) (η.restrict C + η.restrict Cᶜ) := by
                        rw [Measure.restrict_add_restrict_compl hC]
                      _ = Measure.map (fun _ : X => a) (η.restrict C) + Measure.map (fun _ : X => b) (η.restrict Cᶜ) := by
                        rw [Measure.map_add _ _ hf]
                        congr 1
                        · apply Measure.map_congr
                          filter_upwards [ae_restrict_mem hC] with x hx
                          simp only [if_pos hx]
                        · apply Measure.map_congr
                          filter_upwards [ae_restrict_mem hC.compl] with x hx
                          simp only [if_neg hx]
                      _ = _ := by rw [Measure.map_const, Measure.map_const]; simp
                  let pairLaw : Measure (Fin 2 → Bool) := Measure.infinitePi (fun _ : Fin 2 => β)
                  haveI : IsProbabilityMeasure pairLaw := by dsimp only [pairLaw]; infer_instance
                  let Pass : Set (Fin 2 → Bool) := {b | b 0 = true ∧ b 1 = true}
                  have hPassMeas : MeasurableSet Pass :=
                    (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter
                      (measurableSet_eq_fun (measurable_pi_apply 1) measurable_const)
                  have hPassMass : pairLaw Pass = ENNReal.ofReal (1 / 4 : ℝ) := by
                    have hmap : Measure.map (fun b : Fin 2 → Bool => (b 0, b 1)) pairLaw = β.prod β := by
                      dsimp only [pairLaw]
                      rw [Measure.infinitePi_eq_pi]
                      exact (measurePreserving_piFinTwo (fun _ : Fin 2 => β)).map_eq
                    have heq : (fun b : Fin 2 → Bool => (b 0, b 1)) ⁻¹' ({true} ×ˢ {true}) = Pass := by
                      ext b
                      simp [Pass]
                    have hh : (β.prod β) ({true} ×ˢ {true}) = pairLaw Pass := by
                      rw [← hmap, Measure.map_apply ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
                        ((measurableSet_singleton true).prod (measurableSet_singleton true)), heq]
                    have hb : β {true} = ENNReal.ofReal (1 / 2 : ℝ) := by
                      norm_num [β, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply', ENNReal.ofReal_div_of_pos]
                    rw [← hh, Measure.prod_prod, hb, ← ENNReal.ofReal_mul (by norm_num)]
                    norm_num
                  have hFailMass : pairLaw Passᶜ = ENNReal.ofReal (3 / 4 : ℝ) := by
                    rw [measure_compl hPassMeas (measure_ne_top _ _), measure_univ, hPassMass]
                    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num : (0 : ℝ) ≤ 1 / 4)]
                    norm_num
                  let classify : (Fin 2 → Bool) → ℤ := fun b => if b ∈ Pass then 1 else -2
                  have hclassifyMeas : Measurable classify := Measurable.ite hPassMeas measurable_const measurable_const
                  have hclassifyLaw : Measure.map classify pairLaw = stepLaw := by
                    have heq : classify = (fun b => @ite ℤ (b ∈ Pass) (Classical.propDecidable _) 1 (-2)) := by
                      funext b
                      by_cases hb : b ∈ Pass
                      · simp only [classify, if_pos hb]
                      · simp only [classify, if_neg hb]
                    rw [heq]
                    exact (htwoValues pairLaw Pass hPassMeas 1 (-2)).trans (by rw [hPassMass, hFailMass])
                  let ix : ℕ × Fin 2 → ℤ := fun p => -2 * (p.1 : ℤ) - (p.2.val : ℤ) - 1
                  have hix : Function.Injective ix := by
                    intro p q hpq
                    have hp := p.2.isLt
                    have hq' := q.2.isLt
                    change -2 * (p.1 : ℤ) - (p.2.val : ℤ) - 1 = -2 * (q.1 : ℤ) - (q.2.val : ℤ) - 1 at hpq
                    apply Prod.ext
                    · omega
                    · apply Fin.ext
                      omega
                  let bits : B → ℤ → Bool := fun s n => (s n).1
                  have hbitsMeas : Measurable bits := measurable_pi_iff.mpr fun n => (measurable_pi_apply n).fst
                  have hbitsLaw : Measure.map bits μ = Measure.infinitePi (fun _ : ℤ => β) := by
                    dsimp only [μ, bits]
                    rw [Measure.infinitePi_map_pi (fun _ : ℤ => β.prod M.orderLaw) (fun _ => measurable_fst)]
                    simp
                  let flatBits : B → ℕ × Fin 2 → Bool := fun s p => bits s (ix p)
                  have hflatMeas : Measurable flatBits := measurable_pi_iff.mpr fun p => (measurable_pi_apply (ix p)).comp hbitsMeas
                  have hflatLaw : Measure.map flatBits μ = Measure.infinitePi (fun _ : ℕ × Fin 2 => β) := by
                    have heq : flatBits = (fun b : ℤ → Bool => fun p => b (ix p)) ∘ bits := rfl
                    rw [heq, ← Measure.map_map (measurable_pi_iff.mpr fun p => measurable_pi_apply (ix p)) hbitsMeas,
                      hbitsLaw]
                    exact Measure.map_infinitePi_infinitePi_of_inj hix
                  let groups : B → ℕ → Fin 2 → Bool := fun s n i => flatBits s (n, i)
                  have hgroupsMeas : Measurable groups := measurable_pi_iff.mpr fun n =>
                    measurable_pi_iff.mpr fun i => (measurable_pi_apply (n, i)).comp hflatMeas
                  have hgroupsLaw : Measure.map groups μ = Measure.infinitePi (fun _ : ℕ => pairLaw) := by
                    have heq : groups = (MeasurableEquiv.curry ℕ (Fin 2) Bool) ∘ flatBits := rfl
                    rw [heq, ← Measure.map_map (MeasurableEquiv.curry ℕ (Fin 2) Bool).measurable hflatMeas, hflatLaw]
                    exact Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Fin 2) => β)
                  let steps : B → ℕ → ℤ := fun s n => classify (groups s n)
                  have hstepsMeas : Measurable steps := measurable_pi_iff.mpr fun n => hclassifyMeas.comp
                    ((measurable_pi_apply n).comp hgroupsMeas)
                  have hstepsLaw : Measure.map steps μ = walkLaw := by
                    change Measure.map ((fun b : ℕ → Fin 2 → Bool => fun n => classify (b n)) ∘ groups) μ = _
                    have hm : Measurable (fun b : ℕ → Fin 2 → Bool => fun n => classify (b n)) :=
                      measurable_pi_iff.mpr fun n => hclassifyMeas.comp (measurable_pi_apply n)
                    rw [← Measure.map_map hm hgroupsMeas, hgroupsLaw,
                      Measure.infinitePi_map_pi (fun _ : ℕ => pairLaw) (fun _ => hclassifyMeas)]
                    simp only [hclassifyLaw]
                    rfl
                  have hPairDom : ∀ lam : {lam : ℝ // 0 < lam}, lam.val < 1 / 4 → ∀ s n,
                      (51 / 50 : ℝ) - (G lam s (ix (n, 0)) + G lam s (ix (n, 1))) ≤
                        (13 / 25 : ℝ) * (steps s n : ℝ) := by
                    intro lam hl s n
                    have hl1 : lam.val < 1 := by linarith only [hl]
                    have hlong : (31 / 4 : ℝ) ≤ 2 / lam.val - 1 / 4 := by
                      have hh : (8 : ℝ) < 2 / lam.val := (lt_div_iff₀ lam.property).mpr (by linarith only [hl])
                      linarith only [hh]
                    have hlo0 : (1 / 4 : ℝ) ≤ G lam s (ix (n, 0)) := by
                      have hh := hτlower lam (s (ix (n, 0))).1
                      simpa only [δ, if_pos hl1] using hh
                    have hlo1 : (1 / 4 : ℝ) ≤ G lam s (ix (n, 1)) := by
                      have hh := hτlower lam (s (ix (n, 1))).1
                      simpa only [δ, if_pos hl1] using hh
                    by_cases hp : groups s n ∈ Pass
                    · have hb0 : (s (ix (n, 0))).1 = true := hp.1
                      have hb1 : (s (ix (n, 1))).1 = true := hp.2
                      have hstep : steps s n = 1 := if_pos hp
                      rw [hstep]
                      norm_num only [Int.cast_one, mul_one]
                      simp only [G, τ, if_pos hl1, hb0, hb1, if_true]
                      norm_num
                    · have hstep : steps s n = -2 := if_neg hp
                      rw [hstep]
                      norm_num only [Int.cast_neg, Int.cast_ofNat]
                      have hsum : 3 ≤ G lam s (ix (n, 0)) + G lam s (ix (n, 1)) := by
                        cases hb0 : (s (ix (n, 0))).1 with
                        | false =>
                          have hg : G lam s (ix (n, 0)) = 2 / lam.val - 1 / 4 := by
                            simp only [G, τ, if_pos hl1, hb0, Bool.false_eq_true, if_false]
                          rw [hg]
                          linarith only [hlong, hlo1]
                        | true =>
                          have hb1 : (s (ix (n, 1))).1 = false := by
                            cases h : (s (ix (n, 1))).1 with
                            | false => rfl
                            | true => exact (hp ⟨hb0, h⟩).elim
                          have hg : G lam s (ix (n, 1)) = 2 / lam.val - 1 / 4 := by
                            simp only [G, τ, if_pos hl1, hb1, Bool.false_eq_true, if_false]
                          rw [hg]
                          linarith only [hlong, hlo0]
                      linarith only [hsum]
                  let excess : {lam : ℝ // 0 < lam} → B → ℕ → ℝ := fun lam s n =>
                    S (G lam s) (-2 * (n : ℤ)) + (51 / 50 : ℝ) * n
                  have hExcessStep : ∀ lam s n, excess lam s (n + 1) = excess lam s n +
                      ((51 / 50 : ℝ) - (G lam s (ix (n, 0)) + G lam s (ix (n, 1)))) := by
                    intro lam s n
                    have h1 := hSstep (G lam s) (ix (n, 1))
                    have h2 := hSstep (G lam s) (ix (n, 0))
                    have e1 : ix (n, 1) + 1 = ix (n, 0) := by dsimp only [ix]; norm_num <;> ring
                    have e2 : ix (n, 0) + 1 = -2 * (n : ℤ) := by dsimp only [ix]; norm_num <;> ring
                    have e3 : ix (n, 1) = -2 * ((n + 1 : ℕ) : ℤ) := by dsimp only [ix]; norm_num <;> push_cast <;> ring
                    rw [e1] at h1
                    rw [e2] at h2
                    dsimp only [excess]
                    rw [← e3]
                    push_cast
                    linarith only [h1, h2]
                  have hExcessBound : ∀ lam : {lam : ℝ // 0 < lam}, lam.val < 1 / 4 → ∀ s n,
                      excess lam s n ≤ (13 / 25 : ℝ) * ((∑ i ∈ Finset.range n, steps s i : ℤ) : ℝ) := by
                    intro lam hl s n
                    induction n with
                    | zero => simp [excess, hSz]
                    | succ n ih =>
                      rw [hExcessStep, Finset.sum_range_succ]
                      push_cast
                      have hh := add_le_add ih (hPairDom lam hl s n)
                      push_cast at hh
                      nlinarith only [hh]
                  have hWdom : ∀ lam : {lam : ℝ // 0 < lam}, lam.val < 1 / 4 → ∀ s,
                      W ((renewal lam).request (ι s)) 0 ≤ ENNReal.ofReal (13 / 25 : ℝ) * walkMax (steps s) := by
                    intro lam hl s
                    apply iSup_le
                    intro n
                    have heq : (T lam (0 - 2 * (n : ℤ)) (ι s) + (51 / 50 : ℝ) * n - T lam 0 (ι s)) =
                        excess lam s n := by
                      dsimp only [T, H, ι, excess]
                      rw [hSz]
                      simp
                    change ENNReal.ofReal (T lam (0 - 2 * (n : ℤ)) (ι s) + (51 / 50 : ℝ) * n - T lam 0 (ι s)) ≤ _
                    rw [heq]
                    calc
                      _ ≤ ENNReal.ofReal ((13 / 25 : ℝ) * ((∑ i ∈ Finset.range n, steps s i : ℤ) : ℝ)) :=
                        ENNReal.ofReal_le_ofReal (hExcessBound lam hl s n)
                      _ = ENNReal.ofReal (13 / 25 : ℝ) * ENNReal.ofReal ((∑ i ∈ Finset.range n, steps s i : ℤ) : ℝ) :=
                        ENNReal.ofReal_mul (by norm_num)
                      _ ≤ _ := by
                        gcongr
                        exact le_iSup (fun n : ℕ => ENNReal.ofReal ((∑ i ∈ Finset.range n, steps s i : ℤ) : ℝ)) n
                  have hWmean : ∀ lam : {lam : ℝ // 0 < lam}, lam.val < 1 / 4 →
                      (∫⁻ ω, W ((renewal lam).request ω) 0 ∂P0) ≤ ENNReal.ofReal (52 / 275 : ℝ) := by
                    intro lam hl
                    dsimp only [P0]
                    rw [lintegral_map (hWmeas lam 0) hιmeas]
                    calc
                      (∫⁻ s, W ((renewal lam).request (ι s)) 0 ∂μ) ≤
                          ∫⁻ s, ENNReal.ofReal (13 / 25 : ℝ) * walkMax (steps s) ∂μ := lintegral_mono (hWdom lam hl)
                      _ = ENNReal.ofReal (13 / 25 : ℝ) * ∫⁻ s, walkMax (steps s) ∂μ :=
                        lintegral_const_mul _ (hwalkMaxMeas.comp hstepsMeas)
                      _ = ENNReal.ofReal (13 / 25 : ℝ) * ∫⁻ s, walkMax s ∂walkLaw := by
                        rw [← lintegral_map hwalkMaxMeas hstepsMeas, hstepsLaw]
                      _ ≤ ENNReal.ofReal (13 / 25 : ℝ) * ENNReal.ofReal (4 / 11 : ℝ) := by gcongr
                      _ = ENNReal.ofReal (52 / 275 : ℝ) := by rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
                  have hWbase : ∀ lam (ω ω' : Ω), ω.1 = ω'.1 → ∀ j,
                      W ((renewal lam).request ω) j = W ((renewal lam).request ω') j := by
                    intro lam ω ω' heq j
                    apply iSup_congr
                    intro n
                    change ENNReal.ofReal (T lam (j - 2 * (n : ℤ)) ω + (51 / 50 : ℝ) * n - T lam j ω) =
                      ENNReal.ofReal (T lam (j - 2 * (n : ℤ)) ω' + (51 / 50 : ℝ) * n - T lam j ω')
                    dsimp only [T]
                    rw [heq]
                    congr 1
                    ring
                  have hMarksGood : ∀ᵐ s ∂μ, ∀ j : ℤ, (s j).2.1 ∈ M.spatial.R ∧ (s j).2.2 = 1 := by
                    have hm : ∀ᵐ z ∂M.orderLaw, z.1 ∈ M.spatial.R ∧ z.2 = 1 := by
                      have hset : M.orderLaw (M.spatial.R ×ˢ ({1} : Set NNReal)) = 1 := by
                        rw [horder, Measure.prod_prod, hRm]
                        simp
                      have hh := (mem_ae_iff_prob_eq_one (hR.prod (measurableSet_singleton (1 : NNReal)))).mpr hset
                      filter_upwards [hh] with z hz
                      exact ⟨hz.1, Set.mem_singleton_iff.mp hz.2⟩
                    apply ae_all_iff.mpr
                    intro j
                    have hmap : Measure.map (fun s : B => (s j).2) μ = M.orderLaw := by
                      calc
                        _ = Measure.map Prod.snd (Measure.map (fun s : B => s j) μ) := by
                          rw [Measure.map_map measurable_snd (measurable_pi_apply j)]
                          rfl
                        _ = M.orderLaw := by
                          rw [show Measure.map (fun s : B => s j) μ = β.prod M.orderLaw from
                            Measure.infinitePi_map_eval _ j]
                          rw [Measure.map_snd_prod, measure_univ, one_smul]
                    exact (show MeasurePreserving (fun s : B => (s j).2) μ M.orderLaw from
                      ⟨(measurable_pi_apply j).snd, hmap⟩).quasiMeasurePreserving.ae hm
                  have hPprojection : ∀ lam, Measure.QuasiMeasurePreserving (fun ω : Ω => ω.1) (P lam) μ := by
                    intro lam
                    refine ⟨measurable_fst, ?_⟩
                    apply Measure.AbsolutelyContinuous.mk
                    intro C hC hnull
                    rw [Measure.map_apply measurable_fst hC]
                    dsimp only [P]
                    rw [Measure.smul_apply, Measure.map_apply (hQmeas lam) (measurable_fst hC)]
                    have heq : Q lam ⁻¹' (Prod.fst ⁻¹' C) = Prod.fst ⁻¹' C := by
                      ext z
                      simp only [Set.mem_preimage, hQfst]
                    rw [heq, Measure.restrict_apply (measurable_fst hC)]
                    have hvnull : V (Prod.fst ⁻¹' C) = 0 :=
                      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := (volume : Measure ℝ))).preimage_null hnull
                    rw [measure_mono_null Set.inter_subset_left hvnull, smul_zero]
                  have hUpper : ∀ lam : {lam : ℝ // 0 < lam}, lam.val < 1 / 4 →
                      ∃ π : PolicyRealization (renewal lam) ℝ M.spatial.m,
                        π.Admissible M.spatial.x0 M.spatial.v M.spatial.q ∧ π.cost ≤ (6 / 5 : ℝ≥0∞) := by
                    intro lam hl
                    have hb := hWmean lam hl
                    have hw0 : ∀ᵐ s ∂μ, W ((renewal lam).request (ι s)) 0 ≠ ⊤ := by
                      have hmean : (∫⁻ s, W ((renewal lam).request (ι s)) 0 ∂μ) ≠ ⊤ := by
                        have hh := hb
                        dsimp only [P0] at hh
                        rw [lintegral_map (hWmeas lam 0) hιmeas] at hh
                        exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh
                      exact (ae_lt_top ((hWmeas lam 0).comp hιmeas) hmean).mono fun s hs => hs.ne
                    have hw : ∀ᵐ s ∂μ, ∀ j : ℤ, W ((renewal lam).request (ι s)) j ≠ ⊤ := by
                      apply ae_all_iff.mpr
                      intro j
                      filter_upwards [(hμsh j).quasiMeasurePreserving.ae hw0] with s hs
                      have heq : W ((renewal lam).request (ι (sh j s))) 0 =
                          W ((renewal lam).request (ι s)) j := by
                        simpa only [hArrivalShift, ι] using hWarrival lam (ι s) j
                      exact heq ▸ hs
                    have hgood : ∀ᵐ s ∂μ, (∀ j, W ((renewal lam).request (ι s)) j ≠ ⊤) ∧
                        ∀ j, (s j).2.1 ∈ M.spatial.R ∧ (s j).2.2 = 1 := hw.and hMarksGood
                    apply hUpperIf lam _ _ hb
                    · filter_upwards [(hPprojection lam).ae hgood] with ω hω
                      refine ⟨?_, hω.2⟩
                      intro j
                      have heq := hWbase lam ω (ι ω.1) rfl j
                      exact heq.symm ▸ hω.1 j
                    · change ∀ᵐ ω ∂Measure.map ι μ, _
                      have hGoodSet : MeasurableSet {ω : Ω |
                          (∀ j, W ((renewal lam).request ω) j ≠ ⊤) ∧
                          ∀ j, ((renewal lam).request ω j).location ∈ M.spatial.R ∧
                            ((renewal lam).request ω j).duration = 1} := by
                        apply MeasurableSet.inter
                        · change MeasurableSet {ω : Ω | ∀ j : ℤ, W ((renewal lam).request ω) j ≠ ⊤}
                          rw [Set.ofPred_forall]
                          apply MeasurableSet.iInter
                          intro j
                          exact (measurableSet_eq_fun (hWmeas lam j)
                            (measurable_const : Measurable (fun _ : Ω => (⊤ : ℝ≥0∞)))).compl
                        · change MeasurableSet {ω : Ω | ∀ j : ℤ, (mark j ω).1 ∈ M.spatial.R ∧ (mark j ω).2 = 1}
                          simp only [Set.setOf_forall]
                          apply MeasurableSet.iInter
                          intro j
                          exact ((hmarkmeas j).fst hR).inter
                            (measurableSet_eq_fun (hmarkmeas j).snd (measurable_const : Measurable (fun _ : Ω => (1 : NNReal))))
                      exact (ae_map_iff hιmeas.aemeasurable hGoodSet).mpr hgood
                  have hPacking : ∀ F : Finset ℕ, ∀ x : ℕ → ℝ, ∀ a : ℝ,
                      (∀ j ∈ F, a ≤ x j) →
                      (∀ j ∈ F, ∀ k ∈ F, j ≠ k → x j + 1 ≤ x k ∨ x k + 1 ≤ x j) →
                        (F.card : ℝ) * a + (F.card : ℝ) * (F.card - 1) / 2 ≤ ∑ j ∈ F, x j := by
                    intro F
                    induction F using Finset.strongInductionOn
                    rename_i F ih
                    intro x a hlow hsep
                    by_cases hempty : F = ∅
                    · simp [hempty]
                    · have hne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
                      obtain ⟨j, hj, hmin⟩ := F.exists_min_image x hne
                      have hlow' : ∀ k ∈ F.erase j, x j + 1 ≤ x k := by
                        intro k hk
                        have hkmem := Finset.mem_of_mem_erase hk
                        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
                        rcases hsep j hj k hkmem hkj.symm with hh | hh
                        · exact hh
                        · have hh' := hmin k hkmem
                          linarith only [hh, hh']
                      have hh := ih (F.erase j) (Finset.erase_ssubset hj) x (x j + 1) hlow'
                        (fun k hk l hl hkl => hsep k (Finset.mem_of_mem_erase hk) l (Finset.mem_of_mem_erase hl) hkl)
                      have hcard : ((F.erase j).card : ℝ) + 1 = F.card := by
                        exact_mod_cast Finset.card_erase_add_one hj
                      have hsum := F.sum_erase_add x hj
                      have hjlow := hlow j hj
                      have hprod := mul_le_mul_of_nonneg_left hjlow (Nat.cast_nonneg F.card : (0 : ℝ) ≤ F.card)
                      have hcard' : ((F.erase j).card : ℝ) = F.card - 1 := by linarith only [hcard]
                      rw [hcard'] at hh
                      nlinarith only [hh, hsum, hprod]
                  have hVisitCost : ∀ (r : ℤ → Request CarlssonPartition.Equitable.Plane)
                      (p : RoutingSchedule CarlssonPartition.Equitable.Plane M.spatial.m), p.Feasible M.spatial.x0 M.spatial.v M.spatial.q r →
                        ∀ j : ℤ, ∃ (i : Fin M.spatial.m) (n : ℤ) (u : DepotTour CarlssonPartition.Equitable.Plane) (a : Fin u.orders.length),
                          p.tour i n = some u ∧ u.orders.get a = j ∧
                          p.waiting r j = ENNReal.ofReal (u.start a - (r j).arrival) ∧
                          (r j).arrival ≤ u.start a := by
                    intro r p hp j
                    obtain ⟨slot, hs, huniq⟩ := hp.2.2.1 j
                    obtain ⟨u, hu, hj⟩ := hs
                    obtain ⟨a, ha⟩ := List.mem_iff_get.mp hj
                    have huf := hp.1 slot.1 slot.2 u hu
                    have harr : (r j).arrival ≤ u.start a :=
                      (huf.2.2.2.2.1 j hj).trans (huf.2.2.2.2.2.2.2.2.1 a).1
                    refine ⟨slot.1, slot.2, u, a, hu, ha, ?_, harr⟩
                    apply le_antisymm
                    · exact iInf_le_of_le slot.1 (iInf_le_of_le slot.2 (iInf_le_of_le u
                        (iInf_le_of_le hu (iInf_le_of_le a (iInf_le_of_le ha le_rfl)))))
                    · apply le_iInf
                      intro i
                      apply le_iInf
                      intro n
                      apply le_iInf
                      intro w
                      apply le_iInf
                      intro hw
                      apply le_iInf
                      intro b
                      apply le_iInf
                      intro hb
                      have hslot : (i, n) = slot := huniq (i, n) ⟨w, hw, List.mem_iff_get.mpr ⟨b, hb⟩⟩
                      have hi : i = slot.1 := congrArg Prod.fst hslot
                      have hn : n = slot.2 := congrArg Prod.snd hslot
                      subst i n
                      have huw : u = w := Option.some.inj (hu.symm.trans hw)
                      subst w
                      have hab : a = b := (List.Nodup.get_inj_iff huf.1).mp (ha.trans hb.symm)
                      subst b
                      exact le_rfl
                  have hSep : ∀ (r : ℤ → Request CarlssonPartition.Equitable.Plane)
                      (p : RoutingSchedule CarlssonPartition.Equitable.Plane M.spatial.m),
                      p.Feasible M.spatial.x0 M.spatial.v M.spatial.q r →
                      ∀ i n k u w (a : Fin u.orders.length) (b : Fin w.orders.length),
                      p.tour i n = some u → p.tour i k = some w →
                      u.orders.get a ≠ w.orders.get b →
                      (r (u.orders.get a)).duration = 1 → (r (w.orders.get b)).duration = 1 →
                      u.start a + 1 ≤ w.start b ∨ w.start b + 1 ≤ u.start a := by
                    intro r p hp i n k u w a b hu hw hne hdua hdub
                    have huf := hp.1 i n u hu
                    have hwf := hp.1 i k w hw
                    have hua := huf.2.2.2.2.2.2.2.2.1 a
                    have hwb := hwf.2.2.2.2.2.2.2.2.1 b
                    rw [hdua] at hua
                    rw [hdub] at hwb
                    norm_num only [NNReal.coe_one] at hua hwb
                    by_cases hnk : n = k
                    · subst k
                      have huw : u = w := Option.some.inj (hu.symm.trans hw)
                      subst w
                      have hlen : u.orders.length ≤ 1 := hq ▸ huf.2.2.1
                      have hab : a = b := Fin.ext (by have := a.isLt; have := b.isLt; omega)
                      exact (hne (congrArg _ hab)).elim
                    · rcases hp.2.1 i n k u w hnk hu hw with h | h
                      · exact Or.inl (hua.2.1.trans (h.trans hwb.1))
                      · exact Or.inr (hwb.2.1.trans (h.trans hua.1))
                  have hColorPacking : ∀ (F : Finset ℕ) (c : ℕ → Bool) (x : ℕ → ℝ) (a : ℝ),
                      (∀ j ∈ F, a ≤ x j) →
                      (∀ j ∈ F, ∀ k ∈ F, j ≠ k → c j = c k → x j + 1 ≤ x k ∨ x k + 1 ≤ x j) →
                      (∑ b : Bool, (((F.filter fun j => c j = b).card).choose 2 : ℝ)) + F.card * a ≤ ∑ j ∈ F, x j := by
                    intro F c x a hlow hsep
                    have hh : ∀ b : Bool,
                        (((F.filter fun j => c j = b).card).choose 2 : ℝ) +
                          (F.filter fun j => c j = b).card * a ≤ ∑ j ∈ F.filter (fun j => c j = b), x j := by
                      intro b
                      have h := hPacking (F.filter fun j => c j = b) x a
                        (fun j hj => hlow j (Finset.mem_filter.mp hj).1)
                        (fun j hj k hk hne => hsep j (Finset.mem_filter.mp hj).1 k
                          (Finset.mem_filter.mp hk).1 hne ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk).2.symm))
                      rw [Nat.cast_choose_two]
                      linarith only [h]
                    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hh b)
                    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_fiberwise] at hsum
                    have hcard : (∑ b : Bool, ((F.filter fun j => c j = b).card : ℝ)) = F.card := by
                      simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
                      rw [Finset.sum_fiberwise]
                    rw [hcard] at hsum
                    exact hsum
                  let Q : ℕ → Finset (ℕ × ℕ) := fun n => ((Finset.range n) ×ˢ (Finset.range n)).filter fun p => p.1 < p.2
                  have hQcard : ∀ n, (Q n).card = n.choose 2 := by
                    intro n
                    simpa only [Q, Finset.card_range] using (Finset.card_product_filter_lt (s := Finset.range n))
                  have hColorPairs : ∀ n (c : ℕ → Bool) b,
                      (((Finset.range n).filter fun j => c j = b).card.choose 2 : ℝ) =
                        ∑ p ∈ Q n, if c p.1 = b ∧ c p.2 = b then (1 : ℝ) else 0 := by
                    intro n c b
                    rw [← Finset.card_product_filter_lt]
                    have heq : (((Finset.range n).filter fun j => c j = b) ×ˢ
                        ((Finset.range n).filter fun j => c j = b)).filter (fun p => p.1 < p.2) =
                        (Q n).filter fun p => c p.1 = b ∧ c p.2 = b := by
                      ext p
                      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Q]
                      tauto
                    rw [heq]
                    simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
                  let col : CarlssonPartition.Equitable.Plane → Bool := fun x => decide (x ∈ D)
                  have hRscolor : ∀ (i k : Fin M.spatial.m) x y, x ∈ Rs i → y ∈ Rs k → col x = col y → i = k := by
                    intro i k x y hx hy hc
                    have hi := i.isLt
                    have hk := k.isLt
                    apply Fin.ext
                    by_cases hi0 : i.val = 0 <;> by_cases hk0 : k.val = 0
                    · omega
                    · have hxD : x ∈ D := by simpa only [Rs, if_pos hi0] using hx
                      have hyD : y ∉ D := (show y ∈ M.spatial.R \ D from by simpa only [Rs, if_neg hk0] using hy).2
                      simp [col, hxD, hyD] at hc
                    · have hxD : x ∉ D := (show x ∈ M.spatial.R \ D from by simpa only [Rs, if_neg hi0] using hx).2
                      have hyD : y ∈ D := by simpa only [Rs, if_pos hk0] using hy
                      simp [col, hxD, hyD] at hc
                    · omega
                  have hBlockPacking : ∀ (r : ℤ → Request CarlssonPartition.Equitable.Plane)
                      (p : RoutingSchedule CarlssonPartition.Equitable.Plane M.spatial.m),
                      p.Feasible M.spatial.x0 M.spatial.v M.spatial.q r →
                      (∀ i k u, p.tour i k = some u → ∀ j ∈ u.orders, (r j).location ∈ Rs i) →
                      (∀ j, (r j).duration = 1) → ∀ n : ℕ,
                      (∀ j < n, (r (j : ℤ)).arrival = (r 0).arrival + (j : ℝ) / 4) →
                      ENNReal.ofReal ((∑ b : Bool, ∑ q ∈ Q n,
                        if col (r (q.1 : ℤ)).location = b ∧ col (r (q.2 : ℤ)).location = b then (1 : ℝ) else 0)
                          - (n.choose 2 : ℝ) / 4) ≤ ∑ j ∈ Finset.range n, p.waiting r (j : ℤ) := by
                    intro r p hp hd hdu n ha
                    choose drv slot tour ix ht hj hw harr using fun j : ℕ => hVisitCost r p hp (j : ℤ)
                    have hpack := hColorPacking (Finset.range n) (fun j => col (r (j : ℤ)).location)
                      (fun j => (tour j).start (ix j)) (r 0).arrival
                      (fun j hjmem => by
                        have hh := harr j
                        rw [ha j (Finset.mem_range.mp hjmem)] at hh
                        linarith only [hh, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
                    have hsep : ∀ j ∈ Finset.range n, ∀ k ∈ Finset.range n, j ≠ k →
                        col (r (j : ℤ)).location = col (r (k : ℤ)).location →
                        (tour j).start (ix j) + 1 ≤ (tour k).start (ix k) ∨
                          (tour k).start (ix k) + 1 ≤ (tour j).start (ix j) := by
                      intro j hjmem k hkmem hne hc
                      have hdrv : drv j = drv k := hRscolor _ _ _ _
                        (hd _ _ _ (ht j) _ (List.mem_iff_get.mpr ⟨ix j, hj j⟩))
                        (hd _ _ _ (ht k) _ (List.mem_iff_get.mpr ⟨ix k, hj k⟩)) hc
                      apply hSep r p hp (drv j) (slot j) (slot k) (tour j) (tour k) (ix j) (ix k)
                        (ht j) (hdrv ▸ ht k)
                      · rw [hj j, hj k]
                        exact_mod_cast hne
                      · rw [hj j]
                        exact hdu _
                      · rw [hj k]
                        exact hdu _
                    specialize hpack hsep
                    simp only [Finset.card_range] at hpack
                    have hsumj : (∑ j ∈ Finset.range n, (j : ℝ)) = (n.choose 2 : ℝ) := by
                      rw [← Nat.cast_sum, Finset.sum_range_id, ← Nat.choose_two_right]
                    have hsuma : (∑ j ∈ Finset.range n, (r (j : ℤ)).arrival) = n * (r 0).arrival + (n.choose 2 : ℝ) / 4 := by
                      simp_rw [Finset.sum_congr rfl (fun j hjmem => ha j (Finset.mem_range.mp hjmem)),
                        Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                        ← Finset.sum_div, hsumj]
                    have hsumw : (∑ j ∈ Finset.range n, p.waiting r (j : ℤ)) =
                        ENNReal.ofReal (∑ j ∈ Finset.range n, ((tour j).start (ix j) - (r (j : ℤ)).arrival)) := by
                      simp_rw [hw]
                      exact (ENNReal.ofReal_sum_of_nonneg (fun j _ => sub_nonneg.mpr (harr j))).symm
                    rw [hsumw]
                    apply ENNReal.ofReal_le_ofReal
                    rw [Finset.sum_sub_distrib, hsuma]
                    have hcp : (∑ b : Bool, ∑ q ∈ Q n,
                        if col (r (q.1 : ℤ)).location = b ∧ col (r (q.2 : ℤ)).location = b then (1 : ℝ) else 0) =
                        ∑ b : Bool, (((Finset.range n).filter fun j : ℕ => col (r (j : ℤ)).location = b).card.choose 2 : ℝ) := by
                      apply Finset.sum_congr rfl
                      intro b hb
                      exact (hColorPairs n (fun j => col (r (j : ℤ)).location) b).symm
                    rw [hcp]
                    linarith only [hpack]
                  have hcolMeas : Measurable col := by
                    have heq : col = (fun x => if x ∈ D then true else false) := by
                      funext x
                      by_cases hx : x ∈ D <;> simp [col, hx]
                    rw [heq]
                    exact Measurable.ite hD measurable_const measurable_const
                  let markCol : (CarlssonPartition.Equitable.Plane × NNReal) → Bool := fun z => col z.1
                  have hMarkColMeas : Measurable markCol := hcolMeas.comp measurable_fst
                  have hMarkColMass : ∀ b : Bool, M.orderLaw (markCol ⁻¹' {b}) = (1 / 2 : ℝ≥0∞) := by
                    have htrue : M.orderLaw (markCol ⁻¹' {true}) = (1 / 2 : ℝ≥0∞) := by
                      have heq : markCol ⁻¹' {true} = D ×ˢ (Set.univ : Set NNReal) := by
                        ext z
                        simp [markCol, col]
                      rw [heq, horder, Measure.prod_prod, hDm, measure_univ, mul_one]
                    intro b
                    cases b with
                    | true => exact htrue
                    | false =>
                      have heq : markCol ⁻¹' {false} = (markCol ⁻¹' {true})ᶜ := by
                        ext z
                        cases hz : markCol z <;> simp [hz]
                      rw [heq, measure_compl (hMarkColMeas (measurableSet_singleton true)) (measure_ne_top _ _), htrue, measure_univ]
                      norm_num
                  have hβ : ∀ b : Bool, β {b} = (1 / 2 : ℝ≥0∞) := by
                    intro b
                    cases b <;> norm_num [β, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply']
                  have hCylinder : ∀ (F : Finset ℤ) (v : ℤ → Bool),
                      μ {s : B | ∀ z ∈ F, (s z).1 = v z} = (1 / 2 : ℝ≥0∞) ^ F.card := by
                    intro F v
                    have heq : {s : B | ∀ z ∈ F, (s z).1 = v z} =
                        (↑F : Set ℤ).pi (fun z => {v z} ×ˢ (Set.univ : Set (CarlssonPartition.Equitable.Plane × NNReal))) := by
                      ext s
                      change (∀ z ∈ F, (s z).1 = v z) ↔ ∀ z ∈ F, (s z).1 ∈ ({v z} : Set Bool) ∧ (s z).2 ∈ (Set.univ : Set (CarlssonPartition.Equitable.Plane × NNReal))
                      simp
                    rw [heq, Measure.infinitePi_pi]
                    · simp [Measure.prod_prod, hβ]
                    · intro z hz
                      exact (measurableSet_singleton _).prod MeasurableSet.univ
                  have hCylinderPair : ∀ (F : Finset ℤ) (v : ℤ → Bool) (j k : ℤ) (b : Bool),
                      j ∈ F → k ∈ F → j ≠ k →
                      μ {s : B | (∀ z ∈ F, (s z).1 = v z) ∧ markCol (s j).2 = b ∧ markCol (s k).2 = b} =
                        (1 / 2 : ℝ≥0∞) ^ F.card * (1 / 4 : ℝ≥0∞) := by
                    intro F v j k b hj hk hjk
                    let U : ℤ → Set (CarlssonPartition.Equitable.Plane × NNReal) := fun z => if z = j ∨ z = k then markCol ⁻¹' {b} else Set.univ
                    have heq : {s : B | (∀ z ∈ F, (s z).1 = v z) ∧ markCol (s j).2 = b ∧ markCol (s k).2 = b} =
                        (↑F : Set ℤ).pi (fun z => {v z} ×ˢ U z) := by
                      ext s
                      simp only [Set.mem_setOf_eq, Set.mem_pi, Finset.mem_coe, Set.mem_prod,
                        Set.mem_singleton_iff]
                      constructor
                      · rintro ⟨hs, hsj, hsk⟩ z hz
                        refine ⟨hs z hz, ?_⟩
                        dsimp only [U]
                        split_ifs with h
                        · rcases h with rfl | rfl <;> assumption
                        · trivial
                      · intro hs
                        refine ⟨fun z hz => (hs z hz).1, ?_, ?_⟩
                        · simpa [U] using (hs j hj).2
                        · simpa [U] using (hs k hk).2
                    have hU : ∀ z, M.orderLaw (U z) =
                        (if z = j then (1 / 2 : ℝ≥0∞) else 1) * (if z = k then (1 / 2 : ℝ≥0∞) else 1) := by
                      intro z
                      by_cases hzj : z = j
                      · subst z
                        simp [U, hjk, hMarkColMass]
                      · by_cases hzk : z = k
                        · subst z
                          simp [U, hzj, hMarkColMass]
                        · simp [U, hzj, hzk]
                    rw [heq, Measure.infinitePi_pi]
                    · simp_rw [Measure.prod_prod, hβ, hU]
                      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
                      simp only [Finset.prod_const, Finset.prod_ite_eq', hj, hk, if_true]
                      congr 1
                      simp only [one_div]
                      rw [← ENNReal.mul_inv (a := 2) (b := 2) (by simp) (by simp)]
                      norm_num
                    · intro z hz
                      apply (measurableSet_singleton _).prod
                      dsimp only [U]
                      split_ifs
                      · exact hMarkColMeas (measurableSet_singleton b)
                      · exact MeasurableSet.univ
                  let C : ℤ → ℕ → Set B := fun k n => {s | (s (k - 1)).1 = false ∧
                    (s (k + (n : ℤ) - 1)).1 = false ∧ ∀ z : ℤ, k ≤ z → z < k + n - 1 → (s z).1 = true}
                  have hCmeas : ∀ k n, MeasurableSet (C k n) := by
                    intro k n
                    have heq : ∀ z b, Measurable (fun s : B => (s z).1 = b) :=
                      fun z b => (measurableSet_eq_fun (measurable_pi_apply z).fst measurable_const).mem
                    exact measurableSet_setOf.mpr ((heq _ _).and ((heq _ _).and
                      (Measurable.forall fun z => measurable_const.imp (measurable_const.imp (heq z true)))))
                  have hCeq : ∀ k n, 1 ≤ n → C k n =
                      {s : B | ∀ z ∈ Finset.Icc (k - 1) (k + (n : ℤ) - 1),
                        (s z).1 = if z = k - 1 ∨ z = k + n - 1 then false else true} := by
                    intro k n hn
                    ext s
                    constructor
                    · rintro ⟨hl, hr, hi⟩ z hz
                      have hz' := Finset.mem_Icc.mp hz
                      split_ifs with h
                      · rcases h with rfl | rfl <;> assumption
                      · exact hi z (by omega) (by omega)
                    · intro hh
                      refine ⟨?_, ?_, fun z hz hzn => ?_⟩
                      · simpa using hh (k - 1) (Finset.mem_Icc.mpr (by omega))
                      · simpa using hh (k + (n : ℤ) - 1) (Finset.mem_Icc.mpr (by omega))
                      · simpa only [if_neg (show ¬(z = k - 1 ∨ z = k + (n : ℤ) - 1) by omega)] using
                          hh z (Finset.mem_Icc.mpr (by omega))
                  have hCcard : ∀ (k : ℤ) (n : ℕ), (Finset.Icc (k - 1) (k + (n : ℤ) - 1)).card = n + 1 := by
                    intro k n
                    rw [Int.card_Icc]
                    omega
                  have hCmass : ∀ k n, 1 ≤ n → μ (C k n) = (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
                    intro k n hn
                    rw [hCeq k n hn, hCylinder, hCcard]
                  have hCPairMass : ∀ n (p : ℕ × ℕ) b, p.1 < n → p.2 < n → p.1 ≠ p.2 →
                      μ {s : B | s ∈ C 0 n ∧ markCol (s (p.1 : ℤ)).2 = b ∧ markCol (s (p.2 : ℤ)).2 = b} =
                        (1 / 2 : ℝ≥0∞) ^ (n + 1) * (1 / 4 : ℝ≥0∞) := by
                    intro n p b hj hk hjk
                    have hn : 1 ≤ n := by omega
                    simp only [hCeq 0 n hn, Set.mem_setOf_eq]
                    rw [hCylinderPair _ _ _ _ b (Finset.mem_Icc.mpr (by omega)) (Finset.mem_Icc.mpr (by omega))
                      (by exact_mod_cast hjk), hCcard]
                  have hCshift : ∀ k n a s, sh a s ∈ C k n ↔ s ∈ C (k + a) n := by
                    intro k n a s
                    change ((s (k - 1 + a)).1 = false ∧ (s (k + n - 1 + a)).1 = false ∧
                      ∀ z, k ≤ z → z < k + n - 1 → (s (z + a)).1 = true) ↔ _
                    simp only [show k - 1 + a = k + a - 1 by ring,
                      show k + (n : ℤ) - 1 + a = k + a + n - 1 by ring]
                    constructor
                    · rintro ⟨hl, hr, hi⟩
                      refine ⟨hl, hr, fun z hz hzn => ?_⟩
                      simpa using hi (z - a) (by omega) (by omega)
                    · rintro ⟨hl, hr, hi⟩
                      exact ⟨hl, hr, fun z hz hzn => hi (z + a) (by omega) (by omega)⟩
                  have hCunique : ∀ s n m (j k : ℕ), j < n → k < m → s ∈ C (-(j : ℤ)) n →
                      s ∈ C (-(k : ℤ)) m → n = m ∧ j = k := by
                    intro s n m j k hj hk hn hm
                    have hjk : j = k := by
                      by_contra hne
                      rcases lt_or_gt_of_ne hne with hlt | hgt
                      · have hh := hm.2.2 (-(j : ℤ) - 1) (by omega) (by omega)
                        rw [hn.1] at hh
                        contradiction
                      · have hh := hn.2.2 (-(k : ℤ) - 1) (by omega) (by omega)
                        rw [hm.1] at hh
                        contradiction
                    subst k
                    refine ⟨?_, rfl⟩
                    by_contra hne
                    rcases lt_or_gt_of_ne hne with hlt | hgt
                    · have hh := hm.2.2 (-(j : ℤ) + n - 1) (by omega) (by omega)
                      rw [hn.2.1] at hh
                      contradiction
                    · have hh := hn.2.2 (-(j : ℤ) + m - 1) (by omega) (by omega)
                      rw [hm.2.1] at hh
                      contradiction
                  let CP : ℕ → (ℕ × ℕ) → Bool → Set B := fun n p b =>
                    {s | s ∈ C 0 n ∧ markCol (s (p.1 : ℤ)).2 = b ∧ markCol (s (p.2 : ℤ)).2 = b}
                  have hCPmeas : ∀ n p b, MeasurableSet (CP n p b) := by
                    intro n p b
                    exact (hCmeas 0 n).inter
                      ((measurableSet_eq_fun (hMarkColMeas.comp (measurable_pi_apply (p.1 : ℤ)).snd) measurable_const).inter
                      (measurableSet_eq_fun (hMarkColMeas.comp (measurable_pi_apply (p.2 : ℤ)).snd) measurable_const))
                  let price : ℕ → B → ℝ := fun n s =>
                    (∑ b : Bool, ∑ q ∈ Q n, (CP n q b).indicator (fun _ => (1 : ℝ)) s) -
                      (C 0 n).indicator (fun _ => (n.choose 2 : ℝ) / 4) s
                  have hpriceInt : ∀ n, Integrable (price n) μ := by
                    intro n
                    exact (integrable_finset_sum _ (fun b _ =>
                      integrable_finset_sum _ (fun q _ => (integrable_const (1 : ℝ)).indicator (hCPmeas n q b)))).sub
                        ((integrable_const _).indicator (hCmeas 0 n))
                  have hpriceVal : ∀ n s, price n s =
                      (C 0 n).indicator (fun s => (∑ b : Bool, ∑ q ∈ Q n,
                        if markCol (s (q.1 : ℤ)).2 = b ∧ markCol (s (q.2 : ℤ)).2 = b then (1 : ℝ) else 0)
                          - (n.choose 2 : ℝ) / 4) s := by
                    intro n s
                    by_cases hs : s ∈ C 0 n
                    · simp only [price, Set.indicator_of_mem hs]
                      congr 1
                      apply Finset.sum_congr rfl
                      intro b hb
                      apply Finset.sum_congr rfl
                      intro q hq
                      simp [CP, Set.indicator_apply, hs]
                    · simp [price, CP, Set.indicator_apply, hs]
                  have hpriceMean : ∀ n, 1 ≤ n → (∫ s, price n s ∂μ) =
                      (n.choose 2 : ℝ) / 4 * (1 / 2 : ℝ) ^ (n + 1) := by
                    intro n hn
                    dsimp only [price]
                    rw [integral_sub
                      (integrable_finset_sum _ (fun b _ => integrable_finset_sum _
                        (fun q _ => (integrable_const (1 : ℝ)).indicator (hCPmeas n q b))))
                      ((integrable_const _).indicator (hCmeas 0 n)),
                      integral_finset_sum _ (fun b _ => integrable_finset_sum _
                        (fun q _ => (integrable_const (1 : ℝ)).indicator (hCPmeas n q b)))]
                    have hisum : ∀ b : Bool, (∫ s, ∑ q ∈ Q n, (CP n q b).indicator (fun _ => (1 : ℝ)) s ∂μ) =
                        ∑ q ∈ Q n, μ.real (CP n q b) := by
                      intro b
                      rw [integral_finset_sum _ (fun q _ => (integrable_const (1 : ℝ)).indicator (hCPmeas n q b))]
                      apply Finset.sum_congr rfl
                      intro q hq
                      exact integral_indicator_one (hCPmeas n q b)
                    simp_rw [hisum]
                    have hp : ∀ q ∈ Q n, ∀ b, μ.real (CP n q b) = (1 / 2 : ℝ) ^ (n + 1) / 4 := by
                      intro q hq b
                      have hq' := Finset.mem_filter.mp hq
                      have hqr := Finset.mem_product.mp hq'.1
                      rw [measureReal_def, hCPairMass n q b (Finset.mem_range.mp hqr.1)
                        (Finset.mem_range.mp hqr.2) (by omega)]
                      simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_div,
                        ENNReal.toReal_one, ENNReal.toReal_ofNat]
                      ring
                    simp_rw [Finset.sum_congr rfl (fun q hq => hp q hq _), Finset.sum_const, hQcard,
                      nsmul_eq_mul]
                    rw [integral_indicator (hCmeas 0 n), setIntegral_const]
                    rw [measureReal_def, hCmass 0 n hn]
                    simp only [ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_one,
                      ENNReal.toReal_ofNat, smul_eq_mul, Fintype.sum_bool, Finset.card_univ, Fintype.card_bool]
                    ring
                  have hIntegralLower : ∀ {Y : Type} [MeasurableSpace Y] (η : Measure Y) (f : Y → ℝ),
                      Integrable f η → ENNReal.ofReal (∫ y, f y ∂η) ≤ ∫⁻ y, ENNReal.ofReal (f y) ∂η := by
                    intro Y _ η f hf
                    calc
                      _ ≤ ENNReal.ofReal (∫ y, max (f y) 0 ∂η) := ENNReal.ofReal_le_ofReal
                        (integral_mono hf hf.pos_part (fun y => le_max_left _ _))
                      _ = _ := by
                        rw [ofReal_integral_eq_lintegral_ofReal hf.pos_part (Filter.Eventually.of_forall fun y => le_max_right _ _)]
                        simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero]
                        apply lintegral_congr
                        intro y
                        exact max_eq_left (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal (f y) from bot_le)
                  have hActiveUnique : ∀ s (a b : Σ n : ℕ, Fin (n + 2)),
                      s ∈ C (-(a.2.val : ℤ)) (a.1 + 2) → s ∈ C (-(b.2.val : ℤ)) (b.1 + 2) → a = b := by
                    intro s ⟨n, j⟩ ⟨m, k⟩ hj hk
                    obtain ⟨hnm, hjk⟩ := hCunique s (n + 2) (m + 2) j.val k.val j.isLt k.isLt hj hk
                    have hnm' : n = m := by omega
                    subst m
                    have hjk' : j = k := Fin.ext hjk
                    subst k
                    rfl
                  have hMassTransport : ∀ (w : ℤ → B → ℝ≥0∞),
                      (∀ j, AEMeasurable (w j) μ) →
                      (∀ j : ℤ, ∀ᵐ s ∂μ, w 0 (sh j s) = w j s) →
                      (∑' n : ℕ, ∑ j : Fin (n + 2), ∫⁻ s, (C 0 (n + 2)).indicator (w (j.val : ℤ)) s ∂μ) ≤
                        ∫⁻ s, w 0 s ∂μ := by
                    intro w hw hstat
                    have htrans : ∀ n (j : Fin (n + 2)),
                        (∫⁻ s, (C 0 (n + 2)).indicator (w (j.val : ℤ)) s ∂μ) =
                          ∫⁻ s, (C (-(j.val : ℤ)) (n + 2)).indicator (w 0) s ∂μ := by
                      intro n j
                      have hf := (hw 0).indicator (hCmeas (-(j.val : ℤ)) (n + 2))
                      calc
                        _ = ∫⁻ s, (C (-(j.val : ℤ)) (n + 2)).indicator (w 0) (sh (j.val : ℤ) s) ∂μ := by
                          apply lintegral_congr_ae
                          filter_upwards [hstat (j.val : ℤ)] with s hs
                          simp only [Set.indicator_apply, hCshift, neg_add_cancel, hs]
                        _ = ∫⁻ s, (C (-(j.val : ℤ)) (n + 2)).indicator (w 0) s ∂Measure.map (sh (j.val : ℤ)) μ := by
                          apply (lintegral_map' _ (hshmeas _).aemeasurable).symm
                          rwa [(hμsh _).map_eq]
                        _ = _ := by rw [(hμsh _).map_eq]
                    simp_rw [htrans]
                    have hle : ∀ s, (∑' a : Σ n : ℕ, Fin (n + 2),
                        (C (-(a.2.val : ℤ)) (a.1 + 2)).indicator (w 0) s) ≤ w 0 s := by
                      intro s
                      by_cases hex : ∃ a : Σ n : ℕ, Fin (n + 2), s ∈ C (-(a.2.val : ℤ)) (a.1 + 2)
                      · obtain ⟨a, ha⟩ := hex
                        rw [tsum_eq_single a]
                        · simp [ha]
                        · intro b hba
                          have hb : s ∉ C (-(b.2.val : ℤ)) (b.1 + 2) := fun hb => hba (hActiveUnique s b a hb ha)
                          exact Set.indicator_of_notMem hb _
                      · have hz : ∀ a : Σ n : ℕ, Fin (n + 2), (C (-(a.2.val : ℤ)) (a.1 + 2)).indicator (w 0) s = 0 := by
                          intro a
                          exact Set.indicator_of_notMem (fun ha => hex ⟨a, ha⟩) _
                        simp only [hz, tsum_zero, zero_le]
                    have hh : (∫⁻ s, ∑' a : Σ n : ℕ, Fin (n + 2),
                        (C (-(a.2.val : ℤ)) (a.1 + 2)).indicator (w 0) s ∂μ) ≤ ∫⁻ s, w 0 s ∂μ := lintegral_mono hle
                    rw [lintegral_tsum (fun a => (hw 0).indicator (hCmeas _ _))] at hh
                    rw [ENNReal.tsum_sigma (fun n (j : Fin (n + 2)) =>
                      ∫⁻ s, (C (-(j.val : ℤ)) (n + 2)).indicator (w 0) s ∂μ)] at hh
                    simpa only [tsum_fintype] using hh
                  have hCtime : ∀ (lam : {lam : ℝ // 0 < lam}), lam.val < 1 / 4 → ∀ n s,
                      s ∈ C 0 n → ∀ j : ℕ, j < n → T lam (j : ℤ) (ι s) = T lam 0 (ι s) + (j : ℝ) / 4 := by
                    intro lam hl n s hs j hj
                    have hl1 : lam.val < 1 := by linarith only [hl]
                    have hlin : ∀ j : ℕ, j < n → S (G lam s) (j : ℤ) = (j : ℝ) / 4 := by
                      intro j
                      induction j with
                      | zero => intro _; simp only [Nat.cast_zero, hSz, zero_div]
                      | succ j ih =>
                        intro hj
                        have hbit := hs.2.2 (j : ℤ) (by omega) (by omega)
                        rw [Nat.cast_succ, hSstep, ih (by omega)]
                        simp only [G, τ, if_pos hl1, hbit, if_true]
                        push_cast
                        ring
                    simpa only [T, H, ι, mul_zero, sub_zero, hSz, zero_add] using hlin j hj
                  have hcoeffSum : (∑' n : ℕ, ENNReal.ofReal ((((n + 2).choose 2 : ℝ) / 4) * (1 / 2 : ℝ) ^ (n + 3))) =
                      (1 / 4 : ℝ≥0∞) := by
                    have hh := (hasSum_choose_mul_geometric_of_norm_lt_one 2
                      (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)).mul_left (1 / 32 : ℝ)
                    have heq : ∀ n : ℕ, ((n + 2).choose 2 : ℝ) / 4 * (1 / 2 : ℝ) ^ (n + 3) =
                        (1 / 32 : ℝ) * ((n + 2).choose 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
                      intro n
                      rw [pow_add]
                      ring
                    have hs : HasSum (fun n : ℕ => ((n + 2).choose 2 : ℝ) / 4 * (1 / 2 : ℝ) ^ (n + 3)) (1 / 4 : ℝ) := by
                      have hf : (fun n : ℕ => ((n + 2).choose 2 : ℝ) / 4 * (1 / 2 : ℝ) ^ (n + 3)) =
                          (fun n : ℕ => (1 / 32 : ℝ) * (((n + 2).choose 2 : ℝ) * (1 / 2 : ℝ) ^ n)) := by
                        funext n
                        rw [heq]
                        ring
                      rw [hf]
                      norm_num at hh
                      exact hh
                    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (by positivity)) hs.summable, hs.tsum_eq]
                    norm_num [ENNReal.ofReal_div_of_pos]
                  have hLower : ∀ (lam : {lam : ℝ // 0 < lam}), lam.val < 1 / 4 →
                      ∀ E : Execution (renewal lam) M.spatial.m,
                      E.Valid M.spatial.x0 M.spatial.v M.spatial.q → E.StationaryCosts → E.DedicatedTo Rs →
                      (5 / 4 : ℝ≥0∞) ≤ E.meanDelivery := by
                    intro lam hl E he hs hd
                    have hιmp : MeasurePreserving ι μ P0 := ⟨hιmeas, rfl⟩
                    let w : ℤ → B → ℝ≥0∞ := fun j s => E.waiting j (ι s)
                    have hwm : ∀ j, AEMeasurable (w j) μ := by
                      intro j
                      exact (he.2.2.2 j).1.comp_quasiMeasurePreserving hιmp.quasiMeasurePreserving
                    have hwstat : ∀ j : ℤ, ∀ᵐ s ∂μ, w 0 (sh j s) = w j s := by
                      intro j
                      filter_upwards [hιmp.quasiMeasurePreserving.ae (hs j)] with s hs
                      have hh := hs.1
                      change E.waiting 0 (θ lam (T lam j (ι s)) (ι s)) = E.waiting j (ι s) at hh
                      simpa only [hArrivalShift, ι] using hh
                    have hgood : ∀ᵐ s ∂μ,
                        (E.schedule (ι s)).Feasible M.spatial.x0 M.spatial.v M.spatial.q ((renewal lam).request (ι s)) ∧
                        (∀ i k u, (E.schedule (ι s)).tour i k = some u →
                          ∀ j ∈ u.orders, ((renewal lam).request (ι s) j).location ∈ Rs i) ∧
                        ∀ j, ((renewal lam).request (ι s) j).duration = 1 := by
                      filter_upwards [hιmp.quasiMeasurePreserving.ae he.2.2.1,
                        hιmp.quasiMeasurePreserving.ae hd, hMarksGood] with s hf hd hm
                      exact ⟨hf, hd, fun j => (hm j).2⟩
                    have hcluster : ∀ n : ℕ,
                        ENNReal.ofReal ((((n + 2).choose 2 : ℝ) / 4) * (1 / 2 : ℝ) ^ (n + 3)) ≤
                          ∑ j : Fin (n + 2), ∫⁻ s, (C 0 (n + 2)).indicator (w (j.val : ℤ)) s ∂μ := by
                      intro n
                      have hpoint : ∀ᵐ s ∂μ, ENNReal.ofReal (price (n + 2) s) ≤
                          ∑ j : Fin (n + 2), (C 0 (n + 2)).indicator (w (j.val : ℤ)) s := by
                        filter_upwards [hgood] with s hs
                        rw [hpriceVal]
                        by_cases hcs : s ∈ C 0 (n + 2)
                        · simp only [Set.indicator_of_mem hcs]
                          rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => w (j : ℤ) s) (n + 2)]
                          exact hBlockPacking ((renewal lam).request (ι s)) (E.schedule (ι s)) hs.1 hs.2.1 hs.2.2
                            (n + 2) (hCtime lam hl (n + 2) s hcs)
                        · simp only [Set.indicator_of_notMem hcs, ENNReal.ofReal_zero, Finset.sum_const_zero, le_refl]
                      calc
                        _ = ENNReal.ofReal (∫ s, price (n + 2) s ∂μ) := by rw [hpriceMean (n + 2) (by omega)]
                        _ ≤ ∫⁻ s, ENNReal.ofReal (price (n + 2) s) ∂μ := hIntegralLower μ _ (hpriceInt _)
                        _ ≤ ∫⁻ s, ∑ j : Fin (n + 2), (C 0 (n + 2)).indicator (w (j.val : ℤ)) s ∂μ := lintegral_mono_ae hpoint
                        _ = _ := lintegral_finset_sum' _ (fun j _ => (hwm _).indicator (hCmeas _ _))
                    have hwait : (1 / 4 : ℝ≥0∞) ≤ ∫⁻ s, w 0 s ∂μ := by
                      rw [← hcoeffSum]
                      exact (ENNReal.tsum_le_tsum hcluster).trans (hMassTransport w hwm hwstat)
                    change (5 / 4 : ℝ≥0∞) ≤ ∫⁻ ω, E.delivery 0 ω ∂P0
                    rw [lintegral_map' (he.2.2.2 0).2 hιmeas.aemeasurable]
                    calc
                      (5 / 4 : ℝ≥0∞) = (1 / 4 : ℝ≥0∞) + 1 := by
                        have hh := ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 1)
                        norm_num [ENNReal.ofReal_div_of_pos] at hh
                        simpa only [one_div] using hh
                      _ ≤ (∫⁻ s, w 0 s ∂μ) + 1 := add_le_add hwait (le_refl 1)
                      _ = ∫⁻ s, w 0 s + 1 ∂μ := by rw [lintegral_add_left' (hwm 0)]; simp
                      _ = ∫⁻ s, E.delivery 0 (ι s) ∂μ := by
                        apply lintegral_congr_ae
                        filter_upwards [hMarksGood] with s hs
                        change E.waiting 0 (ι s) + 1 = E.waiting 0 (ι s) + (((s 0).2.2 : NNReal) : ℝ≥0∞)
                        rw [(hs 0).2]
                        rfl
                  refine ⟨Ω, inferInstance, A, Rs, hRsp, hRshalf, fun lam => rfl, ?_⟩
                  apply Filter.Eventually.of_forall
                  intro lam
                  exact ⟨hUpper ⟨lam.val, lam.property.1⟩ lam.property.2,
                    hLower ⟨lam.val, lam.property.1⟩ lam.property.2⟩
                )
