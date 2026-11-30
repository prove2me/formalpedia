-- Prove2me | solution 1 for NHPPArrivals.LinearRate.Supplement.conditioning
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:22:07.110632+00:00
-- url     : https://prove2.me/submissions/6db32c96-0607-4061-8d75-ca930da3b428

import Mathlib
import Definitions.hex_d3.hex_c5.Def_NHPPArrivals_LinearRate_Supplement_ConditionalSample

open NHPPArrivals
open NHPPArrivals.LinearRate
open NHPPArrivals.LinearRate.Supplement

open MeasureTheory ProbabilityTheory

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (lam : ℝ → ℝ) (T c : ℝ) (hrate : AdmissibleRate lam T) (hc : 0 < c)
    (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ)
    (hN : IsNHPP P (fun s => c * lam s) T N X) :
    0 < cumRate lam T ∧
    IsProbabilityMeasure (scaledArrivalLaw lam T) ∧
    scaledArrivalLaw lam T = volume.withDensity (fun t => ENNReal.ofReal (condDensity lam T t)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      (scaledArrivalLaw lam T).real (Set.Iic t) = condCdf lam T t ∧
      condDensity lam T t = T * lam (t * T) / cumRate lam T) ∧
    (∀ n : ℕ, 0 < P {ω | N T ω = n} ∧
      conditionalVectorLaw P N X T n = orderedLaw (scaledArrivalLaw lam T) n) ∧
    scaledArrivalLaw (fun s => c * lam s) T = scaledArrivalLaw lam T ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      condCdf (fun s => c * lam s) T t = condCdf lam T t) ∧
    (∀ t : ℝ, condDensity (fun s => c * lam s) T t = condDensity lam T t) := by
      obtain ⟨hT, hint, hnn, hfin⟩ := hrate
      have hTne : T ≠ 0 := hT.ne'
      have hmeas : Measurable (fun s : ℝ => s / T) := measurable_id.div_const T
      -- positivity of the cumulative rate
      have hΛ : 0 < cumRate lam T := by
        unfold cumRate
        rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' _ hint]
        · refine ⟨hT, ?_⟩
          have hsub : Set.Ioc 0 T \ {s ∈ Set.Icc (0 : ℝ) T | lam s = 0} ⊆
              Function.support lam ∩ Set.Ioc 0 T := by
            intro s ⟨hs, hs'⟩
            refine ⟨?_, hs⟩
            intro h0
            exact hs' ⟨Set.Ioc_subset_Icc_self hs, h0⟩
          refine lt_of_lt_of_le ?_ (measure_mono hsub)
          rw [measure_diff_null (hfin.measure_zero _), Real.volume_Ioc]
          simpa using hT
        · rw [Set.uIoc_of_le hT.le]
          exact ae_restrict_of_forall_mem measurableSet_Ioc
            (fun s hs => hnn s (Set.Ioc_subset_Icc_self hs))
      have hΛne : cumRate lam T ≠ 0 := hΛ.ne'
      have hcum : ∀ t, cumRate (fun s => c * lam s) t = c * cumRate lam t := by
        intro t
        unfold cumRate
        exact intervalIntegral.integral_const_mul c lam
      -- arrival law of a set inside [0,T]
      have hIntOn : IntegrableOn lam (Set.Icc 0 T) volume := by
        rw [integrableOn_Icc_iff_integrableOn_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hint
      have harr : ∀ a ∈ Set.Icc (0:ℝ) T, arrivalLaw lam T (Set.Iic a) =
          ENNReal.ofReal (cumRate lam a / cumRate lam T) := by
        intro a ha
        unfold arrivalLaw
        have hset : Set.Iic a ∩ Set.Icc 0 T = Set.Icc 0 a := by
          ext s; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
          constructor
          · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
          · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans ha.2⟩
        rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, hset]
        rw [← ofReal_integral_eq_lintegral_ofReal]
        · congr 1
          rw [integral_div, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha.1]
          rfl
        · exact ((hIntOn.mono_set (Set.Icc_subset_Icc_right ha.2)).div_const _)
        · exact ae_restrict_of_forall_mem measurableSet_Icc
            (fun s hs => div_nonneg (hnn s ⟨hs.1, hs.2.trans ha.2⟩) hΛ.le)
      have hcumnn : ∀ a ∈ Set.Icc (0:ℝ) T, 0 ≤ cumRate lam a := by
        intro a ha
        unfold cumRate
        exact intervalIntegral.integral_nonneg ha.1 (fun s hs => hnn s ⟨hs.1, hs.2.trans ha.2⟩)
      have hscaled_Iic : ∀ t ∈ Set.Icc (0:ℝ) 1, scaledArrivalLaw lam T (Set.Iic t) =
          ENNReal.ofReal (cumRate lam (t * T) / cumRate lam T) := by
        intro t ht
        unfold scaledArrivalLaw
        rw [Measure.map_apply (hmeas) measurableSet_Iic]
        have : (fun s => s / T) ⁻¹' Set.Iic t = Set.Iic (t * T) := by
          ext s
          simp [div_le_iff₀ hT]
        rw [this]
        exact harr _ ⟨mul_nonneg ht.1 hT.le, by nlinarith [ht.2]⟩
      have hprob : IsProbabilityMeasure (scaledArrivalLaw lam T) := by
        constructor
        have h1 := hscaled_Iic 1 ⟨zero_le_one, le_rfl⟩
        have hle : scaledArrivalLaw lam T (Set.Iic 1) ≤ scaledArrivalLaw lam T Set.univ :=
          measure_mono (Set.subset_univ _)
        have hge : scaledArrivalLaw lam T Set.univ ≤ scaledArrivalLaw lam T (Set.Iic 1) := by
          unfold scaledArrivalLaw
          rw [Measure.map_apply (hmeas) MeasurableSet.univ,
            Measure.map_apply (hmeas) measurableSet_Iic]
          unfold arrivalLaw
          rw [Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, withDensity_apply _ (measurableSet_Iic.preimage
            (hmeas))]
          rw [Measure.restrict_restrict (measurableSet_Iic.preimage hmeas)]
          apply lintegral_mono_set
          intro s hs
          refine ⟨?_, hs⟩
          simp only [Set.mem_preimage, Set.mem_Iic]
          rw [div_le_one hT]
          exact hs.2
        rw [le_antisymm hge hle, h1, one_mul, div_self hΛne, ENNReal.ofReal_one]
      have hiff : ∀ t : ℝ, t * T ∈ Set.Icc (0:ℝ) T ↔ t ∈ Set.Icc (0:ℝ) 1 := by
        intro t
        simp only [Set.mem_Icc]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨nonneg_of_mul_nonneg_left h1 hT, by nlinarith⟩
        · rintro ⟨h1, h2⟩
          exact ⟨mul_nonneg h1 hT.le, by nlinarith⟩
      have hcov : ∀ f : ℝ → ENNReal, ∫⁻ x, f (x * T) = ENNReal.ofReal |T⁻¹| * ∫⁻ x, f x := by
        intro f
        have := lintegral_map_equiv f (MeasurableEquiv.mulRight₀ T hTne) (μ := volume)
        rw [← smul_eq_mul, ← lintegral_smul_measure, ← Real.map_volume_mul_right hTne]
        exact this.symm
      have hdens : scaledArrivalLaw lam T =
          volume.withDensity (fun t => ENNReal.ofReal (condDensity lam T t)) := by
        ext A hA
        have hB : MeasurableSet ((fun s => s / T) ⁻¹' A) := hA.preimage hmeas
        unfold scaledArrivalLaw arrivalLaw
        rw [Measure.map_apply hmeas hA, withDensity_apply _ hB, withDensity_apply _ hA,
          Measure.restrict_restrict hB, ← lintegral_indicator (hB.inter measurableSet_Icc),
          ← lintegral_indicator hA]
        set F : ℝ → ENNReal := ((fun s => s / T) ⁻¹' A ∩ Set.Icc 0 T).indicator
          (fun s => ENNReal.ofReal (lam s / cumRate lam T)) with hF
        have hpt : ∀ t, A.indicator (fun t => ENNReal.ofReal (condDensity lam T t)) t =
            ENNReal.ofReal T * F (t * T) := by
          intro t
          have hmem : t * T ∈ (fun s => s / T) ⁻¹' A ∩ Set.Icc 0 T ↔ t ∈ A ∧ t ∈ Set.Icc (0:ℝ) 1 := by
            rw [Set.mem_inter_iff, Set.mem_preimage, mul_div_cancel_right₀ t hTne, hiff]
          rw [hF]
          by_cases htA : t ∈ A
          · by_cases ht : t ∈ Set.Icc (0:ℝ) 1
            · rw [Set.indicator_of_mem htA, Set.indicator_of_mem (hmem.mpr ⟨htA, ht⟩)]
              simp only [condDensity, if_pos ht]
              rw [mul_div_assoc, ENNReal.ofReal_mul hT.le]
            · rw [Set.indicator_of_mem htA, Set.indicator_of_notMem (fun h => ht (hmem.mp h).2)]
              simp [condDensity, ht]
          · rw [Set.indicator_of_notMem htA, Set.indicator_of_notMem (fun h => htA (hmem.mp h).1)]
            simp
        simp_rw [hpt]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hcov, ← mul_assoc,
          ← ENNReal.ofReal_mul hT.le, abs_of_pos (inv_pos.mpr hT), mul_inv_cancel₀ hTne,
          ENNReal.ofReal_one, one_mul]
      refine ⟨hΛ, hprob, hdens, ?_, ?_, ?_, ?_, ?_⟩
      · intro t ht
        refine ⟨?_, by simp [condDensity, ht]⟩
        rw [Measure.real, hscaled_Iic t ht, ENNReal.toReal_ofReal
          (div_nonneg (hcumnn _ ((hiff t).mpr ht)) hΛ.le)]
        rfl
      · obtain ⟨⟨hNmeas, hXmeas, hae⟩, hinc⟩ := hN
        have h0 : ∀ᵐ ω ∂P, N 0 ω = 0 := by
          filter_upwards [hae] with ω hω
          rw [hω.2.2 0 ⟨le_rfl, hT.le⟩, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j hj
          exact not_le.mpr (hω.2.1 j (Finset.mem_range.mp hj)).1
        intro n
        have hpos : 0 < P {ω | N T ω = n} := by
          have hI := hinc 1 (fun _ => 0) (fun _ => T) (fun _ => n)
            (fun _ => ⟨le_rfl, hT.le, le_rfl⟩)
            (fun i j hij => absurd (Subsingleton.elim i j) hij)
          have hcongr : {ω | N T ω = n} =ᵐ[P] {ω | ∀ i : Fin 1, N T ω - N 0 ω = n} := by
            filter_upwards [h0] with ω hω
            change (N T ω = n) = (∀ i : Fin 1, N T ω - N 0 ω = n)
            simp [hω]
          rw [measure_congr hcongr, hI, Fin.prod_univ_one]
          simp only [poissonMeasure, PMF.toMeasure_apply_singleton]
          simp
          refine lt_of_lt_of_le ?_ (ENNReal.le_tsum n)
          have hr : 0 < ∫ s in (0:ℝ)..T, c * lam s := by
            have := hcum T
            unfold cumRate at this
            rw [this]
            exact mul_pos hc hΛ
          simp only [Pi.single_eq_same, mul_one]
          apply ENNReal.ofReal_pos.mpr
          have : (0:ℝ) < ((∫ s in (0:ℝ)..T, c * lam s).toNNReal : ℝ) := by
            simpa using hr
          positivity
        refine ⟨hpos, ?_⟩
        have hXv : Measurable (fun ω (i : Fin n) => X (i : ℕ) ω / T) :=
          measurable_pi_iff.mpr (fun i => (hXmeas i).div_const T)
        have hcondprob : IsProbabilityMeasure (conditionalVectorLaw P N X T n) := by
          constructor
          unfold conditionalVectorLaw
          rw [Measure.map_apply hXv MeasurableSet.univ, Set.preimage_univ, Measure.smul_apply,
            Measure.restrict_apply_univ, smul_eq_mul]
          exact ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top _ _)
        rcases n with _ | n
        · ext A hA
          rcases Set.eq_empty_or_nonempty A with h | h
          · rw [h, measure_empty, measure_empty]
          · have hAu : A = Set.univ := Set.eq_univ_of_forall (fun x => by
              obtain ⟨y, hy⟩ := h
              rwa [Subsingleton.elim x y])
            rw [hAu, measure_univ]
            unfold orderedLaw
            rw [Measure.map_apply (Subsingleton.measurable) MeasurableSet.univ, Set.preimage_univ,
              measure_univ]
        · have huniq : ∀ (m : ℕ) (Q O : Measure (Fin m → ℝ)), IsProbabilityMeasure Q → IsProbabilityMeasure O →
              ∀ (S : Set (Fin m → ℝ)), S = {x | (∀ i j, i < j → x i < x j) ∧ ∀ i, x i ∈ Set.Ioc (0:ℝ) 1} →
              Q Sᶜ = 0 →
              (∀ a b : Fin m → ℝ, (∀ i, 0 ≤ a i ∧ b i ≤ 1) → (∀ i j, i < j → b i ≤ a j) →
                Q (Set.univ.pi fun i => Set.Ioc (a i) (b i)) = O (Set.univ.pi fun i => Set.Ioc (a i) (b i))) →
              Q = O := by
            intro m Q O hQ hO S hS hQS hbox
            set G : Set (Set (Fin m → ℝ)) := {B | ∃ a b : Fin m → ℝ, ((∀ i, 0 ≤ a i ∧ b i ≤ 1) ∧ (∀ i j, i < j → b i ≤ a j)) ∧
                B = Set.univ.pi fun i => Set.Ioc (a i) (b i)} ∪ {C | MeasurableSet C ∧ C ⊆ Sᶜ} with hG
            have hSm : MeasurableSet S := by
              have h1 : {x : Fin m → ℝ | ∀ i j, i < j → x i < x j} = ⋂ i, ⋂ j, {x | i < j → x i < x j} := by
                ext; simp
              have h2 : {x : Fin m → ℝ | ∀ i, x i ∈ Set.Ioc (0:ℝ) 1} = ⋂ i, {x | x i ∈ Set.Ioc (0:ℝ) 1} := by
                ext; simp
              rw [hS, Set.setOf_and, h1, h2]
              refine MeasurableSet.inter ?_ ?_
              · refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
                by_cases hij : i < j
                · simp only [hij, true_implies]
                  exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
                · simp [hij]
              · exact MeasurableSet.iInter fun i => measurableSet_Ioc.preimage (measurable_pi_apply i)
            have hOS : O Sᶜ = 0 := by
              set G1 : Set (Set (Fin m → ℝ)) := {B | ∃ a b : Fin m → ℝ, ((∀ i, 0 ≤ a i ∧ b i ≤ 1) ∧
                (∀ i j, i < j → b i ≤ a j)) ∧ B = Set.univ.pi fun i => Set.Ioc (a i) (b i)} with hG1
              have hpi1 : IsPiSystem G1 := by
                rintro s ⟨a, b, ⟨hab1, hab2⟩, rfl⟩ t ⟨a', b', ⟨hab1', hab2'⟩, rfl⟩ -
                refine ⟨fun i => max (a i) (a' i), fun i => min (b i) (b' i), ⟨fun i => ⟨le_max_of_le_left (hab1 i).1, min_le_of_left_le (hab1 i).2⟩, fun i j hij => min_le_of_left_le ((hab2 i j hij).trans (le_max_left _ _))⟩, ?_⟩
                ext x
                simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioc, max_lt_iff, le_min_iff]
                constructor
                · rintro ⟨h1, h2⟩ i; exact ⟨⟨(h1 i).1, (h2 i).1⟩, (h1 i).2, (h2 i).2⟩
                · intro h; exact ⟨fun i => ⟨(h i).1.1, (h i).2.1⟩, fun i => ⟨(h i).1.2, (h i).2.2⟩⟩
              have hSg : MeasurableSet[MeasurableSpace.generateFrom G1] S := by
                classical
                let aa : (Fin m → ℚ) × (Fin m → ℚ) → Fin m → ℝ := fun p k => (p.1 k : ℝ)
                let bb : (Fin m → ℚ) × (Fin m → ℚ) → Fin m → ℝ := fun p k => min 1 (p.2 k : ℝ)
                let OB : (Fin m → ℚ) × (Fin m → ℚ) → Prop := fun p =>
                  (∀ k, 0 ≤ aa p k ∧ bb p k ≤ 1) ∧ (∀ k l, k < l → bb p k ≤ aa p l)
                let Bx : (Fin m → ℚ) × (Fin m → ℚ) → Set (Fin m → ℝ) := fun p =>
                  if OB p then Set.univ.pi fun k => Set.Ioc (aa p k) (bb p k) else ∅
                have heq : S = ⋃ p, Bx p := by
                  ext x
                  simp only [Set.mem_iUnion]
                  constructor
                  · intro hxS
                    rw [hS] at hxS
                    obtain ⟨hinc, hrng⟩ := hxS
                    have hev : ∀ᶠ δ in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < δ ∧ (∀ k, δ < x k) ∧
                        ∀ k l, k < l → δ < x l - x k := by
                      refine (eventually_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds ?_)
                      refine (Filter.eventually_all.2 fun k => eventually_lt_nhds (hrng k).1).and ?_
                      refine Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun l => ?_
                      by_cases hkl : k < l
                      · filter_upwards [eventually_lt_nhds (sub_pos.2 (hinc k l hkl))] with δ hδ _ using hδ
                      · exact Filter.Eventually.of_forall fun δ h => absurd h hkl
                    obtain ⟨δ, hδ0, hδx, hδd⟩ := hev.exists
                    have hα : ∀ k, ∃ q : ℚ, x k - δ/2 < q ∧ (q:ℝ) < x k := fun k => exists_rat_btwn (by linarith)
                    have hβ : ∀ k, ∃ q : ℚ, x k < q ∧ (q:ℝ) < x k + δ/2 := fun k => exists_rat_btwn (by linarith)
                    choose α hα using hα
                    choose β hβ using hβ
                    refine ⟨(α, β), ?_⟩
                    have hOB : OB (α, β) := by
                      refine ⟨fun k => ⟨?_, ?_⟩, fun k l hkl => ?_⟩
                      · show (0:ℝ) ≤ α k
                        linarith [(hα k).1, hδx k]
                      · exact min_le_left _ _
                      · show min 1 (β k : ℝ) ≤ α l
                        refine (min_le_right _ _).trans ?_
                        linarith [(hβ k).2, (hα l).1, hδd k l hkl]
                    simp only [Bx, if_pos hOB, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioc]
                    intro k
                    exact ⟨(hα k).2, le_min (hrng k).2 (hβ k).1.le⟩
                  · rintro ⟨p, hp⟩
                    by_cases hOB : OB p
                    · simp only [Bx, if_pos hOB, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioc] at hp
                      rw [hS]
                      exact ⟨fun k l hkl => (hp k).2.trans_lt ((hOB.2 k l hkl).trans_lt (hp l).1), fun k =>
                        ⟨(hOB.1 k).1.trans_lt (hp k).1, (hp k).2.trans (hOB.1 k).2⟩⟩
                    · simp [Bx, if_neg hOB] at hp
                rw [heq]
                refine @MeasurableSet.iUnion _ _ (MeasurableSpace.generateFrom G1) _ _ fun p => ?_
                by_cases hOB : OB p
                · simp only [Bx, if_pos hOB]
                  exact MeasurableSpace.measurableSet_generateFrom ⟨aa p, bb p, hOB, rfl⟩
                · simp only [Bx, if_neg hOB]; exact @MeasurableSet.empty _ (MeasurableSpace.generateFrom G1)
              have hQO : Q S = O S := ext_on_measurableSpace_of_generate_finite _ G1
                (by rintro s ⟨a, b, ⟨h1, h2⟩, rfl⟩; exact hbox a b h1 h2)
                (MeasurableSpace.generateFrom_le (by
                  rintro s ⟨a, b, -, rfl⟩; exact MeasurableSet.univ_pi fun i => measurableSet_Ioc))
                rfl hpi1 (by simp) hSg
              rw [measure_compl hSm (measure_ne_top O S), measure_univ, ← hQO, ← measure_univ (μ := Q),
                ← measure_compl hSm (measure_ne_top Q S), hQS]
            have hpi : IsPiSystem G := by
              rintro s hs t ht -
              rcases hs with ⟨a, b, ⟨hab1, hab2⟩, rfl⟩ | ⟨hs1, hs2⟩
              · rcases ht with ⟨a', b', ⟨hab1', hab2'⟩, rfl⟩ | ⟨ht1, ht2⟩
                · left
                  refine ⟨fun i => max (a i) (a' i), fun i => min (b i) (b' i), ⟨fun i => ⟨le_max_of_le_left (hab1 i).1, min_le_of_left_le (hab1 i).2⟩, fun i j hij => min_le_of_left_le ((hab2 i j hij).trans (le_max_left _ _))⟩, ?_⟩
                  ext x
                  simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioc, max_lt_iff, le_min_iff]
                  constructor
                  · rintro ⟨h1, h2⟩ i; exact ⟨⟨(h1 i).1, (h2 i).1⟩, (h1 i).2, (h2 i).2⟩
                  · intro h; exact ⟨fun i => ⟨(h i).1.1, (h i).2.1⟩, fun i => ⟨(h i).1.2, (h i).2.2⟩⟩
                · right
                  exact ⟨(MeasurableSet.univ_pi fun i => measurableSet_Ioc).inter ht1, Set.inter_subset_right.trans ht2⟩
              · right
                exact ⟨hs1.inter (by rcases ht with ⟨a, b, -, rfl⟩ | ⟨ht1, -⟩; exacts [MeasurableSet.univ_pi fun i => measurableSet_Ioc, ht1]), Set.inter_subset_left.trans hs2⟩
            have hgen : (MeasurableSpace.pi : MeasurableSpace (Fin m → ℝ)) = MeasurableSpace.generateFrom G := by
              apply le_antisymm
              · clear_value G
                refine iSup_le fun i => ?_
                refine Measurable.comap_le ?_
                refine @measurable_of_Iic _ _ _ _ _ (MeasurableSpace.generateFrom G) _ _ _ _ fun r => ?_
                set A : Set (Fin m → ℝ) := (fun x => x i) ⁻¹' Set.Iic r with hA
                have hAm : MeasurableSet A := measurableSet_Iic.preimage (measurable_pi_apply i)
                have hsplit : A = (A ∩ Sᶜ) ∪ (A ∩ S) := by
                  rw [← Set.inter_union_distrib_left, Set.compl_union_self, Set.inter_univ]
                rw [hsplit]
                refine MeasurableSet.union (MeasurableSpace.measurableSet_generateFrom ?_) ?_
                · rw [hG]; right; exact ⟨hAm.inter hSm.compl, Set.inter_subset_right⟩
                classical
                let t : Fin m → ℝ := fun k => if k = i then r else 1
                let aa : (Fin m → ℚ) × (Fin m → ℚ) → Fin m → ℝ := fun p k => (p.1 k : ℝ)
                let bb : (Fin m → ℚ) × (Fin m → ℚ) → Fin m → ℝ := fun p k => min (min (t k) 1) (p.2 k : ℝ)
                let OB : (Fin m → ℚ) × (Fin m → ℚ) → Prop := fun p =>
                  (∀ k, 0 ≤ aa p k ∧ bb p k ≤ 1) ∧ (∀ k l, k < l → bb p k ≤ aa p l)
                let Bx : (Fin m → ℚ) × (Fin m → ℚ) → Set (Fin m → ℝ) := fun p =>
                  if OB p then Set.univ.pi fun k => Set.Ioc (aa p k) (bb p k) else ∅
                have heq : A ∩ S = ⋃ p, Bx p := by
                  ext x
                  simp only [Set.mem_iUnion]
                  constructor
                  · rintro ⟨hxA, hxS⟩
                    rw [hS] at hxS
                    obtain ⟨hinc, hrng⟩ := hxS
                    have hev : ∀ᶠ δ in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < δ ∧ (∀ k, δ < x k) ∧
                        ∀ k l, k < l → δ < x l - x k := by
                      refine (eventually_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds ?_)
                      refine (Filter.eventually_all.2 fun k => eventually_lt_nhds (hrng k).1).and ?_
                      refine Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun l => ?_
                      by_cases hkl : k < l
                      · filter_upwards [eventually_lt_nhds (sub_pos.2 (hinc k l hkl))] with δ hδ _ using hδ
                      · exact Filter.Eventually.of_forall fun δ h => absurd h hkl
                    obtain ⟨δ, hδ0, hδx, hδd⟩ := hev.exists
                    have hα : ∀ k, ∃ q : ℚ, x k - δ/2 < q ∧ (q:ℝ) < x k := fun k => exists_rat_btwn (by linarith)
                    have hβ : ∀ k, ∃ q : ℚ, x k < q ∧ (q:ℝ) < x k + δ/2 := fun k => exists_rat_btwn (by linarith)
                    choose α hα using hα
                    choose β hβ using hβ
                    refine ⟨(α, β), ?_⟩
                    have hOB : OB (α, β) := by
                      refine ⟨fun k => ⟨?_, ?_⟩, fun k l hkl => ?_⟩
                      · show (0:ℝ) ≤ α k
                        linarith [(hα k).1, hδx k]
                      · exact (min_le_left _ _).trans (min_le_right _ _)
                      · show min (min (t k) 1) (β k : ℝ) ≤ α l
                        refine (min_le_right _ _).trans ?_
                        linarith [(hβ k).2, (hα l).1, hδd k l hkl]
                    simp only [Bx, if_pos hOB, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioc]
                    intro k
                    refine ⟨(hα k).2, le_min (le_min ?_ (hrng k).2) (hβ k).1.le⟩
                    simp only [t]
                    split_ifs with hk
                    · subst hk; exact hxA
                    · exact (hrng k).2
                  · rintro ⟨p, hp⟩
                    by_cases hOB : OB p
                    · simp only [Bx, if_pos hOB, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioc] at hp
                      refine ⟨?_, ?_⟩
                      · show x i ≤ r
                        refine (hp i).2.trans ((min_le_left _ _).trans ((min_le_left _ _).trans ?_))
                        simp [t]
                      · rw [hS]
                        refine ⟨fun k l hkl => (hp k).2.trans_lt ((hOB.2 k l hkl).trans_lt (hp l).1), fun k =>
                          ⟨(hOB.1 k).1.trans_lt (hp k).1, (hp k).2.trans (hOB.1 k).2⟩⟩
                    · simp [Bx, if_neg hOB] at hp
                rw [heq]
                refine @MeasurableSet.iUnion _ _ (MeasurableSpace.generateFrom G) _ _ fun p => ?_
                by_cases hOB : OB p
                · simp only [Bx, if_pos hOB]
                  refine MeasurableSpace.measurableSet_generateFrom ?_
                  rw [hG]; left; exact ⟨aa p, bb p, hOB, rfl⟩
                · simp only [Bx, if_neg hOB]; exact @MeasurableSet.empty _ (MeasurableSpace.generateFrom G)
              · apply MeasurableSpace.generateFrom_le
                rintro s (⟨a, b, -, rfl⟩ | ⟨hs, -⟩)
                exacts [MeasurableSet.univ_pi fun i => measurableSet_Ioc, hs]
            refine ext_of_generate_finite G hgen hpi ?_ (by simp)
            rintro s (⟨a, b, ⟨h1, h2⟩, rfl⟩ | ⟨hs, hsS⟩)
            · exact hbox a b h1 h2
            · rw [measure_mono_null hsS hQS, measure_mono_null hsS hOS]
          have hgm : Measurable (fun x : Fin (n+1) → ℝ => x ∘ Tuple.sort x) := by
            have hset : ∀ σ : Equiv.Perm (Fin (n+1)), MeasurableSet {x : Fin (n+1) → ℝ | Tuple.sort x = σ} := by
              intro σ
              have h : {x : Fin (n+1) → ℝ | Tuple.sort x = σ} =
                  (⋂ i, ⋂ j, {x | i ≤ j → x (σ i) ≤ x (σ j)}) ∩
                  (⋂ i, ⋂ j, {x | i < j → x (σ i) = x (σ j) → σ i < σ j}) := by
                ext x
                simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
                rw [eq_comm, Tuple.eq_sort_iff, Monotone]
                rfl
              rw [h]
              refine MeasurableSet.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)
                (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)
              · by_cases hij : i ≤ j
                · simp only [hij, true_implies]
                  exact measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
                · simp [hij]
              · by_cases hij : i < j
                · by_cases hs : σ i < σ j
                  · simp [hij, hs]
                  · simp only [hij, hs, true_implies, imp_false]
                    exact (measurableSet_eq_fun (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))).compl
                · simp [hij]
            rw [measurable_pi_iff]
            intro k
            have heq : (fun x : Fin (n+1) → ℝ => (x ∘ Tuple.sort x) k) =
                fun x => ∑ σ : Equiv.Perm (Fin (n+1)), {x : Fin (n+1) → ℝ | Tuple.sort x = σ}.indicator (fun x => x (σ k)) x := by
              funext x
              rw [Finset.sum_eq_single (Tuple.sort x)]
              · simp
              · intro σ _ hσ
                exact Set.indicator_of_notMem (fun h => hσ h.symm) _
              · simp
            rw [heq]
            exact Finset.measurable_sum _ fun σ _ => (measurable_pi_apply _).indicator (hset σ)
          haveI : IsProbabilityMeasure (orderedLaw (scaledArrivalLaw lam T) (n+1)) := by
            unfold orderedLaw; exact Measure.isProbabilityMeasure_map hgm.aemeasurable
          refine huniq (n+1) _ _ hcondprob inferInstance _ rfl ?_ ?_
          · have hSm : MeasurableSet {x : Fin (n+1) → ℝ | (∀ i j, i < j → x i < x j) ∧ ∀ i, x i ∈ Set.Ioc (0:ℝ) 1} := by
              have h1 : {x : Fin (n+1) → ℝ | ∀ i j, i < j → x i < x j} = ⋂ i, ⋂ j, {x | i < j → x i < x j} := by
                ext; simp
              have h2 : {x : Fin (n+1) → ℝ | ∀ i, x i ∈ Set.Ioc (0:ℝ) 1} = ⋂ i, {x | x i ∈ Set.Ioc (0:ℝ) 1} := by
                ext; simp
              rw [Set.setOf_and, h1, h2]
              refine MeasurableSet.inter ?_ ?_
              · refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
                by_cases hij : i < j
                · simp only [hij, true_implies]
                  exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
                · simp [hij]
              · exact MeasurableSet.iInter fun i => measurableSet_Ioc.preimage (measurable_pi_apply i)
            unfold conditionalVectorLaw
            rw [Measure.map_apply hXv hSm.compl, Measure.smul_apply, smul_eq_mul,
              Measure.restrict_apply (hSm.compl.preimage hXv)]
            refine mul_eq_zero_of_right _ ?_
            rw [measure_eq_zero_iff_ae_notMem]
            filter_upwards [hae] with ω hω
            rintro ⟨hω1, hω2⟩
            apply hω1
            simp only [Set.mem_setOf_eq] at hω2
            refine ⟨fun i j hij => div_lt_div_of_pos_right (hω.1 i j hij (by rw [hω2]; exact j.2)) hT, fun i => ?_⟩
            have hx := hω.2.1 i (by rw [hω2]; exact i.2)
            exact ⟨div_pos hx.1 hT, (div_le_one hT).2 hx.2⟩
          · intro a b h1 h2
            by_cases hab : ∀ i, a i ≤ b i
            · have hcummono : ∀ x y, 0 ≤ x → x ≤ y → y ≤ T → cumRate lam x ≤ cumRate lam y := by
                intro x y hx hxy hy
                have hII : ∀ x y, x ∈ Set.Icc (0:ℝ) T → y ∈ Set.Icc (0:ℝ) T → IntervalIntegrable lam volume x y :=
                  fun x y hx hy => hint.mono_set (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc hx) (Set.Icc_subset_uIcc hy))
                have hxT : x ∈ Set.Icc (0:ℝ) T := ⟨hx, hxy.trans hy⟩
                have hyT : y ∈ Set.Icc (0:ℝ) T := ⟨hx.trans hxy, hy⟩
                unfold cumRate
                rw [← sub_nonneg, intervalIntegral.integral_interval_sub_left (hII _ _ ⟨le_rfl, hT.le⟩ hyT)
                  (hII _ _ ⟨le_rfl, hT.le⟩ hxT)]
                exact intervalIntegral.integral_nonneg hxy (fun s hs => hnn s ⟨hx.trans hs.1, hs.2.trans hy⟩)
              have hRHS : ∀ (m : ℕ) (hgm : Measurable (fun x : Fin m → ℝ => x ∘ Tuple.sort x)) (a b : Fin m → ℝ)
                  (h1 : ∀ i, 0 ≤ a i ∧ b i ≤ 1) (h2 : ∀ i j, i < j → b i ≤ a j) (hab : ∀ i, a i ≤ b i),
                  orderedLaw (scaledArrivalLaw lam T) m (Set.univ.pi fun i => Set.Ioc (a i) (b i)) =
                  ENNReal.ofReal ((m.factorial : ℝ) * ∏ i, ((cumRate lam (b i * T) - cumRate lam (a i * T)) / cumRate lam T)) := by
                intro m hgm a b h1 h2 hab
                have hboxm : MeasurableSet (Set.univ.pi fun i => Set.Ioc (a i) (b i)) :=
                  MeasurableSet.univ_pi fun i => measurableSet_Ioc
                have hsort : ∀ (Y : Fin m → ℝ) (σ : Equiv.Perm (Fin m)),
                    (∀ i, Y (σ i) ∈ Set.Ioc (a i) (b i)) → σ = Tuple.sort Y := by
                  intro Y σ hσ
                  have hstrict : ∀ i j, i < j → Y (σ i) < Y (σ j) := fun i j hij =>
                    lt_of_le_of_lt ((hσ i).2.trans (h2 i j hij)) (hσ j).1
                  rw [Tuple.eq_sort_iff]
                  refine ⟨fun i j hij => ?_, fun i j hij heq => absurd heq (hstrict i j hij).ne⟩
                  rcases hij.lt_or_eq with h | h
                  · exact (hstrict i j h).le
                  · rw [h]
                have hpre : (fun x : Fin m → ℝ => x ∘ Tuple.sort x) ⁻¹' (Set.univ.pi fun i => Set.Ioc (a i) (b i)) =
                    ⋃ σ : Equiv.Perm (Fin m), Set.univ.pi (fun k => Set.Ioc (a (σ.symm k)) (b (σ.symm k))) := by
                  ext Y
                  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_univ_pi, Function.comp]
                  constructor
                  · intro h
                    exact ⟨Tuple.sort Y, fun k => by simpa using h ((Tuple.sort Y).symm k)⟩
                  · rintro ⟨σ, hσ⟩
                    have hσ' : ∀ i, Y (σ i) ∈ Set.Ioc (a i) (b i) := fun i => by simpa using hσ (σ i)
                    rw [← hsort Y σ hσ']
                    exact hσ'
                have hμI : ∀ i, scaledArrivalLaw lam T (Set.Ioc (a i) (b i)) =
                    ENNReal.ofReal ((cumRate lam (b i * T) - cumRate lam (a i * T)) / cumRate lam T) := by
                  intro i
                  have ha : a i ∈ Set.Icc (0:ℝ) 1 := ⟨(h1 i).1, (hab i).trans (h1 i).2⟩
                  have hb : b i ∈ Set.Icc (0:ℝ) 1 := ⟨(h1 i).1.trans (hab i), (h1 i).2⟩
                  have hset : Set.Ioc (a i) (b i) = Set.Iic (b i) \ Set.Iic (a i) := by
                    ext x; simp only [Set.mem_Ioc, Set.mem_diff, Set.mem_Iic, not_le]; exact and_comm
                  rw [hset, measure_diff (Set.Iic_subset_Iic.mpr (hab i)) measurableSet_Iic.nullMeasurableSet
                    (by rw [hscaled_Iic _ ha]; exact ENNReal.ofReal_ne_top), hscaled_Iic _ ha, hscaled_Iic _ hb,
                    ← ENNReal.ofReal_sub _ (div_nonneg (hcumnn _ ⟨mul_nonneg ha.1 hT.le, by nlinarith [ha.2]⟩) hΛ.le),
                    sub_div]
                unfold orderedLaw
                haveI := hprob
                rw [Measure.map_apply hgm hboxm, hpre, measure_iUnion, tsum_fintype]
                · simp_rw [Measure.pi_pi, hμI]
                  rw [Finset.sum_congr rfl fun (σ : Equiv.Perm (Fin m)) _ => Equiv.prod_comp σ.symm (fun i => ENNReal.ofReal ((cumRate lam (b i * T) - cumRate lam (a i * T)) / cumRate lam T))]
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
                    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg]
                  · simp
                  · intro i _
                    refine div_nonneg (sub_nonneg.mpr (hcummono _ _ (mul_nonneg (h1 i).1 hT.le)
                      (mul_le_mul_of_nonneg_right (hab i) hT.le) (by nlinarith [(h1 i).2]))) hΛ.le
                · intro σ τ hστ
                  refine Set.disjoint_left.mpr fun Y hY hY' => hστ ?_
                  simp only [Set.mem_univ_pi] at hY hY'
                  rw [hsort Y σ (fun i => by simpa using hY (σ i)), hsort Y τ (fun i => by simpa using hY' (τ i))]
                · intro σ
                  exact MeasurableSet.univ_pi fun i => measurableSet_Ioc
              have hLHS : ∀ (m : ℕ) (hpos : 0 < P {ω | N T ω = m}) (hXv : Measurable (fun ω (i : Fin m) => X (i : ℕ) ω / T))
                  (a b : Fin m → ℝ)
                  (h1 : ∀ i, 0 ≤ a i ∧ b i ≤ 1) (h2 : ∀ i j, i < j → b i ≤ a j) (hab : ∀ i, a i ≤ b i),
                  conditionalVectorLaw P N X T m (Set.univ.pi fun i => Set.Ioc (a i) (b i)) =
                  ENNReal.ofReal ((m.factorial : ℝ) * ∏ i, ((cumRate lam (b i * T) - cumRate lam (a i * T)) / cumRate lam T)) := by
                intro m hpos hXv a b h1 h2 hab
                have hboxm : MeasurableSet (Set.univ.pi fun i => Set.Ioc (a i) (b i)) :=
                  MeasurableSet.univ_pi fun i => measurableSet_Ioc
                classical
                let A' : ℕ → ℝ := fun i => if h : i < m then a ⟨i, h⟩ else 1
                let B' : ℕ → ℝ := fun i => if h : i < m then b ⟨i, h⟩ else 1
                let W : ℕ → ℝ := fun j => if j = 0 then 0 else if j % 2 = 1 then A' (j / 2) * T else B' (j / 2 - 1) * T
                have hW0 : W 0 = 0 := by simp [W]
                have hWo : ∀ i, W (2 * i + 1) = A' i * T := by
                  intro i
                  have e1 : (2 * i + 1) % 2 = 1 := by omega
                  have e2 : (2 * i + 1) / 2 = i := by omega
                  simp only [W, e1, e2]; simp
                have hWe : ∀ i, W (2 * i + 2) = B' i * T := by
                  intro i
                  have e1 : (2 * i + 2) % 2 = 0 := by omega
                  have e2 : (2 * i + 2) / 2 - 1 = i := by omega
                  simp only [W, e1, e2]; simp
                have hAB : ∀ i < m, A' i ≤ B' i := by
                  intro i hi; simp only [A', B', dif_pos hi]; exact hab _
                have hBA : ∀ i < m, B' i ≤ A' (i + 1) := by
                  intro i hi
                  simp only [A', B', dif_pos hi]
                  by_cases hi' : i + 1 < m
                  · rw [dif_pos hi']; exact h2 _ _ (by simp [Fin.lt_def])
                  · rw [dif_neg hi']; exact (h1 _).2
                have hA0 : 0 ≤ A' 0 := by
                  simp only [A']; split_ifs
                  · exact (h1 _).1
                  · exact zero_le_one
                have hWstep : ∀ j < 2 * m + 1, W j ≤ W (j + 1) := by
                  intro j hj
                  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
                  · rcases i with _ | i
                    · rw [hW0, show 2 * 0 + 1 = 2 * 0 + 1 from rfl, hWo]; exact mul_nonneg hA0 hT.le
                    · rw [show 2 * (i + 1) = 2 * i + 2 by ring, show 2 * i + 2 + 1 = 2 * (i + 1) + 1 by ring,
                        hWe, hWo]
                      exact mul_le_mul_of_nonneg_right (hBA i (by omega)) hT.le
                  · rw [show 2 * i + 1 + 1 = 2 * i + 2 by ring, hWe, hWo]
                    exact mul_le_mul_of_nonneg_right (hAB i (by omega)) hT.le
                have hWmono : ∀ j j', j ≤ j' → j' ≤ 2 * m + 1 → W j ≤ W j' := by
                  intro j j' hjj'
                  induction j', hjj' using Nat.le_induction with
                  | base => intro _; exact le_rfl
                  | succ k hk ih => intro hk'; exact (ih (by omega)).trans (hWstep k (by omega))
                have hWT : W (2 * m + 1) = T := by
                  rw [hWo]; simp [A']
                have hWr : ∀ j ≤ 2 * m + 1, W j ∈ Set.Icc (0:ℝ) T := by
                  intro j hj
                  exact ⟨hW0 ▸ hWmono 0 j (Nat.zero_le _) hj, hWT ▸ hWmono j _ hj le_rfl⟩
                have hII : ∀ x y, x ∈ Set.Icc (0:ℝ) T → y ∈ Set.Icc (0:ℝ) T → IntervalIntegrable lam volume x y :=
                  fun x y hx hy => hint.mono_set (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc hx) (Set.Icc_subset_uIcc hy))
                let u : Fin (2 * m + 1) → ℝ := fun k => W k
                let v : Fin (2 * m + 1) → ℝ := fun k => W (k + 1)
                let q : Fin (2 * m + 1) → ℕ := fun k => ((k:ℕ) + 1) / 2 - (k:ℕ) / 2
                have hI := hinc (2 * m + 1) u v q
                  (fun k => ⟨(hWr k (by omega)).1, hWstep k k.2, (hWr (k + 1) (by omega)).2⟩)
                  (fun k l hkl => by
                    rcases lt_or_gt_of_ne hkl with h | h
                    · left; exact hWmono (k + 1) l (by rw [Fin.lt_def] at h; omega) (by omega)
                    · right; exact hWmono (l + 1) k (by rw [Fin.lt_def] at h; omega) (by omega))
                have hEq : (((fun ω (i : Fin m) => X (i : ℕ) ω / T) ⁻¹' (Set.univ.pi fun i => Set.Ioc (a i) (b i)) : Set Ω) ∩
                    {ω | N T ω = m} : Set Ω) =ᵐ[P] {ω | ∀ k, N (v k) ω - N (u k) ω = q k} := by
                  filter_upwards [hae] with ω hω
                  obtain ⟨hX1, hX2, hX3⟩ := hω
                  have hmonoN : ∀ s t, s ∈ Set.Icc (0:ℝ) T → t ∈ Set.Icc (0:ℝ) T → s ≤ t → N s ω ≤ N t ω := by
                    intro s t hs ht hst
                    rw [hX3 s hs, hX3 t ht]
                    exact Finset.card_le_card (fun j hj => by
                      simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.trans hst⟩)
                  have hchar : ∀ t ∈ Set.Icc (0:ℝ) T, ∀ i < N T ω, (X i ω ≤ t ↔ i < N t ω) := by
                    intro t ht i hi
                    rw [hX3 t ht]
                    constructor
                    · intro hxi
                      have hsub : Finset.range (i + 1) ⊆ (Finset.range (N T ω)).filter (fun j => X j ω ≤ t) := by
                        intro j hj
                        simp only [Finset.mem_range, Finset.mem_filter] at hj ⊢
                        refine ⟨by omega, ?_⟩
                        rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with h | h
                        · exact (hX1 j i h hi).le.trans hxi
                        · rw [h]; exact hxi
                      have := Finset.card_le_card hsub
                      simp only [Finset.card_range] at this
                      omega
                    · intro hlt
                      by_contra hxi
                      push_neg at hxi
                      have hsub : (Finset.range (N T ω)).filter (fun j => X j ω ≤ t) ⊆ Finset.range i := by
                        intro j hj
                        simp only [Finset.mem_range, Finset.mem_filter] at hj ⊢
                        by_contra hji
                        push_neg at hji
                        rcases hji.lt_or_eq with h | h
                        · linarith [hX1 i j h hj.1, hj.2]
                        · subst h; linarith [hj.2]
                      have := Finset.card_le_card hsub
                      simp only [Finset.card_range] at this
                      omega
                  have hdet : ∀ t ∈ Set.Icc (0:ℝ) T, ∀ k ≤ N T ω, (∀ i < N T ω, (i < k ↔ X i ω ≤ t)) → N t ω = k := by
                    intro t ht k hk h
                    have hle : N t ω ≤ N T ω := by
                      rw [hX3 t ht]; exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le
                    by_contra hne
                    rcases lt_or_gt_of_ne hne with hl | hl
                    · have h' := (h (N t ω) (by omega)).mp hl
                      rw [hchar t ht _ (by omega)] at h'
                      exact lt_irrefl _ h'
                    · have h' := (h k (by omega)).mpr ((hchar t ht k (by omega)).mpr hl)
                      exact lt_irrefl _ h'
                  have hconv : ∀ i (hi : i < m), (X i ω / T ∈ Set.Ioc (a ⟨i, hi⟩) (b ⟨i, hi⟩)) ↔
                      (W (2 * i + 1) < X i ω ∧ X i ω ≤ W (2 * i + 2)) := by
                    intro i hi
                    rw [hWo, hWe]
                    simp only [A', B', dif_pos hi, Set.mem_Ioc, lt_div_iff₀ hT, div_le_iff₀ hT]
                  refine propext ?_
                  change ((∀ i : Fin m, i ∈ Set.univ → X i ω / T ∈ Set.Ioc (a i) (b i)) ∧ N T ω = m) ↔
                    ∀ k : Fin (2 * m + 1), N (v k) ω - N (u k) ω = q k
                  constructor
                  · rintro ⟨hbx, hNT⟩ k
                    have hb : ∀ i < m, W (2 * i + 1) < X i ω ∧ X i ω ≤ W (2 * i + 2) :=
                      fun i hi => (hconv i hi).mp (hbx ⟨i, hi⟩ (Set.mem_univ _))
                    have hNW : ∀ j ≤ 2 * m + 1, N (W j) ω = j / 2 := by
                      intro j hj
                      apply hdet _ (hWr j hj) _ (by omega)
                      intro i hi
                      rw [hNT] at hi
                      constructor
                      · intro hij; exact (hb i hi).2.trans (hWmono _ _ (by omega) hj)
                      · intro hx
                        by_contra hij
                        have := hWmono j (2 * i + 1) (by omega) (by omega)
                        linarith [(hb i hi).1]
                    show N (W (k + 1)) ω - N (W k) ω = ((k:ℕ) + 1) / 2 - (k:ℕ) / 2
                    rw [hNW _ (by omega), hNW _ (by omega)]
                  · intro hk
                    have hN0 : N (W 0) ω = 0 := by
                      rw [hW0, hX3 0 ⟨le_rfl, hT.le⟩, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                      intro j hj
                      exact not_le.mpr (hX2 j (Finset.mem_range.mp hj)).1
                    have hNW : ∀ j ≤ 2 * m + 1, N (W j) ω = j / 2 := by
                      intro j
                      induction j with
                      | zero => intro _; simpa using hN0
                      | succ j ih =>
                        intro hj
                        have h : N (W (j + 1)) ω - N (W j) ω = (j + 1) / 2 - j / 2 := hk ⟨j, by omega⟩
                        have hm := hmonoN _ _ (hWr j (by omega)) (hWr (j + 1) hj) (hWstep j (by omega))
                        rw [ih (by omega)] at h hm
                        omega
                    have hNT : N T ω = m := by rw [← hWT, hNW _ le_rfl]; omega
                    refine ⟨fun i _ => (hconv i i.2).mpr ⟨?_, ?_⟩, hNT⟩
                    · by_contra hx
                      push_neg at hx
                      have := (hchar _ (hWr (2 * i + 1) (by omega)) i (by omega)).mp hx
                      rw [hNW _ (by omega)] at this
                      omega
                    · rw [hchar _ (hWr (2 * i + 2) (by omega)) i (by omega), hNW _ (by omega)]
                      omega
                have hc1 : ∫ s in (0:ℝ)..T, c * lam s = c * cumRate lam T := by
                  rw [intervalIntegral.integral_const_mul]; rfl
                have hPm : P {ω | N T ω = m} =
                    ENNReal.ofReal (Real.exp (-(c * cumRate lam T)) * (c * cumRate lam T) ^ m / (m.factorial : ℝ)) := by
                  have hI1 := hinc 1 (fun _ => 0) (fun _ => T) (fun _ => m)
                    (fun _ => ⟨le_rfl, hT.le, le_rfl⟩)
                    (fun i j hij => absurd (Subsingleton.elim i j) hij)
                  have hcongr : {ω | N T ω = m} =ᵐ[P] {ω | ∀ i : Fin 1, N T ω - N 0 ω = m} := by
                    filter_upwards [hae] with ω hω
                    have h0 : N 0 ω = 0 := by
                      rw [hω.2.2 0 ⟨le_rfl, hT.le⟩, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                      intro j hj
                      exact not_le.mpr (hω.2.1 j (Finset.mem_range.mp hj)).1
                    change (N T ω = m) = (∀ i : Fin 1, N T ω - N 0 ω = m)
                    simp [h0]
                  rw [measure_congr hcongr, hI1, Fin.prod_univ_one, poissonMeasure_singleton]
                  simp only [hc1]
                  rw [Real.coe_toNNReal _ (mul_pos hc hΛ).le]
                let R : ℕ → ℝ := fun j => ∫ s in W j..W (j + 1), c * lam s
                have hRnn : ∀ j < 2 * m + 1, 0 ≤ R j := fun j hj =>
                  intervalIntegral.integral_nonneg (hWstep j hj) (fun s hs => mul_nonneg hc.le
                    (hnn s ⟨(hWr j (by omega)).1.trans hs.1, hs.2.trans (hWr (j + 1) (by omega)).2⟩))
                have hprododd : ∀ (f : ℕ → ℝ) (l : ℕ), ∏ j ∈ Finset.range (2 * l + 1), f j ^ ((j + 1) / 2 - j / 2) =
                    ∏ i ∈ Finset.range l, f (2 * i + 1) := by
                  intro f l
                  induction l with
                  | zero => simp
                  | succ l ih =>
                    rw [show 2 * (l + 1) + 1 = 2 * l + 1 + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ, ih,
                      Finset.prod_range_succ]
                    have e1 : (2 * l + 1 + 1) / 2 - (2 * l + 1) / 2 = 1 := by omega
                    have e2 : (2 * l + 1 + 1 + 1) / 2 - (2 * l + 1 + 1) / 2 = 0 := by omega
                    rw [e1, e2, pow_one, pow_zero, mul_one]
                have hsumR : ∑ j ∈ Finset.range (2 * m + 1), R j = c * cumRate lam T := by
                  rw [intervalIntegral.sum_integral_adjacent_intervals, hW0, hWT, hc1]
                  intro k hk
                  exact (hII _ _ (hWr k (by omega)) (hWr (k + 1) (by omega))).const_mul c
                have hRodd : ∀ i : Fin m, R (2 * i + 1) = c * (cumRate lam (b i * T) - cumRate lam (a i * T)) := by
                  intro i
                  show (∫ s in W (2 * i + 1)..W (2 * i + 2), c * lam s) = _
                  rw [hWo, hWe, intervalIntegral.integral_const_mul]
                  simp only [A', B', dif_pos i.2]
                  congr 1
                  unfold cumRate
                  have hai : a i * T ∈ Set.Icc (0:ℝ) T := ⟨mul_nonneg (h1 i).1 hT.le, by nlinarith [(h1 i).2, hab i]⟩
                  have hbi : b i * T ∈ Set.Icc (0:ℝ) T := ⟨mul_nonneg ((h1 i).1.trans (hab i)) hT.le, by nlinarith [(h1 i).2]⟩
                  rw [intervalIntegral.integral_interval_sub_left (hII _ _ ⟨le_rfl, hT.le⟩ hbi) (hII _ _ ⟨le_rfl, hT.le⟩ hai)]
                have hPE : P ((((fun ω (i : Fin m) => X (i : ℕ) ω / T) ⁻¹' (Set.univ.pi fun i => Set.Ioc (a i) (b i)) : Set Ω) ∩
                    {ω | N T ω = m} : Set Ω)) = ENNReal.ofReal (Real.exp (-(c * cumRate lam T)) *
                      ∏ i : Fin m, (c * (cumRate lam (b i * T) - cumRate lam (a i * T)))) := by
                  rw [measure_congr hEq, hI]
                  simp only [poissonMeasure_singleton]
                  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)]
                  congr 1
                  rw [Fin.prod_univ_eq_prod_range (fun j => Real.exp (-((R j).toNNReal : ℝ)) * ((R j).toNNReal : ℝ) ^ ((j + 1) / 2 - j / 2) /
                    (((j + 1) / 2 - j / 2).factorial : ℝ)) (2 * m + 1)]
                  rw [Finset.prod_congr rfl (g := fun j => Real.exp (-R j) * R j ^ ((j + 1) / 2 - j / 2)) (fun j hj => by
                    rw [Real.coe_toNNReal _ (hRnn j (by simpa using hj))]
                    have : (j + 1) / 2 - j / 2 = 0 ∨ (j + 1) / 2 - j / 2 = 1 := by omega
                    rcases this with h | h <;> simp [h])]
                  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib, hsumR, hprododd,
                    ← Fin.prod_univ_eq_prod_range (fun i => R (2 * i + 1))]
                  simp only [hRodd]
                unfold conditionalVectorLaw
                rw [Measure.map_apply hXv hboxm, Measure.smul_apply, smul_eq_mul,
                  Measure.restrict_apply (hboxm.preimage hXv), hPE, hPm, ← ENNReal.div_eq_inv_mul,
                  ← ENNReal.ofReal_div_of_pos (by positivity)]
                congr 1
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                  Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                have hfac : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
                have hexp : 0 < Real.exp (-(c * cumRate lam T)) := Real.exp_pos _
                generalize ∏ i : Fin m, (cumRate lam (b i * T) - cumRate lam (a i * T)) = Pr
                field_simp
                ring
              rw [hLHS (n+1) hpos hXv a b h1 h2 hab, hRHS (n+1) hgm a b h1 h2 hab]
            · push_neg at hab
              obtain ⟨i, hi⟩ := hab
              have hE : (Set.univ.pi fun i => Set.Ioc (a i) (b i)) = ∅ :=
                Set.univ_pi_eq_empty (Set.Ioc_eq_empty (not_lt.mpr hi.le))
              rw [hE, measure_empty, measure_empty]
      · simp only [scaledArrivalLaw, arrivalLaw, hcum]
        congr
        funext s
        rw [mul_div_mul_left _ _ hc.ne']
      · intro t ht
        simp only [condCdf, hcum]
        rw [mul_div_mul_left _ _ hc.ne']
      · intro t
        simp only [condDensity, hcum]
        split_ifs
        · rw [mul_left_comm, mul_div_mul_left _ _ hc.ne']
        · rfl
