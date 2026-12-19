-- Prove2me | solution 1 for KRS2010.theorem11
-- status  : ACCEPTED   (prove)
-- author  : @doctosil
-- created : 2026-12-19T16:21:59.327311+00:00
-- url     : https://prove2.me/submissions/682ca132-bd10-4b65-a740-6b826a55b349

import Definitions.hex_b6.hex_df.Def_KRS2010_Model
import Theorems.hex_84.hex_be.Thm_Loeffen2008_Full_theorem_two
import Theorems.hex_8d.hex_23.Thm_AvramDividend_Classical_barrierStrategy_right_increment_formula

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

section Theorem11Helpers

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

private lemma isDividendStrategy_nonneg (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (t : ℝ≥0) : 0 ≤ D t ω := by
  rw [← hD.1 ω]; exact hD.2.1 ω zero_le

private lemma isDividendStrategy_le_rightLimit (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (t : ℝ≥0) : D t ω ≤ rightLimit D t ω := by
  refine le_ciInf fun s => hD.2.1 ω s.2.le

private lemma isDividendStrategy_rightLimit_le (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) {t s : ℝ≥0} (hts : t < s) : rightLimit D t ω ≤ D s ω := by
  have hBdd : BddBelow (range fun u : Ioi t => D u ω) :=
    ⟨D t ω, by rintro _ ⟨u, rfl⟩; exact hD.2.1 ω u.2.le⟩
  exact ciInf_le hBdd ⟨s, hts⟩

private lemma isDividendStrategy_rightLimit_nonneg (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (t : ℝ≥0) : 0 ≤ rightLimit D t ω :=
  le_trans (isDividendStrategy_nonneg D hD ω t) (isDividendStrategy_le_rightLimit D hD ω t)

private lemma dividendStrategy_stieltjes_eval_nonneg (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) {x : ℝ} (hx : 0 ≤ x) :
    (show Monotone (fun r : ℝ => D r.toNNReal ω) from
      fun _ _ hab => hD.2.1 ω (Real.toNNReal_le_toNNReal hab)).stieltjesFunction x =
      rightLimit D x.toNNReal ω := by
  set hf : Monotone (fun r : ℝ => D r.toNNReal ω) :=
    fun _ _ hab => hD.2.1 ω (Real.toNNReal_le_toNNReal hab)
  rw [hf.stieltjesFunction_eq, hf.rightLim_eq_sInf, sInf_image']
  dsimp only [rightLimit]
  have hBdd1 : BddBelow (range fun s : Ioi x => D (s : ℝ).toNNReal ω) :=
    ⟨0, fun _ ⟨s, hs⟩ => hs ▸ isDividendStrategy_nonneg D hD ω _⟩
  have hBdd2 : BddBelow (range fun t : Ioi x.toNNReal => D t ω) :=
    ⟨0, fun _ ⟨t, ht⟩ => ht ▸ isDividendStrategy_nonneg D hD ω _⟩
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun t => ?_
    have hxt : x < (t.1 : ℝ) := by
      have := NNReal.coe_lt_coe.mpr t.2
      rwa [Real.coe_toNNReal x hx] at this
    simpa [Real.toNNReal_coe] using ciInf_le hBdd1 ⟨(t.1 : ℝ), hxt⟩
  · refine le_ciInf fun s => ?_
    have hxs : x.toNNReal < (s.1 : ℝ).toNNReal :=
      (Real.toNNReal_lt_toNNReal_iff (lt_of_le_of_lt hx s.2)).mpr s.2
    exact ciInf_le hBdd2 ⟨(s.1 : ℝ).toNNReal, hxs⟩

private lemma dividendStrategy_stieltjes_eval_neg (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) {x : ℝ} (hx : x < 0) :
    (show Monotone (fun r : ℝ => D r.toNNReal ω) from
      fun _ _ hab => hD.2.1 ω (Real.toNNReal_le_toNNReal hab)).stieltjesFunction x = 0 := by
  set hf : Monotone (fun r : ℝ => D r.toNNReal ω) :=
    fun _ _ hab => hD.2.1 ω (Real.toNNReal_le_toNNReal hab)
  rw [hf.stieltjesFunction_eq]
  refine rightLim_eq_of_tendsto (f := fun r : ℝ => D r.toNNReal ω) (a := x) (y := 0) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx)] with r hr
  have hr_neg : r ≤ 0 := le_of_lt hr
  simp [Real.toNNReal_of_nonpos hr_neg, hD.1 ω]

private lemma dividendMeasure_singleton_eq_zero_of_rightLimit_eq
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) {τ : ℝ≥0} (hτ_pos : 0 < τ) (heq : rightLimit D τ ω = D τ ω) :
    dividendMeasure D ω {(τ : ℝ)} = 0 := by
  have hf : Monotone (fun r : ℝ => D r.toNNReal ω) :=
    fun _ _ hab => hD.2.1 ω (Real.toNNReal_le_toNNReal hab)
  have hdef : dividendMeasure D ω = hf.stieltjesFunction.measure := by
    dsimp only [dividendMeasure]; rw [dif_pos hf]
  rw [hdef, StieltjesFunction.measure_singleton]
  have hgτ : hf.stieltjesFunction (τ : ℝ) = D τ ω := by
    rw [dividendStrategy_stieltjes_eval_nonneg D hD ω (NNReal.coe_nonneg τ),
      Real.toNNReal_coe, heq]
  have hTend_D : Tendsto (fun r : ℝ => D r.toNNReal ω) (𝓝[<] (τ : ℝ)) (𝓝 (D τ ω)) := by
    have hcont : ContinuousWithinAt (fun s : ℝ≥0 => D s ω) (Iic τ) (τ : ℝ).toNNReal := by
      simpa [Real.toNNReal_coe] using hD.2.2.1 ω τ
    have hcomp : ContinuousWithinAt (fun r : ℝ => D r.toNNReal ω) (Iio (τ : ℝ)) (τ : ℝ) :=
      (ContinuousWithinAt.comp (g := fun s : ℝ≥0 => D s ω) (f := Real.toNNReal)
        hcont continuous_real_toNNReal.continuousWithinAt
        (fun r hr => mem_Iic.mpr (Real.toNNReal_le_iff_le_coe.mpr (mem_Iic.mp hr)))).mono Iio_subset_Iic_self
    simpa [Real.toNNReal_coe] using hcomp.tendsto
  have hTend_g : Tendsto hf.stieltjesFunction (𝓝[<] (τ : ℝ)) (𝓝 (D τ ω)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hTend_D tendsto_const_nhds ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (NNReal.coe_pos.mpr hτ_pos))] with r hr
      rw [dividendStrategy_stieltjes_eval_nonneg D hD ω (le_of_lt hr)]
      exact isDividendStrategy_le_rightLimit D hD ω r.toNNReal
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (NNReal.coe_pos.mpr hτ_pos))] with r hr_lt hr_pos
      rw [dividendStrategy_stieltjes_eval_nonneg D hD ω (le_of_lt hr_pos)]
      have hrt : r.toNNReal < τ := (Real.toNNReal_lt_iff_lt_coe (le_of_lt hr_pos)).mpr hr_lt
      exact isDividendStrategy_rightLimit_le D hD ω hrt
  have hLeft : Function.leftLim hf.stieltjesFunction (τ : ℝ) = D τ ω :=
    leftLim_eq_of_tendsto hTend_g
  rw [hgτ, hLeft, sub_self, ENNReal.ofReal_zero]

/-- The set `{ω | ruinTime X x D ω < t}` is `𝓕 t`-measurable by right-continuity of `X` and
    monotonicity of `D`. -/
private lemma ruinTime_lt_measurableSet (X : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D) (t : ℝ≥0) :
    MeasurableSet[𝓕 t] {ω | ruinTime X x D ω < (t : ℝ≥0∞)} := by
  let Qt := {q : ℚ // 0 ≤ q ∧ (q : ℝ) < (t : ℝ)}
  have hEq : {ω | ruinTime X x D ω < (t : ℝ≥0∞)} =
      ⋃ q : Qt, {ω | riskProcess X x D (Real.toNNReal (q.1 : ℝ)) ω < 0} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hlt
      dsimp only [ruinTime] at hlt
      rw [iInf_lt_iff] at hlt
      obtain ⟨s, hs⟩ := hlt
      rw [iInf_lt_iff] at hs
      obtain ⟨hneg, hst⟩ := hs
      rw [ENNReal.coe_lt_coe] at hst
      let δ : ℝ := -riskProcess X x D s ω
      have hδ : 0 < δ := neg_pos.mpr hneg
      have hRC := Metric.continuousWithinAt_iff.mp (X.rightCont ω s) δ hδ
      obtain ⟨η, hη_pos, hη⟩ := hRC
      have hs_lt_min : (s : ℝ) < min (t : ℝ) ((s : ℝ) + η) :=
        lt_min (NNReal.coe_lt_coe.mpr hst) (by linarith)
      obtain ⟨q, hsq, hqm⟩ := exists_rat_btwn hs_lt_min
      have hq_nn : 0 ≤ q := by exact_mod_cast le_trans s.2 hsq.le
      have hq_lt_t : (q : ℝ) < (t : ℝ) := lt_of_lt_of_le hqm (min_le_left _ _)
      have hq_lt_eta : (q : ℝ) < (s : ℝ) + η := lt_of_lt_of_le hqm (min_le_right _ _)
      let qs : ℝ≥0 := Real.toNNReal (q : ℝ)
      have hqs_coe : (qs : ℝ) = (q : ℝ) := Real.coe_toNNReal _ (by exact_mod_cast hq_nn)
      have hs_le_qs : s ≤ qs := by rw [← NNReal.coe_le_coe, hqs_coe]; exact hsq.le
      have hdist : dist qs s < η := by
        rw [NNReal.dist_eq, hqs_coe, abs_of_nonneg (sub_nonneg.mpr hsq.le)]
        linarith
      have hX_close := hη hs_le_qs hdist
      rw [Real.dist_eq, abs_lt] at hX_close
      have hD_le : D s ω ≤ D qs ω := hD.2.1 ω hs_le_qs
      refine ⟨⟨q, hq_nn, hq_lt_t⟩, ?_⟩
      dsimp only [riskProcess, δ] at hneg hX_close ⊢
      dsimp only [qs] at hX_close hD_le
      linarith
    · rintro ⟨⟨q, hq_nn, hq_lt_t⟩, hneg⟩
      let qs : ℝ≥0 := Real.toNNReal (q : ℝ)
      have hqs_lt : qs < t := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by exact_mod_cast hq_nn)]
        exact hq_lt_t
      refine lt_of_le_of_lt ?_ (ENNReal.coe_lt_coe.mpr hqs_lt)
      exact iInf₂_le qs hneg
  rw [hEq]
  refine MeasurableSet.iUnion fun ⟨q, hq_nn, hq_lt_t⟩ => ?_
  have hqs_le : Real.toNNReal (q : ℝ) ≤ t := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by exact_mod_cast hq_nn)]
    exact hq_lt_t.le
  have hXm : StronglyMeasurable[𝓕 t] (X.X (Real.toNNReal (q : ℝ))) :=
    ((X.adapted _).mono (𝓕.mono hqs_le) le_rfl).stronglyMeasurable
  have hDm : StronglyMeasurable[𝓕 t] (D (Real.toNNReal (q : ℝ))) :=
    ((hD.2.2.2 _).mono (𝓕.mono hqs_le) le_rfl).stronglyMeasurable
  have hRm : Measurable[𝓕 t] (riskProcess X x D (Real.toNNReal (q : ℝ))) :=
    ((stronglyMeasurable_const.add hXm).sub hDm).measurable
  exact hRm measurableSet_Iio

/-- On `{t : ℝ≥0∞ | 0 ≤ t ∧ ENNReal.ofReal t ≤ σ}`, the modified strategy
    `D̃_t = (1 - ε) D_{t ∧ σ+}` is an admissible strategy in the open-ruin sense of
    Avram–Palmowski–Pistorius (2007) whose dividend value is at least `(1 - ε)` times
    `KRS2010.dividendValue X q x D`. -/
private lemma closedRuin_dividendValue_le_valueFunction
    (X : SpectrallyNegativeLevy P 𝓕) (q x : ℝ) (hx : 0 ≤ x)
    (D : ℝ≥0 → Ω → ℝ) (hD : KRS2010.admissible X x D) :
    KRS2010.dividendValue X q x D ≤ valueFunction X q x := by
  have := X.isProbability
  let σ : Ω → ℝ≥0∞ := ruinTime X x D
  have hStrat : IsDividendStrategy 𝓕 D := hD.1
  have hStep_eps : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ENNReal.ofReal (1 - ε) * KRS2010.dividendValue X q x D ≤ valueFunction X q x := by
    intro ε hε0 hε1
    have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
    have h1ε_le1 : 1 - ε ≤ 1 := by linarith
    let Dtilde : ℝ≥0 → Ω → ℝ := fun t ω =>
      (1 - ε) * (if (t : ℝ≥0∞) ≤ σ ω then D t ω else rightLimit D ((σ ω).toNNReal) ω)
    -- Basic properties of Dtilde
    have hDt_mono : ∀ ω, Monotone (fun t => Dtilde t ω) := fun ω s t hst => by
      dsimp only [Dtilde]
      refine mul_le_mul_of_nonneg_left ?_ h1ε_pos.le
      split_ifs with h1 h2 h2
      · exact hStrat.2.1 ω hst
      · have hs_le_τ : s ≤ (σ ω).toNNReal := by
          have hσ_ne_top : σ ω ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le (lt_of_not_ge h2) le_top)
          rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hσ_ne_top]; exact h1
        exact le_trans (hStrat.2.1 ω hs_le_τ) (isDividendStrategy_le_rightLimit D hStrat ω _)
      · exact absurd (le_trans (ENNReal.coe_le_coe.mpr hst) h2) h1
      · exact le_rfl
    have hDt_zero : ∀ ω, Dtilde 0 ω = 0 := fun ω => by
      dsimp only [Dtilde]; simp [hStrat.1 ω]
    have hDt_lc : ∀ ω t, ContinuousWithinAt (fun s => Dtilde s ω) (Iic t) t := fun ω t => by
      by_cases hle : (t : ℝ≥0∞) ≤ σ ω
      · have hEq : Set.EqOn (fun s => Dtilde s ω) (fun s => (1 - ε) * D s ω) (Iic t) := by
          intro s hs; dsimp only [Dtilde]
          rw [if_pos (le_trans (ENNReal.coe_le_coe.mpr hs) hle)]
        exact (continuousWithinAt_const.mul (hStrat.2.2.1 ω t)).congr hEq (hEq (mem_Iic.mpr le_rfl))
      · have hσ_lt : σ ω < (t : ℝ≥0∞) := lt_of_not_ge hle
        have hσ_ne_top : σ ω ≠ ⊤ := ne_top_of_lt hσ_lt
        let τ := (σ ω).toNNReal
        have hτ_lt : τ < t := by
          rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hσ_ne_top]; exact hσ_lt
        have hMem : Ioi τ ∈ 𝓝[≤] t :=
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hτ_lt)
        have hEv : (fun s => Dtilde s ω) =ᶠ[𝓝[≤] t]
            fun _ => (1 - ε) * rightLimit D τ ω := by
          filter_upwards [hMem] with s hs
          dsimp only [Dtilde]
          have hnot : ¬ (s : ℝ≥0∞) ≤ σ ω := by
            rw [not_le, ← ENNReal.coe_toNNReal hσ_ne_top, ENNReal.coe_lt_coe]; exact hs
          rw [if_neg hnot]
        exact continuousWithinAt_const.congr_of_eventuallyEq hEv (by dsimp only [Dtilde]; rw [if_neg hle])
    have hDt_adapted : Adapted 𝓕 Dtilde := fun t => by
      have hLt_m : MeasurableSet[𝓕 t] {ω | σ ω < (t : ℝ≥0∞)} :=
        ruinTime_lt_measurableSet X x D hStrat t
      have hLe_m : MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) ≤ σ ω} := by
        convert hLt_m.compl using 1; ext ω; simp [not_lt]
      let Qt := {q : ℚ // 0 ≤ q ∧ (q : ℝ) < (t : ℝ)}
      let g : Ω → ℝ := fun ω =>
        (⨅ q : Qt, ENNReal.ofReal
          (if σ ω < (Real.toNNReal (q.1 : ℝ) : ℝ≥0∞) then D (Real.toNNReal (q.1 : ℝ)) ω else D t ω)).toReal
      have hg_meas : StronglyMeasurable[𝓕 t] g := by
        refine (Measurable.ennreal_toReal (Measurable.iInf fun ⟨q, hq_nn, hq_lt⟩ => ?_)).stronglyMeasurable
        let qs : ℝ≥0 := Real.toNNReal (q : ℝ)
        have hqs_le : qs ≤ t := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by exact_mod_cast hq_nn)]; exact hq_lt.le
        have hS_m : MeasurableSet[𝓕 t] {ω | σ ω < (qs : ℝ≥0∞)} :=
          𝓕.mono hqs_le _ (ruinTime_lt_measurableSet X x D hStrat qs)
        have hDqs_m : Measurable[𝓕 t] (D qs) := (hStrat.2.2.2 qs).mono (𝓕.mono hqs_le) le_rfl
        have hDt_m : Measurable[𝓕 t] (D t) := hStrat.2.2.2 t
        exact ENNReal.measurable_ofReal.comp (Measurable.ite hS_m hDqs_m hDt_m)
      have hEq_fun : Dtilde t = fun ω => (1 - ε) * (if (t : ℝ≥0∞) ≤ σ ω then D t ω else g ω) := by
        ext ω; dsimp only [Dtilde]
        split_ifs with hle
        · rfl
        · congr 1
          have hσ_lt : σ ω < (t : ℝ≥0∞) := lt_of_not_ge hle
          have hσ_ne_top : σ ω ≠ ⊤ := ne_top_of_lt hσ_lt
          let τ := (σ ω).toNNReal
          have hτ_lt : τ < t := by
            rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hσ_ne_top]; exact hσ_lt
          have hInf_eq : (⨅ q : Qt, ENNReal.ofReal
              (if σ ω < (Real.toNNReal (q.1 : ℝ) : ℝ≥0∞) then D (Real.toNNReal (q.1 : ℝ)) ω else D t ω)) =
              ENNReal.ofReal (rightLimit D τ ω) := by
            apply le_antisymm
            · set L := ⨅ q : Qt, ENNReal.ofReal
                (if σ ω < (Real.toNNReal (q.1 : ℝ) : ℝ≥0∞) then D (Real.toNNReal (q.1 : ℝ)) ω else D t ω)
              have hL_ne_top : L ≠ ⊤ := by
                have hL_le_Dt : L ≤ ENNReal.ofReal (D t ω) :=
                  le_trans (iInf_le _ ⟨0, le_rfl, by exact_mod_cast (lt_of_le_of_lt τ.2 hτ_lt)⟩)
                    (ENNReal.ofReal_le_ofReal (by
                      split_ifs with h0
                      · exact hStrat.2.1 ω (by simp)
                      · exact le_rfl))
                exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hL_le_Dt
              have hL_le : L.toReal ≤ rightLimit D τ ω := by
                refine le_ciInf fun s => ?_
                have hmin : (τ : ℝ) < min (s.1 : ℝ) (t : ℝ) :=
                  lt_min (NNReal.coe_lt_coe.mpr s.2) (NNReal.coe_lt_coe.mpr hτ_lt)
                obtain ⟨q, hτq, hqm⟩ := exists_rat_btwn hmin
                have hq_nn : 0 ≤ q := by exact_mod_cast le_trans τ.2 hτq.le
                have hq_lt_t : (q : ℝ) < (t : ℝ) := lt_of_lt_of_le hqm (min_le_right _ _)
                have hq_lt_s : (q : ℝ) < (s.1 : ℝ) := lt_of_lt_of_le hqm (min_le_left _ _)
                let qs : ℝ≥0 := Real.toNNReal (q : ℝ)
                have hqs_coe : (qs : ℝ) = (q : ℝ) := Real.coe_toNNReal _ (by exact_mod_cast hq_nn)
                have hσ_lt_qs : σ ω < (qs : ℝ≥0∞) := by
                  rw [← ENNReal.coe_toNNReal hσ_ne_top, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, hqs_coe]
                  exact hτq
                have hqs_le_s : qs ≤ s.1 := by rw [← NNReal.coe_le_coe, hqs_coe]; exact hq_lt_s.le
                have h1 : L ≤ ENNReal.ofReal (D s.1 ω) := by
                  refine le_trans (iInf_le _ ⟨q, hq_nn, hq_lt_t⟩) ?_
                  rw [if_pos hσ_lt_qs]
                  exact ENNReal.ofReal_le_ofReal (hStrat.2.1 ω hqs_le_s)
                have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
                rwa [ENNReal.toReal_ofReal (isDividendStrategy_nonneg D hStrat ω s.1)] at h2
              rw [← ENNReal.ofReal_toReal hL_ne_top]
              exact ENNReal.ofReal_le_ofReal hL_le
            · refine le_iInf fun ⟨q, hq_nn, hq_lt⟩ => ENNReal.ofReal_le_ofReal ?_
              split_ifs with hq_gt
              · have hτ_lt_q : τ < Real.toNNReal (q : ℝ) := by
                  rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hσ_ne_top]; exact hq_gt
                exact isDividendStrategy_rightLimit_le D hStrat ω hτ_lt_q
              · exact isDividendStrategy_rightLimit_le D hStrat ω hτ_lt
          dsimp only [g]
          rw [hInf_eq, ENNReal.toReal_ofReal (isDividendStrategy_rightLimit_nonneg D hStrat ω τ)]
      rw [hEq_fun]
      exact (stronglyMeasurable_const.mul (StronglyMeasurable.ite hLe_m (hStrat.2.2.2 t).stronglyMeasurable hg_meas)).measurable
    have hDt_strat : IsDividendStrategy 𝓕 Dtilde := ⟨hDt_zero, hDt_mono, hDt_lc, hDt_adapted⟩
    -- Dtilde ≤ D pointwise, so riskProcess D ≤ riskProcess Dtilde and σ ≤ ruinTime Dtilde
    have hDt_le_D : ∀ ω s, Dtilde s ω ≤ D s ω := fun ω s => by
      dsimp only [Dtilde]
      have hinner : (if (s : ℝ≥0∞) ≤ σ ω then D s ω else rightLimit D ((σ ω).toNNReal) ω) ≤ D s ω := by
        split_ifs with hle
        · exact le_rfl
        · have hσ_lt : σ ω < (s : ℝ≥0∞) := lt_of_not_ge hle
          have hσ_ne_top : σ ω ≠ ⊤ := ne_top_of_lt hσ_lt
          have hτ_lt : (σ ω).toNNReal < s := by
            rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hσ_ne_top]; exact hσ_lt
          exact isDividendStrategy_rightLimit_le D hStrat ω hτ_lt
      calc (1 - ε) * (if (s : ℝ≥0∞) ≤ σ ω then D s ω else rightLimit D ((σ ω).toNNReal) ω)
          ≤ (1 - ε) * D s ω := mul_le_mul_of_nonneg_left hinner h1ε_pos.le
        _ ≤ 1 * D s ω := mul_le_mul_of_nonneg_right h1ε_le1 (isDividendStrategy_nonneg D hStrat ω s)
        _ = D s ω := one_mul _
    have hRisk_le : ∀ ω s, riskProcess X x D s ω ≤ riskProcess X x Dtilde s ω := fun ω s => by
      dsimp only [riskProcess]; linarith [hDt_le_D ω s]
    have hσ_le : ∀ ω, σ ω ≤ ruinTime X x Dtilde ω := fun ω =>
      le_iInf fun s => le_iInf fun hs =>
        iInf_le_of_le s (iInf_le_of_le (lt_of_le_of_lt (hRisk_le ω s) hs) le_rfl)
    -- Right limit formula for Dtilde
    have hDt_rl : ∀ ω (t : ℝ≥0), (t : ℝ≥0∞) ≤ σ ω →
        rightLimit Dtilde t ω = (1 - ε) * rightLimit D t ω := fun ω t hle => by
      by_cases heq : (t : ℝ≥0∞) = σ ω
      · have hσ_ne_top : σ ω ≠ ⊤ := heq ▸ ENNReal.coe_ne_top
        have hτ_eq : (σ ω).toNNReal = t := by rw [← heq, ENNReal.toNNReal_coe]
        dsimp only [rightLimit]
        have hEq_fn : ∀ s : Ioi t, Dtilde s ω = (1 - ε) * rightLimit D t ω := fun s => by
          dsimp only [Dtilde]
          have hnot : ¬ (s.1 : ℝ≥0∞) ≤ σ ω := by
            rw [not_le, ← heq, ENNReal.coe_lt_coe]; exact s.2
          rw [if_neg hnot, hτ_eq]
        simp_rw [hEq_fn]
        exact ciInf_const
      · have hlt : (t : ℝ≥0∞) < σ ω := lt_of_le_of_ne hle heq
        apply le_antisymm
        · have hle_div : rightLimit Dtilde t ω / (1 - ε) ≤ rightLimit D t ω := by
            refine le_ciInf fun s => (div_le_iff₀ h1ε_pos).mpr ?_
            have hEx_u : ∃ u : ℝ≥0, t < u ∧ u ≤ s.1 ∧ (u : ℝ≥0∞) ≤ σ ω := by
              by_cases hσ_top : σ ω = ⊤
              · exact ⟨s.1, s.2, le_rfl, hσ_top ▸ le_top⟩
              · have ht_lt_τ : t < (σ ω).toNNReal := by
                  rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hσ_top]; exact hlt
                exact ⟨min s.1 (σ ω).toNNReal, lt_min s.2 ht_lt_τ, min_le_left _ _,
                  by rw [← ENNReal.coe_toNNReal hσ_top, ENNReal.coe_le_coe]; exact min_le_right _ _⟩
            obtain ⟨u, htu, hus, huσ⟩ := hEx_u
            calc rightLimit Dtilde t ω
                ≤ Dtilde u ω := isDividendStrategy_rightLimit_le Dtilde hDt_strat ω htu
              _ = (1 - ε) * D u ω := by dsimp only [Dtilde]; rw [if_pos huσ]
              _ ≤ (1 - ε) * D s.1 ω := mul_le_mul_of_nonneg_left (hStrat.2.1 ω hus) h1ε_pos.le
              _ = D s.1 ω * (1 - ε) := mul_comm _ _
          have := (div_le_iff₀ h1ε_pos).mp hle_div
          linarith
        · refine le_ciInf fun s => ?_
          dsimp only [Dtilde]
          refine mul_le_mul_of_nonneg_left ?_ h1ε_pos.le
          split_ifs with hs
          · exact isDividendStrategy_rightLimit_le D hStrat ω s.2
          · have hσ_ne_top : σ ω ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le (lt_of_not_ge hs) le_top)
            have ht_lt_τ : t < (σ ω).toNNReal := by
              rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hσ_ne_top]; exact hlt
            exact le_trans (isDividendStrategy_rightLimit_le D hStrat ω ht_lt_τ)
              (isDividendStrategy_le_rightLimit D hStrat ω _)
    -- Check IsAdmissible X x Dtilde
    have hDt_adm : IsAdmissible X x Dtilde := by
      refine ⟨hDt_strat, fun ω t ht => ?_⟩
      have hRisk_nn : 0 ≤ riskProcess X x Dtilde t ω := by
        rcases ht with rfl | hlt
        · simp [riskProcess, X.X_zero ω, hDt_zero ω, hx]
        · by_contra hneg
          exact not_le_of_gt hlt (iInf_le_of_le t (iInf_le_of_le (lt_of_not_ge hneg) le_rfl))
      by_cases hle : (t : ℝ≥0∞) ≤ σ ω
      · rw [hDt_rl ω t hle]
        dsimp only [Dtilde]; rw [if_pos hle, ← mul_sub]
        have hJump := hD.2 ω t hle
        by_cases hR_nn : 0 ≤ riskProcess X x D t ω
        · rw [max_eq_left hR_nn] at hJump
          have h1 : rightLimit D t ω - D t ω ≤ riskProcess X x Dtilde t ω :=
            le_trans hJump (hRisk_le ω t)
          have h2 : 0 ≤ rightLimit D t ω - D t ω :=
            sub_nonneg.mpr (isDividendStrategy_le_rightLimit D hStrat ω t)
          nlinarith
        · rw [max_eq_right (le_of_not_ge hR_nn)] at hJump
          have h2 : 0 ≤ rightLimit D t ω - D t ω :=
            sub_nonneg.mpr (isDividendStrategy_le_rightLimit D hStrat ω t)
          nlinarith
      · have hσ_lt : σ ω < (t : ℝ≥0∞) := lt_of_not_ge hle
        have hEq_fn : ∀ s : Ioi t, Dtilde s ω = Dtilde t ω := fun s => by
          dsimp only [Dtilde]
          have hnot : ¬ (s.1 : ℝ≥0∞) ≤ σ ω :=
            not_le_of_gt (lt_trans hσ_lt (ENNReal.coe_lt_coe.mpr s.2))
          rw [if_neg hnot, if_neg hle]
        have hrl_eq : rightLimit Dtilde t ω = Dtilde t ω := by
          dsimp only [rightLimit]; simp_rw [hEq_fn]; exact ciInf_const
        rw [hrl_eq, sub_self]; exact hRisk_nn
    -- Compare dividend values pointwise in ω
    have hVal_le : ENNReal.ofReal (1 - ε) * KRS2010.dividendValue X q x D ≤
        dividendValue X q x Dtilde := by
      dsimp only [KRS2010.dividendValue, dividendValue]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun ω => ?_
      have hInt_eq : (∫⁻ t in {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t ≤ σ ω},
            ENNReal.ofReal (Real.exp (-q * t)) ∂dividendMeasure D ω) =
          ∫⁻ t in {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t ≤ σ ω},
            ENNReal.ofReal (Real.exp (-(q * t))) ∂dividendMeasure D ω := by
        congr 1; ext t; rw [neg_mul]
      rw [hInt_eq]
      let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t ≤ σ ω}
      have hRestr : (dividendMeasure Dtilde ω).restrict S =
          ENNReal.ofReal (1 - ε) • (dividendMeasure D ω).restrict S := by
        have hf : Monotone (fun r : ℝ => D r.toNNReal ω) :=
          fun _ _ hab => hStrat.2.1 ω (Real.toNNReal_le_toNNReal hab)
        have hft : Monotone (fun r : ℝ => Dtilde r.toNNReal ω) :=
          fun _ _ hab => hDt_strat.2.1 ω (Real.toNNReal_le_toNNReal hab)
        have hμD : dividendMeasure D ω = hf.stieltjesFunction.measure := by
          dsimp only [dividendMeasure]; rw [dif_pos hf]
        have hμDt : dividendMeasure Dtilde ω = hft.stieltjesFunction.measure := by
          dsimp only [dividendMeasure]; rw [dif_pos hft]
        rw [hμD, hμDt]
        by_cases hσ_top : σ ω = ⊤
        · have hFull : hft.stieltjesFunction.measure =
              ENNReal.ofReal (1 - ε) • hf.stieltjesFunction.measure := by
            have hgEq : ∀ x : ℝ, hft.stieltjesFunction x = (1 - ε) * hf.stieltjesFunction x := fun x => by
              by_cases hx0 : x < 0
              · rw [dividendStrategy_stieltjes_eval_neg Dtilde hDt_strat ω hx0,
                  dividendStrategy_stieltjes_eval_neg D hStrat ω hx0, mul_zero]
              · have hx : 0 ≤ x := le_of_not_gt hx0
                rw [dividendStrategy_stieltjes_eval_nonneg Dtilde hDt_strat ω hx,
                  dividendStrategy_stieltjes_eval_nonneg D hStrat ω hx,
                  hDt_rl ω x.toNNReal (by simp [hσ_top])]
            refine Measure.ext_of_Ioc' _ _
              (fun a b _ => by rw [StieltjesFunction.measure_Ioc]; exact ENNReal.ofReal_ne_top)
              (fun a b _ => ?_)
            simp only [Measure.smul_apply, smul_eq_mul, StieltjesFunction.measure_Ioc, hgEq, ← mul_sub,
              ENNReal.ofReal_mul h1ε_pos.le]
          rw [hFull, Measure.restrict_smul]
        · let τ := (σ ω).toNNReal
          have hσ_eq : σ ω = (τ : ℝ≥0∞) := (ENNReal.coe_toNNReal hσ_top).symm
          have hgEq : ∀ x : ℝ, hft.stieltjesFunction x =
              (1 - ε) * hf.stieltjesFunction (min x (τ : ℝ)) := fun x => by
            by_cases hx0 : x < 0
            · have hmin : min x (τ : ℝ) = x := min_eq_left (le_trans hx0.le (NNReal.coe_nonneg τ))
              rw [hmin, dividendStrategy_stieltjes_eval_neg Dtilde hDt_strat ω hx0,
                dividendStrategy_stieltjes_eval_neg D hStrat ω hx0, mul_zero]
            · have hx : 0 ≤ x := le_of_not_gt hx0
              by_cases hxτ : x ≤ (τ : ℝ)
              · have hmin : min x (τ : ℝ) = x := min_eq_left hxτ
                have hx_le_σ : (x.toNNReal : ℝ≥0∞) ≤ σ ω := by
                  rw [hσ_eq, ENNReal.coe_le_coe]; exact (Real.toNNReal_le_iff_le_coe).mpr hxτ
                rw [hmin, dividendStrategy_stieltjes_eval_nonneg Dtilde hDt_strat ω hx,
                  dividendStrategy_stieltjes_eval_nonneg D hStrat ω hx, hDt_rl ω x.toNNReal hx_le_σ]
              · have hτx : (τ : ℝ) < x := lt_of_not_ge hxτ
                have hmin : min x (τ : ℝ) = (τ : ℝ) := min_eq_right hτx.le
                rw [hmin, dividendStrategy_stieltjes_eval_nonneg Dtilde hDt_strat ω hx,
                  dividendStrategy_stieltjes_eval_nonneg D hStrat ω (NNReal.coe_nonneg τ),
                  Real.toNNReal_coe]
                dsimp only [rightLimit]
                have hConst : ∀ s : Ioi x.toNNReal, Dtilde s ω = (1 - ε) * rightLimit D τ ω := fun s => by
                  dsimp only [Dtilde]
                  have hτ_lt_x : τ < x.toNNReal := (Real.lt_toNNReal_iff_coe_lt).mpr hτx
                  have hnot : ¬ (s.1 : ℝ≥0∞) ≤ σ ω := by
                    rw [not_le, hσ_eq, ENNReal.coe_lt_coe]; exact lt_trans hτ_lt_x s.2
                  rw [if_neg hnot]
                simp_rw [hConst]
                exact ciInf_const
          have hFull : hft.stieltjesFunction.measure =
              ENNReal.ofReal (1 - ε) • hf.stieltjesFunction.measure.restrict (Iic (τ : ℝ)) := by
            refine Measure.ext_of_Ioc' _ _
              (fun a b _ => by rw [StieltjesFunction.measure_Ioc]; exact ENNReal.ofReal_ne_top)
              (fun a b _ => ?_)
            have hInter : Ioc a b ∩ Iic (τ : ℝ) = Ioc (min a (τ : ℝ)) (min b (τ : ℝ)) := by
              ext z; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
              constructor
              · rintro ⟨⟨ha, hb⟩, hτ⟩
                exact ⟨lt_of_le_of_lt (min_le_left _ _) ha, le_min hb hτ⟩
              · rintro ⟨ha, hb⟩
                have hτ : z ≤ (τ : ℝ) := le_trans hb (min_le_right _ _)
                have hb' : z ≤ b := le_trans hb (min_le_left _ _)
                by_cases haτ : a ≤ (τ : ℝ)
                · rw [min_eq_left haτ] at ha; exact ⟨⟨ha, hb'⟩, hτ⟩
                · rw [min_eq_right (le_of_not_ge haτ)] at ha; exact absurd hτ (not_le_of_gt ha)
            rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioc,
              hInter, StieltjesFunction.measure_Ioc, StieltjesFunction.measure_Ioc, hgEq, hgEq,
              ← mul_sub, ENNReal.ofReal_mul h1ε_pos.le]
          have hS_meas : MeasurableSet S :=
            measurableSet_Ici.inter (ENNReal.measurable_ofReal measurableSet_Iic)
          have hS_sub : S ∩ Iic (τ : ℝ) = S := by
            refine inter_eq_left.mpr fun z hz => ?_
            have := hz.2; rw [hσ_eq] at this
            simpa [ENNReal.ofReal_le_coe, hz.1] using (ENNReal.toReal_mono ENNReal.coe_ne_top this)
          rw [hFull, Measure.restrict_smul, Measure.restrict_restrict hS_meas, hS_sub]
      have hMul : ENNReal.ofReal (1 - ε) *
            (∫⁻ t in S, ENNReal.ofReal (Real.exp (-(q * t))) ∂dividendMeasure D ω) =
          ∫⁻ t in S, ENNReal.ofReal (Real.exp (-(q * t))) ∂dividendMeasure Dtilde ω := by
        rw [← smul_eq_mul, ← lintegral_smul_measure, ← hRestr]
      rw [hMul]
      -- Show integral over S is ≤ integral over paymentTimes (ruinTime X x Dtilde ω)
      by_cases hσ_top : σ ω = ⊤
      · refine lintegral_mono_set fun t ht => ⟨ht.1, Or.inr ?_⟩
        rw [show ruinTime X x Dtilde ω = ⊤ from top_le_iff.mp (hσ_top ▸ hσ_le ω)]
        exact ENNReal.ofReal_lt_top
      · let τ := (σ ω).toNNReal
        have hσ_eq : σ ω = (τ : ℝ≥0∞) := (ENNReal.coe_toNNReal hσ_top).symm
        by_cases hτ0 : τ = 0
        · refine lintegral_mono_set fun t ht => ⟨ht.1, Or.inl ?_⟩
          have hle0 : ENNReal.ofReal t ≤ 0 := by simpa [hσ_eq, hτ0] using ht.2
          exact le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm hle0 zero_le)) ht.1
        · by_cases hJmp : D τ ω < rightLimit D τ ω
          · -- Strict jump at τ means Dtilde has strict positive reserve after τ!
            have hSub : S ⊆ paymentTimes (ruinTime X x Dtilde ω) := by
              have hAdm_τ := hD.2 ω τ (show (τ : ℝ≥0∞) ≤ σ ω by rw [hσ_eq])
              have hPos_τ : 0 < riskProcess X x D τ ω := by
                by_contra hnp
                rw [max_eq_right (le_of_not_gt hnp)] at hAdm_τ
                linarith
              have hRl_le : rightLimit D τ ω ≤ x + X.X τ ω := by
                rw [max_eq_left hPos_τ.le] at hAdm_τ
                dsimp only [riskProcess] at hAdm_τ; linarith
              have hGap_pos : 0 < x + X.X τ ω - (1 - ε) * rightLimit D τ ω := by
                have hrl_pos : 0 < rightLimit D τ ω :=
                  lt_of_le_of_lt (isDividendStrategy_nonneg D hStrat ω τ) hJmp
                nlinarith
              have hRC := Metric.continuousWithinAt_iff.mp (X.rightCont ω τ)
                (x + X.X τ ω - (1 - ε) * rightLimit D τ ω) hGap_pos
              obtain ⟨δ, hδ_pos, hδ⟩ := hRC
              have hRuin_gt : (τ : ℝ≥0∞) < ruinTime X x Dtilde ω := by
                let τ' : ℝ≥0 := τ + Real.toNNReal (δ / 2)
                have hτ_lt_τ' : τ < τ' :=
                  lt_add_of_pos_right τ (Real.toNNReal_pos.mpr (by linarith))
                refine lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hτ_lt_τ') ?_
                refine le_iInf fun s => le_iInf fun hs => ?_
                rw [ENNReal.coe_le_coe]
                by_contra hlt_s
                have hs_lt : s < τ' := lt_of_not_ge hlt_s
                by_cases hs_le : s ≤ τ
                · rcases eq_or_lt_of_le hs_le with rfl | hs_lt_τ
                  · linarith [hRisk_le ω τ]
                  · have hnn : 0 ≤ riskProcess X x D s ω := by
                      by_contra hneg
                      exact not_le_of_gt (show (s : ℝ≥0∞) < σ ω by rw [hσ_eq, ENNReal.coe_lt_coe]; exact hs_lt_τ)
                        (iInf_le_of_le s (iInf_le_of_le (lt_of_not_ge hneg) le_rfl))
                    linarith [hRisk_le ω s]
                · have hτ_lt_s : τ < s := lt_of_not_ge hs_le
                  have hdist : dist s τ < δ := by
                    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hτ_lt_s.le))]
                    have h1 := NNReal.coe_lt_coe.mpr hs_lt
                    dsimp only [τ'] at h1
                    rw [NNReal.coe_add, Real.coe_toNNReal _ (by linarith)] at h1
                    linarith
                  have hX_cl := hδ hτ_lt_s.le hdist
                  rw [Real.dist_eq, abs_lt] at hX_cl
                  have hnot : ¬ (s : ℝ≥0∞) ≤ σ ω := by
                    rw [not_le, hσ_eq, ENNReal.coe_lt_coe]; exact hτ_lt_s
                  have hDt_s : Dtilde s ω = (1 - ε) * rightLimit D τ ω := by
                    dsimp only [Dtilde]; rw [if_neg hnot]
                  dsimp only [riskProcess] at hs; rw [hDt_s] at hs
                  linarith
              intro t ht
              exact ⟨ht.1, Or.inr (lt_of_le_of_lt (hσ_eq ▸ ht.2) hRuin_gt)⟩
            exact lintegral_mono_set hSub
          · -- D is continuous at τ, so dividendMeasure Dtilde ω {τ} = 0
            have hZero_τ : dividendMeasure Dtilde ω {(τ : ℝ)} = 0 := by
              have hrl_D : rightLimit D τ ω = D τ ω :=
                le_antisymm (le_of_not_gt hJmp) (isDividendStrategy_le_rightLimit D hStrat ω τ)
              have hrl_Dt : rightLimit Dtilde τ ω = Dtilde τ ω := by
                rw [hDt_rl ω τ (by rw [hσ_eq]), hrl_D]
                dsimp only [Dtilde]; rw [if_pos (by rw [hσ_eq])]
              exact dividendMeasure_singleton_eq_zero_of_rightLimit_eq Dtilde hDt_strat ω
                (pos_iff_ne_zero.mpr hτ0) hrl_Dt
            have hS_eq : S = (S \ {(τ : ℝ)}) ∪ {(τ : ℝ)} := by
              ext t; simp only [mem_union, Set.mem_sdiff, mem_singleton_iff]
              by_cases ht : t = (τ : ℝ)
              · subst ht; simp [S, hσ_eq]
              · simp [ht]
            have hS_diff_sub : S \ {(τ : ℝ)} ⊆ paymentTimes (ruinTime X x Dtilde ω) := by
              rintro t ⟨htS, hne⟩
              refine ⟨htS.1, Or.inr ?_⟩
              have ht_lt : ENNReal.ofReal t < (τ : ℝ≥0∞) := by
                refine lt_of_le_of_ne (hσ_eq ▸ htS.2) ?_
                intro heq; apply hne
                rw [mem_singleton_iff]
                have := congrArg ENNReal.toReal heq
                simpa [ENNReal.toReal_ofReal htS.1] using this
              exact lt_of_lt_of_le ht_lt (hσ_eq ▸ hσ_le ω)
            have hInt_diff : (∫⁻ t in S, ENNReal.ofReal (Real.exp (-(q * t))) ∂dividendMeasure Dtilde ω) =
                ∫⁻ t in S \ {(τ : ℝ)}, ENNReal.ofReal (Real.exp (-(q * t))) ∂dividendMeasure Dtilde ω := by
              conv_lhs => rw [hS_eq]
              rw [lintegral_union (measurableSet_singleton _) disjoint_sdiff_self_left,
                setLIntegral_measure_zero _ _ hZero_τ, add_zero]
            rw [hInt_diff]
            exact lintegral_mono_set hS_diff_sub
    exact le_trans hVal_le (le_iSup₂ (f := fun D _ => dividendValue X q x D) Dtilde hDt_adm)
  -- Let ε = 1 / (n + 2) → 0
  by_cases hTop : KRS2010.dividendValue X q x D = ⊤
  · have h := hStep_eps (1 / 2) (by norm_num) (by norm_num)
    rw [hTop, ENNReal.mul_top (by positivity)] at h
    rw [hTop]; exact h
  · have hLim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2)) *
        KRS2010.dividendValue X q x D) atTop (𝓝 (KRS2010.dividendValue X q x D)) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
            dsimp; push_cast; ring
        simpa using tendsto_const_nhds.sub h0
      have h2 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
      rw [ENNReal.ofReal_one] at h2
      simpa [one_mul] using ENNReal.Tendsto.mul_const h2 (Or.inr hTop)
    exact le_of_tendsto hLim (Filter.Eventually.of_forall fun n =>
      hStep_eps (1 / ((n : ℝ) + 2)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith))

end Theorem11Helpers

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π)
    (hreg : (ContDiffOn ℝ 1 W (Ioi 0) ∧
      (¬ X.BoundedVariation → ContDiffOn ℝ 2 W (Ioi 0)))) :
    IsGreatest (KRS2010.minimisers W) (KRS2010.aStar W) ∧
      (MonotoneOn (scaleDeriv W) (Ici (KRS2010.aStar W)) → (∀ x : ℝ, 0 ≤ x →
      KRS2010.admissible X x (barrierStrategy X x (KRS2010.aStar W)) ∧
      KRS2010.dividendValue X q x (barrierStrategy X x (KRS2010.aStar W)) =
        ENNReal.ofReal (barrierValue W (KRS2010.aStar W) x) ∧
      KRS2010.valueFunction X q x =
        KRS2010.dividendValue X q x (barrierStrategy X x (KRS2010.aStar W)))) := by
  have hLoeffen := Loeffen2008.Full.theorem_two X hX hcomplete q hq W hW hreg
  refine ⟨hLoeffen.1, fun hMono x hx => ?_⟩
  set a := KRS2010.aStar W
  have ha_nn : 0 ≤ a := hLoeffen.1.1.1
  obtain ⟨hAdm_open, hVal_open, hOpt_open⟩ := hLoeffen.2 hMono x hx
  have hAdm_closed : KRS2010.admissible X x (barrierStrategy X x a) := by
    refine ⟨hAdm_open.1, fun ω t _ => ?_⟩
    rw [AvramDividend.Classical.barrierStrategy_right_increment_formula X x a ω t]
    split_ifs with ht
    · subst ht
      rw [riskProcess, X.X_zero ω, barrierStrategy, if_pos rfl, add_zero, sub_zero, max_eq_left hx]
      exact max_le hx (by linarith)
    · exact le_max_right _ _
  have hVal_eq : KRS2010.dividendValue X q x (barrierStrategy X x a) =
      dividendValue X q x (barrierStrategy X x a) := by
    dsimp only [KRS2010.dividendValue, dividendValue]
    refine lintegral_congr fun ω => ?_
    have hExp_eq : ∀ t : ℝ, ENNReal.ofReal (Real.exp (-q * t)) =
        ENNReal.ofReal (Real.exp (-(q * t))) := fun t => by rw [neg_mul]
    simp_rw [hExp_eq]
    set σ := ruinTime X x (barrierStrategy X x a) ω
    by_cases hσ_top : σ = ⊤
    · have hS : {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t ≤ σ} = paymentTimes σ := by
        ext t; simp [paymentTimes, hσ_top]
      rw [hS]
    · by_cases hσ0 : σ = 0
      · have hS : {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t ≤ σ} = paymentTimes σ := by
          ext t
          simp only [mem_ofPred_eq, paymentTimes, hσ0]
          constructor
          · rintro ⟨ht0, hle⟩
            exact ⟨ht0, Or.inl (le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm hle (zero_le))) ht0)⟩
          · rintro ⟨ht0, rfl | hlt⟩
            · exact ⟨le_rfl, by simp⟩
            · exact absurd hlt (not_lt_of_ge (zero_le))
        rw [hS]
      · let τ := σ.toNNReal
        have hσ_eq : σ = (τ : ℝ≥0∞) := (ENNReal.coe_toNNReal hσ_top).symm
        have hτ_pos : 0 < τ := pos_iff_ne_zero.mpr fun h0 => hσ0 (by simp [hσ_eq, h0])
        have hZero_τ : dividendMeasure (barrierStrategy X x a) ω {(τ : ℝ)} = 0 := by
          have hrl : rightLimit (barrierStrategy X x a) τ ω = barrierStrategy X x a τ ω := by
            have := AvramDividend.Classical.barrierStrategy_right_increment_formula X x a ω τ
            rw [if_neg hτ_pos.ne'] at this
            linarith
          exact dividendMeasure_singleton_eq_zero_of_rightLimit_eq
            (barrierStrategy X x a) hAdm_open.1 ω hτ_pos hrl
        have hSet_eq : {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t ≤ σ} = paymentTimes σ ∪ {(τ : ℝ)} := by
          ext t; simp only [mem_setOf_eq, paymentTimes, mem_union, mem_singleton_iff]
          constructor
          · rintro ⟨ht0, hle⟩
            by_cases heq : t = (τ : ℝ)
            · exact Or.inr heq
            · left; refine ⟨ht0, Or.inr (lt_of_le_of_ne hle fun h => heq ?_)⟩
              rw [hσ_eq] at h
              have := congrArg ENNReal.toReal h
              simpa [ENNReal.toReal_ofReal ht0] using this
          · rintro (⟨ht0, rfl | hlt⟩ | rfl)
            · exact ⟨le_rfl, by simp⟩
            · exact ⟨ht0, hlt.le⟩
            · exact ⟨NNReal.coe_nonneg τ, by rw [hσ_eq, ENNReal.ofReal_coe_nnreal]⟩
        rw [hSet_eq, lintegral_union (measurableSet_singleton _) (by
          refine Set.disjoint_singleton_right.mpr ?_
          rintro ⟨_, h0 | hlt⟩
          · exact (NNReal.coe_pos.mpr hτ_pos).ne' h0
          · rw [hσ_eq, ENNReal.ofReal_coe_nnreal] at hlt; exact lt_irrefl _ hlt),
          setLIntegral_measure_zero _ _ hZero_τ, add_zero]
  refine ⟨hAdm_closed, hVal_eq.trans hVal_open, le_antisymm ?_ ?_⟩
  · refine iSup₂_le fun D hD => ?_
    calc KRS2010.dividendValue X q x D
        ≤ valueFunction X q x := closedRuin_dividendValue_le_valueFunction X q x hx D hD
      _ = dividendValue X q x (barrierStrategy X x a) := hOpt_open
      _ = KRS2010.dividendValue X q x (barrierStrategy X x a) := hVal_eq.symm
  · exact le_iSup₂ (f := fun D _ => KRS2010.dividendValue X q x D) (barrierStrategy X x a) hAdm_closed
