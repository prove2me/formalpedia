-- Prove2me | solution 1 for SelDisclosure.proposition_27
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:41:26.70163+00:00
-- url     : https://prove2.me/submissions/6d4aed57-64ab-46d5-8d6a-e7be154c23a9

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq
import Definitions.hex_0b.hex_fe.Def_SelDisclosure_IsReceiverUtility
import Definitions.hex_43.hex_3e.Def_SelDisclosure_eqReceiverPayoff
import Definitions.hex_dd.hex_8a.Def_SelDisclosure_distFactor
import Definitions.hex_55.hex_13.Def_SelDisclosure_IsICMechanism
import Theorems.hex_e1.hex_a6.Thm_SelDisclosure_claim_24

open MeasureTheory ProbabilityTheory Filter
open SelDisclosure

section Helpers27

private lemma typeLaw_isFinite {J : ℕ} {D : Type*} [Fintype D] (G : Game J D) :
    IsFiniteMeasure (typeLaw G) := by
  constructor
  rw [typeLaw]
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  have hterm : ∀ j : Fin J, ENNReal.ofReal (G.prior j) *
      ((volume.withDensity (fun μ => ENNReal.ofReal (G.g j μ))).map (fun μ : ℝ => (μ, j))) Set.univ =
      ENNReal.ofReal (G.prior j) := by
    intro j
    have hm : Measurable (fun μ : ℝ => (μ, j)) := measurable_id.prodMk measurable_const
    rw [Measure.map_apply hm MeasurableSet.univ,
      Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (G.g_integrable j) (ae_of_all _ (G.g_nonneg j)),
      G.g_total j, ENNReal.ofReal_one, mul_one]
  simp_rw [hterm]
  exact ENNReal.sum_lt_top.mpr fun j _ => ENNReal.ofReal_lt_top

private lemma typeLaw_ae_Icc {J : ℕ} {D : Type*} [Fintype D] (G : Game J D) :
    ∀ᵐ t ∂(typeLaw G), t.1 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff, typeLaw]
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero_iff.mpr fun j _ => ?_
  have hm : Measurable (fun μ : ℝ => (μ, j)) := measurable_id.prodMk measurable_const
  have hcompl : MeasurableSet {t : ℝ × Fin J | t.1 ∉ Set.Icc (0 : ℝ) 1} :=
    (measurableSet_Icc.compl).preimage measurable_fst
  rw [Measure.map_apply hm hcompl]
  have hpre : (fun μ : ℝ => (μ, j)) ⁻¹' {t : ℝ × Fin J | t.1 ∉ Set.Icc (0 : ℝ) 1} =
      {μ : ℝ | μ ∉ Set.Icc (0 : ℝ) 1} := rfl
  have hm_compl : MeasurableSet {μ : ℝ | μ ∉ Set.Icc (0 : ℝ) 1} := measurableSet_Icc.compl
  rw [hpre, withDensity_apply _ hm_compl]
  have hzero : ∫⁻ μ in {μ : ℝ | μ ∉ Set.Icc (0 : ℝ) 1}, ENNReal.ofReal (G.g j μ) = 0 := by
    have hcongr : Set.EqOn (fun μ => ENNReal.ofReal (G.g j μ)) (fun _ => 0)
        {μ : ℝ | μ ∉ Set.Icc (0 : ℝ) 1} := fun μ hμ => by
      dsimp only; rw [G.g_support j μ hμ, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun hm_compl hcongr]
    simp
  rw [hzero, mul_zero]

private lemma canSend_dataset_mono {J : ℕ} {D : Type*} [Fintype D] (G : Game J D)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (h12 : μ₁ ≤ μ₂) (j : Fin J) :
    CanSend (dataset G (μ₂, j)) (dataset G (μ₁, j)) := by
  refine ⟨fun d => mul_nonneg hμ₁ (G.f_nonneg j d), fun d => ?_⟩
  exact mul_le_mul_of_nonneg_right h12 (G.f_nonneg j d)

private lemma canSend_trans {D : Type*} {x y z : D → ℝ}
    (hxy : CanSend x y) (hyz : CanSend y z) : CanSend x z :=
  ⟨hyz.1, hyz.2.trans hxy.2⟩

private lemma postMean_bddAbove {J : ℕ} {D : Type*} [Fintype D] (G : Game J D)
    (β : (D → ℝ) → Fin J → ℝ) (hbel : ∀ m, IsBeliefVec (β m)) (x : D → ℝ) :
    BddAbove (postMean G β '' {m | CanSend x m}) := by
  refine ⟨∑ j : Fin J, |G.θ j|, ?_⟩
  rintro _ ⟨m, _, rfl⟩
  rw [postMean]
  calc ∑ j, β m j * G.θ j
      ≤ ∑ j, |β m j * G.θ j| := Finset.sum_le_sum fun j _ => le_abs_self _
    _ = ∑ j, β m j * |G.θ j| := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [abs_mul, abs_of_nonneg ((hbel m).1 j)]
    _ ≤ ∑ j, 1 * |G.θ j| := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        calc β m j ≤ ∑ i, β m i := Finset.single_le_sum (fun i _ => (hbel m).1 i) (Finset.mem_univ j)
          _ = 1 := (hbel m).2
    _ = ∑ j, |G.θ j| := by simp

private lemma postMean_le_outcomeAt {J : ℕ} {D : Type*} [Fintype D] (G : Game J D)
    (β : (D → ℝ) → Fin J → ℝ) (hbel : ∀ m, IsBeliefVec (β m)) {x m : D → ℝ}
    (hsend : CanSend x m) : postMean G β m ≤ outcomeAt G β x :=
  le_csSup (postMean_bddAbove G β hbel x) ⟨m, hsend, rfl⟩

private lemma outcomeAt_mono_canSend {J : ℕ} {D : Type*} [Fintype D] (G : Game J D)
    (β : (D → ℝ) → Fin J → ℝ) (hbel : ∀ m, IsBeliefVec (β m)) {x y : D → ℝ}
    (hx : 0 ≤ x) (hxy : CanSend y x) : outcomeAt G β x ≤ outcomeAt G β y := by
  refine csSup_le_csSup (postMean_bddAbove G β hbel y) ⟨_, 0, ⟨le_rfl, hx⟩, rfl⟩ ?_
  rintro _ ⟨m, hm, rfl⟩
  exact ⟨m, canSend_trans hxy hm, rfl⟩

private lemma jointLaw_fst {J : ℕ} {D : Type*} [Fintype D] (G : Game J D)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (hmk : IsMarkovKernel σ) :
    (jointLaw G σ).map Prod.fst = typeLaw G := by
  have := typeLaw_isFinite G
  ext S hS
  rw [Measure.map_apply measurable_fst hS, jointLaw, Measure.compProd_apply (hS.preimage measurable_fst)]
  have hcongr : (fun t : ℝ × Fin J => σ t (Prod.mk t ⁻¹' (Prod.fst ⁻¹' S))) =
      S.indicator (fun _ => 1) := by
    classical
    ext t
    rw [Set.indicator_apply]
    by_cases ht : t ∈ S
    · have hpre : Prod.mk t ⁻¹' (Prod.fst ⁻¹' S) = (Set.univ : Set (D → ℝ)) := by ext m; simp [ht]
      rw [hpre, measure_univ, if_pos ht]
    · have hpre : Prod.mk t ⁻¹' (Prod.fst ⁻¹' S) = (∅ : Set (D → ℝ)) := by ext m; simp [ht]
      rw [hpre, measure_empty, if_neg ht]
  rw [hcongr, lintegral_indicator hS, setLIntegral_one]

private lemma eqReceiverPayoff_eq_mechValue {J : ℕ} {D : Type*} [Fintype D]
    (G : Game J D) (ur : ℝ → ℝ → ℝ) (hur : IsReceiverUtility G ur)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsPBE G σ β) :
    eqReceiverPayoff G ur σ β = mechValue G ur (fun t => outcomeAt G β (dataset G t)) := by
  rcases hσ with ⟨hmk, hbel, hbc, hopt⟩
  have := typeLaw_isFinite G
  have := hmk
  let clamp : ℝ → ℝ := fun μ => max 0 (min 1 μ)
  have hclamp_mem : ∀ μ, clamp μ ∈ Set.Icc (0 : ℝ) 1 := fun μ =>
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 μ)⟩
  have hclamp_eq : ∀ μ ∈ Set.Icc (0 : ℝ) 1, clamp μ = μ := fun μ hμ => by
    simp [clamp, min_eq_right hμ.2, max_eq_right hμ.1]
  have hclamp_mono : Monotone clamp := fun μ₁ μ₂ h =>
    max_le_max_left 0 (min_le_min_left 1 h)
  let uExt : ℝ × Fin J → ℝ := fun t => outcomeAt G β (dataset G (clamp t.1, t.2))
  have huExt_meas : Measurable uExt := by
    have hslice : ∀ j : Fin J, Measurable fun μ : ℝ => outcomeAt G β (dataset G (clamp μ, j)) := by
      intro j
      refine Monotone.measurable fun μ₁ μ₂ hμ => ?_
      refine outcomeAt_mono_canSend G β hbel ?_ ?_
      · intro d; exact mul_nonneg (hclamp_mem μ₁).1 (G.f_nonneg j d)
      · exact canSend_dataset_mono G (hclamp_mem μ₁).1 (hclamp_mono hμ) j
    have hfn : uExt = fun t => ∑ j : Fin J, if t.2 = j then outcomeAt G β (dataset G (clamp t.1, j)) else 0 := by
      ext ⟨μ, j⟩; simp [uExt]
    rw [hfn]
    refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ ((hslice j).comp measurable_fst) measurable_const
    exact measurableSet_eq.preimage measurable_snd
  have hpm_meas : Measurable (postMean G β) :=
    Finset.measurable_sum _ fun j _ => (hbc.1 j).mul_const (G.θ j)
  let Bad : Set ((ℝ × Fin J) × (D → ℝ)) :=
    {p | p.1.1 ∉ Set.Icc (0 : ℝ) 1} ∪ {p | postMean G β p.2 ≠ uExt p.1}
  have hBad_meas : MeasurableSet Bad := by
    refine ((measurableSet_Icc.compl).preimage (measurable_fst.comp measurable_fst)).union ?_
    exact (measurableSet_eq_fun (hpm_meas.comp measurable_snd) (huExt_meas.comp measurable_fst)).compl
  have hBad_null : jointLaw G σ Bad = 0 := by
    rw [jointLaw, Measure.compProd_apply hBad_meas]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [typeLaw_ae_Icc G] with t ht
    have hsub : Prod.mk t ⁻¹' Bad ⊆ {m | ¬ (CanSend (dataset G t) m ∧
        ∀ m', CanSend (dataset G t) m' → postMean G β m' ≤ postMean G β m)} := by
      rintro m (htn | hne) ⟨hsend, hm_opt⟩
      · exact htn ht
      · apply hne
        change postMean G β m = outcomeAt G β (dataset G (clamp t.1, t.2))
        rw [hclamp_eq t.1 ht]
        apply le_antisymm
        · exact postMean_le_outcomeAt G β hbel hsend
        · refine csSup_le ⟨_, m, hsend, rfl⟩ ?_
          rintro _ ⟨m', hm', rfl⟩
          exact hm_opt m' hm'
    exact measure_mono_null hsub (hopt t ht)
  have hae_pm : (fun p : (ℝ × Fin J) × (D → ℝ) => ur (postMean G β p.2) (G.θ p.1.2)) =ᵐ[jointLaw G σ]
      fun p => ur (uExt p.1) (G.θ p.1.2) := by
    have hcompl : ∀ᵐ p ∂(jointLaw G σ), p ∉ Bad := ae_iff.mpr (by simpa using hBad_null)
    filter_upwards [hcompl] with p hp
    have hne : postMean G β p.2 = uExt p.1 := by
      by_contra h
      exact hp (Or.inr h)
    rw [hne]
  have hur_cont : ∀ j : Fin J, Continuous fun x => ur x (G.θ j) := by
    intro j
    let p : Fin J → ℝ := Pi.single j 1
    have hp : IsBeliefVec p := ⟨fun i => by by_cases hij : i = j <;> simp [p, hij], by simp [p]⟩
    have hdiff := (hur p hp).1
    have hfun : (fun x => ∑ i, p i * ur x (G.θ i)) = fun x => ur x (G.θ j) := by
      ext x; simp [p, Pi.single_apply]
    rw [hfun] at hdiff
    exact hdiff.continuous
  have hur_uExt_meas : Measurable (fun t : ℝ × Fin J => ur (uExt t) (G.θ t.2)) := by
    have hfn : (fun t : ℝ × Fin J => ur (uExt t) (G.θ t.2)) =
        fun t => ∑ j : Fin J, if t.2 = j then ur (uExt t) (G.θ j) else 0 := by
      ext t; simp
    rw [hfn]
    refine Finset.measurable_sum _ fun j _ => Measurable.ite (measurableSet_eq.preimage measurable_snd)
      ((hur_cont j).measurable.comp huExt_meas) measurable_const
  have hae_uExt : (fun t : ℝ × Fin J => ur (uExt t) (G.θ t.2)) =ᵐ[typeLaw G]
      fun t => ur (outcomeAt G β (dataset G t)) (G.θ t.2) := by
    filter_upwards [typeLaw_ae_Icc G] with t ht
    change ur (outcomeAt G β (dataset G (clamp t.1, t.2))) (G.θ t.2) =
      ur (outcomeAt G β (dataset G t)) (G.θ t.2)
    rw [hclamp_eq t.1 ht]
  rw [eqReceiverPayoff, integral_congr_ae hae_pm,
    ← integral_map measurable_fst.aemeasurable hur_uExt_meas.aestronglyMeasurable,
    jointLaw_fst G σ hmk, integral_congr_ae hae_uExt]
  rfl

private lemma typeLaw_congr {J : ℕ} {D D' : Type*} [Fintype D] [Fintype D']
    (G : Game J D) (G' : Game J D') (hp : G'.prior = G.prior) (hg : G'.g = G.g) :
    typeLaw G' = typeLaw G := by
  simp [typeLaw, hp, hg]

private lemma canSend_transfer_of_distFactor_le {J : ℕ} {D D' : Type*} [Fintype D] [Fintype D']
    (G : Game J D) (G' : Game J D') (hr : ∀ j k, distFactor G'.f j k ≤ distFactor G.f j k)
    {t t' : ℝ × Fin J} (ht : t.1 ∈ Set.Icc (0 : ℝ) 1) (ht' : t'.1 ∈ Set.Icc (0 : ℝ) 1)
    (hsend : CanSend (dataset G t') (dataset G t)) :
    CanSend (dataset G' t') (dataset G' t) := by
  refine ⟨fun d' => mul_nonneg ht.1 (G'.f_nonneg t.2 d'), fun d' => ?_⟩
  change t.1 * G'.f t.2 d' ≤ t'.1 * G'.f t'.2 d'
  rcases eq_or_lt_of_le ht.1 with hμ0 | hμpos
  · rw [← hμ0, zero_mul]
    exact mul_nonneg ht'.1 (G'.f_nonneg t'.2 d')
  · have hμ_ne0 : ENNReal.ofReal t.1 ≠ 0 := by
      simp [ENNReal.ofReal_eq_zero, not_le.mpr hμpos]
    have hμ_neTop : ENNReal.ofReal t.1 ≠ ⊤ := ENNReal.ofReal_ne_top
    have hG_bound : distFactor G.f t'.2 t.2 ≤ ENNReal.ofReal t'.1 / ENNReal.ofReal t.1 := by
      unfold distFactor
      refine iSup_le fun d => ?_
      have hle : t.1 * G.f t.2 d ≤ t'.1 * G.f t'.2 d := hsend.2 d
      by_cases hfk : G.f t'.2 d = 0
      · rw [hfk, mul_zero] at hle
        have hfj : G.f t.2 d = 0 := by nlinarith [hle, hμpos, G.f_nonneg t.2 d]
        simp [hfj, hfk]
      · have hfk_pos : 0 < G.f t'.2 d := lt_of_le_of_ne (G.f_nonneg t'.2 d) (Ne.symm hfk)
        have hfk_ne0 : ENNReal.ofReal (G.f t'.2 d) ≠ 0 := by
          simp [ENNReal.ofReal_eq_zero, not_le.mpr hfk_pos]
        have hfk_neTop : ENNReal.ofReal (G.f t'.2 d) ≠ ⊤ := ENNReal.ofReal_ne_top
        rw [ENNReal.div_le_iff hfk_ne0 hfk_neTop]
        have hmul : ENNReal.ofReal t.1 * ENNReal.ofReal (G.f t.2 d) ≤
            ENNReal.ofReal t'.1 * ENNReal.ofReal (G.f t'.2 d) := by
          rw [← ENNReal.ofReal_mul ht.1, ← ENNReal.ofReal_mul ht'.1]
          exact ENNReal.ofReal_le_ofReal hle
        calc ENNReal.ofReal (G.f t.2 d)
            = (ENNReal.ofReal t.1 * ENNReal.ofReal (G.f t.2 d)) / ENNReal.ofReal t.1 := by
                rw [mul_comm, ENNReal.mul_div_cancel_right hμ_ne0 hμ_neTop]
          _ ≤ (ENNReal.ofReal t'.1 * ENNReal.ofReal (G.f t'.2 d)) / ENNReal.ofReal t.1 :=
                ENNReal.div_le_div_right hmul _
          _ = ENNReal.ofReal t'.1 / ENNReal.ofReal t.1 * ENNReal.ofReal (G.f t'.2 d) := by
                simp only [div_eq_mul_inv]; ring
    have hG'_bound : ENNReal.ofReal (G'.f t.2 d') / ENNReal.ofReal (G'.f t'.2 d') ≤
        ENNReal.ofReal t'.1 / ENNReal.ofReal t.1 :=
      (le_iSup (fun d => ENNReal.ofReal (G'.f t.2 d) / ENNReal.ofReal (G'.f t'.2 d)) d').trans
        ((hr t'.2 t.2).trans hG_bound)
    by_cases hfk' : G'.f t'.2 d' = 0
    · have hfj' : G'.f t.2 d' = 0 := by
        by_contra hne
        have hpos : 0 < G'.f t.2 d' := lt_of_le_of_ne (G'.f_nonneg t.2 d') (Ne.symm hne)
        have htop : ENNReal.ofReal (G'.f t.2 d') / ENNReal.ofReal (G'.f t'.2 d') = ⊤ := by
          rw [hfk', ENNReal.ofReal_zero, ENNReal.div_zero]
          simp [ENNReal.ofReal_eq_zero, not_le.mpr hpos]
        rw [htop, top_le_iff] at hG'_bound
        exact (ENNReal.div_lt_top ENNReal.ofReal_ne_top hμ_ne0).ne hG'_bound
      rw [hfk', hfj', mul_zero, mul_zero]
    · have hfk_pos : 0 < G'.f t'.2 d' := lt_of_le_of_ne (G'.f_nonneg t'.2 d') (Ne.symm hfk')
      have hfk_ne0 : ENNReal.ofReal (G'.f t'.2 d') ≠ 0 := by
        simp [ENNReal.ofReal_eq_zero, not_le.mpr hfk_pos]
      have hfk_neTop : ENNReal.ofReal (G'.f t'.2 d') ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [ENNReal.div_le_iff hfk_ne0 hfk_neTop] at hG'_bound
      have hmul : ENNReal.ofReal (t.1 * G'.f t.2 d') ≤ ENNReal.ofReal (t'.1 * G'.f t'.2 d') := by
        rw [ENNReal.ofReal_mul ht.1, ENNReal.ofReal_mul ht'.1]
        -- from hG'_bound: ofReal (G'.f t.2 d') ≤ (ofReal t'.1 / ofReal t.1) * ofReal (G'.f t'.2 d')
        -- multiply both sides by ofReal t.1
        have h1 := mul_le_mul_of_nonneg_left hG'_bound (bot_le : (0 : ENNReal) ≤ ENNReal.ofReal t.1)
        rwa [← mul_assoc, ENNReal.mul_div_cancel hμ_ne0 hμ_neTop] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ht'.1 (G'.f_nonneg t'.2 d'))).mp hmul

end Helpers27

theorem solution {J : ℕ} {D D' : Type*} [Fintype D] [Fintype D'] (G : Game J D)
    (G' : Game J D') (hG : MainTextData G)
    (hθ : G'.θ = G.θ) (hp : G'.prior = G.prior) (hg : G'.g = G.g)
    (hr : ∀ j k, distFactor G'.f j k ≤ distFactor G.f j k)
    (ur : ℝ → ℝ → ℝ) (hur : IsReceiverUtility G ur)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq G σ β)
    (σ' : Kernel (ℝ × Fin J) (D' → ℝ)) (β' : (D' → ℝ) → Fin J → ℝ)
    (hσ' : IsImitationEq G' σ' β') :
    eqReceiverPayoff G' ur σ' β' ≤ eqReceiverPayoff G ur σ β := by
  have hur' : IsReceiverUtility G' ur := by
    intro p hp_bel
    have h := hur p hp_bel
    simpa only [hθ] using h
  rw [eqReceiverPayoff_eq_mechValue G' ur hur' σ' β' hσ'.1,
      eqReceiverPayoff_eq_mechValue G ur hur σ β hσ.1]
  have htl : typeLaw G' = typeLaw G := typeLaw_congr G G' hp hg
  have hmv : mechValue G' ur (fun t => outcomeAt G' β' (dataset G' t)) =
      mechValue G ur (fun t => outcomeAt G' β' (dataset G' t)) := by
    simp [mechValue, htl, hθ]
  rw [hmv]
  have hIC' : IsICMechanism G (fun t => outcomeAt G' β' (dataset G' t)) := by
    intro t t' ht ht' hsend
    exact outcomeAt_mono_canSend G' β' hσ'.1.2.1
      (fun d' => mul_nonneg ht.1 (G'.f_nonneg t.2 d'))
      (canSend_transfer_of_distFactor_le G G' hr ht ht' hsend)
  exact (SelDisclosure.claim_24 G hG ur hur σ β hσ).2 _ hIC'
