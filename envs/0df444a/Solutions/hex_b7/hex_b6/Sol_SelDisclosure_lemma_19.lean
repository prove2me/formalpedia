-- Prove2me | solution 1 for SelDisclosure.lemma_19
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:25:05.336805+00:00
-- url     : https://prove2.me/submissions/ac6ab6dd-7fa4-40e0-a317-104cd79aaf82

import Mathlib
import Definitions.hex_d6.hex_21.Def_SelDisclosure_GeneralData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq
import Definitions.hex_3c.hex_57.Def_SelDisclosure_burden
import Definitions.hex_16.hex_ee.Def_SelDisclosure_poolValue

open MeasureTheory ProbabilityTheory
open SelDisclosure

section Helpers19

private lemma measurableSet_Icc_upward (I : Set ℝ) (hsub : I ⊆ Set.Icc (0 : ℝ) 1)
    (hup : ∀ x ∈ I, ∀ y ∈ Set.Icc (0 : ℝ) 1, x ≤ y → y ∈ I) : MeasurableSet I := by
  by_cases hne : I.Nonempty
  · let a := sInf I
    have ha0 : 0 ≤ a := le_csInf hne fun x hx => (hsub hx).1
    have hb : BddBelow I := ⟨0, fun x hx => (hsub hx).1⟩
    by_cases ha_mem : a ∈ I
    · have heq : I = Set.Icc a 1 := by
        ext x; constructor
        · intro hx; exact ⟨csInf_le hb hx, (hsub hx).2⟩
        · intro ⟨hax, hx1⟩; exact hup a ha_mem x ⟨ha0.trans hax, hx1⟩ hax
      rw [heq]; exact measurableSet_Icc
    · have heq : I = Set.Ioc a 1 := by
        ext x; constructor
        · intro hx
          refine ⟨lt_of_le_of_ne (csInf_le hb hx) ?_, (hsub hx).2⟩
          intro hxa; apply ha_mem; subst hxa; exact hx
        · intro ⟨hax, hx1⟩
          obtain ⟨y, hyI, hyx⟩ := (csInf_lt_iff hb hne).mp hax
          exact hup y hyI x ⟨(hsub hyI).1.trans hyx.le, hx1⟩ hyx.le
      rw [heq]; exact measurableSet_Ioc
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]; exact MeasurableSet.empty

private lemma canSend_dataset_mono {J : ℕ} {D : Type*} [Fintype D] (G : Game J D)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (h12 : μ₁ ≤ μ₂) (j : Fin J) :
    CanSend (dataset G (μ₂, j)) (dataset G (μ₁, j)) := by
  refine ⟨fun d => mul_nonneg hμ₁ (G.f_nonneg j d), fun d => ?_⟩
  exact mul_le_mul_of_nonneg_right h12 (G.f_nonneg j d)

private lemma canSend_trans {D : Type*} {x y z : D → ℝ}
    (hxy : CanSend x y) (hyz : CanSend y z) : CanSend x z :=
  ⟨hyz.1, hyz.2.trans hxy.2⟩

private lemma measurableSet_upperSet {J : ℕ} {D : Type*} [Fintype D]
    (G : Game J D) (S : Set (D → ℝ)) : MeasurableSet (upperSet G S) := by
  have heq : upperSet G S = ⋃ j : Fin J,
      {μ ∈ Set.Icc (0 : ℝ) 1 | ∃ m ∈ S, CanSend (dataset G (μ, j)) m} ×ˢ ({j} : Set (Fin J)) := by
    ext ⟨μ, j⟩
    simp only [upperSet, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hμ, m, hmS, hsend⟩
      exact ⟨j, ⟨hμ, m, hmS, hsend⟩, rfl⟩
    · rintro ⟨k, ⟨hμ, m, hmS, hsend⟩, rfl⟩
      exact ⟨hμ, m, hmS, hsend⟩
  rw [heq]
  refine MeasurableSet.iUnion fun j => MeasurableSet.prod ?_ (measurableSet_singleton j)
  refine measurableSet_Icc_upward _ (fun μ hμ => hμ.1) ?_
  rintro μ₁ ⟨hμ₁, m, hmS, hsend⟩ μ₂ hμ₂ h12
  exact ⟨hμ₂, m, hmS, canSend_trans (canSend_dataset_mono G hμ₁.1 h12 j) hsend⟩

private lemma measurableSet_dataset_image {J : ℕ} {D : Type*} [Fintype D]
    (G : Game J D) (j : Fin J) {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurableSet ((fun μ : ℝ => dataset G (μ, j)) '' s) := by
  let ψ : (D → ℝ) → ℝ := fun m => ∑ d, m d
  have hψ_meas : Measurable ψ := Finset.measurable_sum _ fun d _ => measurable_pi_apply d
  have hφ_meas : Measurable (fun μ : ℝ => dataset G (μ, j)) :=
    measurable_pi_lambda _ fun d => measurable_id.mul_const (G.f j d)
  have hleft : ∀ μ : ℝ, ψ (dataset G (μ, j)) = μ := by
    intro μ
    simp [ψ, dataset, ← Finset.mul_sum, G.f_sum j]
  have heq : ((fun μ : ℝ => dataset G (μ, j)) '' s) =
      {m : D → ℝ | ψ m ∈ s ∧ dataset G (ψ m, j) = m} := by
    ext m
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      simp only [Set.mem_ofPred_eq]
      rw [hleft μ]
      exact ⟨hμ, rfl⟩
    · rintro ⟨hm, heq⟩
      exact ⟨ψ m, hm, heq⟩
  rw [heq]
  exact (hs.preimage hψ_meas).inter (measurableSet_eq_fun (hφ_meas.comp hψ_meas) measurable_id)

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
  have hm_eq : (volume.withDensity (fun μ => ENNReal.ofReal (G.g j μ))).map (fun μ : ℝ => (μ, j))
      {a : ℝ × Fin J | a.1 ∉ Set.Icc 0 1} = 0 := by
    have hm : Measurable (fun μ : ℝ => (μ, j)) := measurable_id.prodMk measurable_const
    have hs : MeasurableSet {a : ℝ × Fin J | a.1 ∉ Set.Icc (0 : ℝ) 1} :=
      measurableSet_Icc.compl.preimage measurable_fst
    rw [Measure.map_apply hm hs, withDensity_apply _ (hs.preimage hm)]
    have hcongr : Set.EqOn (fun μ => ENNReal.ofReal (G.g j μ)) (fun _ => 0)
        ((fun μ : ℝ => (μ, j)) ⁻¹' {a | a.1 ∉ Set.Icc 0 1}) := by
      intro μ hμ
      rw [Set.mem_preimage] at hμ
      dsimp only
      rw [G.g_support j μ hμ, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun (hs.preimage hm) hcongr]
    simp
  rw [hm_eq, mul_zero]

private lemma typeLaw_singleton_slice_null {J : ℕ} {D : Type*} [Fintype D] (G : Game J D)
    (j : Fin J) (c : ℝ) : typeLaw G {t : ℝ × Fin J | t.2 = j ∧ t.1 = c} = 0 := by
  have hmeas : MeasurableSet {t : ℝ × Fin J | t.2 = j ∧ t.1 = c} :=
    (measurableSet_eq.preimage measurable_snd).inter (measurableSet_eq.preimage measurable_fst)
  rw [typeLaw]
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero_iff.mpr fun i _ => ?_
  have hm : Measurable (fun μ : ℝ => (μ, i)) := measurable_id.prodMk measurable_const
  rw [Measure.map_apply hm hmeas]
  by_cases hij : i = j
  · subst hij
    have hsub : (fun μ : ℝ => (μ, i)) ⁻¹' {t : ℝ × Fin J | t.2 = i ∧ t.1 = c} ⊆ {c} := by
      intro μ hμ; exact hμ.2
    have hnull : (volume.withDensity (fun μ => ENNReal.ofReal (G.g i μ))) {c} = 0 := by
      rw [withDensity_apply _ (measurableSet_singleton c),
        Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure]
    rw [measure_mono_null hsub hnull, mul_zero]
  · have hpre : (fun μ : ℝ => (μ, i)) ⁻¹' {t : ℝ × Fin J | t.2 = j ∧ t.1 = c} = ∅ := by
      ext μ; simp [hij]
    rw [hpre, measure_empty, mul_zero]

private lemma jointLaw_slice {J : ℕ} {D : Type*} [Fintype D] (G : Game J D)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) [IsMarkovKernel σ] (j : Fin J)
    {A : Set (D → ℝ)} (hA : MeasurableSet A) :
    jointLaw G σ {p | p.1.2 = j ∧ p.2 ∈ A} =
      ∫⁻ t in {t : ℝ × Fin J | t.2 = j}, σ t A ∂(typeLaw G) := by
  have := typeLaw_isFinite G
  have hmeas : MeasurableSet {p : (ℝ × Fin J) × (D → ℝ) | p.1.2 = j ∧ p.2 ∈ A} :=
    ((measurableSet_eq.preimage measurable_snd).preimage measurable_fst).inter
      (hA.preimage measurable_snd)
  rw [jointLaw, Measure.compProd_apply hmeas]
  have hcongr : (fun t : ℝ × Fin J => σ t (Prod.mk t ⁻¹' {p | p.1.2 = j ∧ p.2 ∈ A})) =
      Set.indicator {t : ℝ × Fin J | t.2 = j} (fun t => σ t A) := by
    ext t
    rw [Set.indicator_apply]
    by_cases ht : t.2 = j
    · simp only [Set.mem_ofPred_eq, ht, ↓reduceIte]
      congr 1; ext m; simp [ht]
    · simp only [Set.mem_ofPred_eq, ht, ↓reduceIte]
      have hpre : Prod.mk t ⁻¹' {p : (ℝ × Fin J) × (D → ℝ) | p.1.2 = j ∧ p.2 ∈ A} = ∅ := by
        ext m; simp [ht]
      rw [hpre, measure_empty]
  rw [hcongr]
  have hsj : MeasurableSet {t : ℝ × Fin J | t.2 = j} := measurableSet_eq.preimage measurable_snd
  rw [lintegral_indicator hsj]

private lemma msgLaw_isFinite {J : ℕ} {D : Type*} [Fintype D] (G : Game J D)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) [IsMarkovKernel σ] :
    IsFiniteMeasure (msgLaw G σ) := by
  have := typeLaw_isFinite G
  constructor
  rw [msgLaw, Measure.map_apply measurable_snd MeasurableSet.univ, jointLaw,
    Measure.compProd_apply (MeasurableSet.univ.preimage measurable_snd)]
  have hcongr : (fun t : ℝ × Fin J => σ t (Prod.mk t ⁻¹' (Prod.snd ⁻¹' Set.univ))) = fun _ => 1 := by
    ext t; simp
  rw [hcongr, lintegral_one]
  exact measure_lt_top (typeLaw G) Set.univ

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

private lemma dataset_nonneg {J : ℕ} {D : Type*} [Fintype D] (G : Game J D)
    {μ : ℝ} (hμ : 0 ≤ μ) (j : Fin J) : 0 ≤ dataset G (μ, j) :=
  fun d => mul_nonneg hμ (G.f_nonneg j d)

private lemma outcomeAt_lt_of_mem_diff {J : ℕ} {D : Type*} [Fintype D] (G : Game J D)
    (β : (D → ℝ) → Fin J → ℝ) (v : ℝ) (M : Set (D → ℝ))
    {t : ℝ × Fin J} (ht : t ∈ upperSet G M \ upperSet G (frontier G β v)) :
    outcomeAt G β (dataset G t) < v := by
  by_contra hle
  push Not at hle
  have hne : {μ | μ ∈ Set.Icc (0 : ℝ) 1 ∧ v ≤ uhat G β t.2 μ}.Nonempty :=
    ⟨t.1, ht.1.1, hle⟩
  have hbd : BddBelow {μ | μ ∈ Set.Icc (0 : ℝ) 1 ∧ v ≤ uhat G β t.2 μ} :=
    ⟨0, fun μ hμ => hμ.1.1⟩
  let μ₀ := sInf {μ | μ ∈ Set.Icc (0 : ℝ) 1 ∧ v ≤ uhat G β t.2 μ}
  have hμ₀_nonneg : 0 ≤ μ₀ := le_csInf hne fun μ hμ => hμ.1.1
  have hμ₀_le : μ₀ ≤ t.1 := csInf_le hbd ⟨ht.1.1, hle⟩
  have hbur : burden G β t.2 v = (μ₀ : WithTop ℝ) := by
    unfold burden
    rw [if_pos hne]
  have hmem : (fun d => μ₀ * G.f t.2 d) ∈ frontier G β v :=
    ⟨t.2, μ₀, hbur, rfl⟩
  have hsend : CanSend (dataset G t) (fun d => μ₀ * G.f t.2 d) :=
    canSend_dataset_mono G hμ₀_nonneg hμ₀_le t.2
  exact ht.2 ⟨ht.1.1, _, hmem, hsend⟩

private lemma typeLaw_measure_sum_slices {J : ℕ} {D : Type*} [Fintype D] (G : Game J D)
    {T : Set (ℝ × Fin J)} (hT : MeasurableSet T) :
    ∑ j : Fin J, typeLaw G (T ∩ {t : ℝ × Fin J | t.2 = j}) = typeLaw G T := by
  have hpart : (⋃ j : Fin J, (T ∩ {t : ℝ × Fin J | t.2 = j})) = T := by
    ext ⟨μ, j⟩; simp
  have hdisj : Pairwise (Function.onFun Disjoint fun j : Fin J => T ∩ {t : ℝ × Fin J | t.2 = j}) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨μ, k⟩ ⟨_, rfl⟩ ⟨_, hk⟩
    exact hij hk
  have hmu := measure_iUnion (μ := typeLaw G) hdisj
    (fun j => hT.inter (measurableSet_eq.preimage measurable_snd))
  rw [hpart, tsum_fintype] at hmu
  exact hmu.symm

end Helpers19

theorem solution {J : ℕ} {D : Type*} [Fintype D] (G : Game J D) (hG : GeneralData G)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq G σ β)
    (v : ℝ) (hv : (∃ i : Fin J, G.θ i < v) ∧ ∃ i : Fin J, v ≤ G.θ i) (M : Set (D → ℝ))
    (hpos : 0 < typeLaw G (upperSet G M \ upperSet G (frontier G β v))) :
    poolValue G (upperSet G M \ upperSet G (frontier G β v)) < v := by
  classical
  rcases hσ with ⟨⟨hmk, hbel, ⟨hmeasβ, hbc⟩, hopt⟩, himit⟩
  have := typeLaw_isFinite G
  have := msgLaw_isFinite G σ
  have := hmk
  let T : Set (ℝ × Fin J) := upperSet G M \ upperSet G (frontier G β v)
  have hT_meas : MeasurableSet T :=
    (measurableSet_upperSet G M).diff (measurableSet_upperSet G (frontier G β v))
  let Tge : Set (ℝ × Fin J) := T ∩ {t : ℝ × Fin J | v ≤ G.θ t.2}
  let Mge : Set (D → ℝ) := ⋃ j ∈ Finset.univ.filter (fun j : Fin J => v ≤ G.θ j),
    (fun μ : ℝ => dataset G (μ, j)) '' {μ : ℝ | (μ, j) ∈ T}
  have hMge_meas : MeasurableSet Mge := by
    refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => ?_
    exact measurableSet_dataset_image G j (hT_meas.preimage (measurable_id.prodMk measurable_const))
  have hMge_eq : ∀ m, m ∈ Mge ↔ ∃ t ∈ Tge, m = dataset G t := by
    intro m
    simp only [Mge, Tge, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨j, hj, μ, hμ, rfl⟩
      exact ⟨(μ, j), ⟨hμ, hj⟩, rfl⟩
    · rintro ⟨⟨μ, j⟩, ⟨hμ, hj⟩, rfl⟩
      exact ⟨j, hj, μ, hμ, rfl⟩
  have hpm_Mge : ∀ m ∈ Mge, postMean G β m < v := by
    intro m hm
    obtain ⟨t, ht, rfl⟩ := (hMge_eq m).mp hm
    have hsend : CanSend (dataset G t) (dataset G t) := ⟨dataset_nonneg G ht.1.1.1.1 t.2, le_rfl⟩
    exact (postMean_le_outcomeAt G β hbel hsend).trans_lt (outcomeAt_lt_of_mem_diff G β v M ht.1)
  have hσ_Tge : ∀ t ∈ Tge, σ t Mge = 1 := by
    intro t ht
    have ht1 : t.1 ∈ Set.Icc (0 : ℝ) 1 := ht.1.1.1
    have hlt : outcomeAt G β (dataset G t) < v := outcomeAt_lt_of_mem_diff G β v M ht.1
    have hnot : ¬ G.θ t.2 < outcomeAt G β (dataset G t) := not_lt.mpr (hlt.le.trans ht.2)
    rw [(himit t ht1).2.2 hnot, Measure.dirac_apply' _ hMge_meas]
    rw [Set.indicator_of_mem ((hMge_eq _).mpr ⟨t, ht, rfl⟩)]
    rfl
  -- Show no burden can be 0 when 0 < typeLaw G T
  have hbur_pos : ∀ k : Fin J, ∀ μ₀ : ℝ, burden G β k v = (μ₀ : WithTop ℝ) → 0 < μ₀ := by
    intro k μ₀ hbur
    have hnonneg : 0 ≤ μ₀ := by
      by_cases hne : {μ | μ ∈ Set.Icc (0 : ℝ) 1 ∧ v ≤ uhat G β k μ}.Nonempty
      · unfold burden at hbur
        rw [if_pos hne, WithTop.coe_eq_coe] at hbur
        rw [← hbur]
        exact le_csInf hne fun μ hμ => hμ.1.1
      · unfold burden at hbur
        rw [if_neg hne] at hbur
        cases hbur
    refine lt_of_le_of_ne hnonneg ?_
    intro h0
    subst h0
    have hzero_mem : (0 : D → ℝ) ∈ frontier G β v :=
      ⟨k, 0, hbur, by ext d; simp⟩
    have hT_empty : T = ∅ := by
      ext t
      simp only [T, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro htM
      exact ⟨htM.1, 0, hzero_mem, ⟨le_rfl, dataset_nonneg G htM.1.1 t.2⟩⟩
    have hT0 : typeLaw G T = 0 := by rw [hT_empty, measure_empty]
    exact hpos.ne' hT0
  -- Bad set of boundary equality points where burden is exact
  let Bad : Set (ℝ × Fin J) := ⋃ (k : Fin J) (j : Fin J) (d : D),
    {t : ℝ × Fin J | t.2 = j ∧ ∃ μ₀ : ℝ, burden G β k v = (μ₀ : WithTop ℝ) ∧
      0 < G.f k d ∧ t.1 * G.f j d = μ₀ * G.f k d}
  have hBad_null : typeLaw G Bad = 0 := by
    refine measure_iUnion_null fun k => measure_iUnion_null fun j => measure_iUnion_null fun d => ?_
    by_cases hfk : 0 < G.f k d
    · by_cases hfj : G.f j d = 0
      · have hemp : {t : ℝ × Fin J | t.2 = j ∧ ∃ μ₀ : ℝ, burden G β k v = (μ₀ : WithTop ℝ) ∧
            0 < G.f k d ∧ t.1 * G.f j d = μ₀ * G.f k d} = ∅ := by
          ext t
          simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq, not_and]
          rintro _ ⟨μ₀, hbur, _, heq⟩
          rw [hfj, mul_zero] at heq
          have hμ₀ := hbur_pos k μ₀ hbur
          linarith [mul_pos hμ₀ hfk]
        rw [hemp, measure_empty]
      · have hbur_cases : burden G β k v = ⊤ ∨ ∃ μ₀ : ℝ, burden G β k v = (μ₀ : WithTop ℝ) := by
          cases burden G β k v with
          | top => exact Or.inl rfl
          | coe μ₀ => exact Or.inr ⟨μ₀, rfl⟩
        rcases hbur_cases with hbur | ⟨μ₀, hbur⟩
        · have hemp : {t : ℝ × Fin J | t.2 = j ∧ ∃ μ₀ : ℝ, burden G β k v = (μ₀ : WithTop ℝ) ∧
              0 < G.f k d ∧ t.1 * G.f j d = μ₀ * G.f k d} = ∅ := by
            ext t
            simp [hbur]
          rw [hemp, measure_empty]
        · have hsub : {t : ℝ × Fin J | t.2 = j ∧ ∃ μ₀' : ℝ, burden G β k v = (μ₀' : WithTop ℝ) ∧
              0 < G.f k d ∧ t.1 * G.f j d = μ₀' * G.f k d} ⊆
              {t : ℝ × Fin J | t.2 = j ∧ t.1 = μ₀ * G.f k d / G.f j d} := by
            rintro t ⟨ht2, μ₀', hbur', _, heq⟩
            rw [hbur, WithTop.coe_eq_coe] at hbur'
            subst hbur'
            exact ⟨ht2, (eq_div_iff hfj).mpr heq⟩
          exact measure_mono_null hsub (typeLaw_singleton_slice_null G j (μ₀ * G.f k d / G.f j d))
    · have hemp : {t : ℝ × Fin J | t.2 = j ∧ ∃ μ₀ : ℝ, burden G β k v = (μ₀ : WithTop ℝ) ∧
          0 < G.f k d ∧ t.1 * G.f j d = μ₀ * G.f k d} = ∅ := by
        ext t
        simp [hfk]
      rw [hemp, measure_empty]
  -- Outside Bad, t ∈ upperSet G (frontier G β v) implies v ≤ outcomeAt G β (dataset G t)
  have hfront_ge : ∀ t : ℝ × Fin J, t.1 ∈ Set.Icc 0 1 →
      t ∈ upperSet G (frontier G β v) → t ∉ Bad → v ≤ outcomeAt G β (dataset G t) := by
    rintro ⟨μ, j⟩ hμ ⟨_, m, ⟨k, μ₀, hbur, rfl⟩, hsend⟩ hnbad
    have hne : {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ v ≤ uhat G β k x}.Nonempty := by
      by_contra hem
      unfold burden at hbur
      rw [if_neg hem] at hbur
      cases hbur
    have hbd : BddBelow {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ v ≤ uhat G β k x} :=
      ⟨0, fun x hx => hx.1.1⟩
    have hμ₀_def : sInf {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ v ≤ uhat G β k x} = μ₀ := by
      unfold burden at hbur
      rw [if_pos hne, WithTop.coe_eq_coe] at hbur
      exact hbur
    have hμ₀_le_one : μ₀ ≤ 1 := by
      have hμ₀_le : μ₀ ≤ μ := by
        have hsum : ∑ d, μ₀ * G.f k d ≤ ∑ d, μ * G.f j d :=
          Finset.sum_le_sum fun d _ => hsend.2 d
        simpa [← Finset.mul_sum, G.f_sum k, G.f_sum j] using hsum
      exact hμ₀_le.trans hμ.2
    by_cases hμ₁ : μ₀ = 1
    · have h1_mem : (1 : ℝ) ∈ {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ v ≤ uhat G β k x} := by
        obtain ⟨x, hx⟩ := hne
        have h1x : 1 ≤ x := by rw [← hμ₁, ← hμ₀_def]; exact csInf_le hbd hx
        have heqx : x = 1 := le_antisymm hx.1.2 h1x
        exact ⟨⟨zero_le_one, le_rfl⟩, heqx ▸ hx.2⟩
      have hdataset_eq : dataset G (1, k) = fun d => μ₀ * G.f k d := by
        ext d; simp [dataset, hμ₁]
      have hsend1 : CanSend (dataset G (μ, j)) (dataset G (1, k)) := by
        rw [hdataset_eq]; exact hsend
      exact h1_mem.2.trans (outcomeAt_mono_canSend G β hbel (dataset_nonneg G zero_le_one k) hsend1)
    · have hμ₀_lt_one : μ₀ < 1 := lt_of_le_of_ne hμ₀_le_one hμ₁
      have hpos_d : ∀ d : D, 0 < G.f k d → μ₀ * G.f k d < μ * G.f j d := by
        intro d hfk
        refine lt_of_le_of_ne (hsend.2 d) fun heq => hnbad ?_
        refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨d, ?_⟩⟩⟩
        exact ⟨rfl, μ₀, hbur, hfk, heq.symm⟩
      -- Choose ε > 0 small enough so μ₀ + ε ≤ 1 and (μ₀ + ε) * f k d ≤ μ * f j d for all d
      have hex_eps : ∃ ε : ℝ, 0 < ε ∧ μ₀ + ε ≤ 1 ∧
          ∀ d : D, (μ₀ + ε) * G.f k d ≤ μ * G.f j d := by
        let Sdiff : Finset ℝ := (Finset.univ.filter (fun d => 0 < G.f k d)).image
          (fun d => (μ * G.f j d - μ₀ * G.f k d) / G.f k d)
        let Bset : Finset ℝ := insert (1 - μ₀) Sdiff
        have hB_ne : Bset.Nonempty := ⟨1 - μ₀, Finset.mem_insert_self _ _⟩
        have hB_pos : ∀ x ∈ Bset, 0 < x := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · exact sub_pos.mpr hμ₀_lt_one
          · rcases Finset.mem_image.mp hxS with ⟨d, hd, rfl⟩
            have hfk : 0 < G.f k d := (Finset.mem_filter.mp hd).2
            exact div_pos (sub_pos.mpr (hpos_d d hfk)) hfk
        let ε := Bset.min' hB_ne
        have hε_pos : 0 < ε := hB_pos ε (Finset.min'_mem Bset hB_ne)
        have hε1 : μ₀ + ε ≤ 1 := by
          have := Finset.min'_le Bset (1 - μ₀) (Finset.mem_insert_self _ _)
          linarith
        refine ⟨ε, hε_pos, hε1, fun d => ?_⟩
        by_cases hfk : 0 < G.f k d
        · have hmem : (μ * G.f j d - μ₀ * G.f k d) / G.f k d ∈ Sdiff :=
            Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hfk⟩, rfl⟩
          have hle := Finset.min'_le Bset _ (Finset.mem_insert_of_mem hmem)
          have hle' : ε * G.f k d ≤ μ * G.f j d - μ₀ * G.f k d := (le_div_iff₀ hfk).mp hle
          linarith
        · have hfk0 : G.f k d = 0 := le_antisymm (not_lt.mp hfk) (G.f_nonneg k d)
          rw [hfk0, mul_zero]
          exact mul_nonneg hμ.1 (G.f_nonneg j d)
      obtain ⟨ε, hε_pos, hε1, hε_d⟩ := hex_eps
      have hlt_sInf : sInf {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ v ≤ uhat G β k x} < μ₀ + ε := by
        rw [hμ₀_def]; linarith
      obtain ⟨x, hx, hx_lt⟩ := (csInf_lt_iff hbd hne).mp hlt_sInf
      have hsendx : CanSend (dataset G (μ, j)) (dataset G (x, k)) := by
        refine ⟨dataset_nonneg G hx.1.1 k, fun d => ?_⟩
        calc x * G.f k d ≤ (μ₀ + ε) * G.f k d := mul_le_mul_of_nonneg_right hx_lt.le (G.f_nonneg k d)
          _ ≤ μ * G.f j d := hε_d d
      exact hx.2.trans (outcomeAt_mono_canSend G β hbel (dataset_nonneg G hx.1.1 k) hsendx)
  -- For typeLaw-a.e. t, t ∉ T → σ t Mge = 0
  have hae_outside : ∀ᵐ t ∂(typeLaw G), t ∉ T → σ t Mge = 0 := by
    have hae_nbad : ∀ᵐ t ∂(typeLaw G), t ∉ Bad := ae_iff.mpr (by simpa using hBad_null)
    filter_upwards [typeLaw_ae_Icc G, hae_nbad] with t ht_Icc ht_nbad ht_nT
    by_contra hne0
    have hnull_opt := hopt t ht_Icc
    have hnonempty : (Mge ∩ {m | CanSend (dataset G t) m ∧
        ∀ m', CanSend (dataset G t) m' → postMean G β m' ≤ postMean G β m}).Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty] at hem
      have hsub : Mge ⊆ {m | ¬ (CanSend (dataset G t) m ∧
          ∀ m', CanSend (dataset G t) m' → postMean G β m' ≤ postMean G β m)} := by
        intro m hm hopt_m
        exact Set.notMem_empty m (hem ▸ ⟨hm, hopt_m⟩)
      exact hne0 (measure_mono_null hsub hnull_opt)
    obtain ⟨m, hm_Mge, hm_send, hm_opt⟩ := hnonempty
    obtain ⟨t₀, ht₀, rfl⟩ := (hMge_eq m).mp hm_Mge
    have ht_in_M : t ∈ upperSet G M := by
      obtain ⟨_, m₀, hm₀, hsend₀⟩ := ht₀.1.1
      exact ⟨ht_Icc, m₀, hm₀, canSend_trans hm_send hsend₀⟩
    have ht_in_fr : t ∈ upperSet G (frontier G β v) := by
      by_contra hnfr
      exact ht_nT ⟨ht_in_M, hnfr⟩
    have hv_le : v ≤ outcomeAt G β (dataset G t) := hfront_ge t ht_Icc ht_in_fr ht_nbad
    have hout_eq : outcomeAt G β (dataset G t) = postMean G β (dataset G t₀) := by
      apply le_antisymm
      · refine csSup_le ⟨_, 0, ⟨le_rfl, dataset_nonneg G ht_Icc.1 t.2⟩, rfl⟩ ?_
        rintro _ ⟨m', hm', rfl⟩
        exact hm_opt m' hm'
      · exact postMean_le_outcomeAt G β hbel hm_send
    have hlt_v : postMean G β (dataset G t₀) < v := hpm_Mge (dataset G t₀) ((hMge_eq _).mpr ⟨t₀, ht₀, rfl⟩)
    linarith
  -- Compute Bayes consistency integrals on Mge
  let mMass : Fin J → ℝ := fun j => (∫⁻ m in Mge, ENNReal.ofReal (β m j) ∂(msgLaw G σ)).toReal
  let qMass : Fin J → ℝ := fun j => (typeLaw G (T ∩ {t : ℝ × Fin J | t.2 = j})).toReal
  have hm_eq_int : ∀ j : Fin J,
      ∫⁻ m in Mge, ENNReal.ofReal (β m j) ∂(msgLaw G σ) =
        ∫⁻ t in (T ∩ {t : ℝ × Fin J | t.2 = j}), σ t Mge ∂(typeLaw G) := by
    intro j
    rw [← hbc j Mge hMge_meas, jointLaw_slice G σ j hMge_meas]
    have hsj : MeasurableSet {t : ℝ × Fin J | t.2 = j} := measurableSet_eq.preimage measurable_snd
    have hTj : MeasurableSet (T ∩ {t : ℝ × Fin J | t.2 = j}) := hT_meas.inter hsj
    rw [← lintegral_indicator hsj, ← lintegral_indicator hTj]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_outside] with t ht_out
    by_cases ht2 : t.2 = j
    · by_cases htT : t ∈ T
      · simp [Set.indicator_apply, ht2, htT]
      · simp [Set.indicator_apply, ht2, htT, ht_out htT]
    · simp [Set.indicator_apply, ht2]
  have hm_le_q : ∀ j : Fin J, mMass j ≤ qMass j := by
    intro j
    refine ENNReal.toReal_mono (measure_lt_top (typeLaw G) _).ne ?_
    rw [hm_eq_int j]
    calc ∫⁻ t in (T ∩ {t : ℝ × Fin J | t.2 = j}), σ t Mge ∂(typeLaw G)
        ≤ ∫⁻ _ in (T ∩ {t : ℝ × Fin J | t.2 = j}), 1 ∂(typeLaw G) := by
          refine setLIntegral_mono' (hT_meas.inter (measurableSet_eq.preimage measurable_snd)) ?_
          intro t _; exact (measure_mono (Set.subset_univ Mge)).trans (measure_univ).le
      _ = typeLaw G (T ∩ {t : ℝ × Fin J | t.2 = j}) := setLIntegral_one _
  have hm_eq_q_ge : ∀ j : Fin J, v ≤ G.θ j → mMass j = qMass j := by
    intro j hj
    dsimp only [mMass, qMass]
    congr 1
    rw [hm_eq_int j]
    have hTj : MeasurableSet (T ∩ {t : ℝ × Fin J | t.2 = j}) :=
      hT_meas.inter (measurableSet_eq.preimage measurable_snd)
    have hcongr : Set.EqOn (fun t : ℝ × Fin J => σ t Mge) (fun _ => 1)
        (T ∩ {t : ℝ × Fin J | t.2 = j}) := by
      intro t ⟨htT, ht2⟩
      exact hσ_Tge t ⟨htT, by show v ≤ G.θ t.2; rw [ht2]; exact hj⟩
    rw [setLIntegral_congr_fun hTj hcongr, setLIntegral_one]
  -- Partition Fin J into Jlt (θ j < v) and Jge (v ≤ θ j)
  let Jlt := Finset.univ.filter (fun j : Fin J => G.θ j < v)
  let Jge := Finset.univ.filter (fun j : Fin J => v ≤ G.θ j)
  have hsum_q : ∑ j : Fin J, qMass j = (typeLaw G T).toReal := by
    rw [← typeLaw_measure_sum_slices G hT_meas, ENNReal.toReal_sum]
    intro j _; exact (measure_lt_top (typeLaw G) _).ne
  have hkey_ineq : ∑ j ∈ Jge, (G.θ j - v) * qMass j < ∑ j ∈ Jlt, (v - G.θ j) * qMass j := by
    by_cases hMpos : 0 < msgLaw G σ Mge
    · -- Case 0 < msgLaw G σ Mge: use 0 < ∫⁻ in Mge, ofReal (v - postMean)
      have hdiff_id : ∀ m : D → ℝ,
          ∑ j ∈ Jlt, (v - G.θ j) * β m j =
            (v - postMean G β m) + ∑ j ∈ Jge, (G.θ j - v) * β m j := by
        intro m
        have hpart : ∑ j : Fin J, (v - G.θ j) * β m j =
            (∑ j ∈ Jlt, (v - G.θ j) * β m j) + ∑ j ∈ Jge, (v - G.θ j) * β m j := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin J => G.θ j < v)]
          congr 2; ext j; simp [Jge]
        have htot : ∑ j : Fin J, (v - G.θ j) * β m j = v - postMean G β m := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, (hbel m).2, mul_one]
          rw [postMean]
          congr 1; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
        have hneg : ∑ j ∈ Jge, (G.θ j - v) * β m j = - ∑ j ∈ Jge, (v - G.θ j) * β m j := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        linarith
      have hL_eq : (∫⁻ m in Mge, ENNReal.ofReal (∑ j ∈ Jlt, (v - G.θ j) * β m j) ∂(msgLaw G σ)).toReal =
          ∑ j ∈ Jlt, (v - G.θ j) * mMass j := by
        have h1 : ∀ m, ENNReal.ofReal (∑ j ∈ Jlt, (v - G.θ j) * β m j) =
            ∑ j ∈ Jlt, ENNReal.ofReal ((v - G.θ j) * β m j) := fun m =>
          ENNReal.ofReal_sum_of_nonneg fun j hj =>
            mul_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hj).2.le) ((hbel m).1 j)
        simp_rw [h1]
        rw [lintegral_finsetSum (s := Jlt) (f := fun j m => ENNReal.ofReal ((v - G.θ j) * β m j))
          fun j _ => ENNReal.measurable_ofReal.comp ((hmeasβ j).const_mul (v - G.θ j))]
        have hfin_lt : ∀ j ∈ Jlt,
            (∫⁻ m in Mge, ENNReal.ofReal ((v - G.θ j) * β m j) ∂(msgLaw G σ)) ≠ ⊤ := by
          intro j hj
          have hle : ∫⁻ m in Mge, ENNReal.ofReal ((v - G.θ j) * β m j) ∂(msgLaw G σ) ≤
              ENNReal.ofReal (v - G.θ j) * msgLaw G σ Mge := by
            rw [← setLIntegral_const]
            refine setLIntegral_mono' hMge_meas fun m _ => ENNReal.ofReal_le_ofReal ?_
            refine mul_le_of_le_one_right (sub_nonneg.mpr (Finset.mem_filter.mp hj).2.le) ?_
            calc β m j ≤ ∑ i, β m i := Finset.single_le_sum (fun i _ => (hbel m).1 i) (Finset.mem_univ j)
              _ = 1 := (hbel m).2
          exact (lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (msgLaw G σ) Mge))).ne
        rw [ENNReal.toReal_sum hfin_lt]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_pos : 0 ≤ v - G.θ j := sub_nonneg.mpr (Finset.mem_filter.mp hj).2.le
        have hcongr : ∀ m, ENNReal.ofReal ((v - G.θ j) * β m j) =
            ENNReal.ofReal (v - G.θ j) * ENNReal.ofReal (β m j) := fun m =>
          ENNReal.ofReal_mul hj_pos
        simp_rw [hcongr]
        rw [lintegral_const_mul (ENNReal.ofReal (v - G.θ j)) (f := fun m => ENNReal.ofReal (β m j))
            (ENNReal.measurable_ofReal.comp (hmeasβ j)),
          ENNReal.toReal_mul, ENNReal.toReal_ofReal hj_pos]
      have hR_eq : (∫⁻ m in Mge, ENNReal.ofReal (∑ j ∈ Jge, (G.θ j - v) * β m j) ∂(msgLaw G σ)).toReal =
          ∑ j ∈ Jge, (G.θ j - v) * mMass j := by
        have h1 : ∀ m, ENNReal.ofReal (∑ j ∈ Jge, (G.θ j - v) * β m j) =
            ∑ j ∈ Jge, ENNReal.ofReal ((G.θ j - v) * β m j) := fun m =>
          ENNReal.ofReal_sum_of_nonneg fun j hj =>
            mul_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hj).2) ((hbel m).1 j)
        simp_rw [h1]
        rw [lintegral_finsetSum (s := Jge) (f := fun j m => ENNReal.ofReal ((G.θ j - v) * β m j))
          fun j _ => ENNReal.measurable_ofReal.comp ((hmeasβ j).const_mul (G.θ j - v))]
        have hfin_ge : ∀ j ∈ Jge,
            (∫⁻ m in Mge, ENNReal.ofReal ((G.θ j - v) * β m j) ∂(msgLaw G σ)) ≠ ⊤ := by
          intro j hj
          have hle : ∫⁻ m in Mge, ENNReal.ofReal ((G.θ j - v) * β m j) ∂(msgLaw G σ) ≤
              ENNReal.ofReal (G.θ j - v) * msgLaw G σ Mge := by
            rw [← setLIntegral_const]
            refine setLIntegral_mono' hMge_meas fun m _ => ENNReal.ofReal_le_ofReal ?_
            refine mul_le_of_le_one_right (sub_nonneg.mpr (Finset.mem_filter.mp hj).2) ?_
            calc β m j ≤ ∑ i, β m i := Finset.single_le_sum (fun i _ => (hbel m).1 i) (Finset.mem_univ j)
              _ = 1 := (hbel m).2
          exact (lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (msgLaw G σ) Mge))).ne
        rw [ENNReal.toReal_sum hfin_ge]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_pos : 0 ≤ G.θ j - v := sub_nonneg.mpr (Finset.mem_filter.mp hj).2
        have hcongr : ∀ m, ENNReal.ofReal ((G.θ j - v) * β m j) =
            ENNReal.ofReal (G.θ j - v) * ENNReal.ofReal (β m j) := fun m =>
          ENNReal.ofReal_mul hj_pos
        simp_rw [hcongr]
        rw [lintegral_const_mul (ENNReal.ofReal (G.θ j - v)) (f := fun m => ENNReal.ofReal (β m j))
            (ENNReal.measurable_ofReal.comp (hmeasβ j)),
          ENNReal.toReal_mul, ENNReal.toReal_ofReal hj_pos]
      have hmeas_pm : Measurable (postMean G β) :=
        Finset.measurable_sum _ fun j _ => (hmeasβ j).mul_const (G.θ j)
      have hsplit : ∫⁻ m in Mge, ENNReal.ofReal (∑ j ∈ Jlt, (v - G.θ j) * β m j) ∂(msgLaw G σ) =
          (∫⁻ m in Mge, ENNReal.ofReal (v - postMean G β m) ∂(msgLaw G σ)) +
          ∫⁻ m in Mge, ENNReal.ofReal (∑ j ∈ Jge, (G.θ j - v) * β m j) ∂(msgLaw G σ) := by
        have hcongr : Set.EqOn
            (fun m => ENNReal.ofReal (∑ j ∈ Jlt, (v - G.θ j) * β m j))
            (fun m => ENNReal.ofReal (v - postMean G β m) +
              ENNReal.ofReal (∑ j ∈ Jge, (G.θ j - v) * β m j)) Mge := by
          intro m hm
          dsimp only
          rw [hdiff_id m, ENNReal.ofReal_add (sub_nonneg.mpr (hpm_Mge m hm).le)
            (Finset.sum_nonneg fun j hj =>
              mul_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hj).2) ((hbel m).1 j))]
        have hadd : ∫⁻ m in Mge, (ENNReal.ofReal (v - postMean G β m) +
            ENNReal.ofReal (∑ j ∈ Jge, (G.θ j - v) * β m j)) ∂(msgLaw G σ) =
            (∫⁻ m in Mge, ENNReal.ofReal (v - postMean G β m) ∂(msgLaw G σ)) +
            ∫⁻ m in Mge, ENNReal.ofReal (∑ j ∈ Jge, (G.θ j - v) * β m j) ∂(msgLaw G σ) :=
          lintegral_add_left (ENNReal.measurable_ofReal.comp (measurable_const.sub hmeas_pm)) _
        rw [setLIntegral_congr_fun hMge_meas hcongr, hadd]
      have hfin_pm : ∫⁻ m in Mge, ENNReal.ofReal (v - postMean G β m) ∂(msgLaw G σ) ≠ ⊤ := by
        have hC : ∃ C : ℝ, ∀ m, v - postMean G β m ≤ C := by
          refine ⟨v + ∑ j : Fin J, |G.θ j|, fun m => ?_⟩
          have : - postMean G β m ≤ ∑ j : Fin J, |G.θ j| := by
            rw [postMean, ← Finset.sum_neg_distrib]
            calc ∑ j, -(β m j * G.θ j) ≤ ∑ j, |-(β m j * G.θ j)| := Finset.sum_le_sum fun j _ => le_abs_self _
              _ = ∑ j, β m j * |G.θ j| := Finset.sum_congr rfl fun j _ => by
                  rw [abs_neg, abs_mul, abs_of_nonneg ((hbel m).1 j)]
              _ ≤ ∑ j, 1 * |G.θ j| := Finset.sum_le_sum fun j _ =>
                  mul_le_mul_of_nonneg_right
                    ((Finset.single_le_sum (fun i _ => (hbel m).1 i) (Finset.mem_univ j)).trans (hbel m).2.le)
                    (abs_nonneg _)
              _ = ∑ j, |G.θ j| := by simp
          linarith
        obtain ⟨C, hC⟩ := hC
        have hle : ∫⁻ m in Mge, ENNReal.ofReal (v - postMean G β m) ∂(msgLaw G σ) ≤
            ENNReal.ofReal C * msgLaw G σ Mge := by
          rw [← setLIntegral_const]
          exact setLIntegral_mono' hMge_meas fun m _ => ENNReal.ofReal_le_ofReal (hC m)
        exact (lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (msgLaw G σ) Mge))).ne
      have hfin_ge_tot : ∫⁻ m in Mge, ENNReal.ofReal (∑ j ∈ Jge, (G.θ j - v) * β m j) ∂(msgLaw G σ) ≠ ⊤ := by
        have h1 : ∀ m, ENNReal.ofReal (∑ j ∈ Jge, (G.θ j - v) * β m j) =
            ∑ j ∈ Jge, ENNReal.ofReal ((G.θ j - v) * β m j) := fun m =>
          ENNReal.ofReal_sum_of_nonneg fun j hj =>
            mul_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hj).2) ((hbel m).1 j)
        simp_rw [h1]
        rw [lintegral_finsetSum (s := Jge) (f := fun j m => ENNReal.ofReal ((G.θ j - v) * β m j))
          fun j _ => ENNReal.measurable_ofReal.comp ((hmeasβ j).const_mul (G.θ j - v))]
        refine (ENNReal.sum_lt_top.mpr fun j hj => ?_).ne
        have hle : ∫⁻ m in Mge, ENNReal.ofReal ((G.θ j - v) * β m j) ∂(msgLaw G σ) ≤
            ENNReal.ofReal (G.θ j - v) * msgLaw G σ Mge := by
          rw [← setLIntegral_const]
          refine setLIntegral_mono' hMge_meas fun m _ => ENNReal.ofReal_le_ofReal ?_
          refine mul_le_of_le_one_right (sub_nonneg.mpr (Finset.mem_filter.mp hj).2) ?_
          calc β m j ≤ ∑ i, β m i := Finset.single_le_sum (fun i _ => (hbel m).1 i) (Finset.mem_univ j)
            _ = 1 := (hbel m).2
        exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (msgLaw G σ) Mge))
      have hpm_int_pos : 0 < (∫⁻ m in Mge, ENNReal.ofReal (v - postMean G β m) ∂(msgLaw G σ)).toReal := by
        refine ENNReal.toReal_pos ?_ hfin_pm
        intro hzero
        have hae0 : ∀ᵐ m ∂((msgLaw G σ).restrict Mge), ENNReal.ofReal (v - postMean G β m) = 0 :=
          (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp (measurable_const.sub hmeas_pm))).mp hzero
        have hnull_Mge : msgLaw G σ Mge = 0 := by
          have hae_mem : ∀ᵐ m ∂((msgLaw G σ).restrict Mge), m ∈ Mge := ae_restrict_mem hMge_meas
          have hae_false : ∀ᵐ m ∂((msgLaw G σ).restrict Mge), False := by
            filter_upwards [hae0, hae_mem] with m hm0 hmM
            have hpos_m : 0 < v - postMean G β m := sub_pos.mpr (hpm_Mge m hmM)
            exact (ENNReal.ofReal_pos.mpr hpos_m).ne' hm0
          simpa [Measure.restrict_apply MeasurableSet.univ] using ae_iff.mp hae_false
        exact hMpos.ne' hnull_Mge
      have hreal_split : ∑ j ∈ Jlt, (v - G.θ j) * mMass j =
          (∫⁻ m in Mge, ENNReal.ofReal (v - postMean G β m) ∂(msgLaw G σ)).toReal +
          ∑ j ∈ Jge, (G.θ j - v) * mMass j := by
        rw [← hL_eq, ← hR_eq, hsplit, ENNReal.toReal_add hfin_pm hfin_ge_tot]
      have hlt_m : ∑ j ∈ Jge, (G.θ j - v) * mMass j < ∑ j ∈ Jlt, (v - G.θ j) * mMass j := by
        linarith
      have hge_eq : ∑ j ∈ Jge, (G.θ j - v) * qMass j = ∑ j ∈ Jge, (G.θ j - v) * mMass j :=
        Finset.sum_congr rfl fun j hj => by rw [hm_eq_q_ge j (Finset.mem_filter.mp hj).2]
      have hlt_le : ∑ j ∈ Jlt, (v - G.θ j) * mMass j ≤ ∑ j ∈ Jlt, (v - G.θ j) * qMass j :=
        Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left (hm_le_q j) (sub_nonneg.mpr (Finset.mem_filter.mp hj).2.le)
      linarith
    · -- Case msgLaw G σ Mge = 0: qMass = 0 on Jge, while ∑ Jlt qMass > 0
      have hM0 : msgLaw G σ Mge = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hMpos)
      have hm0 : ∀ j : Fin J, mMass j = 0 := by
        intro j
        have hnull : ∫⁻ m in Mge, ENNReal.ofReal (β m j) ∂(msgLaw G σ) = 0 := by
          have : (msgLaw G σ).restrict Mge = 0 := Measure.restrict_eq_zero.mpr hM0
          rw [this, lintegral_zero_measure]
        simp [mMass, hnull]
      have hq_ge0 : ∀ j ∈ Jge, qMass j = 0 := by
        intro j hj
        rw [← hm_eq_q_ge j (Finset.mem_filter.mp hj).2, hm0 j]
      have hge_sum0 : ∑ j ∈ Jge, (G.θ j - v) * qMass j = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hq_ge0 j hj, mul_zero]
      have hlt_sum_pos : 0 < ∑ j ∈ Jlt, (v - G.θ j) * qMass j := by
        have hT_real_pos : 0 < (typeLaw G T).toReal :=
          ENNReal.toReal_pos hpos.ne' (measure_lt_top (typeLaw G) T).ne
        have hpart_q : (∑ j ∈ Jlt, qMass j) + (∑ j ∈ Jge, qMass j) = (typeLaw G T).toReal := by
          rw [← hsum_q, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin J => G.θ j < v)]
          congr 2; ext j; simp [Jge]
        have hlt_q_pos : 0 < ∑ j ∈ Jlt, qMass j := by
          have : ∑ j ∈ Jge, qMass j = 0 := Finset.sum_eq_zero hq_ge0
          linarith
        have hex_j : ∃ j₀ ∈ Jlt, 0 < qMass j₀ := by
          by_contra hnone
          push Not at hnone
          have hle : ∑ j ∈ Jlt, qMass j ≤ 0 := Finset.sum_nonpos hnone
          linarith
        obtain ⟨j₀, hj₀, hj₀_pos⟩ := hex_j
        refine lt_of_lt_of_le (mul_pos (sub_pos.mpr (Finset.mem_filter.mp hj₀).2) hj₀_pos) ?_
        exact Finset.single_le_sum (fun j hj => mul_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hj).2.le)
          (ENNReal.toReal_nonneg : 0 ≤ qMass j)) hj₀
      linarith
  -- Finish: poolValue G T < v
  have hT_real_pos : 0 < (typeLaw G T).toReal :=
    ENNReal.toReal_pos hpos.ne' (measure_lt_top (typeLaw G) T).ne
  have hpart_diff : ∑ j : Fin J, (G.θ j - v) * qMass j =
      (∑ j ∈ Jge, (G.θ j - v) * qMass j) - ∑ j ∈ Jlt, (v - G.θ j) * qMass j := by
    have hsplit : ∑ j : Fin J, (G.θ j - v) * qMass j =
        (∑ j ∈ Jlt, (G.θ j - v) * qMass j) + ∑ j ∈ Jge, (G.θ j - v) * qMass j := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin J => G.θ j < v)]
      congr 2; ext j; simp [Jge]
    have hneg : ∑ j ∈ Jlt, (G.θ j - v) * qMass j = - ∑ j ∈ Jlt, (v - G.θ j) * qMass j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hsum_neg : ∑ j : Fin J, (G.θ j - v) * qMass j < 0 := by linarith
  have hsum_lt : ∑ j : Fin J, G.θ j * qMass j < v * (typeLaw G T).toReal := by
    have hexpand : ∑ j : Fin J, (G.θ j - v) * qMass j =
        (∑ j : Fin J, G.θ j * qMass j) - v * (typeLaw G T).toReal := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_q]
    linarith
  rw [poolValue]
  exact (div_lt_iff₀ hT_real_pos).mpr hsum_lt

