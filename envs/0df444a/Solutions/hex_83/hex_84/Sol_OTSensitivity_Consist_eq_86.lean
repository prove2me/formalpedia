-- Prove2me | solution 1 for OTSensitivity.Consist.eq_86
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:04:50.387216+00:00
-- url     : https://prove2.me/submissions/f0468df8-26b8-45bd-abd2-c1a3884fb7ad

import Mathlib
import Definitions.hex_75.hex_a7.Def_RWPI_SqrtLasso_transportCost
import Definitions.hex_37.hex_34.Def_OTSensitivity_Consist_Setting
import Definitions.hex_c6.hex_3a.Def_OTSensitivity_Consist_Estimation
import Theorems.hex_e3.hex_79.Thm_OTSensitivity_Consist_cell_convergence
import Theorems.hex_57.hex_5b.Thm_OTSensitivity_Consist_transportCost_le_liminf
import Theorems.hex_ac.hex_cf.Thm_OTSensitivity_Consist_transportCost_limsup_le

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace OTSCW

/-- If `xₙ + yₙ → x + y < ∞` and `x ≤ liminf xₙ`, `y ≤ liminf yₙ`, then `xₙ → x`. -/
lemma split_tendsto {x y : ℝ≥0∞} {xs ys : ℕ → ℝ≥0∞}
    (hsum : Tendsto (fun n => xs n + ys n) atTop (𝓝 (x + y))) (hy : y ≠ ⊤)
    (hx : x ≤ liminf xs atTop) (hy' : y ≤ liminf ys atTop) : Tendsto xs atTop (𝓝 x) := by
  rw [tendsto_order]
  refine ⟨fun b hb => eventually_lt_of_lt_liminf (hb.trans_le hx), fun b hb => ?_⟩
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 hb
  have hx_top : x ≠ ⊤ := ne_top_of_lt hb
  set ε : ℝ≥0∞ := ((r / 2 : ℝ≥0) : ℝ≥0∞)
  have hε0 : ε ≠ 0 := by simp [ε]; exact hr0.ne'
  have hεtop : ε ≠ ⊤ := ENNReal.coe_ne_top
  have h2ε : ε + ε = (r : ℝ≥0∞) := by
    simp only [ε, ← ENNReal.coe_add, add_halves]
  have hev1 : ∀ᶠ n in atTop, y - ε ≤ ys n := by
    by_cases hy0 : y = 0
    · exact Eventually.of_forall fun n => by simp [hy0]
    · exact (eventually_lt_of_lt_liminf ((ENNReal.sub_lt_self hy hy0 hε0).trans_le hy')).mono
        fun n hn => hn.le
  have hxy : x + y ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hx_top, hy⟩
  have hev2 : ∀ᶠ n in atTop, xs n + ys n < x + y + ε :=
    (tendsto_order.1 hsum).2 _ (ENNReal.lt_add_right hxy hε0)
  filter_upwards [hev1, hev2] with n h1 h2
  have hyε : y - ε ≠ ⊤ := ne_top_of_le_ne_top hy tsub_le_self
  have h3 : xs n + (y - ε) < (x + ε + ε) + (y - ε) := by
    calc xs n + (y - ε) ≤ xs n + ys n := add_le_add_right h1 _
      _ < x + y + ε := h2
      _ ≤ x + ((y - ε) + ε) + ε := by gcongr; exact le_tsub_add
      _ = (x + ε + ε) + (y - ε) := by ring
  have h4 := (ENNReal.add_lt_add_iff_right hyε).1 h3
  calc xs n < x + ε + ε := h4
    _ = x + r := by rw [add_assoc, h2ε]
    _ < b := hr

/-- Portmanteau-type lower bound for functions whose strict superlevel sets are open. -/
lemma lintegral_ofReal_le_liminf {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    {μ : Measure Ω} {μs : ℕ → Measure Ω} {f : Ω → ℝ} (f_meas : Measurable f) (f_nn : 0 ≤ f)
    (f_open : ∀ t : ℝ, 0 < t → IsOpen {a | t < f a})
    (h_opens : ∀ G, IsOpen G → μ G ≤ atTop.liminf (fun i ↦ μs i G)) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ atTop.liminf (fun i ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂(μs i)) := by
  simp_rw [lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall f_nn) f_meas.aemeasurable]
  calc ∫⁻ (t : ℝ) in Set.Ioi 0, μ {a | t < f a}
      ≤ ∫⁻ (t : ℝ) in Set.Ioi 0, atTop.liminf (fun i ↦ (μs i) {a | t < f a}) :=
        setLIntegral_mono' measurableSet_Ioi (fun t ht => h_opens _ (f_open t ht))
    _ ≤ atTop.liminf (fun i ↦ ∫⁻ (t : ℝ) in Set.Ioi 0, (μs i) {a | t < f a}) :=
        lintegral_liminf_le (fun n ↦ Antitone.measurable (fun s t hst ↦
            measure_mono (fun ω hω ↦ lt_of_le_of_lt hst hω)))

/-- Lower semicontinuity of `∫⁻ g` along weakly converging measures, for `g ≥ 0` lower
semicontinuous with values in `ℝ≥0∞`. -/
lemma lintegral_le_liminf_of_lsc {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω]
    {μ : Measure Ω} {μs : ℕ → Measure Ω} {g : Ω → ℝ≥0∞} (hg : LowerSemicontinuous g)
    (h_opens : ∀ G, IsOpen G → μ G ≤ atTop.liminf (fun i ↦ μs i G)) :
    ∫⁻ x, g x ∂μ ≤ atTop.liminf (fun i ↦ ∫⁻ x, g x ∂(μs i)) := by
  have hgm : Measurable g := hg.measurable
  have hpt : ∀ x, g x = ⨆ n : ℕ, ENNReal.ofReal (min (g x) n).toReal := by
    intro x
    simp_rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _)
      (min_le_right _ _))]
    rw [← inf_iSup_eq]
    simp [ENNReal.iSup_natCast]
  have hmono : Monotone fun (n : ℕ) (x : Ω) => ENNReal.ofReal (min (g x) n).toReal := by
    intro m n hmn x
    simp only
    rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (min_le_right _ _)),
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (min_le_right _ _))]
    exact min_le_min le_rfl (by exact_mod_cast hmn)
  have hmeas : ∀ n : ℕ, Measurable fun x => (min (g x) n).toReal :=
    fun n => (hgm.min measurable_const).ennreal_toReal
  conv_lhs => rw [show (fun x => g x) = fun x => ⨆ n : ℕ, ENNReal.ofReal (min (g x) n).toReal from
    funext hpt]
  rw [lintegral_iSup (fun n => (hmeas n).ennreal_ofReal) hmono]
  refine iSup_le fun n => ?_
  have hopen : ∀ t : ℝ, 0 < t → IsOpen {a | t < (min (g a) n).toReal} := by
    intro t ht
    by_cases htn : t < n
    · have : {a | t < (min (g a) n).toReal} = {a | ENNReal.ofReal t < g a} := by
        ext a
        simp only [Set.mem_ofPred_eq]
        have hne : min (g a) n ≠ ⊤ :=
          ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (min_le_right _ _)
        rw [← ENNReal.ofReal_lt_iff_lt_toReal ht.le hne, lt_min_iff]
        constructor
        · exact fun h => h.1
        · intro h
          refine ⟨h, ?_⟩
          rw [ENNReal.ofReal_lt_iff_lt_toReal ht.le (ENNReal.natCast_ne_top _)]
          simpa using htn
      rw [this]
      exact hg.isOpen_preimage _
    · have : {a | t < (min (g a) n).toReal} = ∅ := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        push Not at htn
        refine le_trans ?_ htn
        have := ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (min_le_right (g a) n)
        simpa using this
      rw [this]; exact isOpen_empty
  calc ∫⁻ x, ENNReal.ofReal (min (g x) n).toReal ∂μ
      ≤ atTop.liminf (fun i ↦ ∫⁻ x, ENNReal.ofReal (min (g x) n).toReal ∂(μs i)) :=
        lintegral_ofReal_le_liminf (hmeas n) (fun x => ENNReal.toReal_nonneg) hopen h_opens
    _ ≤ atTop.liminf (fun i ↦ ∫⁻ x, g x ∂(μs i)) := by
        refine liminf_le_liminf (Eventually.of_forall fun i => lintegral_mono fun x => ?_)
        rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _)
          (min_le_right _ _))]
        exact min_le_left _ _

/-- A continuous function times the indicator of an open set is lower semicontinuous. -/
lemma lsc_indicator {Ω : Type*} [TopologicalSpace Ω] {g : Ω → ℝ≥0∞} (hg : Continuous g)
    {U : Set Ω} (hU : IsOpen U) : LowerSemicontinuous (U.indicator g) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  have : U.indicator g ⁻¹' Set.Ioi y = U ∩ g ⁻¹' Set.Ioi y := by
    ext x
    by_cases hx : x ∈ U
    · simp [hx]
    · simp [hx]
  rw [this]
  exact hU.inter (isOpen_Ioi.preimage hg)

/-- Weak convergence of probability measures gives the open-set portmanteau condition. -/
lemma h_opens_of_tendsto {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]
    {μ : ProbabilityMeasure Ω} {μs : ℕ → ProbabilityMeasure Ω} (h : Tendsto μs atTop (𝓝 μ)) :
    ∀ G, IsOpen G → (μ : Measure Ω) G ≤ atTop.liminf (fun i ↦ (μs i : Measure Ω) G) :=
  fun _ hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hG

/-- Lower bound for integrals over a set with null frontier. -/
lemma setLIntegral_le_liminf_of_null_frontier {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω]
    {μ : Measure Ω} {μs : ℕ → Measure Ω} {g : Ω → ℝ≥0∞} (hg : Continuous g)
    (h_opens : ∀ G, IsOpen G → μ G ≤ atTop.liminf (fun i ↦ μs i G))
    {S : Set Ω} (hfr : μ (frontier S) = 0) :
    ∫⁻ x in S, g x ∂μ ≤ atTop.liminf (fun i ↦ ∫⁻ x in S, g x ∂(μs i)) := by
  have h1 : ∫⁻ x in S, g x ∂μ = ∫⁻ x, (interior S).indicator g x ∂μ := by
    rw [lintegral_indicator isOpen_interior.measurableSet,
      setLIntegral_congr (interior_ae_eq_of_null_frontier hfr).symm]
  rw [h1]
  refine (lintegral_le_liminf_of_lsc (lsc_indicator hg isOpen_interior) h_opens).trans ?_
  refine liminf_le_liminf (Eventually.of_forall fun i => ?_)
  rw [lintegral_indicator isOpen_interior.measurableSet]
  exact lintegral_mono_set interior_subset

/-- If `∫ g dμₙ → ∫ g dμ < ∞` for a continuous `g ≥ 0` and the portmanteau open-set condition
holds, then `∫_S g dμₙ → ∫_S g dμ` for every measurable `S` with `μ`-null frontier. -/
lemma tendsto_setLIntegral_of_null_frontier {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω]
    {μ : Measure Ω} {μs : ℕ → Measure Ω} {g : Ω → ℝ≥0∞} (hg : Continuous g)
    (h_opens : ∀ G, IsOpen G → μ G ≤ atTop.liminf (fun i ↦ μs i G))
    (hconv : Tendsto (fun i => ∫⁻ x, g x ∂(μs i)) atTop (𝓝 (∫⁻ x, g x ∂μ)))
    (hfin : ∫⁻ x, g x ∂μ ≠ ⊤)
    {S : Set Ω} (hS : MeasurableSet S) (hfr : μ (frontier S) = 0) :
    Tendsto (fun i => ∫⁻ x in S, g x ∂(μs i)) atTop (𝓝 (∫⁻ x in S, g x ∂μ)) := by
  have hsplit : ∀ ν : Measure Ω, ∫⁻ x in S, g x ∂ν + ∫⁻ x in Sᶜ, g x ∂ν = ∫⁻ x, g x ∂ν :=
    fun ν => lintegral_add_compl _ hS
  refine split_tendsto (y := ∫⁻ x in Sᶜ, g x ∂μ) (ys := fun i => ∫⁻ x in Sᶜ, g x ∂(μs i)) ?_ ?_
    (setLIntegral_le_liminf_of_null_frontier hg h_opens hfr)
    (setLIntegral_le_liminf_of_null_frontier hg h_opens (by rwa [frontier_compl]))
  · simp_rw [hsplit]; exact hconv
  · exact ne_top_of_le_ne_top hfin (setLIntegral_le_lintegral _ _)

end OTSCW


open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace OTSCC

/-- The cost of any coupling bounds the transport cost. -/
lemma transportCost_le_of_coupling {𝒴 : Type*} [MeasurableSpace 𝒴] (k : 𝒴 → 𝒴 → ℝ≥0∞)
    (α β : Measure 𝒴) (γ : Measure (𝒴 × 𝒴)) [IsProbabilityMeasure γ]
    (h1 : γ.map Prod.fst = α) (h2 : γ.map Prod.snd = β) :
    RWPI.SqrtLasso.transportCost k α β ≤ ∫⁻ w, k w.1 w.2 ∂γ := by
  unfold RWPI.SqrtLasso.transportCost
  exact iInf₂_le γ ⟨inferInstance, h1, h2⟩

/-- Product-coupling bound: `K(α, β) ≤ ∫ a₁ dα + ∫ a₂ dβ` when `k ≤ a₁ ⊕ a₂`. -/
lemma transportCost_le_sep {𝒴 : Type*} [MeasurableSpace 𝒴] (k : 𝒴 → 𝒴 → ℝ≥0∞)
    (a₁ a₂ : 𝒴 → ℝ≥0) (ha₁ : Measurable a₁) (ha₂ : Measurable a₂)
    (hk : ∀ y y', k y y' ≤ (a₁ y : ℝ≥0∞) + a₂ y')
    (α β : Measure 𝒴) [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    RWPI.SqrtLasso.transportCost k α β ≤ ∫⁻ y, (a₁ y : ℝ≥0∞) ∂α + ∫⁻ y, (a₂ y : ℝ≥0∞) ∂β := by
  refine (transportCost_le_of_coupling k α β (α.prod β) (by simp) (by simp)).trans ?_
  calc ∫⁻ w, k w.1 w.2 ∂(α.prod β) ≤ ∫⁻ w, ((a₁ w.1 : ℝ≥0∞) + a₂ w.2) ∂(α.prod β) :=
        lintegral_mono fun w => hk w.1 w.2
    _ = ∫⁻ w, (a₁ w.1 : ℝ≥0∞) ∂(α.prod β) + ∫⁻ w, (a₂ w.2 : ℝ≥0∞) ∂(α.prod β) :=
        lintegral_add_left (ha₁.comp measurable_fst).coe_nnreal_ennreal _
    _ = ∫⁻ y, (a₁ y : ℝ≥0∞) ∂α + ∫⁻ y, (a₂ y : ℝ≥0∞) ∂β := by
        rw [← lintegral_map (f := fun y => (a₁ y : ℝ≥0∞)) ha₁.coe_nnreal_ennreal measurable_fst,
          ← lintegral_map (f := fun y => (a₂ y : ℝ≥0∞)) ha₂.coe_nnreal_ennreal measurable_snd]
        simp

/-- A cell law of positive (finite) mass is a probability measure. -/
lemma isProbabilityMeasure_cellLaw {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (π : Measure (𝒳 × 𝒴)) [IsFiniteMeasure π] {A : Set 𝒳} (hA : MeasurableSet A)
    (hpos : π.fst A ≠ 0) : IsProbabilityMeasure (OTSensitivity.Consist.cellLaw π A) := by
  constructor
  unfold OTSensitivity.Consist.cellLaw
  rw [Measure.smul_apply, Measure.snd_apply MeasurableSet.univ,
    Measure.restrict_apply (MeasurableSet.univ.preimage measurable_snd), Set.preimage_univ,
    Set.univ_inter, Set.prod_univ, ← Measure.fst_apply hA, smul_eq_mul,
    ENNReal.inv_mul_cancel hpos (measure_ne_top _ _)]

lemma lintegral_cellLaw {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (μ : Measure (𝒳 × 𝒴)) (A : Set 𝒳) (f : 𝒴 → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y, f y ∂(OTSensitivity.Consist.cellLaw μ A) =
      (μ.fst A)⁻¹ * ∫⁻ z in A ×ˢ Set.univ, f z.2 ∂μ := by
  unfold OTSensitivity.Consist.cellLaw
  rw [lintegral_smul_measure, Measure.snd, lintegral_map hf measurable_snd, smul_eq_mul]

lemma lintegral_snd' {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (μ : Measure (𝒳 × 𝒴)) (f : 𝒴 → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y, f y ∂μ.snd = ∫⁻ z, f z.2 ∂μ := by
  rw [Measure.snd, lintegral_map hf measurable_snd]

end OTSCC


open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

open OTSensitivity.Consist OTSCW OTSCC in
theorem solution {𝒳 𝒴 : Type*}
    [TopologicalSpace 𝒳] [PolishSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳]
    [TopologicalSpace 𝒴] [PolishSpace 𝒴] [MeasurableSpace 𝒴] [BorelSpace 𝒴]
    (k : 𝒴 → 𝒴 → ℝ≥0∞) (hk : IsCost k)
    (a₁ a₂ : 𝒴 → ℝ≥0) (ha : IsSeparateCostBound k a₁ a₂)
    (πs : ℕ → ProbabilityMeasure (𝒳 × 𝒴)) (π : ProbabilityMeasure (𝒳 × 𝒴))
    (hπ : Tendsto πs atTop (𝓝 π))
    (h73 : MomentConvergence a₁ a₂ (fun N => (πs N : Measure (𝒳 × 𝒴))) (π : Measure (𝒳 × 𝒴)))
    (A : Set 𝒳) (hA : MeasurableSet A) (hAπ : (π : Measure (𝒳 × 𝒴)).fst (frontier A) = 0)
    (hpos : (π : Measure (𝒳 × 𝒴)).fst A ≠ 0) :
    Tendsto (fun N => RWPI.SqrtLasso.transportCost k (πs N : Measure (𝒳 × 𝒴)).snd
        (cellLaw (πs N : Measure (𝒳 × 𝒴)) A)) atTop
      (𝓝 (RWPI.SqrtLasso.transportCost k (π : Measure (𝒳 × 𝒴)).snd
        (cellLaw (π : Measure (𝒳 × 𝒴)) A))) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable 𝒳
  let := TopologicalSpace.upgradeIsCompletelyMetrizable 𝒴
  obtain ⟨hwν, hmass, hwcell⟩ := OTSensitivity.Consist.cell_convergence πs π hπ A hA hAπ
  have hwcell := hwcell hpos
  have ha' := ha
  obtain ⟨ha₁, ha₂, hka⟩ := ha'
  obtain ⟨hI, hIfin⟩ := h73
  set μs : ℕ → Measure (𝒳 × 𝒴) := fun N => (πs N : Measure (𝒳 × 𝒴))
  set μ : Measure (𝒳 × 𝒴) := (π : Measure (𝒳 × 𝒴))
  have hopens := h_opens_of_tendsto hπ
  -- continuous integrands on the product
  have hc₁ : Continuous fun z : 𝒳 × 𝒴 => (a₁ z.2 : ℝ≥0∞) :=
    ENNReal.continuous_coe.comp (ha₁.comp continuous_snd)
  have hc₂ : Continuous fun z : 𝒳 × 𝒴 => (a₂ z.2 : ℝ≥0∞) :=
    ENNReal.continuous_coe.comp (ha₂.comp continuous_snd)
  have hm₁ : Measurable fun y => (a₁ y : ℝ≥0∞) := ha₁.measurable.coe_nnreal_ennreal
  have hm₂ : Measurable fun y => (a₂ y : ℝ≥0∞) := ha₂.measurable.coe_nnreal_ennreal
  have hsum : ∀ ρ : Measure (𝒳 × 𝒴), ∫⁻ y, ((a₁ y : ℝ≥0∞) + a₂ y) ∂ρ.snd =
      ∫⁻ z, (a₁ z.2 : ℝ≥0∞) ∂ρ + ∫⁻ z, (a₂ z.2 : ℝ≥0∞) ∂ρ := by
    intro ρ
    rw [lintegral_snd' ρ (fun y => (a₁ y : ℝ≥0∞) + a₂ y) (hm₁.add hm₂),
      lintegral_add_left (f := fun z : 𝒳 × 𝒴 => (a₁ z.2 : ℝ≥0∞)) (hm₁.comp measurable_snd)]
  simp_rw [hsum] at hI hIfin
  have hfin₂ : ∫⁻ z, (a₂ z.2 : ℝ≥0∞) ∂μ ≠ ⊤ := ne_top_of_le_ne_top hIfin.ne le_add_self
  have hfin₁ : ∫⁻ z, (a₁ z.2 : ℝ≥0∞) ∂μ ≠ ⊤ := ne_top_of_le_ne_top hIfin.ne le_self_add
  -- moment convergence of `a₁` and `a₂` separately
  have hT₁ : Tendsto (fun N => ∫⁻ z, (a₁ z.2 : ℝ≥0∞) ∂(μs N)) atTop
      (𝓝 (∫⁻ z, (a₁ z.2 : ℝ≥0∞) ∂μ)) :=
    split_tendsto hI hfin₂ (lintegral_le_liminf_of_lsc hc₁.lowerSemicontinuous hopens)
      (lintegral_le_liminf_of_lsc hc₂.lowerSemicontinuous hopens)
  have hT₂ : Tendsto (fun N => ∫⁻ z, (a₂ z.2 : ℝ≥0∞) ∂(μs N)) atTop
      (𝓝 (∫⁻ z, (a₂ z.2 : ℝ≥0∞) ∂μ)) := by
    refine split_tendsto (y := ∫⁻ z, (a₁ z.2 : ℝ≥0∞) ∂μ) (ys := fun N => ∫⁻ z, (a₁ z.2 : ℝ≥0∞) ∂(μs N))
      ?_ hfin₁ (lintegral_le_liminf_of_lsc hc₂.lowerSemicontinuous hopens)
      (lintegral_le_liminf_of_lsc hc₁.lowerSemicontinuous hopens)
    refine hI.congr' (Eventually.of_forall fun N => add_comm _ _) |>.trans ?_
    rw [add_comm]
  -- on the cell
  have hS : MeasurableSet (A ×ˢ (Set.univ : Set 𝒴)) := hA.prod MeasurableSet.univ
  have hfrS : μ (frontier (A ×ˢ (Set.univ : Set 𝒴))) = 0 := by
    rw [frontier_prod_univ_eq, Set.prod_univ, ← Measure.fst_apply isClosed_frontier.measurableSet]
    exact hAπ
  have hTA : Tendsto (fun N => ∫⁻ z in A ×ˢ Set.univ, (a₂ z.2 : ℝ≥0∞) ∂(μs N)) atTop
      (𝓝 (∫⁻ z in A ×ˢ Set.univ, (a₂ z.2 : ℝ≥0∞) ∂μ)) :=
    tendsto_setLIntegral_of_null_frontier hc₂ hopens hT₂ hfin₂ hS hfrS
  have hinv : Tendsto (fun N => ((μs N).fst A)⁻¹) atTop (𝓝 ((μ.fst A)⁻¹)) :=
    tendsto_inv_iff.2 hmass
  have hcell₂ : Tendsto (fun N => ∫⁻ y, (a₂ y : ℝ≥0∞) ∂(cellLaw (μs N) A)) atTop
      (𝓝 (∫⁻ y, (a₂ y : ℝ≥0∞) ∂(cellLaw μ A))) := by
    simp_rw [lintegral_cellLaw _ A _ hm₂]
    exact ENNReal.Tendsto.mul hinv (Or.inr (ne_top_of_le_ne_top hfin₂
      (setLIntegral_le_lintegral _ _))) hTA (Or.inr (ENNReal.inv_ne_top.2 hpos))
  have hcell₂fin : ∫⁻ y, (a₂ y : ℝ≥0∞) ∂(cellLaw μ A) ≠ ⊤ := by
    rw [lintegral_cellLaw _ A _ hm₂]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hpos)
      (ne_top_of_le_ne_top hfin₂ (setLIntegral_le_lintegral _ _))
  have hν₁ : Tendsto (fun N => ∫⁻ y, (a₁ y : ℝ≥0∞) ∂(μs N).snd) atTop
      (𝓝 (∫⁻ y, (a₁ y : ℝ≥0∞) ∂μ.snd)) := by
    simp_rw [lintegral_snd' _ _ hm₁]; exact hT₁
  have hν₁fin : ∫⁻ y, (a₁ y : ℝ≥0∞) ∂μ.snd ≠ ⊤ := by rw [lintegral_snd' _ _ hm₁]; exact hfin₁
  -- shift to the range where the cell laws are probability measures
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (hmass.eventually_ne hpos)
  have : IsProbabilityMeasure (cellLaw μ A) := isProbabilityMeasure_cellLaw μ hA hpos
  have hprob : ∀ N, IsProbabilityMeasure (cellLaw (μs (N + N0)) A) :=
    fun N => isProbabilityMeasure_cellLaw _ hA (hN0 _ (Nat.le_add_left _ _))
  have hshift : ∀ {f : ℕ → ℝ≥0∞} {l : ℝ≥0∞}, Tendsto f atTop (𝓝 l) →
      Tendsto (fun N => f (N + N0)) atTop (𝓝 l) := fun h => (tendsto_add_atTop_iff_nat N0).2 h
  have hwν' : WeakConv (fun N => (μs (N + N0)).snd) μ.snd := fun f => hshift (hwν f)
  have hwcell' : WeakConv (fun N => cellLaw (μs (N + N0)) A) (cellLaw μ A) :=
    fun f => hshift (hwcell f)
  have hlow := OTSensitivity.Consist.transportCost_le_liminf k hk.1
    (fun N => (μs (N + N0)).snd) (fun N => cellLaw (μs (N + N0)) A) μ.snd (cellLaw μ A)
    hwν' hwcell'
  have hup := OTSensitivity.Consist.transportCost_limsup_le k hk.1 a₁ a₂ ha
    (fun N => (μs (N + N0)).snd) (fun N => cellLaw (μs (N + N0)) A) μ.snd (cellLaw μ A)
    hwν' hwcell' (hshift hν₁) hν₁fin (hshift hcell₂) hcell₂fin
  refine (tendsto_add_atTop_iff_nat N0).1 ?_
  exact tendsto_of_le_liminf_of_limsup_le hlow hup
