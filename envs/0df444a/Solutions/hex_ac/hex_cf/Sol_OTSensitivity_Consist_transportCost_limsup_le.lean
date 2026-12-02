-- Prove2me | solution 1 for OTSensitivity.Consist.transportCost_limsup_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:19:35.077861+00:00
-- url     : https://prove2.me/submissions/2446b17f-9ddf-4cb4-a00a-94c2780aa546

import Mathlib
import Definitions.hex_75.hex_a7.Def_RWPI_SqrtLasso_transportCost
import Definitions.hex_37.hex_34.Def_OTSensitivity_Consist_Setting
import Definitions.hex_c6.hex_3a.Def_OTSensitivity_Consist_Estimation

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

namespace OTSCK

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]

/-- If `γₙ → γ` (open-set portmanteau condition), `k` is continuous with `k ≤ a₁ ⊕ a₂`, and
`∫ a₁ ⊕ a₂ dγₙ → ∫ a₁ ⊕ a₂ dγ < ∞`, then `∫ k dγₙ → ∫ k dγ`. -/
lemma tendsto_lintegral_cost [OpensMeasurableSpace (Y × Y)]
    (k : Y → Y → ℝ≥0∞) (hk : Continuous (Function.uncurry k))
    (a₁ a₂ : Y → ℝ≥0) (ha₁ : Continuous a₁) (ha₂ : Continuous a₂)
    (hka : ∀ y y', k y y' ≤ (a₁ y : ℝ≥0∞) + a₂ y')
    {γs : ℕ → Measure (Y × Y)} {γ : Measure (Y × Y)}
    (h_opens : ∀ G, IsOpen G → γ G ≤ atTop.liminf (fun i ↦ γs i G))
    (hA : Tendsto (fun N => ∫⁻ w, ((a₁ w.1 : ℝ≥0∞) + a₂ w.2) ∂(γs N)) atTop
      (𝓝 (∫⁻ w, ((a₁ w.1 : ℝ≥0∞) + a₂ w.2) ∂γ)))
    (hAfin : ∫⁻ w, ((a₁ w.1 : ℝ≥0∞) + a₂ w.2) ∂γ ≠ ⊤) :
    Tendsto (fun N => ∫⁻ w, k w.1 w.2 ∂(γs N)) atTop (𝓝 (∫⁻ w, k w.1 w.2 ∂γ)) := by
  set A : Y × Y → ℝ≥0∞ := fun w => (a₁ w.1 : ℝ≥0∞) + a₂ w.2
  have hAc : Continuous A :=
    (ENNReal.continuous_coe.comp (ha₁.comp continuous_fst)).add
      (ENNReal.continuous_coe.comp (ha₂.comp continuous_snd))
  have hkc : Continuous fun w : Y × Y => k w.1 w.2 := hk
  have hAfin_pt : ∀ w, A w ≠ ⊤ := fun w => by simp [A]
  have hDc : Continuous fun w => A w - k w.1 w.2 := by
    rw [continuous_iff_continuousAt]
    intro w
    exact ENNReal.Tendsto.sub hAc.continuousAt hkc.continuousAt (Or.inl (hAfin_pt w))
  have hsum : ∀ μ : Measure (Y × Y), ∫⁻ w, k w.1 w.2 ∂μ + ∫⁻ w, (A w - k w.1 w.2) ∂μ =
      ∫⁻ w, A w ∂μ := by
    intro μ
    rw [← lintegral_add_left hkc.measurable]
    refine lintegral_congr fun w => ?_
    exact add_tsub_cancel_of_le (hka w.1 w.2)
  have hDfin : ∫⁻ w, (A w - k w.1 w.2) ∂γ ≠ ⊤ :=
    ne_top_of_le_ne_top hAfin (lintegral_mono fun w => tsub_le_self)
  refine OTSCW.split_tendsto (ys := fun N => ∫⁻ w, (A w - k w.1 w.2) ∂(γs N)) ?_ hDfin
    (OTSCW.lintegral_le_liminf_of_lsc hkc.lowerSemicontinuous h_opens)
    (OTSCW.lintegral_le_liminf_of_lsc hDc.lowerSemicontinuous h_opens)
  simp_rw [hsum]
  exact hA

/-- The `a₁ ⊕ a₂` moment of a coupling is the sum of the marginal moments. -/
lemma lintegral_sep_coupling [OpensMeasurableSpace Y]
    (a₁ a₂ : Y → ℝ≥0) (ha₁ : Measurable a₁) (ha₂ : Measurable a₂)
    (γ : Measure (Y × Y)) (α β : Measure Y) (h1 : γ.map Prod.fst = α)
    (h2 : γ.map Prod.snd = β) :
    ∫⁻ w, ((a₁ w.1 : ℝ≥0∞) + a₂ w.2) ∂γ = ∫⁻ y, (a₁ y : ℝ≥0∞) ∂α + ∫⁻ y, (a₂ y : ℝ≥0∞) ∂β := by
  rw [lintegral_add_left (f := fun w : Y × Y => (a₁ w.1 : ℝ≥0∞))
    (ha₁.comp measurable_fst).coe_nnreal_ennreal, ← h1, ← h2,
    lintegral_map ha₁.coe_nnreal_ennreal measurable_fst,
    lintegral_map ha₂.coe_nnreal_ennreal measurable_snd]

end OTSCK


open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace OTSCB

variable {Y : Type*} [MeasurableSpace Y]

/-- Normalized restriction `α(B)⁻¹ · α|_B` (the zero measure if `α(B) = 0`). -/
noncomputable def nrestr (α : Measure Y) (B : Set Y) : Measure Y := (α B)⁻¹ • α.restrict B

lemma nrestr_apply (α : Measure Y) (B : Set Y) {s : Set Y} (hs : MeasurableSet s) :
    nrestr α B s = (α B)⁻¹ * α (s ∩ B) := by
  simp [nrestr, Measure.restrict_apply hs]

lemma nrestr_univ (α : Measure Y) [IsFiniteMeasure α] (B : Set Y) :
    nrestr α B Set.univ = if α B = 0 then 0 else 1 := by
  rw [nrestr_apply α B MeasurableSet.univ, Set.univ_inter]
  split_ifs with h
  · rw [h, mul_zero]
  · exact ENNReal.inv_mul_cancel h (measure_ne_top _ _)

lemma nrestr_univ_le (α : Measure Y) [IsFiniteMeasure α] (B : Set Y) :
    nrestr α B Set.univ ≤ 1 := by
  rw [nrestr_univ]; split_ifs <;> simp

instance (α : Measure Y) [IsFiniteMeasure α] (B : Set Y) : IsFiniteMeasure (nrestr α B) :=
  ⟨lt_of_le_of_lt (nrestr_univ_le α B) ENNReal.one_lt_top⟩

lemma isProbabilityMeasure_nrestr (α : Measure Y) [IsFiniteMeasure α] {B : Set Y}
    (h : α B ≠ 0) : IsProbabilityMeasure (nrestr α B) :=
  ⟨by rw [nrestr_univ, if_neg h]⟩

lemma mass_mul_nrestr (α : Measure Y) [IsFiniteMeasure α] (B : Set Y) :
    α B • nrestr α B = α.restrict B := by
  by_cases h : α B = 0
  · rw [h, zero_smul, Measure.restrict_eq_zero.2 h]
  · rw [nrestr, smul_smul, ENNReal.mul_inv_cancel h (measure_ne_top _ _), one_smul]

/-- Sum of the restrictions to the cells of a finite partition. -/
lemma sum_restrict_partition (α : Measure Y) {m : ℕ} {P : Fin m → Set Y}
    (hP : OTSensitivity.Consist.IsFinitePartition P) :
    ∑ i, α.restrict (P i) = α := by
  ext s hs
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp_rw [Measure.restrict_apply hs]
  have h := measure_iUnion (μ := α) (f := fun i => s ∩ P i)
    (fun i j hij => Disjoint.mono Set.inter_subset_right Set.inter_subset_right (hP.2.1 hij))
    (fun i => hs.inter (hP.1 i))
  rw [tsum_fintype, ← Set.inter_iUnion, hP.2.2, Set.inter_univ] at h
  exact h.symm

/-- The block measure `∑ᵢⱼ wᵢⱼ · (α_{Pᵢ} ⊗ β_{Qⱼ})`. -/
noncomputable def blk {m n : ℕ} (w : Fin m → Fin n → ℝ≥0∞) (α β : Measure Y)
    [IsFiniteMeasure β] (P : Fin m → Set Y) (Q : Fin n → Set Y) : Measure (Y × Y) :=
  ∑ i, ∑ j, w i j • (nrestr α (P i)).prod (nrestr β (Q j))

lemma blk_apply_prod {m n : ℕ} (w : Fin m → Fin n → ℝ≥0∞) (α β : Measure Y)
    [IsFiniteMeasure β] (P : Fin m → Set Y) (Q : Fin n → Set Y) (s t : Set Y) :
    blk w α β P Q (s ×ˢ t) = ∑ i, ∑ j, w i j * (nrestr α (P i) s * nrestr β (Q j) t) := by
  simp only [blk, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    Measure.prod_prod, smul_eq_mul]

lemma blk_map_fst {m n : ℕ} (w : Fin m → Fin n → ℝ≥0∞) (α β : Measure Y)
    [IsFiniteMeasure α] [IsFiniteMeasure β] {P : Fin m → Set Y} (Q : Fin n → Set Y)
    (hP : OTSensitivity.Consist.IsFinitePartition P)
    (hrow : ∀ i, ∑ j, w i j = α (P i)) (hw0 : ∀ i j, β (Q j) = 0 → w i j = 0) :
    (blk w α β P Q).map Prod.fst = α := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, ← Set.prod_univ, blk_apply_prod]
  have hcol : ∀ i j, w i j * nrestr β (Q j) Set.univ = w i j := by
    intro i j
    rw [nrestr_univ]
    split_ifs with h
    · rw [hw0 i j h, zero_mul]
    · rw [mul_one]
  have : ∀ i j, w i j * (nrestr α (P i) s * nrestr β (Q j) Set.univ) =
      w i j * nrestr α (P i) s := by
    intro i j
    rw [mul_comm (nrestr α (P i) s), ← mul_assoc, hcol, mul_comm]
  simp_rw [this, ← Finset.sum_mul, hrow]
  conv_rhs => rw [← sum_restrict_partition α hP]
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mass_mul_nrestr α (P i), Measure.smul_apply, smul_eq_mul]

lemma blk_map_snd {m n : ℕ} (w : Fin m → Fin n → ℝ≥0∞) (α β : Measure Y)
    [IsFiniteMeasure α] [IsFiniteMeasure β] (P : Fin m → Set Y) {Q : Fin n → Set Y}
    (hQ : OTSensitivity.Consist.IsFinitePartition Q)
    (hcol : ∀ j, ∑ i, w i j = β (Q j)) (hw0 : ∀ i j, α (P i) = 0 → w i j = 0) :
    (blk w α β P Q).map Prod.snd = β := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs, ← Set.univ_prod, blk_apply_prod]
  have hrow : ∀ i j, w i j * nrestr α (P i) Set.univ = w i j := by
    intro i j
    rw [nrestr_univ]
    split_ifs with h
    · rw [hw0 i j h, zero_mul]
    · rw [mul_one]
  have : ∀ i j, w i j * (nrestr α (P i) Set.univ * nrestr β (Q j) s) =
      w i j * nrestr β (Q j) s := by
    intro i j
    rw [← mul_assoc, hrow]
  simp_rw [this]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hcol]
  conv_rhs => rw [← sum_restrict_partition β hQ]
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mass_mul_nrestr β (Q j), Measure.smul_apply, smul_eq_mul]

lemma nrestr_cell {m : ℕ} (α : Measure Y) [IsFiniteMeasure α] {P : Fin m → Set Y}
    (hP : OTSensitivity.Consist.IsFinitePartition P) (i i' : Fin m) :
    nrestr α (P i') (P i) = if i = i' ∧ α (P i) ≠ 0 then 1 else 0 := by
  rw [nrestr_apply α (P i') (hP.1 i)]
  by_cases hii : i = i'
  · subst hii
    rw [Set.inter_self]
    by_cases h : α (P i) = 0
    · simp [h]
    · simp [h, ENNReal.inv_mul_cancel h (measure_ne_top _ _)]
  · rw [Set.disjoint_iff_inter_eq_empty.1 (hP.2.1 hii), measure_empty, mul_zero]
    simp [hii]

lemma blk_cell {m n : ℕ} (w : Fin m → Fin n → ℝ≥0∞) (α β : Measure Y)
    [IsFiniteMeasure α] [IsFiniteMeasure β] {P : Fin m → Set Y} {Q : Fin n → Set Y}
    (hP : OTSensitivity.Consist.IsFinitePartition P)
    (hQ : OTSensitivity.Consist.IsFinitePartition Q)
    (hwα : ∀ i j, α (P i) = 0 → w i j = 0) (hwβ : ∀ i j, β (Q j) = 0 → w i j = 0)
    (i : Fin m) (j : Fin n) :
    blk w α β P Q (P i ×ˢ Q j) = w i j := by
  rw [blk_apply_prod]
  simp_rw [nrestr_cell α hP, nrestr_cell β hQ]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · by_cases hα : α (P i) = 0
    · simp [hα, hwα i j hα]
    by_cases hβ : β (Q j) = 0
    · simp [hβ, hwβ i j hβ]
    simp [hα, hβ]
  · intro j' _ hj'; simp [Ne.symm hj']
  · simp
  · intro i' _ hi'; simp [Ne.symm hi']
  · simp

lemma isProbabilityMeasure_blk {m n : ℕ} (w : Fin m → Fin n → ℝ≥0∞) (α β : Measure Y)
    [IsProbabilityMeasure α] [IsFiniteMeasure β] {P : Fin m → Set Y} (Q : Fin n → Set Y)
    (hP : OTSensitivity.Consist.IsFinitePartition P)
    (hrow : ∀ i, ∑ j, w i j = α (P i)) (hw0 : ∀ i j, β (Q j) = 0 → w i j = 0) :
    IsProbabilityMeasure (blk w α β P Q) := by
  constructor
  have h := congrArg (fun μ : Measure Y => μ Set.univ) (blk_map_fst w α β Q hP hrow hw0)
  simp only [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
    measure_univ] at h
  exact h

end OTSCB


open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace OTSCB

variable {Y : Type*} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

lemma lintegral_nrestr (α : Measure Y) (B : Set Y) (g : Y → ℝ≥0∞) :
    ∫⁻ y, g y ∂(nrestr α B) = (α B)⁻¹ * ∫⁻ y in B, g y ∂α := by
  rw [nrestr, lintegral_smul_measure, smul_eq_mul]

/-- Weak convergence of normalized restrictions to a set of null frontier and positive mass. -/
lemma tendsto_lintegral_nrestr {αs : ℕ → ProbabilityMeasure Y} {α : ProbabilityMeasure Y}
    (hα : Tendsto αs atTop (𝓝 α)) {B : Set Y} (hB : MeasurableSet B)
    (hBf : (α : Measure Y) (frontier B) = 0) (hpos : (α : Measure Y) B ≠ 0) (g : Y →ᵇ ℝ≥0) :
    Tendsto (fun N => ∫⁻ y, (g y : ℝ≥0∞) ∂(nrestr (αs N : Measure Y) B)) atTop
      (𝓝 (∫⁻ y, (g y : ℝ≥0∞) ∂(nrestr (α : Measure Y) B))) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable Y
  simp_rw [lintegral_nrestr]
  have hmass : Tendsto (fun N => (αs N : Measure Y) B) atTop (𝓝 ((α : Measure Y) B)) :=
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hα hBf
  have hinv := tendsto_inv_iff.2 hmass
  have hfin : ∫⁻ y, (g y : ℝ≥0∞) ∂(α : Measure Y) ≠ ⊤ :=
    (g.lintegral_lt_top_of_nnreal (α : Measure Y)).ne
  have hint := OTSCW.tendsto_setLIntegral_of_null_frontier
    (ENNReal.continuous_coe.comp g.continuous) (OTSCW.h_opens_of_tendsto hα)
    ((ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hα) g) hfin hB hBf
  exact ENNReal.Tendsto.mul hinv (Or.inr (ne_top_of_le_ne_top hfin
    (setLIntegral_le_lintegral _ _))) hint (Or.inr (ENNReal.inv_ne_top.2 hpos))

/-- The normalized restriction as a probability measure (with a fallback when the mass is `0`). -/
noncomputable def nrestrP (α : ProbabilityMeasure Y) (B : Set Y) : ProbabilityMeasure Y :=
  if h : (α : Measure Y) B ≠ 0 then ⟨nrestr (α : Measure Y) B, isProbabilityMeasure_nrestr _ h⟩
  else α

lemma nrestrP_coe {α : ProbabilityMeasure Y} {B : Set Y} (h : (α : Measure Y) B ≠ 0) :
    ((nrestrP α B : ProbabilityMeasure Y) : Measure Y) = nrestr (α : Measure Y) B := by
  simp [nrestrP, h]

lemma tendsto_nrestrP {αs : ℕ → ProbabilityMeasure Y} {α : ProbabilityMeasure Y}
    (hα : Tendsto αs atTop (𝓝 α)) {B : Set Y} (hB : MeasurableSet B)
    (hBf : (α : Measure Y) (frontier B) = 0) (hpos : (α : Measure Y) B ≠ 0) :
    Tendsto (fun N => nrestrP (αs N) B) atTop (𝓝 (nrestrP α B)) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable Y
  have hmass : Tendsto (fun N => (αs N : Measure Y) B) atTop (𝓝 ((α : Measure Y) B)) :=
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hα hBf
  have hev : ∀ᶠ N in atTop, (αs N : Measure Y) B ≠ 0 := hmass.eventually_ne hpos
  rw [ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto]
  intro g
  rw [nrestrP_coe hpos]
  refine (tendsto_lintegral_nrestr hα hB hBf hpos g).congr' ?_
  filter_upwards [hev] with N hN
  rw [nrestrP_coe hN]

omit [PolishSpace Y] [BorelSpace Y] in
lemma lintegral_bcf_le_of_le_one (f : (Y × Y) →ᵇ ℝ≥0) (μ : Measure (Y × Y))
    (hμ : μ Set.univ ≤ 1) : ∫⁻ z, (f z : ℝ≥0∞) ∂μ ≤ (nndist f 0 : ℝ≥0∞) := by
  calc ∫⁻ z, (f z : ℝ≥0∞) ∂μ ≤ ∫⁻ _z, (nndist f 0 : ℝ≥0∞) ∂μ := by
        refine lintegral_mono fun z => ?_
        have := f.nndist_coe_le_nndist z (g := 0)
        simp only [BoundedContinuousFunction.coe_zero, Pi.zero_apply] at this
        have h2 : f z ≤ nndist f 0 := by simpa using this
        exact ENNReal.coe_le_coe.2 h2
    _ = (nndist f 0 : ℝ≥0∞) * μ Set.univ := lintegral_const _
    _ ≤ (nndist f 0 : ℝ≥0∞) * 1 := by gcongr
    _ = _ := mul_one _

lemma prod_nrestr_univ_le (α β : Measure Y) [IsFiniteMeasure α] [IsFiniteMeasure β]
    (B B' : Set Y) : ((nrestr α B).prod (nrestr β B')) Set.univ ≤ 1 := by
  rw [← Set.univ_prod_univ, Measure.prod_prod]
  calc nrestr α B Set.univ * nrestr β B' Set.univ ≤ 1 * 1 :=
        mul_le_mul' (nrestr_univ_le α B) (nrestr_univ_le β B')
    _ = 1 := one_mul 1

/-- Weak continuity of the block measures in the weights and the marginals. -/
lemma tendsto_lintegral_blk {m n : ℕ} {αs βs : ℕ → ProbabilityMeasure Y}
    {α β : ProbabilityMeasure Y} (hα : Tendsto αs atTop (𝓝 α)) (hβ : Tendsto βs atTop (𝓝 β))
    {P : Fin m → Set Y} {Q : Fin n → Set Y}
    (hP : OTSensitivity.Consist.IsFinitePartition P)
    (hQ : OTSensitivity.Consist.IsFinitePartition Q)
    (hPf : ∀ i, (α : Measure Y) (frontier (P i)) = 0)
    (hQf : ∀ j, (β : Measure Y) (frontier (Q j)) = 0)
    (ws : ℕ → Fin m → Fin n → ℝ≥0∞) (w : Fin m → Fin n → ℝ≥0∞)
    (hws : ∀ i j, Tendsto (fun N => ws N i j) atTop (𝓝 (w i j))) (hwfin : ∀ i j, w i j ≠ ⊤)
    (hwα : ∀ i j, (α : Measure Y) (P i) = 0 → w i j = 0)
    (hwβ : ∀ i j, (β : Measure Y) (Q j) = 0 → w i j = 0) (f : (Y × Y) →ᵇ ℝ≥0) :
    Tendsto (fun N => ∫⁻ z, (f z : ℝ≥0∞) ∂(blk (ws N) (αs N : Measure Y) (βs N : Measure Y) P Q))
      atTop (𝓝 (∫⁻ z, (f z : ℝ≥0∞) ∂(blk w (α : Measure Y) (β : Measure Y) P Q))) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable Y
  have hexp : ∀ (v : Fin m → Fin n → ℝ≥0∞) (a b : Measure Y) [IsFiniteMeasure b],
      ∫⁻ z, (f z : ℝ≥0∞) ∂(blk v a b P Q) =
        ∑ i, ∑ j, v i j * ∫⁻ z, (f z : ℝ≥0∞) ∂((nrestr a (P i)).prod (nrestr b (Q j))) := by
    intro v a b _
    simp only [blk]
    rw [lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_smul_measure, smul_eq_mul]
  simp_rw [hexp]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  set C : ℝ≥0∞ := (nndist f 0 : ℝ≥0∞)
  have hbound : ∀ (a b : Measure Y) [IsFiniteMeasure a] [IsFiniteMeasure b],
      ∫⁻ z, (f z : ℝ≥0∞) ∂((nrestr a (P i)).prod (nrestr b (Q j))) ≤ C :=
    fun a b _ _ => lintegral_bcf_le_of_le_one f _ (prod_nrestr_univ_le a b _ _)
  by_cases h0 : (α : Measure Y) (P i) = 0 ∨ (β : Measure Y) (Q j) = 0
  · have hw0 : w i j = 0 := h0.elim (hwα i j) (hwβ i j)
    rw [hw0, zero_mul]
    have hup : Tendsto (fun N => ws N i j * C) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.mul_const (hws i j) (Or.inr ENNReal.coe_ne_top) (b := C)
      rwa [hw0, zero_mul] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun N => zero_le) (fun N => ?_)
    exact mul_le_mul_right (hbound _ _) _
  · push Not at h0
    obtain ⟨hαi, hβj⟩ := h0
    have hA := tendsto_nrestrP hα (hP.1 i) (hPf i) hαi
    have hB := tendsto_nrestrP hβ (hQ.1 j) (hQf j) hβj
    have hprod := ((ProbabilityMeasure.continuous_prod).tendsto _).comp (hA.prodMk_nhds hB)
    have hI := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hprod) f
    simp only [Function.comp_apply, ProbabilityMeasure.toMeasure_prod] at hI
    rw [nrestrP_coe hαi, nrestrP_coe hβj] at hI
    have hmA : Tendsto (fun N => (αs N : Measure Y) (P i)) atTop (𝓝 ((α : Measure Y) (P i))) :=
      ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hα (hPf i)
    have hmB : Tendsto (fun N => (βs N : Measure Y) (Q j)) atTop (𝓝 ((β : Measure Y) (Q j))) :=
      ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hβ (hQf j)
    have hI' : Tendsto (fun N => ∫⁻ z, (f z : ℝ≥0∞) ∂((nrestr (αs N : Measure Y) (P i)).prod
        (nrestr (βs N : Measure Y) (Q j)))) atTop
        (𝓝 (∫⁻ z, (f z : ℝ≥0∞) ∂((nrestr (α : Measure Y) (P i)).prod
          (nrestr (β : Measure Y) (Q j))))) := by
      refine hI.congr' ?_
      filter_upwards [hmA.eventually_ne hαi, hmB.eventually_ne hβj] with N h1 h2
      rw [nrestrP_coe h1, nrestrP_coe h2]
    exact ENNReal.Tendsto.mul (hws i j) (Or.inr (ne_top_of_le_ne_top ENNReal.coe_ne_top
      (hbound _ _))) hI' (Or.inr (hwfin i j))

end OTSCB


open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace OTSCB

variable {Y : Type*} [MeasurableSpace Y]

/-- Rows of a coupling over a partition of the second factor. -/
lemma sum_prod_partition_right (γ : Measure (Y × Y)) {n : ℕ} {Q : Fin n → Set Y}
    (hQ : OTSensitivity.Consist.IsFinitePartition Q) {A : Set Y} (hA : MeasurableSet A) :
    ∑ j, γ (A ×ˢ Q j) = γ (A ×ˢ Set.univ) := by
  have h := measure_iUnion (μ := γ) (f := fun j => A ×ˢ Q j)
    (fun j j' hjj' => Set.disjoint_prod.2 (Or.inr (hQ.2.1 hjj'))) (fun j => hA.prod (hQ.1 j))
  rw [tsum_fintype, ← Set.prod_iUnion, hQ.2.2] at h
  exact h.symm

lemma sum_prod_partition_left (γ : Measure (Y × Y)) {m : ℕ} {P : Fin m → Set Y}
    (hP : OTSensitivity.Consist.IsFinitePartition P) {B : Set Y} (hB : MeasurableSet B) :
    ∑ i, γ (P i ×ˢ B) = γ (Set.univ ×ˢ B) := by
  have h := measure_iUnion (μ := γ) (f := fun i => P i ×ˢ B)
    (fun i i' hii' => Set.disjoint_prod.2 (Or.inl (hP.2.1 hii'))) (fun i => (hP.1 i).prod hB)
  rw [tsum_fintype, ← Set.iUnion_prod_const, hP.2.2] at h
  exact h.symm

variable [PseudoMetricSpace Y]

/-- The basic estimate for block approximations of a coupling. -/
lemma blk_le_cthickening (γ : Measure (Y × Y)) (α β : Measure Y)
    [IsFiniteMeasure α] [IsFiniteMeasure β]
    (h1 : γ.map Prod.fst = α) (h2 : γ.map Prod.snd = β) {m n : ℕ}
    {P : Fin m → Set Y} {Q : Fin n → Set Y}
    (hP : OTSensitivity.Consist.IsFinitePartition P)
    (hQ : OTSensitivity.Consist.IsFinitePartition Q) (i₀ : Fin m) (j₀ : Fin n) {δ : ℝ}
    (hPδ : ∀ i, i ≠ i₀ → ∀ x ∈ P i, ∀ y ∈ P i, dist x y ≤ δ)
    (hQδ : ∀ j, j ≠ j₀ → ∀ x ∈ Q j, ∀ y ∈ Q j, dist x y ≤ δ) (F : Set (Y × Y)) :
    blk (fun i j => γ (P i ×ˢ Q j)) α β P Q F ≤
      γ (Metric.cthickening δ F) + α (P i₀) + β (Q j₀) := by
  classical
  have hrowα : ∀ i, γ (P i ×ˢ Set.univ) = α (P i) := by
    intro i; rw [← h1, Measure.map_apply measurable_fst (hP.1 i), Set.prod_univ]
  have hcolβ : ∀ j, γ (Set.univ ×ˢ Q j) = β (Q j) := by
    intro j; rw [← h2, Measure.map_apply measurable_snd (hQ.1 j), Set.univ_prod]
  have hwα : ∀ i j, α (P i) = 0 → γ (P i ×ˢ Q j) = 0 := by
    intro i j h
    refine le_antisymm ?_ zero_le
    rw [← h, ← hrowα i]
    exact measure_mono (Set.prod_mono le_rfl (Set.subset_univ _))
  have hwβ : ∀ i j, β (Q j) = 0 → γ (P i ×ˢ Q j) = 0 := by
    intro i j h
    refine le_antisymm ?_ zero_le
    rw [← h, ← hcolβ j]
    exact measure_mono (Set.prod_mono (Set.subset_univ _) le_rfl)
  set cell : Fin m × Fin n → Set (Y × Y) := fun ij => P ij.1 ×ˢ Q ij.2
  set S : Finset (Fin m × Fin n) := Finset.univ.filter fun ij => (cell ij ∩ F).Nonempty
  have hcover : F ⊆ ⋃ ij ∈ S, cell ij := by
    intro z hz
    have h1' : z.1 ∈ ⋃ i, P i := by rw [hP.2.2]; trivial
    have h2' : z.2 ∈ ⋃ j, Q j := by rw [hQ.2.2]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h1'
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h2'
    refine Set.mem_iUnion₂.2 ⟨(i, j), ?_, ⟨hi, hj⟩⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, z, ⟨hi, hj⟩, hz⟩
  set B := blk (fun i j => γ (P i ×ˢ Q j)) α β P Q
  have hcellB : ∀ ij, B (cell ij) = γ (cell ij) := fun ij =>
    blk_cell _ α β hP hQ hwα hwβ ij.1 ij.2
  have hcm : ∀ ij, MeasurableSet (cell ij) := fun ij => (hP.1 ij.1).prod (hQ.1 ij.2)
  have hcd : Pairwise (fun ij ij' => Disjoint (cell ij) (cell ij')) := by
    intro ij ij' hne
    by_cases h : ij.1 = ij'.1
    · have : ij.2 ≠ ij'.2 := fun h' => hne (Prod.ext h h')
      exact Set.disjoint_prod.2 (Or.inr (hQ.2.1 this))
    · exact Set.disjoint_prod.2 (Or.inl (hP.2.1 h))
  set good : Fin m × Fin n → Prop := fun ij => ij.1 ≠ i₀ ∧ ij.2 ≠ j₀
  calc B F ≤ B (⋃ ij ∈ S, cell ij) := measure_mono hcover
    _ ≤ ∑ ij ∈ S, B (cell ij) := measure_biUnion_finset_le S _
    _ = ∑ ij ∈ S, γ (cell ij) := Finset.sum_congr rfl fun ij _ => hcellB ij
    _ = ∑ ij ∈ S.filter good, γ (cell ij) + ∑ ij ∈ S.filter (fun ij => ¬ good ij), γ (cell ij) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ γ (Metric.cthickening δ F) + (α (P i₀) + β (Q j₀)) := by
        gcongr
        · rw [← measure_biUnion_finset (fun ij _ ij' _ hne => hcd hne) (fun ij _ => hcm ij)]
          refine measure_mono (Set.iUnion₂_subset fun ij hij => ?_)
          rw [Finset.mem_filter, Finset.mem_filter] at hij
          obtain ⟨⟨-, z', hz'c, hz'F⟩, hg1, hg2⟩ := hij
          intro z hz
          refine Metric.mem_cthickening_of_dist_le z z' δ F hz'F ?_
          rw [Prod.dist_eq]
          exact max_le (hPδ _ hg1 _ hz.1 _ hz'c.1) (hQδ _ hg2 _ hz.2 _ hz'c.2)
        · calc ∑ ij ∈ S.filter (fun ij => ¬ good ij), γ (cell ij)
              ≤ ∑ ij : Fin m × Fin n, ((if ij.1 = i₀ then γ (cell ij) else 0) +
                  (if ij.2 = j₀ then γ (cell ij) else 0)) := by
                refine (Finset.sum_le_sum fun ij hij => ?_).trans
                  (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
                rw [Finset.mem_filter] at hij
                by_cases h1 : ij.1 = i₀
                · simp [h1]
                · by_cases h2 : ij.2 = j₀
                  · simp [h2]
                  · exact absurd ⟨h1, h2⟩ hij.2
            _ = α (P i₀) + β (Q j₀) := by
                rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
                congr 1
                · rw [Finset.sum_eq_single i₀]
                  · simp only [if_true, cell]
                    rw [sum_prod_partition_right γ hQ (hP.1 i₀), hrowα]
                  · intro i _ hi; simp [hi]
                  · simp
                · rw [Finset.sum_comm, Finset.sum_eq_single j₀]
                  · simp only [if_true, cell]
                    rw [sum_prod_partition_left γ hP (hQ.1 j₀), hcolβ]
                  · intro j _ hj; simp [hj]
                  · simp
    _ = γ (Metric.cthickening δ F) + α (P i₀) + β (Q j₀) := by ring

end OTSCB


open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace OTSCAux

lemma frontier_diff_subset_union {X : Type*} [TopologicalSpace X] (s t : Set X) :
    frontier (s \ t) ⊆ frontier s ∪ frontier t := by
  rw [Set.sdiff_eq]
  refine (frontier_inter_subset s tᶜ).trans ?_
  rw [frontier_compl]
  exact Set.union_subset_union Set.inter_subset_left Set.inter_subset_right

/-- Finite partitions with null frontiers and small cells, up to one cell of small mass. -/
lemma exists_null_frontier_partition {Y : Type*} [MetricSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (α : Measure Y) [IsProbabilityMeasure α] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (P : Fin n → Set Y) (i₀ : Fin n),
      OTSensitivity.Consist.IsFinitePartition P ∧ (∀ i, α (frontier (P i)) = 0) ∧
      α (P i₀) ≤ ENNReal.ofReal δ ∧
      ∀ i, i ≠ i₀ → ∀ x ∈ P i, ∀ y ∈ P i, dist x y ≤ δ := by
  classical
  have : Nonempty Y := nonempty_of_isProbabilityMeasure α
  obtain ⟨x, hx⟩ := TopologicalSpace.exists_dense_seq Y
  have hab : δ / 4 < δ / 2 := by linarith
  choose r hr hfr using fun k => exists_null_frontier_thickening α {x k} hab
  set B : ℕ → Set Y := fun k => Metric.thickening (r k) {x k} with hB
  set A : ℕ → Set Y := fun k => ⋃ l ∈ Finset.range k, B l with hA
  have hA0 : A 0 = ∅ := by simp [hA]
  have hAsucc : ∀ k, A (k + 1) = B k ∪ A k := fun k => by
    simp only [hA]; rw [Finset.range_add_one, Finset.set_biUnion_insert]
  have hAopen : ∀ k, IsOpen (A k) := fun k =>
    isOpen_biUnion fun l _ => Metric.isOpen_thickening
  have hAmeas : ∀ k, MeasurableSet (A k) := fun k => (hAopen k).measurableSet
  have hAmono : Monotone A := monotone_nat_of_le_succ fun k => by
    rw [hAsucc k]; exact Set.subset_union_right
  have hAfr : ∀ k, α (frontier (A k)) = 0 := by
    intro k
    induction k with
    | zero => simp [hA0]
    | succ k ih =>
      rw [hAsucc k]
      exact measure_mono_null (frontier_union_subset _ _)
        (measure_union_null (measure_mono_null Set.inter_subset_left (hfr k))
          (measure_mono_null Set.inter_subset_right ih))
  have hcov : ∀ y, ∃ k, y ∈ B k := by
    intro y
    obtain ⟨k, hk⟩ := hx.exists_dist_lt y (by linarith : 0 < δ / 4)
    refine ⟨k, ?_⟩
    simp only [hB, Metric.thickening_singleton, Metric.mem_ball]
    linarith [(hr k).1]
  have hAK : ∃ K, α (A K)ᶜ < ENNReal.ofReal δ := by
    have ht := tendsto_measure_iInter_atTop (μ := α) (s := fun k => (A k)ᶜ)
      (fun k => (hAmeas k).compl.nullMeasurableSet)
      (fun a b h => Set.compl_subset_compl.2 (hAmono h)) ⟨0, measure_ne_top _ _⟩
    have h0 : ⋂ k, (A k)ᶜ = ∅ := by
      ext y
      simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
        not_forall, not_not]
      obtain ⟨k, hk⟩ := hcov y
      exact ⟨k + 1, by rw [hAsucc]; exact Or.inl hk⟩
    rw [h0, measure_empty] at ht
    exact (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ))).exists
  obtain ⟨K, hK⟩ := hAK
  let U : Fin (K + 1) → Set Y := fun i => if (i : ℕ) < K then A (i + 1) else Set.univ
  have hUlt : ∀ i : Fin (K + 1), (i : ℕ) < K → U i = A (i + 1) := fun i h => if_pos h
  have hUge : ∀ i : Fin (K + 1), ¬ (i : ℕ) < K → U i = Set.univ := fun i h => if_neg h
  have key : ∀ i j : Fin (K + 1), i < j → Disjoint (U i \ A i) (U j \ A j) := by
    intro i j hij
    have hij' : (i : ℕ) < j := hij
    have hiK : (i : ℕ) < K := by omega
    rw [Set.disjoint_left]
    rintro y ⟨hy1, -⟩ ⟨-, hy2⟩
    rw [hUlt i hiK] at hy1
    exact hy2 (hAmono (by omega : (i : ℕ) + 1 ≤ j) hy1)
  refine ⟨K + 1, fun i => U i \ A i, Fin.last K, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    refine MeasurableSet.diff ?_ (hAmeas _)
    by_cases h : (i : ℕ) < K
    · rw [hUlt i h]; exact hAmeas _
    · rw [hUge i h]; exact MeasurableSet.univ
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · exact (key j i h).symm
  · ext y
    simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_univ, iff_true]
    by_cases hy : y ∈ A K
    · have hex : ∃ k, y ∈ A k := ⟨K, hy⟩
      have hle : Nat.find hex ≤ K := Nat.find_min' hex hy
      have hne : Nat.find hex ≠ 0 := by
        intro h0
        have := Nat.find_spec hex
        rw [h0, hA0] at this
        exact this
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
      refine ⟨⟨k, by omega⟩, ?_, ?_⟩
      · rw [hUlt _ (by simp; omega)]
        have := Nat.find_spec hex
        rw [hk] at this
        exact this
      · exact Nat.find_min hex (show k < Nat.find hex by rw [hk]; exact Nat.lt_succ_self k)
    · refine ⟨Fin.last K, ?_, ?_⟩
      · rw [hUge _ (by simp)]; trivial
      · simpa using hy
  · intro i
    refine measure_mono_null (frontier_diff_subset_union _ _)
      (measure_union_null ?_ (hAfr _))
    by_cases h : (i : ℕ) < K
    · rw [hUlt i h]; exact hAfr _
    · rw [hUge i h]; simp
  · show α (U (Fin.last K) \ A K) ≤ _
    have hc : Set.univ \ A K = (A K)ᶜ := by ext; simp
    rw [hUge _ (by simp), hc]
    exact hK.le
  · intro i hi y hy z hz
    have hiK : (i : ℕ) < K := by
      have := i.isLt
      have : (i : ℕ) ≠ K := fun h => hi (Fin.ext h)
      omega
    have hmem : ∀ w ∈ U i \ A i, dist w (x i) < δ / 2 := by
      rintro w ⟨hw1, hw2⟩
      rw [hUlt i hiK, hAsucc] at hw1
      rcases hw1 with hw1 | hw1
      · simp only [hB, Metric.thickening_singleton, Metric.mem_ball] at hw1
        linarith [(hr i).2]
      · exact absurd hw1 hw2
    have h1 := hmem y hy
    have h2 := hmem z hz
    linarith [dist_triangle_right y z (x i)]


lemma lam_mul_le {a b e : ℝ≥0} (h : (a - b) / a ≤ e) : (1 - e) * a ≤ b := by
  rcases eq_or_ne a 0 with ha | ha
  · simp [ha]
  calc (1 - e) * a ≤ (1 - (a - b) / a) * a := by gcongr
    _ = a - (a - b) := by rw [tsub_mul, one_mul, div_mul_cancel₀ _ ha]
    _ ≤ b := tsub_tsub_le

lemma sum_sub_lam {k : ℕ} (f g : Fin k → ℝ≥0) (hf : ∑ i, f i = 1) (hg : ∑ i, g i = 1)
    (l : ℝ≥0) (h : ∀ i, l * g i ≤ f i) : ∑ i, (f i - l * g i) = 1 - l := by
  rw [Finset.sum_tsub_distrib _ (fun i _ => h i), ← Finset.mul_sum, hf, hg, mul_one]

lemma le_sum_fin {k : ℕ} (f : Fin k → ℝ≥0) (i : Fin k) : f i ≤ ∑ j, f j :=
  Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)

lemma mul_div_self_of_le {a s : ℝ≥0} (h : a ≤ s) : s * a / s = a := by
  rcases eq_or_ne s 0 with hs | hs
  · subst hs; simp at h ⊢; simp [h]
  · rw [mul_div_assoc, mul_div_cancel₀ _ hs]

/-- A transport plan between perturbed marginals converging to a given plan. -/
lemma exists_weights {m n : ℕ} (p : Fin m → Fin n → ℝ≥0) (r : Fin m → ℝ≥0) (c : Fin n → ℝ≥0)
    (hr : ∀ i, ∑ j, p i j = r i) (hc : ∀ j, ∑ i, p i j = c j) (hr1 : ∑ i, r i = 1)
    (rs : ℕ → Fin m → ℝ≥0) (cs : ℕ → Fin n → ℝ≥0)
    (hrs1 : ∀ N, ∑ i, rs N i = 1) (hcs1 : ∀ N, ∑ j, cs N j = 1)
    (hrs : ∀ i, Tendsto (fun N => rs N i) atTop (𝓝 (r i)))
    (hcs : ∀ j, Tendsto (fun N => cs N j) atTop (𝓝 (c j))) :
    ∃ q : ℕ → Fin m → Fin n → ℝ≥0,
      (∀ N i, ∑ j, q N i j = rs N i) ∧ (∀ N j, ∑ i, q N i j = cs N j) ∧
      (∀ i j, Tendsto (fun N => q N i j) atTop (𝓝 (p i j))) := by
  have hc1 : ∑ j, c j = 1 := by
    simp_rw [← hc]; rw [Finset.sum_comm]; simp_rw [hr]; exact hr1
  set ε : ℕ → ℝ≥0 := fun N => ∑ i, (r i - rs N i) / r i + ∑ j, (c j - cs N j) / c j with hε
  set l : ℕ → ℝ≥0 := fun N => 1 - ε N with hl
  set u : ℕ → Fin m → ℝ≥0 := fun N i => rs N i - l N * r i with hu
  set v : ℕ → Fin n → ℝ≥0 := fun N j => cs N j - l N * c j with hv
  have hlr : ∀ N i, l N * r i ≤ rs N i := fun N i => by
    exact lam_mul_le (e := ε N) <|
      (le_sum_fin (fun i => (r i - rs N i) / r i) i).trans le_self_add
  have hlc : ∀ N j, l N * c j ≤ cs N j := fun N j => by
    exact lam_mul_le (e := ε N) <|
      (le_sum_fin (fun j => (c j - cs N j) / c j) j).trans le_add_self
  have hsu : ∀ N, ∑ i, u N i = 1 - l N := fun N => sum_sub_lam _ _ (hrs1 N) hr1 _ (hlr N)
  have hsv : ∀ N, ∑ j, v N j = 1 - l N := fun N => sum_sub_lam _ _ (hcs1 N) hc1 _ (hlc N)
  refine ⟨fun N i j => l N * p i j + u N i * v N j / (1 - l N), ?_, ?_, ?_⟩
  · intro N i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hr, ← Finset.sum_div, ← Finset.mul_sum, hsv,
      mul_comm (u N i) (1 - l N), mul_div_self_of_le]
    · exact add_tsub_cancel_of_le (hlr N i)
    · rw [← hsu]; exact le_sum_fin _ i
  · intro N j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hc, ← Finset.sum_div, ← Finset.sum_mul, hsu,
      mul_div_self_of_le]
    · exact add_tsub_cancel_of_le (hlc N j)
    · rw [← hsv]; exact le_sum_fin _ j
  · intro i j
    have hε0 : Tendsto ε atTop (𝓝 0) := by
      have h1 : Tendsto (fun N => ∑ i, (r i - rs N i) / r i) atTop (𝓝 (∑ i, (r i - r i) / r i)) :=
        tendsto_finsetSum _ fun i _ => ((tendsto_const_nhds.sub (hrs i)).div_const _)
      have h2 : Tendsto (fun N => ∑ j, (c j - cs N j) / c j) atTop (𝓝 (∑ j, (c j - c j) / c j)) :=
        tendsto_finsetSum _ fun j _ => ((tendsto_const_nhds.sub (hcs j)).div_const _)
      simpa using h1.add h2
    have hl1 : Tendsto l atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ≥0))).sub hε0
    have hu0 : Tendsto (fun N => u N i) atTop (𝓝 0) := by
      simpa using (hrs i).sub (hl1.mul_const (r i))
    have hw : Tendsto (fun N => u N i * v N j / (1 - l N)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu0 (fun _ => zero_le)
        (fun N => ?_)
      rw [mul_div_assoc]
      apply mul_le_of_le_one_right zero_le
      apply div_le_one_of_le₀ _ zero_le
      rw [← hsv]; exact le_sum_fin _ j
    simpa using (hl1.mul_const (p i j)).add hw

end OTSCAux


open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace OTSCUsc

open OTSCB

lemma sum_measure_partition {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) {m : ℕ}
    {P : Fin m → Set Y} (hP : OTSensitivity.Consist.IsFinitePartition P) :
    ∑ i, μ (P i) = μ Set.univ := by
  have h := congrArg (fun ν : Measure Y => ν Set.univ) (sum_restrict_partition μ hP)
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter] at h
  exact h

lemma coupling_weights {Y : Type*} [MeasurableSpace Y] (γ : Measure (Y × Y)) (α β : Measure Y)
    (h1 : γ.map Prod.fst = α) (h2 : γ.map Prod.snd = β) {m n : ℕ}
    {P : Fin m → Set Y} {Q : Fin n → Set Y}
    (hP : OTSensitivity.Consist.IsFinitePartition P)
    (hQ : OTSensitivity.Consist.IsFinitePartition Q) :
    (∀ i, ∑ j, γ (P i ×ˢ Q j) = α (P i)) ∧ (∀ j, ∑ i, γ (P i ×ˢ Q j) = β (Q j)) ∧
      (∀ i j, α (P i) = 0 → γ (P i ×ˢ Q j) = 0) ∧ (∀ i j, β (Q j) = 0 → γ (P i ×ˢ Q j) = 0) := by
  have hrowα : ∀ i, γ (P i ×ˢ Set.univ) = α (P i) := by
    intro i; rw [← h1, Measure.map_apply measurable_fst (hP.1 i), Set.prod_univ]
  have hcolβ : ∀ j, γ (Set.univ ×ˢ Q j) = β (Q j) := by
    intro j; rw [← h2, Measure.map_apply measurable_snd (hQ.1 j), Set.univ_prod]
  refine ⟨fun i => ?_, fun j => ?_, fun i j h => ?_, fun i j h => ?_⟩
  · rw [sum_prod_partition_right γ hQ (hP.1 i), hrowα]
  · rw [sum_prod_partition_left γ hP (hQ.1 j), hcolβ]
  · refine le_antisymm ?_ zero_le
    rw [← h, ← hrowα i]
    exact measure_mono (Set.prod_mono le_rfl (Set.subset_univ _))
  · refine le_antisymm ?_ zero_le
    rw [← h, ← hcolβ j]
    exact measure_mono (Set.prod_mono (Set.subset_univ _) le_rfl)

variable {𝒴 : Type*} [TopologicalSpace 𝒴] [PolishSpace 𝒴] [MeasurableSpace 𝒴] [BorelSpace 𝒴]

/-- Level 1: for fixed partitions with null frontiers, the transport costs of the moving
marginals are asymptotically bounded by the cost of the block approximation. -/
lemma level1 (k : 𝒴 → 𝒴 → ℝ≥0∞) (hk : Continuous (Function.uncurry k))
    (a₁ a₂ : 𝒴 → ℝ≥0) (ha₁ : Continuous a₁) (ha₂ : Continuous a₂)
    (hka : ∀ y y', k y y' ≤ (a₁ y : ℝ≥0∞) + a₂ y')
    {αs βs : ℕ → ProbabilityMeasure 𝒴} {α β : ProbabilityMeasure 𝒴}
    (hα : Tendsto αs atTop (𝓝 α)) (hβ : Tendsto βs atTop (𝓝 β))
    (h₁ : Tendsto (fun N => ∫⁻ y, (a₁ y : ℝ≥0∞) ∂(αs N : Measure 𝒴)) atTop
      (𝓝 (∫⁻ y, (a₁ y : ℝ≥0∞) ∂(α : Measure 𝒴))))
    (h₂ : Tendsto (fun N => ∫⁻ y, (a₂ y : ℝ≥0∞) ∂(βs N : Measure 𝒴)) atTop
      (𝓝 (∫⁻ y, (a₂ y : ℝ≥0∞) ∂(β : Measure 𝒴))))
    (hfin : ∫⁻ y, (a₁ y : ℝ≥0∞) ∂(α : Measure 𝒴) + ∫⁻ y, (a₂ y : ℝ≥0∞) ∂(β : Measure 𝒴) ≠ ⊤)
    (γ : Measure (𝒴 × 𝒴)) [IsProbabilityMeasure γ]
    (h1 : γ.map Prod.fst = α) (h2 : γ.map Prod.snd = β) {m n : ℕ}
    {P : Fin m → Set 𝒴} {Q : Fin n → Set 𝒴}
    (hP : OTSensitivity.Consist.IsFinitePartition P)
    (hQ : OTSensitivity.Consist.IsFinitePartition Q)
    (hPf : ∀ i, (α : Measure 𝒴) (frontier (P i)) = 0)
    (hQf : ∀ j, (β : Measure 𝒴) (frontier (Q j)) = 0) :
    limsup (fun N => RWPI.SqrtLasso.transportCost k (αs N : Measure 𝒴) (βs N : Measure 𝒴)) atTop
      ≤ ∫⁻ w, k w.1 w.2 ∂(blk (fun i j => γ (P i ×ˢ Q j)) (α : Measure 𝒴) (β : Measure 𝒴) P Q) := by
  classical
  let := TopologicalSpace.upgradeIsCompletelyMetrizable 𝒴
  set w : Fin m → Fin n → ℝ≥0∞ := fun i j => γ (P i ×ˢ Q j)
  obtain ⟨hrow, hcol, hwα, hwβ⟩ := coupling_weights γ _ _ h1 h2 hP hQ
  have hfinw : ∀ i j, w i j ≠ ⊤ := fun i j => measure_ne_top _ _
  let p : Fin m → Fin n → ℝ≥0 := fun i j => (w i j).toNNReal
  let r : Fin m → ℝ≥0 := fun i => ((α : Measure 𝒴) (P i)).toNNReal
  let c : Fin n → ℝ≥0 := fun j => ((β : Measure 𝒴) (Q j)).toNNReal
  let rs : ℕ → Fin m → ℝ≥0 := fun N i => ((αs N : Measure 𝒴) (P i)).toNNReal
  let cs : ℕ → Fin n → ℝ≥0 := fun N j => ((βs N : Measure 𝒴) (Q j)).toNNReal
  have hr : ∀ i, ∑ j, p i j = r i := by
    intro i; simp only [p, r]
    rw [← ENNReal.toNNReal_sum (fun j _ => hfinw i j), hrow]
  have hc : ∀ j, ∑ i, p i j = c j := by
    intro j; simp only [p, c]
    rw [← ENNReal.toNNReal_sum (fun i _ => hfinw i j), hcol]
  have hr1 : ∑ i, r i = 1 := by
    simp only [r]
    rw [← ENNReal.toNNReal_sum (fun i _ => measure_ne_top _ _), sum_measure_partition _ hP]
    simp
  have hrs1 : ∀ N, ∑ i, rs N i = 1 := by
    intro N; simp only [rs]
    rw [← ENNReal.toNNReal_sum (fun i _ => measure_ne_top _ _), sum_measure_partition _ hP]
    simp
  have hcs1 : ∀ N, ∑ j, cs N j = 1 := by
    intro N; simp only [cs]
    rw [← ENNReal.toNNReal_sum (fun j _ => measure_ne_top _ _), sum_measure_partition _ hQ]
    simp
  have hrs : ∀ i, Tendsto (fun N => rs N i) atTop (𝓝 (r i)) := fun i =>
    (ENNReal.tendsto_toNNReal (measure_ne_top _ _)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hα (hPf i))
  have hcs : ∀ j, Tendsto (fun N => cs N j) atTop (𝓝 (c j)) := fun j =>
    (ENNReal.tendsto_toNNReal (measure_ne_top _ _)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hβ (hQf j))
  obtain ⟨q, hqr, hqc, hqlim⟩ := OTSCAux.exists_weights p r c hr hc hr1 rs cs hrs1 hcs1 hrs hcs
  set ws : ℕ → Fin m → Fin n → ℝ≥0∞ := fun N i j => (q N i j : ℝ≥0∞)
  have hrowN : ∀ N i, ∑ j, ws N i j = (αs N : Measure 𝒴) (P i) := by
    intro N i
    simp only [ws]
    rw [← ENNReal.ofNNReal_finsetSum, hqr N i, ENNReal.coe_toNNReal (measure_ne_top _ _)]
  have hcolN : ∀ N j, ∑ i, ws N i j = (βs N : Measure 𝒴) (Q j) := by
    intro N j
    simp only [ws]
    rw [← ENNReal.ofNNReal_finsetSum, hqc N j, ENNReal.coe_toNNReal (measure_ne_top _ _)]
  have hq0β : ∀ N i j, (βs N : Measure 𝒴) (Q j) = 0 → ws N i j = 0 := by
    intro N i j h
    rw [← hcolN N j] at h
    exact (Finset.sum_eq_zero_iff.1 h) i (Finset.mem_univ _)
  have hq0α : ∀ N i j, (αs N : Measure 𝒴) (P i) = 0 → ws N i j = 0 := by
    intro N i j h
    rw [← hrowN N i] at h
    exact (Finset.sum_eq_zero_iff.1 h) j (Finset.mem_univ _)
  set Γ : ℕ → Measure (𝒴 × 𝒴) := fun N => blk (ws N) (αs N : Measure 𝒴) (βs N : Measure 𝒴) P Q
  have hΓ1 : ∀ N, (Γ N).map Prod.fst = αs N := fun N =>
    blk_map_fst _ _ _ Q hP (hrowN N) (hq0β N)
  have hΓ2 : ∀ N, (Γ N).map Prod.snd = βs N := fun N =>
    blk_map_snd _ _ _ P hQ (hcolN N) (hq0α N)
  have hΓp : ∀ N, IsProbabilityMeasure (Γ N) := fun N =>
    isProbabilityMeasure_blk _ _ _ Q hP (hrowN N) (hq0β N)
  set G : Measure (𝒴 × 𝒴) := blk w (α : Measure 𝒴) (β : Measure 𝒴) P Q
  have hG1 : G.map Prod.fst = α := blk_map_fst _ _ _ Q hP hrow hwβ
  have hG2 : G.map Prod.snd = β := blk_map_snd _ _ _ P hQ hcol hwα
  have hGp : IsProbabilityMeasure G := isProbabilityMeasure_blk _ _ _ Q hP hrow hwβ
  have hK : ∀ N, RWPI.SqrtLasso.transportCost k (αs N : Measure 𝒴) (βs N : Measure 𝒴) ≤
      ∫⁻ w, k w.1 w.2 ∂(Γ N) := fun N =>
    @OTSCC.transportCost_le_of_coupling _ _ k _ _ (Γ N) (hΓp N) (hΓ1 N) (hΓ2 N)
  have hwlim : ∀ i j, Tendsto (fun N => ws N i j) atTop (𝓝 (w i j)) := by
    intro i j
    have := ENNReal.tendsto_coe.2 (hqlim i j)
    simp only [p, ENNReal.coe_toNNReal (hfinw i j)] at this
    exact this
  let ΓP : ℕ → ProbabilityMeasure (𝒴 × 𝒴) := fun N => ⟨Γ N, hΓp N⟩
  let GP : ProbabilityMeasure (𝒴 × 𝒴) := ⟨G, hGp⟩
  have hconv : Tendsto ΓP atTop (𝓝 GP) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto]
    intro f
    exact tendsto_lintegral_blk hα hβ hP hQ hPf hQf ws w hwlim hfinw hwα hwβ f
  have hAΓ : ∀ N, ∫⁻ w, ((a₁ w.1 : ℝ≥0∞) + a₂ w.2) ∂(Γ N) =
      ∫⁻ y, (a₁ y : ℝ≥0∞) ∂(αs N : Measure 𝒴) + ∫⁻ y, (a₂ y : ℝ≥0∞) ∂(βs N : Measure 𝒴) :=
    fun N => OTSCK.lintegral_sep_coupling a₁ a₂ ha₁.measurable ha₂.measurable _ _ _ (hΓ1 N)
      (hΓ2 N)
  have hAG : ∫⁻ w, ((a₁ w.1 : ℝ≥0∞) + a₂ w.2) ∂G =
      ∫⁻ y, (a₁ y : ℝ≥0∞) ∂(α : Measure 𝒴) + ∫⁻ y, (a₂ y : ℝ≥0∞) ∂(β : Measure 𝒴) :=
    OTSCK.lintegral_sep_coupling a₁ a₂ ha₁.measurable ha₂.measurable _ _ _ hG1 hG2
  have hcost : Tendsto (fun N => ∫⁻ w, k w.1 w.2 ∂(Γ N)) atTop (𝓝 (∫⁻ w, k w.1 w.2 ∂G)) := by
    have hop : ∀ U : Set (𝒴 × 𝒴), IsOpen U → G U ≤ liminf (fun i => Γ i U) atTop :=
      fun U hU => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hconv hU
    refine OTSCK.tendsto_lintegral_cost k hk a₁ a₂ ha₁ ha₂ hka hop ?_ ?_
    · simp_rw [hAΓ]; rw [hAG]; exact h₁.add h₂
    · rw [hAG]; exact hfin
  calc limsup (fun N => RWPI.SqrtLasso.transportCost k (αs N : Measure 𝒴) (βs N : Measure 𝒴))
        atTop ≤ limsup (fun N => ∫⁻ w, k w.1 w.2 ∂(Γ N)) atTop :=
        limsup_le_limsup (Eventually.of_forall hK)
    _ = ∫⁻ w, k w.1 w.2 ∂G := hcost.limsup_eq

end OTSCUsc

open OTSensitivity.Consist OTSCB OTSCUsc in
theorem solution {𝒴 : Type*}
    [TopologicalSpace 𝒴] [PolishSpace 𝒴] [MeasurableSpace 𝒴] [BorelSpace 𝒴]
    (k : 𝒴 → 𝒴 → ℝ≥0∞) (hk : Continuous (Function.uncurry k))
    (a₁ a₂ : 𝒴 → ℝ≥0) (ha : IsSeparateCostBound k a₁ a₂)
    (αs βs : ℕ → Measure 𝒴) [∀ N, IsProbabilityMeasure (αs N)]
    [∀ N, IsProbabilityMeasure (βs N)]
    (α β : Measure 𝒴) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (hα : WeakConv αs α) (hβ : WeakConv βs β)
    (h₁ : Tendsto (fun N => ∫⁻ y, (a₁ y : ℝ≥0∞) ∂(αs N)) atTop (𝓝 (∫⁻ y, (a₁ y : ℝ≥0∞) ∂α)))
    (h₁fin : ∫⁻ y, (a₁ y : ℝ≥0∞) ∂α ≠ ⊤)
    (h₂ : Tendsto (fun N => ∫⁻ y, (a₂ y : ℝ≥0∞) ∂(βs N)) atTop (𝓝 (∫⁻ y, (a₂ y : ℝ≥0∞) ∂β)))
    (h₂fin : ∫⁻ y, (a₂ y : ℝ≥0∞) ∂β ≠ ⊤) :
    limsup (fun N => RWPI.SqrtLasso.transportCost k (αs N) (βs N)) atTop ≤
      RWPI.SqrtLasso.transportCost k α β := by
  classical
  let := TopologicalSpace.upgradeIsCompletelyMetrizable 𝒴
  obtain ⟨ha₁, ha₂, hka⟩ := ha
  let As : ℕ → ProbabilityMeasure 𝒴 := fun n => ⟨αs n, inferInstance⟩
  let Bs : ℕ → ProbabilityMeasure 𝒴 := fun n => ⟨βs n, inferInstance⟩
  let A : ProbabilityMeasure 𝒴 := ⟨α, inferInstance⟩
  let B : ProbabilityMeasure 𝒴 := ⟨β, inferInstance⟩
  have hAs : Tendsto As atTop (𝓝 A) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto]; exact hα
  have hBs : Tendsto Bs atTop (𝓝 B) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto]; exact hβ
  have hfin : ∫⁻ y, (a₁ y : ℝ≥0∞) ∂α + ∫⁻ y, (a₂ y : ℝ≥0∞) ∂β ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨h₁fin, h₂fin⟩
  have key : ∀ γ : Measure (𝒴 × 𝒴), IsProbabilityMeasure γ → γ.map Prod.fst = α →
      γ.map Prod.snd = β →
      limsup (fun N => RWPI.SqrtLasso.transportCost k (αs N) (βs N)) atTop ≤
        ∫⁻ w, k w.1 w.2 ∂γ := by
    intro γ hγp h1 h2
    have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
    choose mP P i₀ hP hPf hPi₀ hPδ using fun n => OTSCAux.exists_null_frontier_partition α (hδ n)
    choose mQ Q j₀ hQ hQf hQj₀ hQδ using fun n => OTSCAux.exists_null_frontier_partition β (hδ n)
    set G : ℕ → Measure (𝒴 × 𝒴) := fun n =>
      blk (fun i j => γ (P n i ×ˢ Q n j)) α β (P n) (Q n)
    have hw := fun n => coupling_weights γ α β h1 h2 (hP n) (hQ n)
    have hG1 : ∀ n, (G n).map Prod.fst = α := fun n =>
      blk_map_fst _ α β (Q n) (hP n) (hw n).1 (hw n).2.2.2
    have hG2 : ∀ n, (G n).map Prod.snd = β := fun n =>
      blk_map_snd _ α β (P n) (hQ n) (hw n).2.1 (hw n).2.2.1
    have hGp : ∀ n, IsProbabilityMeasure (G n) := fun n =>
      isProbabilityMeasure_blk _ α β (Q n) (hP n) (hw n).1 (hw n).2.2.2
    have hAint : ∀ (μ : Measure (𝒴 × 𝒴)), μ.map Prod.fst = α → μ.map Prod.snd = β →
        ∫⁻ w, ((a₁ w.1 : ℝ≥0∞) + a₂ w.2) ∂μ =
          ∫⁻ y, (a₁ y : ℝ≥0∞) ∂α + ∫⁻ y, (a₂ y : ℝ≥0∞) ∂β :=
      fun μ h1 h2 => OTSCK.lintegral_sep_coupling a₁ a₂ ha₁.measurable ha₂.measurable μ α β h1 h2
    -- Level 2
    have hL2 : Tendsto (fun n => ∫⁻ w, k w.1 w.2 ∂(G n)) atTop (𝓝 (∫⁻ w, k w.1 w.2 ∂γ)) := by
      let GP : ℕ → ProbabilityMeasure (𝒴 × 𝒴) := fun n => ⟨G n, hGp n⟩
      let γP : ProbabilityMeasure (𝒴 × 𝒴) := ⟨γ, hγp⟩
      have hconv : Tendsto GP atTop (𝓝 γP) := by
        refine tendsto_of_forall_isClosed_limsup_le' fun F hF => ?_
        show limsup (fun n => G n F) atTop ≤ γ F
        have hbound : ∀ n, G n F ≤ γ (Metric.cthickening (1 / ((n : ℝ) + 1)) F) +
            α (P n (i₀ n)) + β (Q n (j₀ n)) := fun n =>
          blk_le_cthickening γ α β h1 h2 (hP n) (hQ n) (i₀ n) (j₀ n) (hPδ n) (hQδ n) F
        have hδlim : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hth : Tendsto (fun n : ℕ => γ (Metric.cthickening (1 / ((n : ℝ) + 1)) F)) atTop
            (𝓝 (γ F)) :=
          (tendsto_measure_cthickening_of_isClosed ⟨1, one_pos, measure_ne_top _ _⟩ hF).comp
            hδlim
        have hof : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
          have := (ENNReal.continuous_ofReal.tendsto 0).comp hδlim
          rw [ENNReal.ofReal_zero] at this
          exact this
        have hα0 : Tendsto (fun n => α (P n (i₀ n))) atTop (𝓝 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hof
            (fun n => zero_le) hPi₀
        have hβ0 : Tendsto (fun n => β (Q n (j₀ n))) atTop (𝓝 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hof
            (fun n => zero_le) hQj₀
        have hlim := (hth.add hα0).add hβ0
        rw [add_zero, add_zero] at hlim
        calc limsup (fun n => G n F) atTop
            ≤ limsup (fun n : ℕ => γ (Metric.cthickening (1 / ((n : ℝ) + 1)) F) +
                α (P n (i₀ n)) + β (Q n (j₀ n))) atTop :=
              limsup_le_limsup (Eventually.of_forall hbound)
          _ = γ F := hlim.limsup_eq
      have hop : ∀ U : Set (𝒴 × 𝒴), IsOpen U → γ U ≤ liminf (fun i => G i U) atTop :=
        fun U hU => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hconv hU
      refine OTSCK.tendsto_lintegral_cost k hk a₁ a₂ ha₁ ha₂ hka hop ?_ ?_
      · have : ∀ n, ∫⁻ w, ((a₁ w.1 : ℝ≥0∞) + a₂ w.2) ∂(G n) =
            ∫⁻ w, ((a₁ w.1 : ℝ≥0∞) + a₂ w.2) ∂γ := fun n => by
          rw [hAint _ (hG1 n) (hG2 n), hAint _ h1 h2]
        simp_rw [this]; exact tendsto_const_nhds
      · rw [hAint _ h1 h2]; exact hfin
    -- Level 1
    have hL1 : ∀ n, limsup (fun N => RWPI.SqrtLasso.transportCost k (αs N) (βs N)) atTop ≤
        ∫⁻ w, k w.1 w.2 ∂(G n) := fun n =>
      level1 k hk a₁ a₂ ha₁ ha₂ hka (αs := As) (βs := Bs) (α := A) (β := B) hAs hBs h₁ h₂ hfin
        γ h1 h2 (hP n) (hQ n) (hPf n) (hQf n)
    exact ge_of_tendsto' hL2 hL1
  exact le_iInf₂ fun γ hγ => key γ hγ.1 hγ.2.1 hγ.2.2
