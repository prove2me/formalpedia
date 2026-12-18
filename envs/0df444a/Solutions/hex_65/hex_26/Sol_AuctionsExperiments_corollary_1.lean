-- Prove2me | solution 1 for AuctionsExperiments.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:16:13.156328+00:00
-- url     : https://prove2.me/submissions/cb440848-00e2-441c-a899-51d54904f89c

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model
import Definitions.hex_e6.hex_68.Def_AuctionsExperiments_Payoff
import Definitions.hex_69.hex_dc.Def_AuctionsExperiments_Lehmann
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace AEL
open AuctionsExperiments
def GoodBid (E : ValueFamily) (β : ℝ → ℝ → ℝ) : Prop :=
  ∀ θ ∈ E.Θ, ContinuousOn (β θ) (E.I θ) ∧ StrictMonoOn (β θ) (E.I θ) ∧ ∀ v ∈ E.I θ, 0 ≤ β θ v
def payoff {X : Type*} [MeasurableSpace X] {Θ : Set ℝ} (D : MonotoneDP Θ) (q0 : Measure ℝ)
    (H : ℝ → Measure X) (σ : X → ℝ) : ℝ :=
  ∫ θ, ∫ x, D.u (σ x) θ ∂(H θ) ∂q0
def kap (e : EReal) : ℝ := if e = ⊤ then 2 else Real.arctan e.toReal
def GridRule (n : ℕ) (σ : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ g : Finset ℝ, ∀ x y : Fin n → ℝ, (∀ i, ∀ t ∈ g, (x i ≤ t ↔ y i ≤ t)) → σ x = σ y
end AEL
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace AEL.PB
open AuctionsExperiments Filter Topology
theorem f_nonneg (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) (v : ℝ) : 0 ≤ E.f θ v := by
  by_cases hv : v ∈ Ioo (E.vlo θ) (E.vhi θ)
  · exact (E.f_pos θ hθ v hv).le
  · exact (E.f_zero θ hθ v hv).ge
theorem f_measurable (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) : Measurable (E.f θ) := by
  classical
  have h : E.f θ = (Ioo (E.vlo θ) (E.vhi θ)).piecewise (E.f θ) (fun _ => 0) := by
    funext v
    by_cases hv : v ∈ Ioo (E.vlo θ) (E.vhi θ)
    · simp [hv]
    · simp [hv, E.f_zero θ hθ v hv]
  rw [h]
  exact ContinuousOn.measurable_piecewise (E.f_continuousOn θ hθ) continuousOn_const measurableSet_Ioo
theorem valueLaw_apply (E : ValueFamily) (θ : ℝ) (s : Set ℝ) :
    E.valueLaw θ s = ∫⁻ v in s, ENNReal.ofReal (E.f θ v) := by
  rw [ValueFamily.valueLaw, withDensity_apply']
end AEL.PB
namespace AEL
open AuctionsExperiments Filter Topology
theorem valueLaw_isProb (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) :
    IsProbabilityMeasure (E.valueLaw θ) :=
  ⟨by rw [PB.valueLaw_apply, Measure.restrict_univ, E.f_total θ hθ]⟩
theorem valueLaw_noAtoms (E : ValueFamily) (θ : ℝ) : NoAtoms (E.valueLaw θ) :=
  ⟨fun x => by rw [PB.valueLaw_apply]; exact setLIntegral_measure_zero _ _ (by simp)⟩
theorem valueLaw_compl_Ioo (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) :
    E.valueLaw θ (Ioo (E.vlo θ) (E.vhi θ))ᶜ = 0 := by
  rw [PB.valueLaw_apply]
  rw [setLIntegral_congr_fun measurableSet_Ioo.compl (g := fun _ => 0)
    (fun v hv => by simp [E.f_zero θ hθ v hv])]
  simp
theorem valueLaw_Iic (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) (v : ℝ) :
    E.valueLaw θ (Iic v) = ENNReal.ofReal (E.cdf θ v) := by
  have := valueLaw_isProb E hθ
  rw [ValueFamily.cdf, ENNReal.ofReal_toReal (measure_ne_top _ _)]
theorem valueLaw_Iio (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) (v : ℝ) :
    E.valueLaw θ (Iio v) = ENNReal.ofReal (E.cdf θ v) := by
  have : NullSingletonClass (E.valueLaw θ) := valueLaw_noAtoms E θ
  rw [← valueLaw_Iic E hθ, measure_congr Iio_ae_eq_Iic]
theorem cdf_monotone (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) : Monotone (E.cdf θ) := by
  have := valueLaw_isProb E hθ
  intro u v huv
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iic_subset_Iic.2 huv))
theorem cdf_continuous (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) : Continuous (E.cdf θ) := by
  have := valueLaw_isProb E hθ
  have : NullSingletonClass (E.valueLaw θ) := valueLaw_noAtoms E θ
  have hc : E.cdf θ = ProbabilityTheory.cdf (E.valueLaw θ) := by
    funext v; rw [ProbabilityTheory.cdf_eq_real]; rfl
  rw [hc]
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hm := ProbabilityTheory.monotone_cdf (E.valueLaw θ)
  rw [hm.continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
  have h1 := StieltjesFunction.measure_singleton (ProbabilityTheory.cdf (E.valueLaw θ)) x
  rw [ProbabilityTheory.measure_cdf, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero] at h1
  exact le_antisymm (hm.leftLim_le le_rfl) (by linarith)
theorem cdf_of_le_vlo (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) {v : ℝ} (hv : v ≤ E.vlo θ) :
    E.cdf θ v = 0 := by
  rw [ValueFamily.cdf, measure_mono_null _ (valueLaw_compl_Ioo E hθ)]
  · simp
  · intro x hx hx'; exact absurd (lt_of_le_of_lt (le_trans hx hv) hx'.1) (lt_irrefl _)
theorem cdf_of_vhi_le (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) {v : ℝ} (hv : E.vhi θ ≤ v) :
    E.cdf θ v = 1 := by
  have := valueLaw_isProb E hθ
  have : E.valueLaw θ (Iic v) = 1 := by
    rw [← prob_compl_eq_zero_iff measurableSet_Iic]
    refine measure_mono_null ?_ (valueLaw_compl_Ioo E hθ)
    intro x hx hx'; simp only [mem_compl_iff, mem_Iic, not_le] at hx
    exact absurd (lt_trans (lt_of_le_of_lt hv hx) hx'.2) (lt_irrefl _)
  rw [ValueFamily.cdf, this]; simp
theorem cdf_nonneg (E : ValueFamily) (θ v : ℝ) : 0 ≤ E.cdf θ v := ENNReal.toReal_nonneg
theorem cdf_le_one (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) (v : ℝ) : E.cdf θ v ≤ 1 := by
  have := valueLaw_isProb E hθ
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
theorem cdf_strictMonoOn (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) :
    StrictMonoOn (E.cdf θ) (Icc (E.vlo θ) (E.vhi θ)) := by
  have := valueLaw_isProb E hθ
  intro u hu v hv huv
  have hpos : 0 < E.valueLaw θ (Ioc u v) := by
    refine lt_of_lt_of_le ?_ (measure_mono Ioo_subset_Ioc_self)
    rw [PB.valueLaw_apply, setLIntegral_pos_iff (PB.f_measurable E hθ).ennreal_ofReal]
    have : Ioo u v ⊆ Function.support (fun v => ENNReal.ofReal (E.f θ v)) ∩ Ioo u v := by
      intro x hx
      refine ⟨?_, hx⟩
      simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact E.f_pos θ hθ x ⟨lt_of_le_of_lt hu.1 hx.1, lt_of_lt_of_le hx.2 hv.2⟩
    exact lt_of_lt_of_le (by simpa using huv) (measure_mono this)
  have hsplit : E.valueLaw θ (Iic v) = E.valueLaw θ (Iic u) + E.valueLaw θ (Ioc u v) := by
    rw [← measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, Iic_union_Ioc_eq_Iic huv.le]
  unfold ValueFamily.cdf
  rw [hsplit]
  exact ENNReal.toReal_strict_mono (by simp [measure_ne_top])
    (ENNReal.lt_add_right (measure_ne_top _ _) hpos.ne')
theorem cdf_pos (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) {v : ℝ} (hv : E.vlo θ < v) :
    0 < E.cdf θ v := by
  have h0 := E.vlo_lt_vhi θ hθ
  have := cdf_strictMonoOn E hθ ⟨le_rfl, h0.le⟩ ⟨le_min hv.le h0.le, min_le_right _ _⟩
    (lt_min hv h0)
  rw [cdf_of_le_vlo E hθ le_rfl] at this
  exact lt_of_lt_of_le this (cdf_monotone E hθ (min_le_left _ _))
theorem cdf_lt_one (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) {v : ℝ} (hv : v < E.vhi θ) :
    E.cdf θ v < 1 := by
  have h0 := E.vlo_lt_vhi θ hθ
  have := cdf_strictMonoOn E hθ ⟨le_max_right _ _, max_le hv.le h0.le⟩ ⟨h0.le, le_rfl⟩
    (max_lt hv h0)
  rw [cdf_of_vhi_le E hθ le_rfl] at this
  exact lt_of_le_of_lt (cdf_monotone E hθ (le_max_left _ _)) this
theorem bid_aemeasurable (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) : AEMeasurable (β θ) (E.valueLaw θ) := by
  classical
  have hm : Measurable ((E.I θ).piecewise (β θ) (fun _ => 0)) :=
    ContinuousOn.measurable_piecewise (hβ θ hθ).1 continuousOn_const measurableSet_Ico
  refine hm.aemeasurable.congr ?_
  have h0 : E.valueLaw θ (E.I θ)ᶜ = 0 := measure_mono_null
    (compl_subset_compl.2 Ioo_subset_Ico_self) (valueLaw_compl_Ioo E hθ)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with v hv
  simp only [mem_compl_iff, not_not] at hv
  simp [hv]
end AEL
namespace AEL.PB
open AuctionsExperiments Filter Topology
theorem valueLaw_compl_I (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) :
    E.valueLaw θ (E.I θ)ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.2 Ioo_subset_Ico_self) (valueLaw_compl_Ioo E hθ)
theorem bidLaw_apply (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) {s : Set ℝ} (hs : MeasurableSet s) :
    bidLaw E β θ s = E.valueLaw θ (β θ ⁻¹' s ∩ E.I θ) := by
  rw [bidLaw, Measure.map_apply_of_aemeasurable (bid_aemeasurable E β hβ hθ) hs,
    measure_inter_conull (valueLaw_compl_I E hθ)]
theorem bidLaw_null (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) {s : Set ℝ} (hs : MeasurableSet s) (h : ∀ v ∈ E.I θ, β θ v ∉ s) :
    bidLaw E β θ s = 0 := by
  rw [bidLaw_apply E β hβ hθ hs]
  convert measure_empty (μ := E.valueLaw θ)
  ext v; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
  exact fun h1 h2 => h v h2 h1
theorem vlo_mem_I (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) : E.vlo θ ∈ E.I θ :=
  ⟨le_rfl, E.vlo_lt_vhi θ hθ⟩
end AEL.PB
namespace AEL
open AuctionsExperiments Filter Topology
theorem bidLaw_isProb (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) : IsProbabilityMeasure (bidLaw E β θ) := by
  have := valueLaw_isProb E hθ
  exact Measure.isProbabilityMeasure_map (bid_aemeasurable E β hβ hθ)
theorem bidLaw_noAtoms (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) : NoAtoms (bidLaw E β θ) := by
  have : NullSingletonClass (E.valueLaw θ) := valueLaw_noAtoms E θ
  refine ⟨fun x => ?_⟩
  rw [PB.bidLaw_apply E β hβ hθ (measurableSet_singleton x)]
  refine Set.Subsingleton.measure_zero ?_ _
  intro u hu w hw
  exact (hβ θ hθ).2.1.injOn hu.2 hw.2 (hu.1.trans hw.1.symm)
theorem bidLaw_Iio_bot (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) : bidLaw E β θ (Iio (β θ (E.vlo θ))) = 0 :=
  PB.bidLaw_null E β hβ hθ measurableSet_Iio fun v hv h =>
    absurd ((hβ θ hθ).2.1.monotoneOn (PB.vlo_mem_I E hθ) hv hv.1) (not_le.2 h)
theorem bidLaw_Ioi_of_bound (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) (d : ℝ) (hd : ∀ w ∈ E.I θ, β θ w ≤ d) : bidLaw E β θ (Ioi d) = 0 :=
  PB.bidLaw_null E β hβ hθ measurableSet_Ioi fun v hv h => absurd (hd v hv) (not_le.2 h)
theorem leftInv_mem (E : ValueFamily) (β : ℝ → ℝ → ℝ) {θ : ℝ} (hθ : θ ∈ E.Θ) (x : ℝ) :
    leftInv E β θ x ∈ Icc (E.vlo θ) (E.vhi θ) := by
  unfold leftInv
  split_ifs with h
  · obtain ⟨w, hw⟩ := h
    exact ⟨le_csInf ⟨w, hw⟩ fun v hv => hv.1.1,
      (csInf_le ⟨E.vlo θ, fun v hv => hv.1.1⟩ hw).trans hw.1.2.le⟩
  · exact ⟨(E.vlo_lt_vhi θ hθ).le, le_rfl⟩
theorem leftInv_monotone (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) : Monotone (leftInv E β θ) := by
  intro x y hxy
  have hsub : {v | v ∈ E.I θ ∧ y ≤ β θ v} ⊆ {v | v ∈ E.I θ ∧ x ≤ β θ v} :=
    fun v hv => ⟨hv.1, hxy.trans hv.2⟩
  by_cases hy : ({v | v ∈ E.I θ ∧ y ≤ β θ v} : Set ℝ).Nonempty
  · have hx : ({v | v ∈ E.I θ ∧ x ≤ β θ v} : Set ℝ).Nonempty := hy.mono hsub
    simp only [leftInv, hx, hy, if_true]
    exact csInf_le_csInf ⟨E.vlo θ, fun v hv => hv.1.1⟩ hy hsub
  · have : leftInv E β θ y = E.vhi θ := by simp only [leftInv, hy, if_false]
    rw [this]; exact (leftInv_mem E β hθ x).2
end AEL
namespace AEL.PB
open AuctionsExperiments Filter Topology
theorem leftInv_le (E : ValueFamily) (β : ℝ → ℝ → ℝ) {θ : ℝ} {x v : ℝ} (hv : v ∈ E.I θ)
    (hx : x ≤ β θ v) : leftInv E β θ x ≤ v := by
  have hne : ({v | v ∈ E.I θ ∧ x ≤ β θ v} : Set ℝ).Nonempty := ⟨v, hv, hx⟩
  simp only [leftInv, hne, if_true]
  exact csInf_le ⟨E.vlo θ, fun v hv => hv.1.1⟩ ⟨hv, hx⟩
theorem le_bid_leftInv (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) {x : ℝ} (hL : leftInv E β θ x < E.vhi θ) :
    x ≤ β θ (leftInv E β θ x) := by
  set S : Set ℝ := {v | v ∈ E.I θ ∧ x ≤ β θ v} with hS
  have hne : S.Nonempty := by
    by_contra h
    simp only [leftInv, ← hS, h, if_false] at hL
    exact lt_irrefl _ hL
  have hL' : leftInv E β θ x = sInf S := by simp only [leftInv, ← hS, hne, if_true]
  have hLI : leftInv E β θ x ∈ E.I θ := ⟨(leftInv_mem E β hθ x).1, hL⟩
  have hcl : sInf S ∈ closure S := csInf_mem_closure hne ⟨E.vlo θ, fun v hv => hv.1.1⟩
  rw [← hL'] at hcl
  have hcont : ContinuousWithinAt (β θ) S (leftInv E β θ x) :=
    ((hβ θ hθ).1 _ hLI).mono fun v hv => hv.1
  have : (𝓝[S] (leftInv E β θ x)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun v hv => hv.2)
theorem le_bid_iff (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) {x v : ℝ} (hv : v ∈ E.I θ) : x ≤ β θ v ↔ leftInv E β θ x ≤ v := by
  refine ⟨leftInv_le E β hv, fun h => ?_⟩
  have hL : leftInv E β θ x < E.vhi θ := lt_of_le_of_lt h hv.2
  exact (le_bid_leftInv E β hβ hθ hL).trans
    ((hβ θ hθ).2.1.monotoneOn ⟨(leftInv_mem E β hθ x).1, hL⟩ hv h)
theorem bid_lt_iff (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) {x v : ℝ} (hv : v ∈ E.I θ) : β θ v < x ↔ v < leftInv E β θ x := by
  rw [← not_le, ← not_le, le_bid_iff E β hβ hθ hv]
theorem continuous_of_monotone_Icc (f : ℝ → ℝ) (hf : Monotone f) {p q : ℝ} (hpq : p < q)
    (h1 : ∀ x, f x ∈ Icc p q) (h2 : ∀ y ∈ Ioo p q, ∃ x, f x = y) : Continuous f := by
  let g : ℝ → Icc p q := fun x => ⟨f x, h1 x⟩
  have hg : Monotone g := fun x y hxy => hf hxy
  have hd : DenseRange g := by
    refine Dense.mono (s₁ := {y : Icc p q | y.1 ∈ Ioo p q}) ?_ ?_
    · rintro y hy
      obtain ⟨x, hx⟩ := h2 y.1 hy
      exact ⟨x, Subtype.ext hx⟩
    · rw [Subtype.dense_iff]
      have : ((↑) '' {y : Icc p q | y.1 ∈ Ioo p q} : Set ℝ) = Ioo p q := by
        ext z; constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · intro hz; exact ⟨⟨z, Ioo_subset_Icc_self hz⟩, hz, rfl⟩
      rw [this, closure_Ioo hpq.ne]
  exact continuous_subtype_val.comp (hg.continuous_of_denseRange hd)
end AEL.PB
namespace AEL
open AuctionsExperiments Filter Topology
theorem leftInv_bid (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) {v : ℝ} (hv : v ∈ E.I θ) : leftInv E β θ (β θ v) = v := by
  refine le_antisymm (PB.leftInv_le E β hv le_rfl) ?_
  by_contra h
  rw [not_le] at h
  have hLI : leftInv E β θ (β θ v) ∈ E.I θ := ⟨(leftInv_mem E β hθ _).1, h.trans hv.2⟩
  have := (PB.le_bid_iff E β hβ hθ hLI).2 le_rfl
  exact absurd ((hβ θ hθ).2.1 hLI hv h) (not_lt.2 this)
theorem leftInv_continuous (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) : Continuous (leftInv E β θ) :=
  PB.continuous_of_monotone_Icc _ (leftInv_monotone E β hβ hθ) (E.vlo_lt_vhi θ hθ)
    (leftInv_mem E β hθ) fun y hy => ⟨β θ y, leftInv_bid E β hβ hθ (Ioo_subset_Ico_self hy)⟩
theorem leftInv_of_le (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) {x : ℝ} (hx : x ≤ β θ (E.vlo θ)) : leftInv E β θ x = E.vlo θ :=
  le_antisymm (PB.leftInv_le E β (PB.vlo_mem_I E hθ) hx) (leftInv_mem E β hθ x).1
theorem bid_le_extBid_top (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) {v : ℝ} (hv : v ∈ E.I θ) : (β θ v : EReal) ≤ extBid E β θ (E.vhi θ) := by
  simp only [extBid, lt_irrefl, if_false]
  exact le_sSup ⟨v, hv, rfl⟩
theorem leftInv_of_ge (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) {x : ℝ} (hx : extBid E β θ (E.vhi θ) ≤ (x : EReal)) :
    leftInv E β θ x = E.vhi θ := by
  have : ¬ ({v | v ∈ E.I θ ∧ x ≤ β θ v} : Set ℝ).Nonempty := by
    rintro ⟨w, hw, hxw⟩
    obtain ⟨w', hw1, hw2⟩ := exists_between hw.2
    have hw' : w' ∈ E.I θ := ⟨hw.1.trans hw1.le, hw2⟩
    have h1 := (hβ θ hθ).2.1 hw hw' hw1
    have h2 := (bid_le_extBid_top E β hβ hθ hw').trans hx
    have h3 : β θ w' ≤ x := by exact_mod_cast h2
    linarith
  simp only [leftInv, this, if_false]
theorem leftInv_interior (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) {x : ℝ} (h1 : β θ (E.vlo θ) < x) (h2 : (x : EReal) < extBid E β θ (E.vhi θ)) :
    leftInv E β θ x ∈ Ioo (E.vlo θ) (E.vhi θ) ∧ β θ (leftInv E β θ x) = x := by
  simp only [extBid, lt_irrefl, if_false] at h2
  obtain ⟨_, ⟨w, hw, rfl⟩, hxw⟩ := lt_sSup_iff.1 h2
  have hxw' : x < β θ w := EReal.coe_lt_coe_iff.1 hxw
  have hsub : Icc (E.vlo θ) w ⊆ E.I θ := fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 hw.2⟩
  obtain ⟨v, hv, hvx⟩ := intermediate_value_Icc hw.1 ((hβ θ hθ).1.mono hsub) ⟨h1.le, hxw'.le⟩
  have hvI := hsub hv
  rw [← hvx, leftInv_bid E β hβ hθ hvI]
  refine ⟨⟨lt_of_le_of_ne hv.1 ?_, hvI.2⟩, rfl⟩
  rintro rfl; exact lt_irrefl _ (hvx ▸ h1)
end AEL
namespace AEL
open AuctionsExperiments Filter Topology
theorem extBid_of_lt (E : ValueFamily) (β : ℝ → ℝ → ℝ) {θ v : ℝ} (hv : v < E.vhi θ) :
    extBid E β θ v = (β θ v : EReal) := by
  simp [extBid, hv]
end AEL
namespace AEL.PB
open AuctionsExperiments Filter Topology
theorem valueLaw_Ioo_pos (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) {u v : ℝ}
    (hu : E.vlo θ ≤ u) (hv : v ≤ E.vhi θ) (huv : u < v) : 0 < E.valueLaw θ (Ioo u v) := by
  rw [PB.valueLaw_apply, setLIntegral_pos_iff (PB.f_measurable E hθ).ennreal_ofReal]
  have : Ioo u v ⊆ Function.support (fun v => ENNReal.ofReal (E.f θ v)) ∩ Ioo u v := by
    intro x hx
    refine ⟨?_, hx⟩
    simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact E.f_pos θ hθ x ⟨lt_of_le_of_lt hu hx.1, lt_of_lt_of_le hx.2 hv⟩
  exact lt_of_lt_of_le (by simpa using huv) (measure_mono this)
theorem extBid_top (E : ValueFamily) (β : ℝ → ℝ → ℝ) (θ : ℝ) :
    extBid E β θ (E.vhi θ) = sSup ((fun w => (β θ w : EReal)) '' E.I θ) := by
  simp [extBid]
theorem extBid_monotoneOn_Ici (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) : MonotoneOn (extBid E β θ) (Ici (E.vlo θ)) := by
  intro u hu v hv huv
  by_cases hv' : v < E.vhi θ
  · rw [extBid_of_lt E β hv', extBid_of_lt E β (lt_of_le_of_lt huv hv')]
    exact EReal.coe_le_coe_iff.2
      ((hβ θ hθ).2.1.monotoneOn ⟨hu, lt_of_le_of_lt huv hv'⟩ ⟨hv, hv'⟩ huv)
  · have hv2 : extBid E β θ v = extBid E β θ (E.vhi θ) := by
      simp only [extBid, hv', lt_irrefl, if_false]
    rw [hv2]
    by_cases hu' : u < E.vhi θ
    · rw [extBid_of_lt E β hu']; exact bid_le_extBid_top E β hβ hθ ⟨hu, hu'⟩
    · simp only [extBid, hu', lt_irrefl, if_false, le_refl]
end AEL.PB
namespace AEL
open AuctionsExperiments Filter Topology
theorem extBid_monotoneOn (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) : MonotoneOn (extBid E β θ) (Icc (E.vlo θ) (E.vhi θ)) :=
  (PB.extBid_monotoneOn_Ici E β hβ hθ).mono Icc_subset_Ici_self
theorem extBid_continuousOn (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) : ContinuousOn (extBid E β θ) (Icc (E.vlo θ) (E.vhi θ)) := by
  intro v hv
  have h0 := E.vlo_lt_vhi θ hθ
  rcases lt_or_eq_of_le hv.2 with hlt | heq
  · have h1 : ContinuousWithinAt (fun w => (β θ w : EReal)) (E.I θ) v :=
      continuous_coe_real_ereal.continuousAt.comp_continuousWithinAt ((hβ θ hθ).1 v ⟨hv.1, hlt⟩)
    have h2 : ContinuousWithinAt (extBid E β θ) (E.I θ) v :=
      h1.congr (fun w hw => extBid_of_lt E β hw.2) (extBid_of_lt E β hlt)
    refine h2.mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Iio (E.vhi θ), isOpen_Iio, hlt, fun x hx => ⟨hx.2.1, hx.1⟩⟩
  · subst heq
    rw [← Ico_insert_right h0.le, continuousWithinAt_insert_self, ContinuousWithinAt,
      nhdsWithin_Ico_eq_nhdsLT h0]
    let g : ℝ → EReal := fun x => extBid E β θ (max x (E.vlo θ))
    have hg : Monotone g := fun x y hxy =>
      PB.extBid_monotoneOn_Ici E β hβ hθ (le_max_right x (E.vlo θ)) (le_max_right y (E.vlo θ))
        (max_le_max hxy le_rfl)
    have hlim := hg.tendsto_nhdsLT (E.vhi θ)
    have himg : g '' Iio (E.vhi θ) = (fun w => (β θ w : EReal)) '' E.I θ := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨max x (E.vlo θ), ⟨le_max_right _ _, max_lt hx h0⟩, ?_⟩
        simp only [g, extBid_of_lt E β (max_lt hx h0)]
      · rintro ⟨w, hw, rfl⟩
        refine ⟨w, hw.2, ?_⟩
        simp only [g, max_eq_left hw.1, extBid_of_lt E β hw.2]
    rw [himg, ← PB.extBid_top] at hlim
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT h0] with x hx
    simp only [g, max_eq_left hx.1.le]
theorem cdfOf_bidLaw (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) (x : ℝ) : cdfOf (bidLaw E β θ) x = E.cdf θ (leftInv E β θ x) := by
  have : NullSingletonClass (E.valueLaw θ) := valueLaw_noAtoms E θ
  set L := leftInv E β θ x
  have hT : bidLaw E β θ (Iic x) = ENNReal.ofReal (E.cdf θ L) := by
    rw [PB.bidLaw_apply E β hβ hθ measurableSet_Iic]
    refine le_antisymm ?_ ?_
    · rw [← valueLaw_Iic E hθ L]
      refine measure_mono fun v hv => ?_
      simp only [mem_inter_iff, mem_preimage, mem_Iic] at hv ⊢
      rcases lt_or_eq_of_le hv.1 with h | h
      · exact ((PB.bid_lt_iff E β hβ hθ hv.2).1 h).le
      · have h' : leftInv E β θ (β θ v) = v := leftInv_bid E β hβ hθ hv.2
        rw [h] at h'; exact h'.ge
    · rw [← valueLaw_Iio E hθ L, ← measure_inter_conull (s := Iio L) (PB.valueLaw_compl_I E hθ)]
      refine measure_mono fun v hv => ?_
      exact ⟨((PB.bid_lt_iff E β hβ hθ hv.2).2 hv.1).le, hv.2⟩
  rw [cdfOf, hT, ENNReal.toReal_ofReal (cdf_nonneg E θ L)]
theorem bidLaw_Iic (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) (x : ℝ) :
    bidLaw E β θ (Iic x) = ENNReal.ofReal (cdfOf (bidLaw E β θ) x) := by
  have := bidLaw_isProb E β hβ hθ
  rw [cdfOf, ENNReal.ofReal_toReal (measure_ne_top _ _)]
theorem bidLaw_Iio (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) (x : ℝ) :
    bidLaw E β θ (Iio x) = ENNReal.ofReal (cdfOf (bidLaw E β θ) x) := by
  have : NullSingletonClass (bidLaw E β θ) := bidLaw_noAtoms E β hβ hθ
  rw [← bidLaw_Iic E β hβ hθ, measure_congr Iio_ae_eq_Iic]
end AEL
namespace AEL.PB
open AuctionsExperiments Filter Topology
theorem bid_mem_support (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) {v : ℝ} (hv : v ∈ E.I θ) : β θ v ∈ (bidLaw E β θ).support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  refine lt_of_lt_of_le ?_ (measure_mono (interior_subset (s := U)))
  have hU' : interior U ∈ 𝓝 (β θ v) := interior_mem_nhds.2 hU
  rw [bidLaw_apply E β hβ hθ isOpen_interior.measurableSet]
  have h1 : β θ ⁻¹' interior U ∈ 𝓝[E.I θ] v := (hβ θ hθ).1 v hv hU'
  have h2 : β θ ⁻¹' interior U ∈ 𝓝[≥] v := by
    rw [← nhdsWithin_Ico_eq_nhdsGE hv.2]
    exact nhdsWithin_mono _ (fun w (hw : w ∈ Ico v (E.vhi θ)) =>
      (⟨hv.1.trans hw.1, hw.2⟩ : w ∈ E.I θ)) h1
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 h2
  have hsub2 : Ioo v (min u (E.vhi θ)) ⊆ β θ ⁻¹' interior U ∩ E.I θ := fun w hw =>
    ⟨hsub (show w ∈ Ico v u from ⟨hw.1.le, lt_of_lt_of_le hw.2 (min_le_left _ _)⟩), hv.1.trans hw.1.le,
      lt_of_lt_of_le hw.2 (min_le_right _ _)⟩
  exact lt_of_lt_of_le (valueLaw_Ioo_pos E hθ hv.1 (min_le_right u (E.vhi θ))
    (lt_min hu hv.2)) (measure_mono hsub2)
theorem support_le_top (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) {b : ℝ} (hb : b ∈ (bidLaw E β θ).support) :
    (b : EReal) ≤ extBid E β θ (E.vhi θ) := by
  by_contra h
  rw [not_le] at h
  obtain ⟨d, hd1, hd2⟩ := EReal.lt_iff_exists_real_btwn.1 h
  have hbd : ∀ w ∈ E.I θ, β θ w ≤ d := fun w hw =>
    EReal.coe_le_coe_iff.1 ((bid_le_extBid_top E β hβ hθ hw).trans hd1.le)
  have h0 := bidLaw_Ioi_of_bound E β hβ hθ d hbd
  exact (Measure.notMem_support_iff_exists.2
    ⟨Ioi d, Ioi_mem_nhds (EReal.coe_lt_coe_iff.1 hd2), h0⟩) hb
end AEL.PB
namespace AEL
open AuctionsExperiments Filter Topology
theorem rightInv_bidLaw (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) {u : ℝ} (hu : u ∈ Icc (E.vlo θ) (E.vhi θ)) :
    rightInv (bidLaw E β θ) (E.cdf θ u) = extBid E β θ u := by
  set G := bidLaw E β θ
  have hiff : ∀ b : ℝ, cdfOf G b ≤ E.cdf θ u ↔ leftInv E β θ b ≤ u := fun b => by
    rw [cdfOf_bidLaw E β hβ hθ]
    exact (cdf_strictMonoOn E hθ).le_iff_le (leftInv_mem E β hθ b) hu
  have hvlo := PB.vlo_mem_I E hθ
  have hne : ({b | b ∈ G.support ∧ cdfOf G b ≤ E.cdf θ u} : Set ℝ).Nonempty :=
    ⟨β θ (E.vlo θ), PB.bid_mem_support E β hβ hθ hvlo,
      (hiff _).2 ((leftInv_bid E β hβ hθ hvlo).symm ▸ hu.1)⟩
  simp only [rightInv, hne, if_true]
  rcases lt_or_eq_of_le hu.2 with hlt | heq
  · have huI : u ∈ E.I θ := ⟨hu.1, hlt⟩
    rw [extBid_of_lt E β hlt]
    refine le_antisymm (sSup_le ?_) (le_sSup ⟨β θ u, ⟨PB.bid_mem_support E β hβ hθ huI,
      (hiff _).2 (leftInv_bid E β hβ hθ huI).le⟩, rfl⟩)
    rintro _ ⟨b, hb, rfl⟩
    exact EReal.coe_le_coe_iff.2 ((PB.le_bid_iff E β hβ hθ huI).2 ((hiff b).1 hb.2))
  · subst heq
    refine le_antisymm (sSup_le ?_) ?_
    · rintro _ ⟨b, hb, rfl⟩
      exact PB.support_le_top E β hβ hθ hb.1
    · rw [PB.extBid_top]
      refine sSup_le_sSup ?_
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨β θ w, ⟨PB.bid_mem_support E β hβ hθ hw, (hiff _).2 (leftInv_mem E β hθ _).2⟩, rfl⟩
theorem lemma_1 (E : ValueFamily) (b b' : ℝ → ℝ → ℝ)
    (hb : ∀ θ ∈ E.Θ, ContinuousOn (b θ) (E.I θ) ∧ StrictMonoOn (b θ) (E.I θ) ∧
      ∀ v ∈ E.I θ, 0 ≤ b θ v)
    (hb' : ∀ θ ∈ E.Θ, ContinuousOn (b' θ) (E.I θ) ∧ StrictMonoOn (b' θ) (E.I θ) ∧
      ∀ v ∈ E.I θ, 0 ≤ b' θ v) :
    MoreAccurate E.Θ (bidLaw E b) (bidLaw E b') ↔
      ∀ θ ∈ E.Θ, ∀ θ' ∈ E.Θ, θ' < θ → ∀ x : ℝ, 0 ≤ x →
        extBid E b θ' (leftInv E b' θ' x) ≤ extBid E b θ (leftInv E b' θ x) := by
  have key : ∀ θ ∈ E.Θ, ∀ x : ℝ,
      rightInv (bidLaw E b θ) (cdfOf (bidLaw E b' θ) x) = extBid E b θ (leftInv E b' θ x) :=
    fun θ hθ x => by
      rw [cdfOf_bidLaw E b' hb' hθ, rightInv_bidLaw E b hb hθ (leftInv_mem E b' hθ x)]
  unfold MoreAccurate
  constructor
  · intro h θ hθ θ' hθ' hlt x hx
    rw [← key θ hθ, ← key θ' hθ']; exact h θ hθ θ' hθ' hlt x hx
  · intro h θ hθ θ' hθ' hlt x hx
    rw [key θ hθ, key θ' hθ']; exact h θ hθ θ' hθ' hlt x hx
theorem LRle_setwise {μ ν : Measure ℝ} (h : LRle μ ν) {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : ∀ x ∈ A, ∀ y ∈ B, x ≤ y) : μ B * ν A ≤ μ A * ν B := by
  obtain ⟨ρ, g, k, hg, hk, rfl, rfl, hgk⟩ := h
  rw [withDensity_apply _ hA, withDensity_apply _ hB, withDensity_apply _ hA,
    withDensity_apply _ hB]
  calc (∫⁻ y in B, g y ∂ρ) * ∫⁻ x in A, k x ∂ρ
      = ∫⁻ y in B, ∫⁻ x in A, g y * k x ∂ρ ∂ρ := by
        rw [← lintegral_mul_const _ hg]
        refine lintegral_congr fun y => ?_
        rw [lintegral_const_mul _ hk]
    _ ≤ ∫⁻ y in B, ∫⁻ x in A, g x * k y ∂ρ ∂ρ :=
        setLIntegral_mono' hB fun y hy => setLIntegral_mono' hA fun x hx => hgk x y (hAB x hx y hy)
    _ = (∫⁻ x in A, g x ∂ρ) * ∫⁻ y in B, k y ∂ρ := by
        rw [← lintegral_const_mul _ hk]
        refine lintegral_congr fun y => ?_
        rw [lintegral_mul_const _ hg]
theorem LRle_Iic {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : LRle μ ν) (x : ℝ) : ν (Iic x) ≤ μ (Iic x) := by
  have h1 := LRle_setwise (A := Iic x) (B := Ioi x) h measurableSet_Iic measurableSet_Ioi
    (fun a ha b hb => le_trans (mem_Iic.1 ha) (mem_Ioi.1 hb).le)
  rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic,
    prob_compl_eq_one_sub measurableSet_Iic] at h1
  have ha : μ (Iic x) ≤ 1 := prob_le_one
  have hc : ν (Iic x) ≤ 1 := prob_le_one
  calc ν (Iic x) = ((1 - μ (Iic x)) + μ (Iic x)) * ν (Iic x) := by
        rw [tsub_add_cancel_of_le ha, one_mul]
    _ = (1 - μ (Iic x)) * ν (Iic x) + μ (Iic x) * ν (Iic x) := add_mul _ _ _
    _ ≤ μ (Iic x) * (1 - ν (Iic x)) + μ (Iic x) * ν (Iic x) := add_le_add h1 le_rfl
    _ = μ (Iic x) := by rw [← mul_add, tsub_add_cancel_of_le hc, mul_one]
end AEL
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace AEL.PR
open AuctionsExperiments
theorem rank_val_zero {n : ℕ} (tb : TieBreak n) (b : Fin n → ℝ) (i : Fin n)
    (h : ∀ j, j ≠ i → b j < b i) : (tb.rank b i).val = 0 := by
  by_contra hne
  set j := (tb.rank b).symm ⟨0, by omega⟩ with hj
  have hji : j ≠ i := by
    intro h'
    apply hne
    have : tb.rank b j = ⟨0, by omega⟩ := by simp [hj]
    rw [h'] at this; rw [this]
  have := tb.consistent b i j (h j hji)
  have h0 : tb.rank b j = ⟨0, by omega⟩ := by simp [hj]
  rw [h0] at this
  exact absurd this (by simp [Fin.lt_def])
theorem rank_val_ne_zero {n : ℕ} (tb : TieBreak n) (b : Fin n → ℝ) (i j : Fin n)
    (h : b i < b j) : (tb.rank b i).val ≠ 0 := by
  have := tb.consistent b j i h
  rw [Fin.lt_def] at this
  omega
theorem rank_val_last {n : ℕ} (tb : TieBreak n) (b : Fin n → ℝ) (i : Fin n)
    (h : ∀ j, j ≠ i → b i < b j) : (tb.rank b i).val + 1 = n := by
  have hi := (tb.rank b i).isLt
  by_contra hne
  set j := (tb.rank b).symm ⟨n - 1, by omega⟩ with hj
  have h0 : tb.rank b j = ⟨n - 1, by omega⟩ := by simp [hj]
  have hji : j ≠ i := by
    intro h'
    apply hne
    rw [h'] at h0; rw [h0]; simp; omega
  have := tb.consistent b j i (h j hji)
  rw [h0, Fin.lt_def] at this
  simp at this
  omega
theorem orderStat_one_of_max {n : ℕ} (b : Fin n → ℝ) (i : Fin n)
    (h : ∀ j, j ≠ i → b j < b i) : orderStat b 1 = b i := by
  have hn : 1 ≤ n := by have := i.isLt; omega
  unfold orderStat
  rw [dif_pos ⟨le_refl 1, hn⟩]
  set k := Tuple.sort b ⟨n - 1, by omega⟩ with hk
  by_contra hne
  have hki : k ≠ i := fun h' => hne (by rw [h'])
  have hlt := h k hki
  have hmono := Tuple.monotone_sort b
  set m := (Tuple.sort b).symm i
  have hm : m ≤ ⟨n - 1, by omega⟩ := by rw [Fin.le_def]; simp; omega
  have := hmono hm
  simp only [Function.comp_apply, m, Equiv.apply_symm_apply] at this
  linarith
theorem orderStat_n_of_min {n : ℕ} (b : Fin n → ℝ) (i : Fin n)
    (h : ∀ j, j ≠ i → b i < b j) : orderStat b n = b i := by
  have hn : 1 ≤ n := by have := i.isLt; omega
  unfold orderStat
  rw [dif_pos ⟨hn, le_refl n⟩]
  set k := Tuple.sort b ⟨n - n, by omega⟩ with hk
  by_contra hne
  have hki : k ≠ i := fun h' => hne (by rw [h'])
  have hlt := h k hki
  have hmono := Tuple.monotone_sort b
  set m := (Tuple.sort b).symm i
  have hm : (⟨n - n, by omega⟩ : Fin n) ≤ m := by rw [Fin.le_def]; simp
  have := hmono hm
  simp only [Function.comp_apply, m, Equiv.apply_symm_apply] at this
  linarith
theorem envelope_integral {U P : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hP : Continuous P)
    (hPm : Monotone P) (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∀ x, P x ≤ 1)
    (hU : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      (y - x) * P x ≤ U y - U x ∧ U y - U x ≤ (y - x) * P y) (ha : U a = 0) :
    U b = ∫ t in a..b, P t := by
  set D : ℝ → ℝ := fun x => U x - ∫ t in a..x, P t with hD
  have hint : ∀ x y : ℝ, IntervalIntegrable P volume x y := fun x y => hP.intervalIntegrable x y
  have key : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → |D y - D x| ≤ (y - x) * (P y - P x) := by
    intro x hx y hy hxy
    have h1 : (∫ t in a..y, P t) - ∫ t in a..x, P t = ∫ t in x..y, P t :=
      intervalIntegral.integral_interval_sub_left (hint a y) (hint a x)
    have h2 : ∫ t in x..y, P x ≤ ∫ t in x..y, P t :=
      intervalIntegral.integral_mono_on hxy intervalIntegrable_const (hint x y)
        (fun t ht => hPm ht.1)
    have h3 : ∫ t in x..y, P t ≤ ∫ t in x..y, P y :=
      intervalIntegral.integral_mono_on hxy (hint x y) intervalIntegrable_const
        (fun t ht => hPm ht.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2 h3
    obtain ⟨hu1, hu2⟩ := hU x hx y hy hxy
    simp only [hD]
    rw [abs_le]
    constructor <;> nlinarith
  have key' : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |D y - D x| ≤ |y - x| := by
    intro x hx y hy
    rcases le_total x y with hxy | hxy
    · have := key x hx y hy hxy
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ y - x)]
      have := hP1 y; have := hP0 x
      nlinarith
    · have := key y hy x hx hxy
      rw [abs_sub_comm, abs_sub_comm y x, abs_of_nonneg (by linarith : (0:ℝ) ≤ x - y)]
      have := hP1 x; have := hP0 y
      nlinarith
  have hcont : ContinuousOn D (Icc a b) := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun {y} hy hyx => ?_⟩
    rw [Real.dist_eq] at hyx ⊢
    exact lt_of_le_of_lt (key' x hx y hy) hyx
  have hderiv : ∀ x ∈ Ico a b, HasDerivWithinAt D 0 (Ici x) x := by
    intro x hx
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have e1 : ∀ᶠ y in nhdsWithin x (Ici x), y ∈ Ici x := self_mem_nhdsWithin
    have e2 : ∀ᶠ y in nhdsWithin x (Ici x), y < b :=
      nhdsWithin_le_nhds (Iio_mem_nhds hx.2)
    have e3 : ∀ᶠ y in nhdsWithin x (Ici x), P y ∈ Metric.ball (P x) c :=
      nhdsWithin_le_nhds ((hP.tendsto x).eventually (Metric.ball_mem_nhds _ hc))
    filter_upwards [e1, e2, e3] with y hy1 hy2 hy3
    have hy1 : x ≤ y := hy1
    rw [Metric.mem_ball, Real.dist_eq] at hy3
    have hk := key x ⟨hx.1, hx.2.le⟩ y ⟨hx.1.trans hy1, hy2.le⟩ hy1
    simp only [smul_zero, sub_zero, Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ y - x)]
    have : P y - P x ≤ c := (abs_lt.mp hy3).2.le
    calc |D y - D x| ≤ (y - x) * (P y - P x) := hk
      _ ≤ (y - x) * c := mul_le_mul_of_nonneg_left this (by linarith)
      _ = c * (y - x) := by ring
  have := constant_of_has_deriv_right_zero hcont hderiv b ⟨hab, le_refl b⟩
  simp only [hD, intervalIntegral.integral_same, sub_zero, ha] at this
  linarith
theorem upd_isProb {n : ℕ} (F : Measure ℝ) [IsProbabilityMeasure F] (i : Fin n) (v : ℝ)
    (j : Fin n) : IsProbabilityMeasure (Function.update (fun _ : Fin n => F) i (Measure.dirac v) j) := by
  rcases eq_or_ne j i with rfl | h
  · rw [Function.update_self]; infer_instance
  · rw [Function.update_of_ne h]; infer_instance
theorem iidGiven_box {n : ℕ} (F : Measure ℝ) [IsProbabilityMeasure F] (i : Fin n) (v : ℝ)
    (s : Set ℝ) :
    iidGiven F i v (Set.univ.pi (Function.update (fun _ => s) i univ)) = F s ^ (n - 1) := by
  have := upd_isProb F i v
  unfold iidGiven
  rw [Measure.pi_pi]
  have : ∀ j, (Function.update (fun _ : Fin n => F) i (Measure.dirac v) j)
      (Function.update (fun _ => s) i univ j) = Function.update (fun _ => F s) i 1 j := by
    intro j
    rcases eq_or_ne j i with rfl | h
    · simp
    · simp [Function.update_of_ne h]
  simp_rw [this]
  rw [Finset.prod_update_of_mem (Finset.mem_univ i), one_mul, Finset.prod_const]
  congr 1
  rw [Finset.card_sdiff_of_subset (by simp)]
  simp
theorem iidGiven_ae {n : ℕ} (F : Measure ℝ) [IsProbabilityMeasure F] (i : Fin n) (v : ℝ)
    (S : Set ℝ) (hS : F Sᶜ = 0) :
    ∀ᵐ w ∂ iidGiven F i v, w i = v ∧ ∀ j, j ≠ i → w j ∈ S := by
  have := upd_isProb F i v
  have h1 : ∀ᵐ w ∂ iidGiven F i v, w i = v := by
    rw [ae_iff]
    have := Measure.pi_eval_preimage_null (Function.update (fun _ : Fin n => F) i (Measure.dirac v))
      (i := i) (s := {v}ᶜ) (by simp)
    exact this
  have h2 : ∀ᵐ w ∂ iidGiven F i v, ∀ j, j ≠ i → w j ∈ S := by
    rw [ae_all_iff]
    intro j
    rcases eq_or_ne j i with rfl | hj
    · exact Filter.Eventually.of_forall (fun w h => absurd rfl h)
    · have : ∀ᵐ w ∂ iidGiven F i v, w j ∈ S := by
        rw [ae_iff]
        exact Measure.pi_eval_preimage_null
          (Function.update (fun _ : Fin n => F) i (Measure.dirac v)) (i := j) (s := Sᶜ) (by
          rw [Function.update_of_ne hj]; exact hS)
      filter_upwards [this] with w hw _ using hw
  filter_upwards [h1, h2] with w hw1 hw2 using ⟨hw1, hw2⟩
theorem lintegral_iidGiven_eq_insertNth {m : ℕ} (F : Measure ℝ) [IsProbabilityMeasure F]
    (i : Fin (m + 1)) (v : ℝ) (f : (Fin (m + 1) → ℝ) → ℝ≥0∞) :
    ∫⁻ w, f w ∂ iidGiven F i v = ∫⁻ y, f (i.insertNth v y) ∂ Measure.pi (fun _ : Fin m => F) := by
  have := upd_isProb F i v
  have hmp := (measurePreserving_piFinSuccAbove
    (Function.update (fun _ : Fin (m + 1) => F) i (Measure.dirac v)) i).symm
  unfold iidGiven
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  have hpi : (fun j : Fin m => Function.update (fun _ : Fin (m + 1) => F) i (Measure.dirac v)
      (i.succAbove j)) = fun _ => F := by
    funext j; rw [Function.update_of_ne (Fin.succAbove_ne i j)]
  rw [hpi, Function.update_self, Measure.dirac_prod,
    (measurableEmbedding_prodMk_left v).lintegral_map]
  rfl
theorem lintegral_iidGiven_indep {n : ℕ} (F : Measure ℝ) [IsProbabilityMeasure F] (i : Fin n)
    (f : (Fin n → ℝ) → ℝ≥0∞) (hf : ∀ w t, f (Function.update w i t) = f w) (v v' : ℝ) :
    ∫⁻ w, f w ∂ iidGiven F i v = ∫⁻ w, f w ∂ iidGiven F i v' := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [lintegral_iidGiven_eq_insertNth, lintegral_iidGiven_eq_insertNth]
    congr 1
    funext y
    have : (i.insertNth v' y : Fin (m + 1) → ℝ) = Function.update (i.insertNth v y) i v' :=
      (Fin.update_insertNth (α := fun _ => ℝ) i v v' y).symm
    rw [this, hf]
section Mech
variable (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ)
include hθ in
theorem good_ae {n : ℕ} (i : Fin n) (v c : ℝ) :
    ∀ᵐ w ∂ iidGiven (E.valueLaw θ) i v,
      w i = v ∧ ∀ j, j ≠ i → w j ∈ Ioo (E.vlo θ) (E.vhi θ) \ {c} := by
  have := valueLaw_isProb E hθ
  have : NullSingletonClass (E.valueLaw θ) := valueLaw_noAtoms E θ
  apply iidGiven_ae
  rw [compl_sdiff, measure_union_null_iff]
  exact ⟨measure_singleton c, valueLaw_compl_Ioo E hθ⟩
def box {n : ℕ} (i : Fin n) (c : ℝ) : Set (Fin n → ℝ) :=
  Set.univ.pi (Function.update (fun _ => Iio c) i univ)
theorem mem_box {n : ℕ} (i : Fin n) (c : ℝ) (w : Fin n → ℝ) :
    w ∈ box i c ↔ ∀ j, j ≠ i → w j < c := by
  simp only [box, Set.mem_univ_pi]
  constructor
  · intro h j hj
    have := h j
    rwa [Function.update_of_ne hj] at this
  · intro h j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · rw [Function.update_of_ne hj]; exact h j hj
theorem measurableSet_box {n : ℕ} (i : Fin n) (c : ℝ) : MeasurableSet (box i c) := by
  refine MeasurableSet.univ_pi (fun j => ?_)
  rcases eq_or_ne j i with rfl | hj
  · simp
  · rw [Function.update_of_ne hj]; exact measurableSet_Iio
include hθ in
theorem measure_box {n : ℕ} (i : Fin n) (v c : ℝ) :
    iidGiven (E.valueLaw θ) i v (box i c) = ENNReal.ofReal (E.cdf θ c) ^ (n - 1) := by
  have := valueLaw_isProb E hθ
  rw [box, iidGiven_box, valueLaw_Iio E hθ]
theorem bid_lt_of_lt {β : ℝ → ℝ} (hm : StrictMonoOn β (E.I θ)) {x y : ℝ}
    (hx : x ∈ Ioo (E.vlo θ) (E.vhi θ)) (hy : y ∈ E.I θ) (h : x < y) : β x < β y :=
  hm (Ioo_subset_Ico_self hx) hy h
theorem bid_gt_of_gt {β : ℝ → ℝ} (hm : StrictMonoOn β (E.I θ)) {x y : ℝ}
    (hx : x ∈ Ioo (E.vlo θ) (E.vhi θ)) (hy : y ∈ E.I θ) (h : y < x) : β y < β x :=
  hm hy (Ioo_subset_Ico_self hx) h
include hθ in
theorem gain_eq {n : ℕ} (ψ : Fin n → (Fin n → ℝ) → ℝ) (tb : TieBreak n) {β : ℝ → ℝ}
    (hm : StrictMonoOn β (E.I θ)) (i : Fin n) (v : ℝ) {w₀ : ℝ} (hw₀ : w₀ ∈ E.I θ) :
    gain (standardMech ψ tb 1) privateVal (iidGiven (E.valueLaw θ) i v) β i (β w₀) =
      ENNReal.ofReal v * ENNReal.ofReal (E.cdf θ w₀) ^ (n - 1) := by
  unfold gain
  rw [← measure_box E hθ i v w₀, ← lintegral_indicator_const (measurableSet_box i w₀)]
  apply lintegral_congr_ae
  filter_upwards [good_ae E hθ i v w₀] with w ⟨hwi, hw⟩
  by_cases hB : ∀ j, j ≠ i → w j < w₀
  · have hwin : (tb.rank (bidProfile β w i (β w₀)) i).val = 0 := by
      apply rank_val_zero
      intro j hj
      simp only [bidProfile, Function.update_of_ne hj, Function.update_self]
      exact bid_lt_of_lt E hm (hw j hj).1 hw₀ (hB j hj)
    rw [Set.indicator_of_mem ((mem_box i w₀ w).2 hB), Set.indicator_of_mem]
    · simp [privateVal, hwi]
    · show (tb.rank (bidProfile β w i (β w₀)) i).val < 1
      omega
  · simp only [not_forall, not_lt] at hB
    obtain ⟨j, hj, hle⟩ := hB
    have hlt : w₀ < w j := lt_of_le_of_ne hle (fun h => (hw j hj).2 h.symm)
    have hlose : (tb.rank (bidProfile β w i (β w₀)) i).val ≠ 0 := by
      apply rank_val_ne_zero tb _ i j
      simp only [bidProfile, Function.update_of_ne hj, Function.update_self]
      exact bid_gt_of_gt E hm (hw j hj).1 hw₀ hlt
    rw [Set.indicator_of_notMem (fun h => by
        have : (tb.rank (bidProfile β w i (β w₀)) i).val < 1 := h
        omega), Set.indicator_of_notMem (fun h => by
        have := (mem_box i w₀ w).1 h j hj; linarith)]
include hθ in
theorem cost_zero {n : ℕ} (ψ : Fin n → (Fin n → ℝ) → ℝ) (hψ : IsStandardAuction ψ)
    (tb : TieBreak n) {β : ℝ → ℝ} (hm : StrictMonoOn β (E.I θ)) (h0 : ∀ v ∈ E.I θ, 0 ≤ β v)
    (i : Fin n) (v : ℝ) :
    cost (standardMech ψ tb 1) (iidGiven (E.valueLaw θ) i v) β i 0 = 0 := by
  have hlo : E.vlo θ ∈ E.I θ := ⟨le_refl _, E.vlo_lt_vhi θ hθ⟩
  have hb0 := h0 _ hlo
  unfold cost
  rw [← lintegral_zero]
  apply lintegral_congr_ae
  filter_upwards [good_ae E hθ i v 0] with w ⟨_, hw⟩
  set b := bidProfile β w i 0 with hb
  have hpos : ∀ j, j ≠ i → b i < b j := by
    intro j hj
    simp only [hb, bidProfile, Function.update_of_ne hj, Function.update_self]
    exact lt_of_le_of_lt hb0 (bid_gt_of_gt E hm (hw j hj).1 hlo (hw j hj).1.1)
  have hnn : ∀ j, 0 ≤ b j := by
    intro j
    rcases eq_or_ne j i with rfl | hj
    · simp [hb, bidProfile]
    · have := hpos j hj
      have h2 : b i = 0 := by simp [hb, bidProfile]
      linarith
  have hlast := rank_val_last tb b i hpos
  have hos : orderStat b ((tb.rank b i).val + 1) = 0 := by
    rw [hlast, orderStat_n_of_min b i hpos]; simp [hb, bidProfile]
  show ENNReal.ofReal (ψ (tb.rank b i) b) = 0
  rw [hψ.2.2.2.2 _ b hnn hos, ENNReal.ofReal_zero]
include hθ in
theorem cost_fp {n : ℕ} (tb : TieBreak n) {β : ℝ → ℝ} (hm : StrictMonoOn β (E.I θ))
    (h0 : ∀ v ∈ E.I θ, 0 ≤ β v) (i : Fin n) (v : ℝ) {w₀ : ℝ} (hw₀ : w₀ ∈ E.I θ) :
    cost (standardMech (kthPrice n 1) tb 1) (iidGiven (E.valueLaw θ) i v) β i (β w₀) =
      ENNReal.ofReal (β w₀ * E.cdf θ w₀ ^ (n - 1)) := by
  rw [ENNReal.ofReal_mul (h0 w₀ hw₀), ENNReal.ofReal_pow (cdf_nonneg E θ w₀),
    ← measure_box E hθ i v w₀, ← lintegral_indicator_const (measurableSet_box i w₀)]
  unfold cost
  apply lintegral_congr_ae
  filter_upwards [good_ae E hθ i v w₀] with w ⟨_, hw⟩
  set b := bidProfile β w i (β w₀) with hb
  show ENNReal.ofReal (kthPrice n 1 (tb.rank b i) b) = _
  by_cases hB : ∀ j, j ≠ i → w j < w₀
  · have hmax : ∀ j, j ≠ i → b j < b i := by
      intro j hj
      simp only [hb, bidProfile, Function.update_of_ne hj, Function.update_self]
      exact bid_lt_of_lt E hm (hw j hj).1 hw₀ (hB j hj)
    have hwin := rank_val_zero tb b i hmax
    rw [Set.indicator_of_mem ((mem_box i w₀ w).2 hB), kthPrice, if_pos hwin,
      orderStat_one_of_max b i hmax]
    simp [hb, bidProfile]
  · simp only [not_forall, not_lt] at hB
    obtain ⟨j, hj, hle⟩ := hB
    have hlt : w₀ < w j := lt_of_le_of_ne hle (fun h => (hw j hj).2 h.symm)
    have hlose : (tb.rank b i).val ≠ 0 := by
      apply rank_val_ne_zero tb _ i j
      simp only [hb, bidProfile, Function.update_of_ne hj, Function.update_self]
      exact bid_gt_of_gt E hm (hw j hj).1 hw₀ hlt
    rw [Set.indicator_of_notMem (fun h => by
        have := (mem_box i w₀ w).1 h j hj; linarith), kthPrice, if_neg hlose,
      ENNReal.ofReal_zero]
end Mech
theorem bidProfile_update {n : ℕ} (β : ℝ → ℝ) (w : Fin n → ℝ) (i : Fin n) (t x : ℝ) :
    bidProfile β (Function.update w i t) i x = bidProfile β w i x := by
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp [bidProfile]
  · simp [bidProfile, Function.update_of_ne hj]
end AEL.PR
namespace AEL
open AuctionsExperiments
theorem revenue_equiv (E : ValueFamily) (n : ℕ) (hn : 2 ≤ n) (ψ : Fin n → (Fin n → ℝ) → ℝ)
    (hψ : IsStandardAuction ψ) (tb : TieBreak n) (β : ℝ → ℝ) {θ : ℝ} (hθ : θ ∈ E.Θ)
    (heq : IsSymMonoEqAt (standardMech ψ tb 1) privateVal
      (fun i v => iidGiven (E.valueLaw θ) i v) (E.I θ) β)
    (i : Fin n) {v : ℝ} (hv : v ∈ E.I θ) :
    cost (standardMech ψ tb 1) (iidGiven (E.valueLaw θ) i v) β i (β v) =
      ENNReal.ofReal (v * E.cdf θ v ^ (n - 1) - ∫ t in (E.vlo θ)..v, E.cdf θ t ^ (n - 1)) := by
  obtain ⟨_, hm, h0, hbr⟩ := heq
  have hP := valueLaw_isProb E hθ
  set M := standardMech ψ tb 1 with hM
  set P : ℝ → ℝ := fun t => E.cdf θ t ^ (n - 1) with hPdef
  set K : ℝ → ℝ≥0∞ := fun x => cost M (iidGiven (E.valueLaw θ) i x) β i (β x) with hK
  have hinv : ∀ v' x y : ℝ, cost M (iidGiven (E.valueLaw θ) i v') β i y =
      cost M (iidGiven (E.valueLaw θ) i x) β i y := by
    intro v' x y
    unfold cost
    apply PR.lintegral_iidGiven_indep
    intro w t
    rw [PR.bidProfile_update]
  have hgain : ∀ v' w, w ∈ E.I θ → gain M privateVal (iidGiven (E.valueLaw θ) i v') β i (β w) =
      ENNReal.ofReal v' * ENNReal.ofReal (E.cdf θ w) ^ (n - 1) :=
    fun v' w hw => PR.gain_eq E hθ ψ tb hm i v' hw
  have hI0 : ∀ x ∈ E.I θ, 0 ≤ x := fun x hx => (E.vlo_nonneg θ hθ).trans hx.1
  have hKle : ∀ x ∈ E.I θ, K x ≤ ENNReal.ofReal (x * P x) := by
    intro x hx
    have h := hbr i x hx 0 (Set.mem_Ici.2 le_rfl)
    rw [PR.cost_zero E hθ ψ hψ tb hm h0 i x, add_zero, hgain x x hx] at h
    rw [ENNReal.ofReal_mul (hI0 x hx), ENNReal.ofReal_pow (cdf_nonneg E θ x)]
    exact le_trans le_add_self h
  set k : ℝ → ℝ := fun x => (K x).toReal with hk
  have hKk : ∀ x ∈ E.I θ, K x = ENNReal.ofReal (k x) := fun x hx =>
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hKle x hx))).symm
  have hk0 : ∀ x, 0 ≤ k x := fun x => ENNReal.toReal_nonneg
  have hP0 : ∀ x, 0 ≤ P x := fun x => pow_nonneg (cdf_nonneg E θ x) _
  have hbrR : ∀ x ∈ E.I θ, ∀ y ∈ E.I θ, x * P y + k x ≤ x * P x + k y := by
    intro x hx y hy
    have h := hbr i x hx (β y) (h0 y hy)
    rw [hgain x y hy, hgain x x hx, hinv x y (β y)] at h
    have h' : ENNReal.ofReal (x * P y + k x) ≤ ENNReal.ofReal (x * P x + k y) := by
      rw [ENNReal.ofReal_add (mul_nonneg (hI0 x hx) (hP0 y)) (hk0 x),
        ENNReal.ofReal_add (mul_nonneg (hI0 x hx) (hP0 x)) (hk0 y),
        ENNReal.ofReal_mul (hI0 x hx), ENNReal.ofReal_mul (hI0 x hx), ← hKk x hx, ← hKk y hy,
        hPdef, ENNReal.ofReal_pow (cdf_nonneg E θ x), ENNReal.ofReal_pow (cdf_nonneg E θ y)]
      exact h
    exact (ENNReal.ofReal_le_ofReal_iff (by
      have := hk0 y; have := mul_nonneg (hI0 x hx) (hP0 x); linarith)).1 h'
  set U : ℝ → ℝ := fun x => x * P x - k x with hUdef
  have hlo : E.vlo θ ∈ E.I θ := ⟨le_refl _, E.vlo_lt_vhi θ hθ⟩
  have hPlo : P (E.vlo θ) = 0 := by
    simp only [hPdef, cdf_of_le_vlo E hθ (le_refl _)]
    exact zero_pow (by omega)
  have hklo : k (E.vlo θ) = 0 := by
    have := hKle _ hlo
    rw [hPlo, mul_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at this
    simp only [hk, this, ENNReal.toReal_zero]
  have hUv : U v = ∫ t in (E.vlo θ)..v, P t := by
    apply PR.envelope_integral hv.1 ((cdf_continuous E hθ).pow _)
      (fun x y hxy => pow_le_pow_left₀ (cdf_nonneg E θ x) (cdf_monotone E hθ hxy) _) hP0
      (fun x => pow_le_one₀ (cdf_nonneg E θ x) (cdf_le_one E hθ x))
    · intro x hx y hy hxy
      have hxI : x ∈ E.I θ := ⟨hx.1, lt_of_le_of_lt hx.2 hv.2⟩
      have hyI : y ∈ E.I θ := ⟨hy.1, lt_of_le_of_lt hy.2 hv.2⟩
      have h1 := hbrR y hyI x hxI
      have h2 := hbrR x hxI y hyI
      show (y - x) * P x ≤ (y * P y - k y) - (x * P x - k x) ∧
        (y * P y - k y) - (x * P x - k x) ≤ (y - x) * P y
      constructor <;> linarith
    · simp only [hUdef, hPlo, hklo]; ring
  show K v = _
  rw [hKk v hv]
  congr 1
  simp only [hUdef] at hUv
  simp only [hPdef] at hUv ⊢
  linarith
theorem cost_firstPrice (E : ValueFamily) (n : ℕ) (hn : 2 ≤ n) (tb : TieBreak n) (β : ℝ → ℝ)
    {θ : ℝ} (hθ : θ ∈ E.Θ) (hc : ContinuousOn β (E.I θ)) (hm : StrictMonoOn β (E.I θ))
    (h0 : ∀ v ∈ E.I θ, 0 ≤ β v) (i : Fin n) (v : ℝ) {w : ℝ} (hw : w ∈ E.I θ) :
    cost (standardMech (kthPrice n 1) tb 1) (iidGiven (E.valueLaw θ) i v) β i (β w) =
      ENNReal.ofReal (β w * E.cdf θ w ^ (n - 1)) :=
  PR.cost_fp E hθ tb hm h0 i v hw
end AEL
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace AEL.PM
open AuctionsExperiments
lemma Ici_le {μ' μ : Measure ℝ} [IsFiniteMeasure μ'] [IsFiniteMeasure μ]
    (h : ∀ t, μ' (Ioi t) ≤ μ (Ioi t)) (s : ℝ) : μ' (Ici s) ≤ μ (Ici s) := by
  have hI : (⋂ k : ℕ, Ioi (s - 1 / ((k : ℝ) + 1))) = Ici s := by
    ext a
    simp only [mem_iInter, mem_Ioi, mem_Ici]
    constructor
    · intro ha
      by_contra hlt
      push Not at hlt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      have := ha k
      linarith
    · intro ha k
      have : 0 < 1 / ((k : ℝ) + 1) := by positivity
      linarith
  have hanti : Antitone (fun k : ℕ => Ioi (s - 1 / ((k : ℝ) + 1))) := by
    intro k l hkl
    apply Ioi_subset_Ioi
    have : 1 / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hkl 1
    linarith
  have t1 := tendsto_measure_iInter_atTop (μ := μ') (fun k => measurableSet_Ioi.nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  have t2 := tendsto_measure_iInter_atTop (μ := μ) (fun k => measurableSet_Ioi.nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [hI] at t1 t2
  exact le_of_tendsto_of_tendsto' t1 t2 fun k => h _
lemma univ_le {μ' μ : Measure ℝ}
    (h : ∀ t, μ' (Ioi t) ≤ μ (Ioi t)) : μ' univ ≤ μ univ := by
  have hU : (⋃ k : ℕ, Ioi (-(k : ℝ))) = univ := by
    ext a
    simp only [mem_iUnion, mem_Ioi, mem_univ, iff_true]
    obtain ⟨k, hk⟩ := exists_nat_gt (-a)
    exact ⟨k, by linarith⟩
  have hmono : Monotone (fun k : ℕ => Ioi (-(k : ℝ))) := by
    intro k l hkl
    apply Ioi_subset_Ioi
    have : (k : ℝ) ≤ l := by exact_mod_cast hkl
    linarith
  have t1 := tendsto_measure_iUnion_atTop (μ := μ') hmono
  have t2 := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hU] at t1 t2
  exact le_of_tendsto_of_tendsto' t1 t2 fun k => h _
lemma upper_le {μ' μ : Measure ℝ} [IsFiniteMeasure μ'] [IsFiniteMeasure μ]
    (h : ∀ t, μ' (Ioi t) ≤ μ (Ioi t)) {U : Set ℝ} (hU : IsUpperSet U) : μ' U ≤ μ U := by
  by_cases hb : BddBelow U
  · by_cases hne : U.Nonempty
    · by_cases hs : sInf U ∈ U
      · have : U = Ici (sInf U) := by
          ext a
          exact ⟨fun ha => csInf_le hb ha, fun ha => hU ha hs⟩
        rw [this]; exact Ici_le h _
      · have : U = Ioi (sInf U) := by
          ext a
          constructor
          · intro ha
            exact lt_of_le_of_ne (csInf_le hb ha) (fun he => hs (he ▸ ha))
          · intro ha
            obtain ⟨u, hu, hua⟩ := exists_lt_of_csInf_lt hne ha
            exact hU hua.le hu
        rw [this]; exact h _
    · rw [not_nonempty_iff_eq_empty.1 hne]; simp
  · have : U = univ := by
      rw [not_bddBelow_iff] at hb
      ext a
      simp only [mem_univ, iff_true]
      obtain ⟨u, hu, hua⟩ := hb a
      exact hU hua.le hu
    rw [this]; exact univ_le h
lemma lintegral_le_of_tail {μ' μ : Measure ℝ} [IsFiniteMeasure μ'] [IsFiniteMeasure μ]
    (h : ∀ t, μ' (Ioi t) ≤ μ (Ioi t)) {H : ℝ → ℝ≥0∞} (hH : Monotone H) :
    ∫⁻ a, H a ∂μ' ≤ ∫⁻ a, H a ∂μ := by
  have key : ∀ N : ℕ, ∫⁻ a, min (H a) N ∂μ' ≤ ∫⁻ a, min (H a) N ∂μ := by
    intro N
    set f : ℝ → ℝ := fun a => (min (H a) N).toReal with hfdef
    have hf : Monotone f := fun a b hab =>
      ENNReal.toReal_mono (by simp) (min_le_min_right _ (hH hab))
    have hfe : ∀ a, min (H a) N = ENNReal.ofReal (f a) := fun a =>
      (ENNReal.ofReal_toReal (by simp)).symm
    simp_rw [hfe]
    rw [lintegral_eq_lintegral_meas_lt μ' (ae_of_all _ fun a => ENNReal.toReal_nonneg)
        hf.measurable.aemeasurable,
      lintegral_eq_lintegral_meas_lt μ (ae_of_all _ fun a => ENNReal.toReal_nonneg)
        hf.measurable.aemeasurable]
    refine lintegral_mono fun t => upper_le h ?_
    intro a b hab ha
    exact lt_of_lt_of_le ha (hf hab)
  have hsup : ∀ ν : Measure ℝ, ∫⁻ a, H a ∂ν = ⨆ N : ℕ, ∫⁻ a, min (H a) N ∂ν := by
    intro ν
    rw [← lintegral_iSup]
    · congr 1
      funext a
      rw [← inf_iSup_eq, ENNReal.iSup_natCast]
      simp
    · exact fun N => hH.measurable.min measurable_const
    · intro N M hNM a
      exact min_le_min_left _ (by exact_mod_cast hNM)
  rw [hsup, hsup]
  exact iSup_mono key
theorem lintegral_pi_le : ∀ (m : ℕ) (μ' μ : Fin m → Measure ℝ) [∀ j, IsFiniteMeasure (μ' j)]
    [∀ j, IsFiniteMeasure (μ j)] (_h : ∀ j t, μ' j (Ioi t) ≤ μ j (Ioi t))
    (f : (Fin m → ℝ) → ℝ≥0∞) (_hf : Measurable f) (_hmono : Monotone f),
    ∫⁻ y, f y ∂(Measure.pi μ') ≤ ∫⁻ y, f y ∂(Measure.pi μ)
  | 0, μ', μ, _, _, _, f, _, _ => by
    rw [Measure.pi_of_empty μ' (isEmptyElim), Measure.pi_of_empty μ (isEmptyElim)]
  | m + 1, μ', μ, _, _, h, f, hf, hmono => by
    have e1 := (measurePreserving_piFinSuccAbove μ' 0).symm
    have e2 := (measurePreserving_piFinSuccAbove μ 0).symm
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    rw [← e1.lintegral_comp_emb e.symm.measurableEmbedding,
      ← e2.lintegral_comp_emb e.symm.measurableEmbedding]
    have hF : Measurable (fun p => f (e.symm p)) := hf.comp e.symm.measurable
    rw [lintegral_prod _ hF.aemeasurable, lintegral_prod _ hF.aemeasurable]
    have hmono2 : ∀ a a' z z', a ≤ a' → z ≤ z' → f (e.symm (a, z)) ≤ f (e.symm (a', z')) := by
      intro a a' z z' ha hz
      apply hmono
      change Fin.insertNth (α := fun _ => ℝ) 0 a z ≤ Fin.insertNth (α := fun _ => ℝ) 0 a' z'
      rw [Fin.insertNth_le_iff]
      refine ⟨by simpa using ha, ?_⟩
      intro j
      simpa using hz j
    calc ∫⁻ a, ∫⁻ z, f (e.symm (a, z)) ∂(Measure.pi fun j => μ' (Fin.succAbove 0 j)) ∂(μ' 0)
        ≤ ∫⁻ a, ∫⁻ z, f (e.symm (a, z)) ∂(Measure.pi fun j => μ (Fin.succAbove 0 j)) ∂(μ' 0) := by
          refine lintegral_mono fun a => ?_
          exact lintegral_pi_le m _ _ (fun j t => h _ t) _
            (hF.comp measurable_prodMk_left) (fun z z' hz => hmono2 a a z z' le_rfl hz)
      _ ≤ _ := by
          refine lintegral_le_of_tail (h 0) ?_
          intro a a' ha
          exact lintegral_mono fun z => hmono2 a a' z z ha le_rfl
lemma isFinite_smul (c : ℝ≥0∞) (hc : c ≠ ∞) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsFiniteMeasure (c • μ) :=
  ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
lemma pi_smul (m : ℕ) (μ : Fin m → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)] (c : ℝ≥0∞)
    (hc : c ≠ ∞) :
    Measure.pi (fun j => c • μ j) = c ^ m • Measure.pi μ := by
  have : ∀ j, IsFiniteMeasure (c • μ j) := fun j => isFinite_smul c hc (μ j)
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
lemma ae_pi_all {m : ℕ} (μ : Fin m → Measure ℝ) [∀ j, SigmaFinite (μ j)] (p : ℝ → Prop)
    (h : ∀ j, ∀ᵐ a ∂(μ j), p a) : ∀ᵐ y ∂(Measure.pi μ), ∀ j, p (y j) :=
  ae_all_iff.2 fun j => (Measure.tendsto_eval_ae_ae (i := j)).eventually (h j)
lemma ae_ge_of (ν : Measure ℝ) (c : ℝ) (h : ν (Iio c) = 0) : ∀ᵐ a ∂ν, c ≤ a := by
  rw [ae_iff]
  have : {a : ℝ | ¬ c ≤ a} = Iio c := by ext; simp
  rw [this]; exact h
theorem lintegral_pi_le' (m : ℕ) (μ' μ : Fin m → Measure ℝ) [∀ j, IsFiniteMeasure (μ' j)]
    [∀ j, IsFiniteMeasure (μ j)] (h : ∀ j t, μ' j (Ioi t) ≤ μ j (Ioi t))
    (h0' : ∀ j, μ' j (Iio 0) = 0) (h0 : ∀ j, μ j (Iio 0) = 0)
    (f : (Fin m → ℝ) → ℝ≥0∞) (hf : Measurable f)
    (hmono : ∀ y y', (∀ j, 0 ≤ y j) → y ≤ y' → f y ≤ f y') :
    ∫⁻ y, f y ∂(Measure.pi μ') ≤ ∫⁻ y, f y ∂(Measure.pi μ) := by
  set g : (Fin m → ℝ) → ℝ≥0∞ := fun y => f (fun j => max 0 (y j)) with hgdef
  have hg : Measurable g :=
    hf.comp (measurable_pi_lambda _ fun j => measurable_const.max (measurable_pi_apply j))
  have hgm : Monotone g := fun y y' hyy =>
    hmono _ _ (fun j => le_max_left _ _) (fun j => max_le_max le_rfl (hyy j))
  have hae : ∀ (ν : Fin m → Measure ℝ) [∀ j, IsFiniteMeasure (ν j)], (∀ j, ν j (Iio 0) = 0) →
      ∫⁻ y, f y ∂(Measure.pi ν) = ∫⁻ y, g y ∂(Measure.pi ν) := by
    intro ν _ hν
    apply lintegral_congr_ae
    filter_upwards [ae_pi_all ν (fun a => 0 ≤ a) (fun j => ae_ge_of (ν j) 0 (hν j))] with y hy
    simp only [hgdef]
    congr 1
    funext j
    exact (max_eq_right (hy j)).symm
  rw [hae μ' h0', hae μ h0]
  exact lintegral_pi_le m μ' μ h g hg hgm
lemma tail_above {μ' μ : Measure ℝ} (hLR : LRle μ' μ) (x t : ℝ) :
    μ (Iio x) * μ' (Ioi t ∩ Ioi x) ≤ μ' (Iio x) * μ (Ioi t ∩ Ioi x) := by
  rw [Ioi_inter_Ioi]
  have := LRle_setwise hLR (A := Iio x) (B := Ioi (t ⊔ x)) measurableSet_Iio measurableSet_Ioi
    (fun a ha b hb => by
      simp only [mem_Iio, mem_Ioi] at ha hb
      have : x ≤ t ⊔ x := le_sup_right
      linarith)
  rw [mul_comm]
  exact this
lemma tail_below {μ' μ : Measure ℝ} (hLR : LRle μ' μ) (x t : ℝ) :
    μ (Iio x) * μ' (Ioi t ∩ Iio x) ≤ μ' (Iio x) * μ (Ioi t ∩ Iio x) := by
  rcases le_or_gt x t with hxt | htx
  · have : Ioi t ∩ Iio x = ∅ := by
      ext a
      simp only [mem_inter_iff, mem_Ioi, mem_Iio, mem_empty_iff_false, iff_false, not_and,
        not_lt]
      intro h1
      linarith
    simp [this]
  · rw [Ioi_inter_Iio]
    have hsplit : ∀ ν : Measure ℝ, ν (Iio x) = ν (Iic t) + ν (Ioo t x) := by
      intro ν
      rw [← Iic_union_Ioo_eq_Iio htx, measure_union _ measurableSet_Ioo]
      exact Set.disjoint_left.2 fun a h1 h2 => (not_lt.2 h1) h2.1
    have := LRle_setwise hLR (A := Iic t) (B := Ioo t x) measurableSet_Iic measurableSet_Ioo
      (fun a ha b hb => by
        simp only [mem_Iic, mem_Ioo] at ha hb
        linarith)
    rw [hsplit μ, hsplit μ', add_mul, add_mul]
    refine add_le_add ?_ (le_of_eq (mul_comm _ _))
    rw [mul_comm]
    exact this
variable {m : ℕ}
lemma insertNth_measurable (i : Fin (m + 1)) (x : ℝ) :
    Measurable (fun y : Fin m → ℝ => Fin.insertNth (α := fun _ => ℝ) i x y) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm.measurable.comp
    measurable_prodMk_left
lemma insertNth_nonneg (i : Fin (m + 1)) {x : ℝ} {y : Fin m → ℝ} (hx : 0 ≤ x)
    (hy : ∀ j, 0 ≤ y j) : ∀ k, 0 ≤ Fin.insertNth (α := fun _ => ℝ) i x y k := by
  intro k
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
  · simpa using hx
  · simpa using hy j
lemma insertNth_mono (i : Fin (m + 1)) (x : ℝ) {y y' : Fin m → ℝ} (h : y ≤ y') :
    Fin.insertNth (α := fun _ => ℝ) i x y ≤ Fin.insertNth (α := fun _ => ℝ) i x y' := by
  intro k
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
  · simp
  · simpa using h j
lemma rank_insertNth (tb : TieBreak (m + 1)) (i : Fin (m + 1)) (x : ℝ) (y : Fin m → ℝ)
    (S : Finset (Fin m)) (hS : ∀ j, (j ∈ S → x < y j) ∧ (j ∉ S → y j < x)) :
    ((tb.rank (Fin.insertNth (α := fun _ => ℝ) i x y)) i).val = S.card := by
  set p := Fin.insertNth (α := fun _ => ℝ) i x y with hp
  set r := tb.rank p with hr
  have h1 : (Finset.univ.filter (fun k => r k < r i)) = S.map (Fin.succAboveEmb i) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.coe_succAboveEmb]
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
    · simp only [lt_self_iff_false, false_iff, not_exists, not_and]
      intro a _ ha
      exact Fin.succAbove_ne k a ha
    · constructor
      · intro hlt
        refine ⟨j, ?_, rfl⟩
        by_contra hj
        have := tb.consistent p i (i.succAbove j) (by simp [hp, (hS j).2 hj])
        exact absurd hlt (not_lt.2 this.le)
      · rintro ⟨j', hj', hjj⟩
        have := Fin.succAbove_right_injective hjj
        subst this
        exact tb.consistent p (i.succAbove j') i (by simp [hp, (hS j').1 hj'])
  have h2 : (Finset.univ.filter (fun k => r k < r i)).card = (r i).val := by
    have : (Finset.univ.filter (fun k => r k < r i)).map r.toEmbedding =
        Finset.univ.filter (fun l => l < r i) := by
      ext l
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact hk
      · intro hl; exact ⟨r.symm l, by simpa using hl, by simp⟩
    rw [← Finset.card_map r.toEmbedding, this, Finset.filter_gt_eq_Iio, Fin.card_Iio]
  rw [← h2, h1, Finset.card_map]
lemma rank_insertNth_zero (tb : TieBreak (m + 1)) (i : Fin (m + 1)) (x : ℝ) (y : Fin m → ℝ)
    (hy : ∀ j, y j < x) :
    tb.rank (Fin.insertNth (α := fun _ => ℝ) i x y) i = ⟨0, by omega⟩ := by
  apply Fin.ext
  rw [rank_insertNth tb i x y ∅ (fun j => ⟨by simp, fun _ => hy j⟩)]
  rfl
def Phi (ψ : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (tb : TieBreak (m + 1)) (i : Fin (m + 1))
    (x : ℝ) (y : Fin m → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (ψ (tb.rank (Fin.insertNth (α := fun _ => ℝ) i x y) i)
    (Fin.insertNth (α := fun _ => ℝ) i x y))
lemma bidProfile_eq (b : ℝ → ℝ) (w : Fin (m + 1) → ℝ) (i : Fin (m + 1)) (x : ℝ) :
    bidProfile b w i x = Fin.insertNth (α := fun _ => ℝ) i x (fun j => b (w (i.succAbove j))) := by
  ext k
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
  · simp [bidProfile]
  · simp [bidProfile, Fin.succAbove_ne]
lemma map_proj (F : Measure ℝ) [IsProbabilityMeasure F] (i : Fin (m + 1)) (v : ℝ) :
    (iidGiven F i v).map (fun w j => w (i.succAbove j)) = Measure.pi (fun _ : Fin m => F) := by
  have : ∀ k, SigmaFinite (Function.update (fun _ : Fin (m + 1) => F) i (Measure.dirac v) k) := by
    intro k
    by_cases hk : k = i
    · subst hk; simp only [Function.update_self]; infer_instance
    · simp only [Function.update_of_ne hk]; infer_instance
  have hmp := measurePreserving_piFinSuccAbove
    (Function.update (fun _ : Fin (m + 1) => F) i (Measure.dirac v)) i
  have : (fun w : Fin (m + 1) → ℝ => fun j => w (i.succAbove j)) =
      Prod.snd ∘ (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i) := rfl
  unfold iidGiven
  rw [this, ← Measure.map_map measurable_snd (MeasurableEquiv.measurable _), hmp.map_eq,
    Measure.map_snd_prod]
  simp
lemma cost_transfer (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) (ψ : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (tb : TieBreak (m + 1))
    (i : Fin (m + 1)) (v x : ℝ) :
    ∃ Y : (Fin (m + 1) → ℝ) → (Fin m → ℝ), AEMeasurable Y (iidGiven (E.valueLaw θ) i v) ∧
      (iidGiven (E.valueLaw θ) i v).map Y = Measure.pi (fun _ => bidLaw E β θ) ∧
      cost (standardMech ψ tb 1) (iidGiven (E.valueLaw θ) i v) (β θ) i x =
        ∫⁻ w, Phi ψ tb i x (Y w) ∂(iidGiven (E.valueLaw θ) i v) := by
  have := valueLaw_isProb E hθ
  have : IsProbabilityMeasure ((E.valueLaw θ).map (β θ)) := bidLaw_isProb E β hβ hθ
  have hb := bid_aemeasurable E β hβ hθ
  have hproj : Measurable (fun w : Fin (m + 1) → ℝ => fun j => w (i.succAbove j)) :=
    measurable_pi_lambda _ fun j => measurable_pi_apply _
  have hg : AEMeasurable (fun (z : Fin m → ℝ) j => β θ (z j))
      ((iidGiven (E.valueLaw θ) i v).map (fun w j => w (i.succAbove j))) := by
    rw [map_proj]
    exact aemeasurable_pi_lambda _ fun j =>
      hb.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ j)
  refine ⟨(fun z j => β θ (z j)) ∘ (fun w j => w (i.succAbove j)), ?_, ?_, ?_⟩
  · exact hg.comp_measurable hproj
  · rw [← AEMeasurable.map_map_of_aemeasurable hg hproj.aemeasurable, map_proj,
      Measure.pi_map_pi (fun _ => hb)]
    rfl
  · simp only [cost, standardMech, bidProfile_eq]
    rfl
lemma cost_le (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) (ψ : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (tb : TieBreak (m + 1))
    (i : Fin (m + 1)) (v x : ℝ) (Ψ : (Fin m → ℝ) → ℝ≥0∞) (hΨ : Measurable Ψ)
    (h : ∀ᵐ y ∂(Measure.pi fun _ => bidLaw E β θ), Phi ψ tb i x y ≤ Ψ y) :
    cost (standardMech ψ tb 1) (iidGiven (E.valueLaw θ) i v) (β θ) i x ≤
      ∫⁻ y, Ψ y ∂(Measure.pi fun _ => bidLaw E β θ) := by
  obtain ⟨Y, hY, hmap, hc⟩ := cost_transfer E β hβ hθ ψ tb i v x
  rw [hc, ← hmap, lintegral_map' hΨ.aemeasurable hY]
  rw [← hmap] at h
  exact lintegral_mono_ae (ae_of_ae_map hY h)
lemma le_cost (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) (ψ : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (tb : TieBreak (m + 1))
    (i : Fin (m + 1)) (v x : ℝ) (Ψ : (Fin m → ℝ) → ℝ≥0∞) (hΨ : Measurable Ψ)
    (h : ∀ᵐ y ∂(Measure.pi fun _ => bidLaw E β θ), Ψ y ≤ Phi ψ tb i x y) :
    ∫⁻ y, Ψ y ∂(Measure.pi fun _ => bidLaw E β θ) ≤
      cost (standardMech ψ tb 1) (iidGiven (E.valueLaw θ) i v) (β θ) i x := by
  obtain ⟨Y, hY, hmap, hc⟩ := cost_transfer E β hβ hθ ψ tb i v x
  rw [hc, ← hmap, lintegral_map' hΨ.aemeasurable hY]
  rw [← hmap] at h
  exact lintegral_mono_ae (ae_of_ae_map hY h)
def box (x : ℝ) (S : Finset (Fin m)) : Fin m → Set ℝ := fun j => if j ∈ S then Ioi x else Iio x
lemma box_meas (x : ℝ) (S : Finset (Fin m)) (j : Fin m) : MeasurableSet (box x S j) := by
  unfold box; split_ifs
  exacts [measurableSet_Ioi, measurableSet_Iio]
lemma mem_box {x : ℝ} {S : Finset (Fin m)} {y : Fin m → ℝ} :
    y ∈ univ.pi (box x S) ↔ ∀ j, (j ∈ S → x < y j) ∧ (j ∉ S → y j < x) := by
  simp only [mem_univ_pi, box]
  refine forall_congr' fun j => ?_
  by_cases hj : j ∈ S <;> simp [hj]
def gS (ψ : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (i : Fin (m + 1)) (x : ℝ)
    (S : Finset (Fin m)) (y : Fin m → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (ψ ⟨S.card, Nat.lt_succ_of_le (by simpa using S.card_le_univ)⟩
    (Fin.insertNth (α := fun _ => ℝ) i x y))
def PsiS (ψ : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (i : Fin (m + 1)) (x : ℝ)
    (y : Fin m → ℝ) : ℝ≥0∞ :=
  ∑ S : Finset (Fin m), (univ.pi (box x S)).indicator (gS ψ i x S) y
lemma gS_meas (ψ : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hψ : ∀ k, Measurable (ψ k))
    (i : Fin (m + 1)) (x : ℝ) (S : Finset (Fin m)) : Measurable (gS ψ i x S) :=
  ENNReal.measurable_ofReal.comp ((hψ _).comp (insertNth_measurable i x))
lemma PsiS_meas (ψ : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hψ : ∀ k, Measurable (ψ k))
    (i : Fin (m + 1)) (x : ℝ) : Measurable (PsiS ψ i x) :=
  Finset.measurable_sum _ fun S _ =>
    (gS_meas ψ hψ i x S).indicator (MeasurableSet.univ_pi (box_meas x S))
lemma PsiS_eq (ψ : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (i : Fin (m + 1)) (x : ℝ)
    (y : Fin m → ℝ) :
    PsiS ψ i x y = (univ.pi (box x (Finset.univ.filter fun j => x < y j))).indicator
      (gS ψ i x (Finset.univ.filter fun j => x < y j)) y := by
  unfold PsiS
  refine Finset.sum_eq_single _ (fun S _ hS => indicator_of_notMem (fun hy => hS ?_) _)
    (fun h => absurd (Finset.mem_univ _) h)
  ext j
  have := (mem_box.1 hy) j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hj : j ∈ S
  · simp [hj, this.1 hj]
  · simp only [hj, false_iff, not_lt]
    exact (this.2 hj).le
lemma gS_eq_Phi (ψ : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (tb : TieBreak (m + 1))
    (i : Fin (m + 1)) (x : ℝ) (S : Finset (Fin m)) (y : Fin m → ℝ)
    (hy : y ∈ univ.pi (box x S)) : gS ψ i x S y = Phi ψ tb i x y := by
  unfold gS Phi
  congr 2
  exact (Fin.ext (rank_insertNth tb i x y S (mem_box.1 hy))).symm
lemma PsiS_le_Phi (ψ : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (tb : TieBreak (m + 1))
    (i : Fin (m + 1)) (x : ℝ) (y : Fin m → ℝ) : PsiS ψ i x y ≤ Phi ψ tb i x y := by
  rw [PsiS_eq]
  by_cases hy : y ∈ univ.pi (box x (Finset.univ.filter fun j => x < y j))
  · rw [indicator_of_mem hy, gS_eq_Phi ψ tb i x _ y hy]
  · rw [indicator_of_notMem hy]; exact zero_le
lemma Phi_le_PsiS (ψ : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (tb : TieBreak (m + 1))
    (i : Fin (m + 1)) (x : ℝ) (y : Fin m → ℝ) (hyx : ∀ j, y j ≠ x) :
    Phi ψ tb i x y ≤ PsiS ψ i x y := by
  have hy : y ∈ univ.pi (box x (Finset.univ.filter fun j => x < y j)) := by
    rw [mem_box]
    intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact ⟨id, fun h => lt_of_le_of_ne h (hyx j)⟩
  rw [PsiS_eq, indicator_of_mem hy, gS_eq_Phi ψ tb i x _ y hy]
lemma per_S (G' G : Measure ℝ) [IsProbabilityMeasure G'] [IsProbabilityMeasure G]
    (hLR : LRle G' G) (hG0' : G' (Iio 0) = 0) (hG0 : G (Iio 0) = 0) (x : ℝ)
    (S : Finset (Fin m)) (f : (Fin m → ℝ) → ℝ≥0∞) (hf : Measurable f)
    (hmono : ∀ y y', (∀ j, 0 ≤ y j) → y ≤ y' → f y ≤ f y') :
    (∫⁻ y, (univ.pi (box x S)).indicator f y ∂(Measure.pi fun _ => G')) * G (Iio x) ^ m ≤
      (∫⁻ y, (univ.pi (box x S)).indicator f y ∂(Measure.pi fun _ => G)) * G' (Iio x) ^ m := by
  have hpi : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (c : ℝ≥0∞), c ≠ ∞ →
      (∫⁻ y, (univ.pi (box x S)).indicator f y ∂(Measure.pi fun _ => ν)) * c ^ m =
        ∫⁻ y, f y ∂(Measure.pi fun j => c • ν.restrict (box x S j)) := by
    intro ν _ c hc
    rw [lintegral_indicator (MeasurableSet.univ_pi (box_meas x S)), Measure.restrict_pi_pi,
      pi_smul m _ c hc, lintegral_smul_measure, smul_eq_mul, mul_comm]
  rw [hpi G' _ (measure_ne_top _ _), hpi G _ (measure_ne_top _ _)]
  have : ∀ j, IsFiniteMeasure (G (Iio x) • G'.restrict (box x S j)) :=
    fun j => isFinite_smul _ (measure_ne_top _ _) _
  have : ∀ j, IsFiniteMeasure (G' (Iio x) • G.restrict (box x S j)) :=
    fun j => isFinite_smul _ (measure_ne_top _ _) _
  apply lintegral_pi_le' m _ _ _ _ _ f hf hmono
  · intro j t
    simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioi]
    unfold box
    split_ifs
    · exact tail_above hLR x t
    · exact tail_below hLR x t
  · intro j
    simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Iio]
    rw [measure_mono_null inter_subset_left hG0', mul_zero]
  · intro j
    simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Iio]
    rw [measure_mono_null inter_subset_left hG0, mul_zero]
lemma bot_nonneg (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ} (hθ : θ ∈ E.Θ) :
    0 ≤ β θ (E.vlo θ) :=
  (hβ θ hθ).2.2 _ ⟨le_rfl, E.vlo_lt_vhi θ hθ⟩
lemma bidLaw_Iio_zero (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) : bidLaw E β θ (Iio 0) = 0 :=
  measure_mono_null (Iio_subset_Iio (bot_nonneg E β hβ hθ)) (bidLaw_Iio_bot E β hβ hθ)
end AEL.PM
namespace AEL
open AuctionsExperiments
theorem cost_ratio_mono (E : ValueFamily) (n : ℕ) (hn : 2 ≤ n) (ψ : Fin n → (Fin n → ℝ) → ℝ)
    (hψ : IsStandardAuction ψ) (tb : TieBreak n) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β)
    {θ θ' : ℝ} (hθ : θ ∈ E.Θ) (hθ' : θ' ∈ E.Θ) (hLR : LRle (bidLaw E β θ') (bidLaw E β θ))
    (i : Fin n) (v v' x : ℝ) (hx : 0 < cdfOf (bidLaw E β θ) x) :
    cost (standardMech ψ tb 1) (iidGiven (E.valueLaw θ') i v') (β θ') i x *
        ENNReal.ofReal (cdfOf (bidLaw E β θ) x) ^ (n - 1) ≤
      cost (standardMech ψ tb 1) (iidGiven (E.valueLaw θ) i v) (β θ) i x *
        ENNReal.ofReal (cdfOf (bidLaw E β θ') x) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have := bidLaw_isProb E β hβ hθ
  have := bidLaw_isProb E β hβ hθ'
  have : NullSingletonClass (bidLaw E β θ') := bidLaw_noAtoms E β hβ hθ'
  have hx0 : 0 ≤ x := by
    by_contra hneg
    push Not at hneg
    have h0 : bidLaw E β θ (Iic x) = 0 :=
      measure_mono_null (Iic_subset_Iio.2 hneg) (PM.bidLaw_Iio_zero E β hβ hθ)
    rw [cdfOf, h0] at hx
    simp at hx
  rw [← bidLaw_Iio E β hβ hθ x, ← bidLaw_Iio E β hβ hθ' x]
  have step1 := PM.cost_le E β hβ hθ' ψ tb i v' x (PM.PsiS ψ i x) (PM.PsiS_meas ψ hψ.1 i x)
    (by
      filter_upwards [ae_all_iff.2 fun j => Measure.ae_eval_ne _ j x] with y hy
      exact PM.Phi_le_PsiS ψ tb i x y hy)
  have step2 := PM.le_cost E β hβ hθ ψ tb i v x (PM.PsiS ψ i x) (PM.PsiS_meas ψ hψ.1 i x)
    (ae_of_all _ fun y => PM.PsiS_le_Phi ψ tb i x y)
  refine le_trans (mul_le_mul_left step1 _) (le_trans ?_ (mul_le_mul_left step2 _))
  unfold PM.PsiS
  rw [lintegral_finsetSum _ (fun S _ => (PM.gS_meas ψ hψ.1 i x S).indicator
      (MeasurableSet.univ_pi (PM.box_meas x S))),
    lintegral_finsetSum _ (fun S _ => (PM.gS_meas ψ hψ.1 i x S).indicator
      (MeasurableSet.univ_pi (PM.box_meas x S))), Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun S _ => ?_
  refine PM.per_S _ _ hLR (PM.bidLaw_Iio_zero E β hβ hθ') (PM.bidLaw_Iio_zero E β hβ hθ) x S _
    (PM.gS_meas ψ hψ.1 i x S) ?_
  intro y y' hy hyy
  exact ENNReal.ofReal_le_ofReal (hψ.2.2.1 _ _ _ (PM.insertNth_nonneg i hx0 hy)
    (PM.insertNth_mono i x hyy))
theorem cost_lower (E : ValueFamily) (n : ℕ) (hn : 2 ≤ n) (ψ : Fin n → (Fin n → ℝ) → ℝ)
    (hψ : IsStandardAuction ψ) (tb : TieBreak n) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β)
    {θ : ℝ} (hθ : θ ∈ E.Θ) (i : Fin n) (v x : ℝ) (hx : β θ (E.vlo θ) ≤ x) :
    ENNReal.ofReal (ψ ⟨0, by omega⟩ (fun _ => β θ (E.vlo θ))) *
        ENNReal.ofReal (cdfOf (bidLaw E β θ) x) ^ (n - 1) ≤
      cost (standardMech ψ tb 1) (iidGiven (E.valueLaw θ) i v) (β θ) i x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have := bidLaw_isProb E β hβ hθ
  set c := β θ (E.vlo θ) with hcdef
  have hc0 : 0 ≤ c := PM.bot_nonneg E β hβ hθ
  have hGc : ∀ᵐ a ∂(bidLaw E β θ), c ≤ a := PM.ae_ge_of _ c (bidLaw_Iio_bot E β hβ hθ)
  set R : Set (Fin m → ℝ) := univ.pi (fun _ => Iio x) with hRdef
  have hR : MeasurableSet R := MeasurableSet.univ_pi fun _ => measurableSet_Iio
  set K := ENNReal.ofReal (ψ ⟨0, by omega⟩ (fun _ => c)) with hK
  have hint : ∫⁻ y, R.indicator (fun _ => K) y ∂(Measure.pi fun _ => bidLaw E β θ) =
      K * ENNReal.ofReal (cdfOf (bidLaw E β θ) x) ^ m := by
    rw [lintegral_indicator_const hR, Measure.pi_pi, ← bidLaw_Iio E β hβ hθ x]
    simp
  rw [← hint]
  apply PM.le_cost E β hβ hθ ψ tb i v x _ (measurable_const.indicator hR)
  filter_upwards [PM.ae_pi_all _ _ (fun _ => hGc)] with y hy
  by_cases hyR : y ∈ R
  · rw [indicator_of_mem hyR]
    have hyx : ∀ j, y j < x := fun j => hyR j (mem_univ _)
    unfold PM.Phi
    rw [PM.rank_insertNth_zero tb i x y hyx]
    apply ENNReal.ofReal_le_ofReal
    apply hψ.2.2.1 _ _ _ (fun _ => hc0)
    intro k
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
    · simpa using hx
    · simpa using hy j
  · rw [indicator_of_notMem hyR]; exact zero_le
theorem cost_upper (E : ValueFamily) (n : ℕ) (hn : 2 ≤ n) (ψ : Fin n → (Fin n → ℝ) → ℝ)
    (hψ : IsStandardAuction ψ) (tb : TieBreak n) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β)
    {θ : ℝ} (hθ : θ ∈ E.Θ) (i : Fin n) (v x d : ℝ) (hx0 : 0 ≤ x) (hxd : x ≤ d)
    (hd : ∀ w ∈ E.I θ, β θ w ≤ d) :
    cost (standardMech ψ tb 1) (iidGiven (E.valueLaw θ) i v) (β θ) i x ≤
      ENNReal.ofReal (ψ ⟨0, by omega⟩ (fun _ => d)) *
          ENNReal.ofReal (cdfOf (bidLaw E β θ) x) ^ (n - 1) +
        (1 - ENNReal.ofReal (cdfOf (bidLaw E β θ) x) ^ (n - 1)) *
          ∑ k : Fin n, ENNReal.ofReal (ψ k (fun _ => d)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have := bidLaw_isProb E β hβ hθ
  have hG0 : ∀ᵐ a ∂(bidLaw E β θ), 0 ≤ a := PM.ae_ge_of _ 0 (PM.bidLaw_Iio_zero E β hβ hθ)
  have hGd : ∀ᵐ a ∂(bidLaw E β θ), a ≤ d := by
    rw [ae_iff]
    have : {a : ℝ | ¬ a ≤ d} = Ioi d := by ext; simp
    rw [this]; exact bidLaw_Ioi_of_bound E β hβ hθ d hd
  set R : Set (Fin m → ℝ) := univ.pi (fun _ => Iio x) with hRdef
  have hR : MeasurableSet R := MeasurableSet.univ_pi fun _ => measurableSet_Iio
  set K0 := ENNReal.ofReal (ψ ⟨0, by omega⟩ (fun _ => d)) with hK0
  set Ks := ∑ k : Fin (m + 1), ENNReal.ofReal (ψ k (fun _ => d)) with hKs
  have hRm : (Measure.pi fun _ : Fin m => bidLaw E β θ) R =
      ENNReal.ofReal (cdfOf (bidLaw E β θ) x) ^ m := by
    rw [Measure.pi_pi, ← bidLaw_Iio E β hβ hθ x]
    simp
  have hint : ∫⁻ y, (R.indicator (fun _ => K0) y + Rᶜ.indicator (fun _ => Ks) y)
      ∂(Measure.pi fun _ => bidLaw E β θ) =
      K0 * ENNReal.ofReal (cdfOf (bidLaw E β θ) x) ^ m +
        (1 - ENNReal.ofReal (cdfOf (bidLaw E β θ) x) ^ m) * Ks := by
    rw [lintegral_add_left (measurable_const.indicator hR), lintegral_indicator_const hR,
      lintegral_indicator_const hR.compl, prob_compl_eq_one_sub hR, hRm, mul_comm Ks]
  rw [← hint]
  apply PM.cost_le E β hβ hθ ψ tb i v x _
    ((measurable_const.indicator hR).add (measurable_const.indicator hR.compl))
  filter_upwards [PM.ae_pi_all _ _ (fun _ => hG0), PM.ae_pi_all _ _ (fun _ => hGd)]
    with y hy0 hyd
  have hle : ∀ k, ENNReal.ofReal (ψ k (Fin.insertNth (α := fun _ => ℝ) i x y)) ≤
      ENNReal.ofReal (ψ k (fun _ => d)) := by
    intro k
    apply ENNReal.ofReal_le_ofReal
    apply hψ.2.2.1 _ _ _ (PM.insertNth_nonneg i hx0 hy0)
    intro k'
    rcases Fin.eq_self_or_eq_succAbove i k' with rfl | ⟨j, rfl⟩
    · simpa using hxd
    · simpa using hyd j
  unfold PM.Phi
  rw [Pi.add_apply]
  by_cases hyR : y ∈ R
  · rw [indicator_of_mem hyR, indicator_of_notMem (show y ∉ Rᶜ from fun h => h hyR), add_zero]
    have hyx : ∀ j, y j < x := fun j => hyR j (mem_univ _)
    rw [PM.rank_insertNth_zero tb i x y hyx]
    exact hle _
  · rw [indicator_of_notMem hyR, indicator_of_mem (show y ∈ Rᶜ from hyR), zero_add]
    exact (hle _).trans (Finset.single_le_sum (f := fun k => ENNReal.ofReal (ψ k (fun _ => d)))
      (fun _ _ => zero_le) (Finset.mem_univ _))
end AEL
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace AEL.PA1
open AuctionsExperiments AEL
theorem orderStat_one_ge {n : ℕ} (hn : 1 ≤ n) (b : Fin n → ℝ) (i : Fin n) :
    b i ≤ orderStat b 1 := by
  unfold orderStat
  rw [dif_pos ⟨le_rfl, hn⟩]
  have hm := Tuple.monotone_sort b
  have hle : (Tuple.sort b).symm i ≤ ⟨n - 1, by omega⟩ := by
    rw [Fin.le_def]
    have := ((Tuple.sort b).symm i).isLt
    simp only
    omega
  have h2 := hm hle
  simp only [Function.comp, Equiv.apply_symm_apply] at h2
  exact h2
theorem orderStat_one_exists {n : ℕ} (hn : 1 ≤ n) (b : Fin n → ℝ) :
    ∃ j, orderStat b 1 = b j := by
  unfold orderStat
  rw [dif_pos ⟨le_rfl, hn⟩]
  exact ⟨_, rfl⟩
theorem kthPrice_one_standard {n : ℕ} (hn : 1 ≤ n) : IsStandardAuction (kthPrice n 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ
    unfold kthPrice
    by_cases h : ℓ.val = 0
    · simp only [h, if_true]
      have hs : (Finset.univ : Finset (Fin n)).Nonempty := ⟨ℓ, Finset.mem_univ _⟩
      have heq : (fun b : Fin n → ℝ => orderStat b 1) =
          (Finset.univ.sup' hs (fun i (b : Fin n → ℝ) => b i)) := by
        funext b
        rw [Finset.sup'_apply]
        apply le_antisymm
        · obtain ⟨j, hj⟩ := orderStat_one_exists hn b
          rw [hj]
          exact Finset.le_sup' (fun i => b i) (Finset.mem_univ j)
        · exact Finset.sup'_le _ _ (fun i _ => orderStat_one_ge hn b i)
      rw [heq]
      exact Finset.measurable_sup' hs (fun i _ => measurable_pi_apply i)
    · simp only [h, if_false]
      exact measurable_const
  · intro ℓ b hb
    unfold kthPrice
    split_ifs
    · obtain ⟨j, hj⟩ := orderStat_one_exists hn b
      rw [hj]; exact hb j
    · exact le_rfl
  · intro ℓ b b' _ hbb'
    unfold kthPrice
    split_ifs
    · obtain ⟨j, hj⟩ := orderStat_one_exists hn b
      rw [hj]; exact (hbb' j).trans (orderStat_one_ge hn b' j)
    · exact le_rfl
  · intro ℓ b σ
    unfold kthPrice
    split_ifs
    · apply le_antisymm
      · obtain ⟨j, hj⟩ := orderStat_one_exists hn (b ∘ σ)
        rw [hj]; exact orderStat_one_ge hn b (σ j)
      · obtain ⟨j, hj⟩ := orderStat_one_exists hn b
        rw [hj]
        have := orderStat_one_ge hn (b ∘ σ) (σ.symm j)
        simpa [Function.comp] using this
    · rfl
  · intro ℓ b _ h
    unfold kthPrice
    split_ifs with h0
    · rw [h0] at h; simpa using h
    · rfl
theorem goodOf {E : ValueFamily} {n : ℕ} {ψ : Fin n → (Fin n → ℝ) → ℝ} {tb : TieBreak n}
    {β : ℝ → ℝ → ℝ} (h : IsSymMonoEq E n ψ tb β) : GoodBid E β :=
  fun θ hθ => ⟨(h θ hθ).1, (h θ hθ).2.1, (h θ hθ).2.2.1⟩
theorem key (E : ValueFamily) (n : ℕ) (hn : 2 ≤ n)
    (ψ : Fin n → (Fin n → ℝ) → ℝ) (hψ : IsStandardAuction ψ)
    (tb₁ tb : TieBreak n) (β₁ β : ℝ → ℝ → ℝ)
    (h₁ : IsSymMonoEq E n (kthPrice n 1) tb₁ β₁) (hβ : IsSymMonoEq E n ψ tb β)
    {t : ℝ} (ht : t ∈ E.Θ) (i : Fin n) {u : ℝ} (hu : u ∈ E.I t) :
    cost (standardMech ψ tb 1) (iidGiven (E.valueLaw t) i u) (β t) i (β t u) =
      ENNReal.ofReal (β₁ t u * E.cdf t u ^ (n - 1)) := by
  rw [revenue_equiv E n hn ψ hψ tb (β t) ht (hβ t ht) i hu,
    ← revenue_equiv E n hn (kthPrice n 1) (kthPrice_one_standard (by omega)) tb₁ (β₁ t) ht
      (h₁ t ht) i hu,
    cost_firstPrice E n hn tb₁ (β₁ t) ht (h₁ t ht).1 (h₁ t ht).2.1 (h₁ t ht).2.2.1 i u hu]
theorem cdfOf_pos_iff (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {t : ℝ}
    (ht : t ∈ E.Θ) (x : ℝ) : 0 < cdfOf (bidLaw E β t) x ↔ β t (E.vlo t) < x := by
  rw [cdfOf_bidLaw E β hβ ht x]
  constructor
  · intro h
    by_contra hx
    rw [not_lt] at hx
    rw [leftInv_of_le E β hβ ht hx, cdf_of_le_vlo E ht le_rfl] at h
    exact lt_irrefl _ h
  · intro hx
    apply cdf_pos E ht
    by_cases h2 : (x : EReal) < extBid E β t (E.vhi t)
    · exact (leftInv_interior E β hβ ht hx h2).1.1
    · rw [leftInv_of_ge E β hβ ht (not_lt.1 h2)]
      exact E.vlo_lt_vhi t ht
theorem cdfOf_lt_one_iff (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {t : ℝ}
    (ht : t ∈ E.Θ) (x : ℝ) :
    cdfOf (bidLaw E β t) x < 1 ↔ (x : EReal) < extBid E β t (E.vhi t) := by
  rw [cdfOf_bidLaw E β hβ ht x]
  constructor
  · intro h
    by_contra hx
    rw [not_lt] at hx
    rw [leftInv_of_ge E β hβ ht hx, cdf_of_vhi_le E ht le_rfl] at h
    exact lt_irrefl _ h
  · intro hx
    by_cases h1 : β t (E.vlo t) < x
    · exact cdf_lt_one E ht (leftInv_interior E β hβ ht h1 hx).1.2
    · rw [leftInv_of_le E β hβ ht (not_lt.1 h1), cdf_of_le_vlo E ht le_rfl]
      exact zero_lt_one
theorem fosd (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ θ' : ℝ}
    (hθ : θ ∈ E.Θ) (hθ' : θ' ∈ E.Θ) (hLR : LRle (bidLaw E β θ') (bidLaw E β θ)) (x : ℝ) :
    cdfOf (bidLaw E β θ) x ≤ cdfOf (bidLaw E β θ') x := by
  have := bidLaw_isProb E β hβ hθ
  have := bidLaw_isProb E β hβ hθ'
  exact ENNReal.toReal_mono (measure_ne_top _ _) (LRle_Iic hLR x)
theorem phi_mono (E : ValueFamily) (β₁ β : ℝ → ℝ → ℝ) (hg1 : GoodBid E β₁) (hg : GoodBid E β)
    {t : ℝ} (ht : t ∈ E.Θ) : Monotone (fun y => extBid E β₁ t (leftInv E β t y)) :=
  fun _ _ hxy => extBid_monotoneOn E β₁ hg1 ht (leftInv_mem E β ht _) (leftInv_mem E β ht _)
    (leftInv_monotone E β hg ht hxy)
theorem phi_cont (E : ValueFamily) (β₁ β : ℝ → ℝ → ℝ) (hg1 : GoodBid E β₁) (hg : GoodBid E β)
    {t : ℝ} (ht : t ∈ E.Θ) : Continuous (fun y => extBid E β₁ t (leftInv E β t y)) :=
  (extBid_continuousOn E β₁ hg1 ht).comp_continuous (leftInv_continuous E β hg ht)
    (fun y => leftInv_mem E β ht y)
theorem arith1 {a a' p p' : ℝ} (k : ℕ) (ha : 0 ≤ a) (ha' : 0 ≤ a') (hp : 0 < p) (hp' : 0 < p')
    (h : ENNReal.ofReal (a' * p' ^ k) * ENNReal.ofReal p ^ k ≤
      ENNReal.ofReal (a * p ^ k) * ENNReal.ofReal p' ^ k) : a' ≤ a := by
  have e1 : ENNReal.ofReal (a' * p' ^ k) * ENNReal.ofReal p ^ k =
      ENNReal.ofReal (a' * p' ^ k * p ^ k) := by
    rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ a' * p' ^ k), ENNReal.ofReal_pow hp.le]
  have e2 : ENNReal.ofReal (a * p ^ k) * ENNReal.ofReal p' ^ k =
      ENNReal.ofReal (a * p ^ k * p' ^ k) := by
    rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ a * p ^ k), ENNReal.ofReal_pow hp'.le]
  rw [e1, e2, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have hq : 0 < p' ^ k * p ^ k := by positivity
  have : a' * (p' ^ k * p ^ k) ≤ a * (p' ^ k * p ^ k) := by
    calc a' * (p' ^ k * p ^ k) = a' * p' ^ k * p ^ k := by ring
      _ ≤ a * p ^ k * p' ^ k := h
      _ = a * (p' ^ k * p ^ k) := by ring
  exact le_of_mul_le_mul_right this hq
theorem arith2 {a P0 S F : ℝ} (k : ℕ) (hP0 : 0 ≤ P0) (hS : 0 ≤ S) (hF0 : 0 < F) (hF1 : F ≤ 1)
    (h : ENNReal.ofReal (a * F ^ k) ≤ ENNReal.ofReal P0 * ENNReal.ofReal F ^ k +
      (1 - ENNReal.ofReal F ^ k) * ENNReal.ofReal S) :
    a ≤ P0 + (1 / F ^ k - 1) * S := by
  have hFk : F ^ k ≤ 1 := pow_le_one₀ hF0.le hF1
  have hFk0 : 0 < F ^ k := pow_pos hF0 k
  have hnn : 0 ≤ P0 * F ^ k + (1 - F ^ k) * S :=
    add_nonneg (mul_nonneg hP0 hFk0.le) (mul_nonneg (sub_nonneg.2 hFk) hS)
  have e : ENNReal.ofReal P0 * ENNReal.ofReal F ^ k +
      (1 - ENNReal.ofReal F ^ k) * ENNReal.ofReal S =
      ENNReal.ofReal (P0 * F ^ k + (1 - F ^ k) * S) := by
    rw [ENNReal.ofReal_add (mul_nonneg hP0 hFk0.le) (mul_nonneg (sub_nonneg.2 hFk) hS),
      ENNReal.ofReal_mul hP0, ENNReal.ofReal_mul (sub_nonneg.2 hFk),
      ENNReal.ofReal_sub _ hFk0.le, ENNReal.ofReal_one, ENNReal.ofReal_pow hF0.le]
  rw [e, ENNReal.ofReal_le_ofReal_iff hnn] at h
  have e2 : P0 + (1 / F ^ k - 1) * S = (P0 * F ^ k + (1 - F ^ k) * S) / F ^ k := by
    field_simp
  rw [e2, le_div_iff₀ hFk0]
  exact h
theorem arith3 {P a F : ℝ} (k : ℕ) (hP : 0 ≤ P) (ha : 0 ≤ a) (hF : 0 < F)
    (h : ENNReal.ofReal P * ENNReal.ofReal F ^ k ≤ ENNReal.ofReal (a * F ^ k)) : P ≤ a := by
  have hFk0 : 0 < F ^ k := pow_pos hF k
  rw [← ENNReal.ofReal_pow hF.le, ← ENNReal.ofReal_mul hP,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha hFk0.le)] at h
  exact le_of_mul_le_mul_right h hFk0
theorem interior (E : ValueFamily) (n : ℕ) (hn : 2 ≤ n)
    (ψ : Fin n → (Fin n → ℝ) → ℝ) (hψ : IsStandardAuction ψ)
    (tb₁ tb : TieBreak n) (β₁ β : ℝ → ℝ → ℝ)
    (h₁ : IsSymMonoEq E n (kthPrice n 1) tb₁ β₁) (hβ : IsSymMonoEq E n ψ tb β)
    (hG : FamilyMLRP E.Θ (bidLaw E β)) {θ θ' : ℝ} (hθ : θ ∈ E.Θ) (hθ' : θ' ∈ E.Θ)
    (hlt : θ' < θ) {y : ℝ} (h1 : β θ (E.vlo θ) < y)
    (h2 : (y : EReal) < extBid E β θ' (E.vhi θ')) :
    extBid E β₁ θ' (leftInv E β θ' y) ≤ extBid E β₁ θ (leftInv E β θ y) := by
  have hg := goodOf hβ
  have hg1 := goodOf h₁
  have hLR := hG θ hθ θ' hθ' hlt
  have hF := fosd E β hg hθ hθ' hLR y
  have hp : 0 < cdfOf (bidLaw E β θ) y := (cdfOf_pos_iff E β hg hθ y).2 h1
  have h1' : β θ' (E.vlo θ') < y := (cdfOf_pos_iff E β hg hθ' y).1 (hp.trans_le hF)
  have h2' : (y : EReal) < extBid E β θ (E.vhi θ) :=
    (cdfOf_lt_one_iff E β hg hθ y).1 (hF.trans_lt ((cdfOf_lt_one_iff E β hg hθ' y).2 h2))
  have hc := cdfOf_bidLaw E β hg hθ y
  have hc' := cdfOf_bidLaw E β hg hθ' y
  obtain ⟨hu, hbu⟩ := leftInv_interior E β hg hθ h1 h2'
  obtain ⟨hu', hbu'⟩ := leftInv_interior E β hg hθ' h1' h2
  have hm := cost_ratio_mono E n hn ψ hψ tb β hg hθ hθ' hLR ⟨0, by omega⟩
    (leftInv E β θ y) (leftInv E β θ' y) y hp
  have hk := key E n hn ψ hψ tb₁ tb β₁ β h₁ hβ hθ ⟨0, by omega⟩ (u := leftInv E β θ y)
    ⟨hu.1.le, hu.2⟩
  have hk' := key E n hn ψ hψ tb₁ tb β₁ β h₁ hβ hθ' ⟨0, by omega⟩ (u := leftInv E β θ' y)
    ⟨hu'.1.le, hu'.2⟩
  rw [hbu] at hk
  rw [hbu'] at hk'
  rw [hk, hk', hc, hc'] at hm
  rw [extBid_of_lt E β₁ hu.2, extBid_of_lt E β₁ hu'.2, EReal.coe_le_coe_iff]
  rw [hc] at hp
  have hp' : 0 < E.cdf θ' (leftInv E β θ' y) := cdf_pos E hθ' hu'.1
  exact arith1 (n - 1) ((hg1 θ hθ).2.2 _ ⟨hu.1.le, hu.2⟩) ((hg1 θ' hθ').2.2 _ ⟨hu'.1.le, hu'.2⟩)
    hp hp' hm
theorem upper_bound (E : ValueFamily) (n : ℕ) (hn : 2 ≤ n)
    (ψ : Fin n → (Fin n → ℝ) → ℝ) (hψ : IsStandardAuction ψ)
    (tb₁ tb : TieBreak n) (β₁ β : ℝ → ℝ → ℝ)
    (h₁ : IsSymMonoEq E n (kthPrice n 1) tb₁ β₁) (hβ : IsSymMonoEq E n ψ tb β)
    {θ' : ℝ} (hθ' : θ' ∈ E.Θ) {d : ℝ} (hd0 : 0 ≤ d)
    (hD : extBid E β θ' (E.vhi θ') ≤ (d : EReal)) :
    ∀ u' ∈ E.I θ', β₁ θ' u' ≤ ψ ⟨0, by omega⟩ (fun _ => d) := by
  have hg := goodOf hβ
  have hg1 := goodOf h₁
  intro u' hu'
  have hdall : ∀ w ∈ E.I θ', β θ' w ≤ d := fun w hw =>
    EReal.coe_le_coe_iff.1 ((bid_le_extBid_top E β hg hθ' hw).trans hD)
  set P0 := ψ ⟨0, by omega⟩ (fun _ => d) with hP0def
  set S := ∑ j : Fin n, ψ j (fun _ => d) with hSdef
  have hdnn : ∀ i : Fin n, 0 ≤ (fun _ : Fin n => d) i := fun _ => hd0
  have hP0 : 0 ≤ P0 := hψ.2.1 _ _ hdnn
  have hS : 0 ≤ S := Finset.sum_nonneg (fun j _ => hψ.2.1 j _ hdnn)
  have hbound : ∀ u'' ∈ Ioo u' (E.vhi θ'),
      β₁ θ' u' ≤ P0 + (1 / E.cdf θ' u'' ^ (n - 1) - 1) * S := by
    intro u'' hu''
    have hu''I : u'' ∈ E.I θ' := ⟨hu'.1.trans hu''.1.le, hu''.2⟩
    have hmono : β₁ θ' u' ≤ β₁ θ' u'' :=
      (hg1 θ' hθ').2.1.monotoneOn hu' hu''I hu''.1.le
    have hc := cost_upper E n hn ψ hψ tb β hg hθ' ⟨0, by omega⟩ u'' (β θ' u'') d
      ((hg θ' hθ').2.2 _ hu''I) (hdall _ hu''I) hdall
    rw [key E n hn ψ hψ tb₁ tb β₁ β h₁ hβ hθ' ⟨0, by omega⟩ hu''I,
      cdfOf_bidLaw E β hg hθ', leftInv_bid E β hg hθ' hu''I,
      ← ENNReal.ofReal_sum_of_nonneg (fun j _ => hψ.2.1 j _ hdnn)] at hc
    have hF0 : 0 < E.cdf θ' u'' := cdf_pos E hθ' (lt_of_le_of_lt hu'.1 hu''.1)
    exact hmono.trans (arith2 (n - 1) hP0 hS hF0 (cdf_le_one E hθ' _) hc)
  have hcF : ContinuousAt (fun u => E.cdf θ' u ^ (n - 1)) (E.vhi θ') :=
    ((cdf_continuous E hθ').pow _).continuousAt
  have h1 : E.cdf θ' (E.vhi θ') ^ (n - 1) = 1 := by
    rw [cdf_of_vhi_le E hθ' le_rfl, one_pow]
  have hgc : ContinuousAt (fun u => P0 + (1 / E.cdf θ' u ^ (n - 1) - 1) * S) (E.vhi θ') :=
    continuousAt_const.add (((continuousAt_const.div hcF (by rw [h1]; exact one_ne_zero)).sub
      continuousAt_const).mul continuousAt_const)
  have ht : Tendsto (fun u => P0 + (1 / E.cdf θ' u ^ (n - 1) - 1) * S) (𝓝[<] (E.vhi θ'))
      (𝓝 P0) := by
    have := hgc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (E.vhi θ')))
    convert this using 2
    show P0 = P0 + (1 / E.cdf θ' (E.vhi θ') ^ (n - 1) - 1) * S
    rw [h1]; ring
  exact ge_of_tendsto ht (Filter.mem_of_superset (Ioo_mem_nhdsLT hu'.2) hbound)
theorem lower_bound (E : ValueFamily) (n : ℕ) (hn : 2 ≤ n)
    (ψ : Fin n → (Fin n → ℝ) → ℝ) (hψ : IsStandardAuction ψ)
    (tb₁ tb : TieBreak n) (β₁ β : ℝ → ℝ → ℝ)
    (h₁ : IsSymMonoEq E n (kthPrice n 1) tb₁ β₁) (hβ : IsSymMonoEq E n ψ tb β)
    {θ : ℝ} (hθ : θ ∈ E.Θ) {d : ℝ} (hd0 : 0 ≤ d) (hdc : d ≤ β θ (E.vlo θ)) :
    ψ ⟨0, by omega⟩ (fun _ => d) ≤ β₁ θ (E.vlo θ) := by
  have hg := goodOf hβ
  have hg1 := goodOf h₁
  have hlohi := E.vlo_lt_vhi θ hθ
  have hloI : E.vlo θ ∈ E.I θ := ⟨le_rfl, hlohi⟩
  have hc0 : 0 ≤ β θ (E.vlo θ) := (hg θ hθ).2.2 _ hloI
  have hmon : ψ ⟨0, by omega⟩ (fun _ => d) ≤ ψ ⟨0, by omega⟩ (fun _ => β θ (E.vlo θ)) :=
    hψ.2.2.1 _ _ _ (fun _ => hd0) (fun _ => hdc)
  have hP : 0 ≤ ψ ⟨0, by omega⟩ (fun _ => β θ (E.vlo θ)) := hψ.2.1 _ _ (fun _ => hc0)
  have hb : ∀ u ∈ Ioo (E.vlo θ) (E.vhi θ),
      ψ ⟨0, by omega⟩ (fun _ => d) ≤ β₁ θ u := by
    intro u hu
    have huI : u ∈ E.I θ := ⟨hu.1.le, hu.2⟩
    have hc := cost_lower E n hn ψ hψ tb β hg hθ ⟨0, by omega⟩ u (β θ u)
      ((hg θ hθ).2.1.monotoneOn hloI huI hu.1.le)
    rw [key E n hn ψ hψ tb₁ tb β₁ β h₁ hβ hθ ⟨0, by omega⟩ huI,
      cdfOf_bidLaw E β hg hθ, leftInv_bid E β hg hθ huI] at hc
    exact hmon.trans (arith3 (n - 1) hP ((hg1 θ hθ).2.2 _ huI) (cdf_pos E hθ hu.1) hc)
  have hcw : ContinuousWithinAt (β₁ θ) (Ioi (E.vlo θ)) (E.vlo θ) :=
    ((hg1 θ hθ).1 _ hloI).mono_of_mem_nhdsWithin (Ico_mem_nhdsGT hlohi)
  exact ge_of_tendsto hcw.tendsto (Filter.mem_of_superset (Ioo_mem_nhdsGT hlohi) hb)
theorem main_ineq (E : ValueFamily) (n : ℕ) (hn : 2 ≤ n)
    (ψ : Fin n → (Fin n → ℝ) → ℝ) (hψ : IsStandardAuction ψ)
    (tb₁ tb : TieBreak n) (β₁ β : ℝ → ℝ → ℝ)
    (h₁ : IsSymMonoEq E n (kthPrice n 1) tb₁ β₁) (hβ : IsSymMonoEq E n ψ tb β)
    (hG : FamilyMLRP E.Θ (bidLaw E β)) {θ θ' : ℝ} (hθ : θ ∈ E.Θ) (hθ' : θ' ∈ E.Θ)
    (hlt : θ' < θ) (x : ℝ) :
    extBid E β₁ θ' (leftInv E β θ' x) ≤ extBid E β₁ θ (leftInv E β θ x) := by
  have hg := goodOf hβ
  have hg1 := goodOf h₁
  have hmono := phi_mono E β₁ β hg1 hg hθ
  have hmono' := phi_mono E β₁ β hg1 hg hθ'
  have hcont := phi_cont E β₁ β hg1 hg hθ
  have hcont' := phi_cont E β₁ β hg1 hg hθ'
  set a := β θ (E.vlo θ) with ha
  set D' := extBid E β θ' (E.vhi θ') with hD'
  have hD'0 : (0 : EReal) ≤ D' := by
    have hloI : E.vlo θ' ∈ E.I θ' := ⟨le_rfl, E.vlo_lt_vhi θ' hθ'⟩
    exact (EReal.coe_le_coe_iff.2 ((hg θ' hθ').2.2 _ hloI)).trans
      (bid_le_extBid_top E β hg hθ' hloI)
  have hD'bot : D' ≠ ⊥ := ne_bot_of_le_ne_bot (by simp) hD'0
  by_cases hA : (a : EReal) < D'
  · 
    obtain ⟨b, hab, hbD, hxb⟩ : ∃ b : ℝ, a < b ∧ (b : EReal) ≤ D' ∧ (x ≤ b ∨ D' = b) := by
      by_cases htop : D' = ⊤
      · refine ⟨max x a + 1, by linarith [le_max_right x a], by rw [htop]; exact le_top,
          Or.inl (by linarith [le_max_left x a])⟩
      · refine ⟨D'.toReal, ?_, by rw [EReal.coe_toReal htop hD'bot], Or.inr
          (EReal.coe_toReal htop hD'bot).symm⟩
        rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal htop hD'bot]
        exact hA
    have hS : IsClosed {y : ℝ | extBid E β₁ θ' (leftInv E β θ' y) ≤
        extBid E β₁ θ (leftInv E β θ y)} := isClosed_le hcont' hcont
    have hsub : Ioo a b ⊆ {y : ℝ | extBid E β₁ θ' (leftInv E β θ' y) ≤
        extBid E β₁ θ (leftInv E β θ y)} := by
      intro y hy
      exact interior E n hn ψ hψ tb₁ tb β₁ β h₁ hβ hG hθ hθ' hlt hy.1
        (lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hy.2) hbD)
    have hIcc : Icc a b ⊆ {y : ℝ | extBid E β₁ θ' (leftInv E β θ' y) ≤
        extBid E β₁ θ (leftInv E β θ y)} := by
      rw [← closure_Ioo (ne_of_lt hab)]
      exact closure_minimal hsub hS
    rcases lt_or_ge x a with hxa | hxa
    · have e1 : leftInv E β θ x = leftInv E β θ a := by
        rw [leftInv_of_le E β hg hθ hxa.le, leftInv_of_le E β hg hθ le_rfl]
      calc extBid E β₁ θ' (leftInv E β θ' x) ≤ extBid E β₁ θ' (leftInv E β θ' a) :=
            hmono' hxa.le
        _ ≤ extBid E β₁ θ (leftInv E β θ a) := hIcc ⟨le_rfl, hab.le⟩
        _ = extBid E β₁ θ (leftInv E β θ x) := by rw [e1]
    · rcases le_or_gt x b with hxb' | hxb'
      · exact hIcc ⟨hxa, hxb'⟩
      · have hDb : D' = b := by
          rcases hxb with h | h
          · exact absurd h (not_le.2 hxb')
          · exact h
        have e1 : leftInv E β θ' x = leftInv E β θ' b := by
          rw [leftInv_of_ge E β hg hθ' (x := x) (by
                rw [← hD', hDb]; exact EReal.coe_le_coe_iff.2 hxb'.le),
            leftInv_of_ge E β hg hθ' (x := b) (by rw [← hD', hDb])]
        calc extBid E β₁ θ' (leftInv E β θ' x) = extBid E β₁ θ' (leftInv E β θ' b) := by
              rw [e1]
          _ ≤ extBid E β₁ θ (leftInv E β θ b) := hIcc ⟨hab.le, le_rfl⟩
          _ ≤ extBid E β₁ θ (leftInv E β θ x) := hmono hxb'.le
  · 
    rw [not_lt] at hA
    have htop : D' ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top a) hA
    set d := D'.toReal with hd
    have hdD : (d : EReal) = D' := EReal.coe_toReal htop hD'bot
    have hd0 : 0 ≤ d := by
      rw [← EReal.coe_le_coe_iff, hdD]; exact hD'0
    have hda : d ≤ a := by
      rw [← EReal.coe_le_coe_iff, hdD]; exact hA
    have hup := upper_bound E n hn ψ hψ tb₁ tb β₁ β h₁ hβ hθ' hd0 hdD.ge
    have hlow := lower_bound E n hn ψ hψ tb₁ tb β₁ β h₁ hβ hθ hd0 hda
    have hlohi := E.vlo_lt_vhi θ hθ
    have hlohi' := E.vlo_lt_vhi θ' hθ'
    have hsup : extBid E β₁ θ' (E.vhi θ') ≤ ((ψ ⟨0, by omega⟩ (fun _ => d) : ℝ) : EReal) := by
      unfold extBid
      rw [if_neg (lt_irrefl _)]
      apply sSup_le
      rintro _ ⟨w, hw, rfl⟩
      exact EReal.coe_le_coe_iff.2 (hup w hw)
    calc extBid E β₁ θ' (leftInv E β θ' x) ≤ extBid E β₁ θ' (E.vhi θ') :=
          extBid_monotoneOn E β₁ hg1 hθ' (leftInv_mem E β hθ' x)
            (right_mem_Icc.2 hlohi'.le) (leftInv_mem E β hθ' x).2
      _ ≤ ((ψ ⟨0, by omega⟩ (fun _ => d) : ℝ) : EReal) := hsup
      _ ≤ (β₁ θ (E.vlo θ) : EReal) := EReal.coe_le_coe_iff.2 hlow
      _ = extBid E β₁ θ (E.vlo θ) := (extBid_of_lt E β₁ hlohi).symm
      _ ≤ extBid E β₁ θ (leftInv E β θ x) :=
          extBid_monotoneOn E β₁ hg1 hθ (left_mem_Icc.2 hlohi.le) (leftInv_mem E β hθ x)
            (leftInv_mem E β hθ x).1
end AEL.PA1
namespace AEL
open AuctionsExperiments
theorem theorem_1_main (E : ValueFamily) (hE : E.MLRP) (n : ℕ) (hn : 2 ≤ n)
    (ψ : Fin n → (Fin n → ℝ) → ℝ) (hψ : IsStandardAuction ψ)
    (tb₁ tb : TieBreak n) (β₁ β : ℝ → ℝ → ℝ)
    (h₁ : IsSymMonoEq E n (kthPrice n 1) tb₁ β₁) (hβ : IsSymMonoEq E n ψ tb β)
    (hG : FamilyMLRP E.Θ (bidLaw E β)) :
    MoreAccurate E.Θ (bidLaw E β₁) (bidLaw E β) := by
  refine (lemma_1 E β₁ β (PA1.goodOf h₁) (PA1.goodOf hβ)).2 ?_
  intro θ hθ θ' hθ' hlt x _
  exact PA1.main_ineq E n hn ψ hψ tb₁ tb β₁ β h₁ hβ hG hθ hθ' hlt x
end AEL
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace AEL.PF
open AuctionsExperiments AEL
theorem kap_coe (r : ℝ) : kap (r : EReal) = Real.arctan r := by
  simp [kap]
theorem arctan_lt_two (r : ℝ) : Real.arctan r < 2 := by
  have h1 := Real.arctan_lt_pi_div_two r
  have h2 := Real.pi_lt_four
  linarith
theorem kap_lt_of_lt {a b : EReal} (hab : a < b) (ha : a ≠ ⊥) : kap a < kap b := by
  have hat : a ≠ ⊤ := ne_top_of_lt hab
  have hb : b ≠ ⊥ := ne_bot_of_gt hab
  by_cases hbt : b = ⊤
  · subst hbt
    lift a to ℝ using ⟨hat, ha⟩
    rw [kap_coe]; simp only [kap, if_true]; exact arctan_lt_two a
  · lift a to ℝ using ⟨hat, ha⟩
    lift b to ℝ using ⟨hbt, hb⟩
    rw [kap_coe, kap_coe]
    exact Real.arctan_strictMono (EReal.coe_lt_coe_iff.mp hab)
theorem kap_le_of_le {a b : EReal} (hab : a ≤ b) (ha : a ≠ ⊥) : kap a ≤ kap b := by
  rcases hab.lt_or_eq with h | h
  · exact (kap_lt_of_lt h ha).le
  · rw [h]
theorem extBid_ne_bot (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) (u : ℝ) : extBid E β θ u ≠ ⊥ := by
  by_cases hu : u < E.vhi θ
  · rw [extBid_of_lt E β hu]; exact EReal.coe_ne_bot _
  · have hvlo : E.vlo θ ∈ E.I θ := ⟨le_rfl, E.vlo_lt_vhi θ hθ⟩
    have h := bid_le_extBid_top E β hβ hθ hvlo
    have heq : extBid E β θ u = extBid E β θ (E.vhi θ) := by
      simp [extBid, hu]
    rw [heq]
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h
theorem extBid_strictMonoOn (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) : StrictMonoOn (extBid E β θ) (Icc (E.vlo θ) (E.vhi θ)) := by
  intro u hu w hw huw
  have hu' : u < E.vhi θ := lt_of_lt_of_le huw hw.2
  rw [extBid_of_lt E β hu']
  rcases hw.2.lt_or_eq with hw' | hw'
  · rw [extBid_of_lt E β hw']
    exact EReal.coe_lt_coe_iff.mpr ((hβ θ hθ).2.1 ⟨hu.1, hu'⟩ ⟨hw.1, hw'⟩ huw)
  · 
    set m := (u + E.vhi θ) / 2 with hm
    have hm1 : u < m := by rw [hm]; linarith
    have hm2 : m < E.vhi θ := by rw [hm]; linarith
    have hmI : m ∈ E.I θ := ⟨le_trans hu.1 hm1.le, hm2⟩
    have h1 : (β θ u : EReal) < β θ m :=
      EReal.coe_lt_coe_iff.mpr ((hβ θ hθ).2.1 ⟨hu.1, hu'⟩ hmI hm1)
    have h2 := bid_le_extBid_top E β hβ hθ hmI
    rw [hw']
    exact lt_of_lt_of_le h1 h2
theorem T_eq (E : ValueFamily) (β β' : ℝ → ℝ → ℝ) (hβ : GoodBid E β) (hβ' : GoodBid E β')
    {θ : ℝ} (hθ : θ ∈ E.Θ) (y : ℝ) :
    rightInv (bidLaw E β θ) (cdfOf (bidLaw E β' θ) y) = extBid E β θ (leftInv E β' θ y) := by
  rw [cdfOf_bidLaw E β' hβ' hθ, rightInv_bidLaw E β hβ hθ (leftInv_mem E β' hθ y)]
theorem T_monotone (E : ValueFamily) (β β' : ℝ → ℝ → ℝ) (hβ : GoodBid E β) (hβ' : GoodBid E β')
    {θ : ℝ} (hθ : θ ∈ E.Θ) :
    Monotone (fun y => kap (rightInv (bidLaw E β θ) (cdfOf (bidLaw E β' θ) y))) := by
  intro x y hxy
  simp only [T_eq E β β' hβ hβ' hθ]
  apply kap_le_of_le _ (extBid_ne_bot E β hβ hθ _)
  exact extBid_monotoneOn E β hβ hθ (leftInv_mem E β' hθ x) (leftInv_mem E β' hθ y)
    (leftInv_monotone E β' hβ' hθ hxy)
theorem T_embed (E : ValueFamily) (β β' : ℝ → ℝ → ℝ) (hβ : GoodBid E β) (hβ' : GoodBid E β')
    {θ : ℝ} (hθ : θ ∈ E.Θ) :
    ∃ S : Set ℝ, MeasurableSet S ∧ bidLaw E β' θ Sᶜ = 0 ∧ ∀ z : ℝ, ∀ x ∈ S,
      kap (rightInv (bidLaw E β θ) (cdfOf (bidLaw E β' θ) z)) ≤
        kap (rightInv (bidLaw E β θ) (cdfOf (bidLaw E β' θ) x)) → z ≤ x := by
  set S : Set ℝ := {x | β' θ (E.vlo θ) ≤ x ∧ (x : EReal) < extBid E β' θ (E.vhi θ)} with hS
  have hlohi := E.vlo_lt_vhi θ hθ
  have hvloI : E.vlo θ ∈ E.I θ := ⟨le_rfl, hlohi⟩
  have hSm : MeasurableSet S := (measurableSet_Ici).inter
      (measurableSet_lt measurable_coe_real_ereal measurable_const)
  refine ⟨S, hSm, ?_, ?_⟩
  · 
    rw [bidLaw, Measure.map_apply_of_aemeasurable (bid_aemeasurable E β' hβ' hθ) hSm.compl]
    apply measure_mono_null _ (valueLaw_compl_Ioo E hθ)
    intro v hv
    simp only [mem_preimage, mem_compl_iff] at hv ⊢
    intro hvI
    apply hv
    have hvI' : v ∈ E.I θ := ⟨hvI.1.le, hvI.2⟩
    refine ⟨((hβ' θ hθ).2.1.monotoneOn hvloI hvI' hvI.1.le), ?_⟩
    have := extBid_strictMonoOn E β' hβ' hθ ⟨hvI.1.le, hvI.2.le⟩
      ⟨hlohi.le, le_rfl⟩ hvI.2
    rwa [extBid_of_lt E β' hvI.2] at this
  · intro z x hx hTle
    by_contra hzx
    push Not at hzx
    simp only [T_eq E β β' hβ hβ' hθ] at hTle
    obtain ⟨u, huI, hux⟩ : ∃ u ∈ E.I θ, β' θ u = x := by
      rcases hx.1.lt_or_eq with h | h
      · obtain ⟨h1, h2⟩ := leftInv_interior E β' hβ' hθ h hx.2
        exact ⟨_, ⟨h1.1.le, h1.2⟩, h2⟩
      · exact ⟨_, hvloI, h⟩
    have hlx : leftInv E β' θ x = u := by rw [← hux]; exact leftInv_bid E β' hβ' hθ huI
    have hlt : leftInv E β' θ x < leftInv E β' θ z := by
      rw [hlx]
      by_cases hz : extBid E β' θ (E.vhi θ) ≤ (z : EReal)
      · rw [leftInv_of_ge E β' hβ' hθ hz]; exact huI.2
      · push Not at hz
        have hz1 : β' θ (E.vlo θ) < z := lt_of_le_of_lt hx.1 hzx
        obtain ⟨h1, h2⟩ := leftInv_interior E β' hβ' hθ hz1 hz
        by_contra hle
        push Not at hle
        have := (hβ' θ hθ).2.1.monotoneOn ⟨h1.1.le, h1.2⟩ huI hle
        rw [h2] at this
        linarith
    have := kap_lt_of_lt (extBid_strictMonoOn E β hβ hθ (leftInv_mem E β' hθ x)
      (leftInv_mem E β' hθ z) hlt) (extBid_ne_bot E β hβ hθ _)
    linarith
end AEL.PF
namespace AEL
open AuctionsExperiments
theorem iid_family (E : ValueFamily) (β β' : ℝ → ℝ → ℝ) (hβ : GoodBid E β)
    (hβ' : GoodBid E β') (hacc : MoreAccurate E.Θ (bidLaw E β) (bidLaw E β')) :
    (∀ θ ∈ E.Θ, Monotone (fun y => kap (rightInv (bidLaw E β θ) (cdfOf (bidLaw E β' θ) y)))) ∧
    (∀ θ ∈ E.Θ, ∃ S : Set ℝ, MeasurableSet S ∧ bidLaw E β' θ Sᶜ = 0 ∧ ∀ z : ℝ, ∀ x ∈ S,
      kap (rightInv (bidLaw E β θ) (cdfOf (bidLaw E β' θ) z)) ≤
        kap (rightInv (bidLaw E β θ) (cdfOf (bidLaw E β' θ) x)) → z ≤ x) ∧
    (∀ θ ∈ E.Θ, ∀ θ' ∈ E.Θ, θ' ≤ θ → ∀ y : ℝ,
      kap (rightInv (bidLaw E β θ') (cdfOf (bidLaw E β' θ') y)) ≤
        kap (rightInv (bidLaw E β θ) (cdfOf (bidLaw E β' θ) y))) ∧
    (∀ θ ∈ E.Θ, (bidLaw E β' θ).map (fun y => kap (rightInv (bidLaw E β θ) (cdfOf (bidLaw E β' θ) y)))
      = (bidLaw E β θ).map Real.arctan) := by
  refine ⟨fun θ hθ => PF.T_monotone E β β' hβ hβ' hθ,
    fun θ hθ => PF.T_embed E β β' hβ hβ' hθ, ?_, ?_⟩
  · intro θ hθ θ' hθ' hle y
    rcases hle.lt_or_eq with hlt | heq
    · 
      have key : ∀ t ∈ E.Θ, rightInv (bidLaw E β t) (cdfOf (bidLaw E β' t) y) =
          rightInv (bidLaw E β t) (cdfOf (bidLaw E β' t) (max y 0)) := by
        intro t ht
        rw [PF.T_eq E β β' hβ hβ' ht, PF.T_eq E β β' hβ hβ' ht]
        rcases le_total y 0 with hy | hy
        · rw [max_eq_right hy, leftInv_of_le E β' hβ' ht (le_trans hy ((hβ' t ht).2.2 _
              ⟨le_rfl, E.vlo_lt_vhi t ht⟩)),
            leftInv_of_le E β' hβ' ht ((hβ' t ht).2.2 _ ⟨le_rfl, E.vlo_lt_vhi t ht⟩)]
        · rw [max_eq_left hy]
      rw [key θ hθ, key θ' hθ']
      apply PF.kap_le_of_le (hacc θ hθ θ' hθ' hlt _ (le_max_right _ _))
      rw [PF.T_eq E β β' hβ hβ' hθ']
      exact PF.extBid_ne_bot E β hβ hθ' _
    · rw [heq]
  · intro θ hθ
    have hmT := (PF.T_monotone E β β' hβ hβ' hθ).measurable
    set T := fun y => kap (rightInv (bidLaw E β θ) (cdfOf (bidLaw E β' θ) y)) with hT
    rw [bidLaw, bidLaw, AEMeasurable.map_map_of_aemeasurable hmT.aemeasurable
        (bid_aemeasurable E β' hβ' hθ),
      AEMeasurable.map_map_of_aemeasurable Real.measurable_arctan.aemeasurable
        (bid_aemeasurable E β hβ hθ)]
    apply Measure.map_congr
    have hae : ∀ᵐ v ∂(E.valueLaw θ), v ∈ Ioo (E.vlo θ) (E.vhi θ) :=
      mem_ae_iff.mpr (valueLaw_compl_Ioo E hθ)
    filter_upwards [hae] with v hv
    have hvI : v ∈ E.I θ := ⟨hv.1.le, hv.2⟩
    simp only [Function.comp, hT, PF.T_eq E β β' hβ hβ' hθ, leftInv_bid E β' hβ' hθ hvI,
      extBid_of_lt E β hv.2, PF.kap_coe]
end AEL
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace AEL.PL1
open AuctionsExperiments
theorem A_isCompact {Θ : Set ℝ} (D : MonotoneDP Θ) : IsCompact D.A := by
  rcases D.A_cases with ⟨hf, _⟩ | ⟨a₀, a₁, _, h⟩
  · exact hf.isCompact
  · rw [h]; exact isCompact_Icc
theorem A_measurableSet {Θ : Set ℝ} (D : MonotoneDP Θ) : MeasurableSet D.A :=
  (A_isCompact D).isClosed.measurableSet
theorem A_nonempty {Θ : Set ℝ} (D : MonotoneDP Θ) : D.A.Nonempty := by
  rcases D.A_cases with ⟨_, h⟩ | ⟨a₀, a₁, h0, h⟩
  · exact h
  · exact ⟨a₀, by rw [h]; exact ⟨le_rfl, h0⟩⟩
def ut {Θ : Set ℝ} (D : MonotoneDP Θ) : ℝ × ℝ → ℝ :=
  by classical exact (D.A ×ˢ Θ).piecewise (fun z => D.u z.1 z.2) (fun _ => 0)
theorem ut_measurable {Θ : Set ℝ} (hΘ : IsCompact Θ) (D : MonotoneDP Θ) : Measurable (ut D) := by
  classical
  unfold ut
  exact D.u_continuousOn.measurable_piecewise continuousOn_const
    ((A_measurableSet D).prod hΘ.isClosed.measurableSet)
theorem ut_eq {Θ : Set ℝ} (D : MonotoneDP Θ) {a θ : ℝ} (ha : a ∈ D.A) (hθ : θ ∈ Θ) :
    ut D (a, θ) = D.u a θ := by
  classical
  unfold ut
  rw [Set.piecewise_eq_of_mem]
  exact ⟨ha, hθ⟩
theorem bound_nonneg {Θ : Set ℝ} (hΘ : IsCompact Θ) (D : MonotoneDP Θ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a ∈ D.A, ∀ θ ∈ Θ, |D.u a θ| ≤ M := by
  obtain ⟨C, hC⟩ := ((A_isCompact D).prod hΘ).exists_bound_of_continuousOn D.u_continuousOn
  refine ⟨max C 0, le_max_right _ _, fun a ha θ hθ => ?_⟩
  have := hC (a, θ) ⟨ha, hθ⟩
  simp only [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)
theorem inner_bound {X : Type*} [MeasurableSpace X] {Θ : Set ℝ} (D : MonotoneDP Θ) {M : ℝ}
    (hM : ∀ a ∈ D.A, ∀ θ ∈ Θ, |D.u a θ| ≤ M) (H : ℝ → Measure X)
    (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (H θ)) (σ : X → ℝ) (hσA : ∀ x, σ x ∈ D.A)
    {θ : ℝ} (hθ : θ ∈ Θ) : |∫ x, D.u (σ x) θ ∂(H θ)| ≤ M := by
  have := hprob θ hθ
  have := norm_integral_le_of_norm_le_const (μ := H θ) (f := fun x => D.u (σ x) θ) (C := M)
    (Filter.Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using hM (σ x) (hσA x) θ hθ)
  simpa [Real.norm_eq_abs] using this
theorem outer_bound {X : Type*} [MeasurableSpace X] {Θ : Set ℝ} (q0 : Measure ℝ)
    [IsProbabilityMeasure q0] (hq0 : q0 Θᶜ = 0) (D : MonotoneDP Θ) {M : ℝ}
    (hM : ∀ a ∈ D.A, ∀ θ ∈ Θ, |D.u a θ| ≤ M) (H : ℝ → Measure X)
    (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (H θ)) (σ : X → ℝ) (hσA : ∀ x, σ x ∈ D.A) :
    |payoff D q0 H σ| ≤ M := by
  have hae : ∀ᵐ θ ∂q0, θ ∈ Θ := by
    rw [ae_iff]; exact hq0
  have := norm_integral_le_of_norm_le_const (μ := q0)
    (f := fun θ => ∫ x, D.u (σ x) θ ∂(H θ)) (C := M)
    (hae.mono fun θ hθ => by simpa [Real.norm_eq_abs] using inner_bound D hM H hprob σ hσA hθ)
  simpa [Real.norm_eq_abs, payoff] using this
end AEL.PL1
namespace AEL
open AuctionsExperiments
theorem exists_bound {Θ : Set ℝ} (hΘ : IsCompact Θ) (D : MonotoneDP Θ) :
    ∃ M : ℝ, ∀ a ∈ D.A, ∀ θ ∈ Θ, |D.u a θ| ≤ M := by
  obtain ⟨M, -, hM⟩ := PL1.bound_nonneg hΘ D
  exact ⟨M, hM⟩
theorem payoff_integrand_aesm {X : Type*} [MeasurableSpace X] {Θ : Set ℝ} (hΘ : IsCompact Θ)
    (q0 : Measure ℝ) [IsProbabilityMeasure q0] (hq0 : q0 Θᶜ = 0) (D : MonotoneDP Θ)
    (H : ℝ → Measure X) (hH : ∃ H' : ℝ → Measure X, Measurable H' ∧ ∀ θ ∈ Θ, H' θ = H θ)
    (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (H θ)) (σ : X → ℝ) (hσ : Measurable σ)
    (hσA : ∀ x, σ x ∈ D.A) :
    AEStronglyMeasurable (fun θ => ∫ x, D.u (σ x) θ ∂(H θ)) q0 := by
  classical
  obtain ⟨H', hH'm, hH'⟩ := hH
  have hΘm : MeasurableSet Θ := hΘ.isClosed.measurableSet
  let κf : ℝ → Measure X := fun θ => if θ ∈ Θ then H' θ else 0
  have hκm : Measurable κf := Measurable.ite hΘm hH'm measurable_const
  let κ : Kernel ℝ X := ⟨κf, hκm⟩
  have : IsFiniteKernel κ := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun θ => ?_⟩⟩
    change κf θ univ ≤ 1
    by_cases hθ : θ ∈ Θ
    · simp only [κf, if_pos hθ, hH' θ hθ]
      have := hprob θ hθ
      simp
    · simp [κf, if_neg hθ]
  have hsm : StronglyMeasurable fun θ => ∫ x, PL1.ut D (σ x, θ) ∂κ θ := by
    apply StronglyMeasurable.integral_kernel_prod_right (f := fun θ x => PL1.ut D (σ x, θ))
    apply Measurable.stronglyMeasurable
    exact (PL1.ut_measurable hΘ D).comp ((hσ.comp measurable_snd).prodMk measurable_fst)
  refine hsm.aestronglyMeasurable.congr ?_
  have hae : ∀ᵐ θ ∂q0, θ ∈ Θ := by
    rw [ae_iff]; exact hq0
  filter_upwards [hae] with θ hθ
  change ∫ x, PL1.ut D (σ x, θ) ∂κf θ = _
  simp only [κf, if_pos hθ, hH' θ hθ]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => PL1.ut_eq D (hσA x) hθ)
theorem payoff_le_of_ae {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂] {Θ : Set ℝ}
    (hΘ : IsCompact Θ) (q0 : Measure ℝ) [IsProbabilityMeasure q0] (hq0 : q0 Θᶜ = 0)
    (D : MonotoneDP Θ) (H₁ : ℝ → Measure X₁) (H₂ : ℝ → Measure X₂)
    (hH₁ : ∃ H' : ℝ → Measure X₁, Measurable H' ∧ ∀ θ ∈ Θ, H' θ = H₁ θ)
    (hH₂ : ∃ H' : ℝ → Measure X₂, Measurable H' ∧ ∀ θ ∈ Θ, H' θ = H₂ θ)
    (hprob₁ : ∀ θ ∈ Θ, IsProbabilityMeasure (H₁ θ)) (hprob₂ : ∀ θ ∈ Θ, IsProbabilityMeasure (H₂ θ))
    (σ₁ : X₁ → ℝ) (hσ₁ : Measurable σ₁) (hσ₁A : ∀ x, σ₁ x ∈ D.A)
    (σ₂ : X₂ → ℝ) (hσ₂ : Measurable σ₂) (hσ₂A : ∀ x, σ₂ x ∈ D.A)
    (h : ∀ᵐ θ ∂q0, ∫ x, D.u (σ₂ x) θ ∂(H₂ θ) ≤ ∫ x, D.u (σ₁ x) θ ∂(H₁ θ)) :
    payoff D q0 H₂ σ₂ ≤ payoff D q0 H₁ σ₁ := by
  obtain ⟨M, -, hM⟩ := PL1.bound_nonneg hΘ D
  have hae : ∀ᵐ θ ∂q0, θ ∈ Θ := by
    rw [ae_iff]; exact hq0
  have i1 : Integrable (fun θ => ∫ x, D.u (σ₁ x) θ ∂(H₁ θ)) q0 :=
    Integrable.of_bound (payoff_integrand_aesm hΘ q0 hq0 D H₁ hH₁ hprob₁ σ₁ hσ₁ hσ₁A) M
      (hae.mono fun θ hθ => by
        simpa [Real.norm_eq_abs] using PL1.inner_bound D hM H₁ hprob₁ σ₁ hσ₁A hθ)
  have i2 : Integrable (fun θ => ∫ x, D.u (σ₂ x) θ ∂(H₂ θ)) q0 :=
    Integrable.of_bound (payoff_integrand_aesm hΘ q0 hq0 D H₂ hH₂ hprob₂ σ₂ hσ₂ hσ₂A) M
      (hae.mono fun θ hθ => by
        simpa [Real.norm_eq_abs] using PL1.inner_bound D hM H₂ hprob₂ σ₂ hσ₂A hθ)
  exact integral_mono_ae i2 i1 h
theorem valueOfInfo_le_of_approx {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    {Θ : Set ℝ} (hΘ : IsCompact Θ) (q0 : Measure ℝ) [IsProbabilityMeasure q0] (hq0 : q0 Θᶜ = 0)
    (D : MonotoneDP Θ) (H₁ : ℝ → Measure X₁) (H₂ : ℝ → Measure X₂)
    (hprob₁ : ∀ θ ∈ Θ, IsProbabilityMeasure (H₁ θ))
    (h : ∀ σ₂ : X₂ → ℝ, Measurable σ₂ → (∀ x, σ₂ x ∈ D.A) → ∀ ε : ℝ, 0 < ε →
      ∃ σ₁ : X₁ → ℝ, Measurable σ₁ ∧ (∀ x, σ₁ x ∈ D.A) ∧
        payoff D q0 H₂ σ₂ ≤ payoff D q0 H₁ σ₁ + ε) :
    valueOfInfo D q0 H₂ ≤ valueOfInfo D q0 H₁ := by
  obtain ⟨M, -, hM⟩ := PL1.bound_nonneg hΘ D
  obtain ⟨a, ha⟩ := PL1.A_nonempty D
  have hbdd : BddAbove (range fun σ : {σ : X₁ → ℝ // Measurable σ ∧ ∀ x, σ x ∈ D.A} =>
      ∫ θ, ∫ x, D.u (σ.1 x) θ ∂(H₁ θ) ∂q0) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨σ, rfl⟩
    exact (le_abs_self _).trans (PL1.outer_bound q0 hq0 D hM H₁ hprob₁ σ.1 σ.2.2)
  have : Nonempty {σ : X₂ → ℝ // Measurable σ ∧ ∀ x, σ x ∈ D.A} :=
    ⟨⟨fun _ => a, measurable_const, fun _ => ha⟩⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  unfold valueOfInfo
  refine ciSup_le fun σ₂ => ?_
  obtain ⟨σ₁, hσ₁, hσ₁A, hle⟩ := h σ₂.1 σ₂.2.1 σ₂.2.2 ε hε
  have := le_ciSup hbdd (⟨σ₁, hσ₁, hσ₁A⟩ : {σ : X₁ → ℝ // Measurable σ ∧ ∀ x, σ x ∈ D.A})
  unfold payoff at hle
  exact hle.trans (by linarith)
theorem iidBids_measurable_on (n : ℕ) {Θ : Set ℝ} (hΘ : MeasurableSet Θ) (G : ℝ → Measure ℝ)
    (hG : Measurable G) (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (G θ)) :
    ∃ H' : ℝ → Measure (Fin n → ℝ), Measurable H' ∧ ∀ θ ∈ Θ, H' θ = iidBids n G θ := by
  classical
  let G' : ℝ → Measure ℝ := fun θ => if θ ∈ Θ then G θ else Measure.dirac 0
  have hG'm : Measurable G' := Measurable.ite hΘ hG measurable_const
  have hG'p : ∀ θ, IsProbabilityMeasure (G' θ) := fun θ => by
    by_cases hθ : θ ∈ Θ
    · simp only [G', if_pos hθ]; exact hprob θ hθ
    · simp only [G', if_neg hθ]; infer_instance
  refine ⟨fun θ => Measure.pi (fun _ : Fin n => G' θ), ?_, fun θ hθ => ?_⟩
  · refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm
      isPiSystem_pi ?_
    rintro _ ⟨s, hs, rfl⟩
    simp only [Measure.pi_pi]
    refine Finset.measurable_prod _ fun i _ => ?_
    have hsi : MeasurableSet (s i) := hs i (mem_univ i)
    exact (Measure.measurable_coe hsi).comp hG'm
  · simp [iidBids, G', if_pos hθ]
end AEL
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace AEL.PL2
open AuctionsExperiments
theorem upper_classify {W : Set ℝ} (hW : IsUpperSet W) :
    W = ∅ ∨ W = univ ∨ W = Ici (sInf W) ∨ W = Ioi (sInf W) := by
  rcases W.eq_empty_or_nonempty with h | hne
  · exact Or.inl h
  by_cases hb : BddBelow W
  · have h1 : Ioi (sInf W) ⊆ W := fun x hx => by
      obtain ⟨w, hw, hwx⟩ := exists_lt_of_csInf_lt hne hx
      exact hW hwx.le hw
    have h2 : W ⊆ Ici (sInf W) := fun w hw => csInf_le hb hw
    by_cases hl : sInf W ∈ W
    · refine Or.inr (Or.inr (Or.inl (subset_antisymm h2 fun x hx => ?_)))
      exact hW hx hl
    · refine Or.inr (Or.inr (Or.inr (subset_antisymm (fun w hw => ?_) h1)))
      rcases (mem_Ici.mp (h2 hw)).eq_or_lt with h | h
      · rw [h] at hl; exact absurd hw hl
      · exact h
  · refine Or.inr (Or.inl (eq_univ_of_forall fun x => ?_))
    rw [not_bddBelow_iff] at hb
    obtain ⟨w, hw, hwx⟩ := hb x
    exact hW hwx.le hw
theorem Ioi_eq_iUnion (l c : ℝ) (hc : 0 < c) :
    Ioi l = ⋃ n : ℕ, Ici (l + c / ((n : ℝ) + 1)) := by
  ext x
  simp only [mem_Ioi, mem_iUnion, mem_Ici]
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := exists_nat_gt (c / (x - l))
    refine ⟨n, ?_⟩
    have hxl : 0 < x - l := by linarith
    have : c / ((n : ℝ) + 1) ≤ x - l := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hxl] at hn
      nlinarith
    linarith
  · rintro ⟨n, hn⟩
    have : 0 < c / ((n : ℝ) + 1) := by positivity
    linarith
theorem Ici_mono_seq (l c : ℝ) (hc : 0 < c) :
    Monotone fun n : ℕ => Ici (l + c / ((n : ℝ) + 1)) := by
  intro n m hnm
  apply Ici_subset_Ici.mpr
  have : c / ((m : ℝ) + 1) ≤ c / ((n : ℝ) + 1) := by
    apply div_le_div_of_nonneg_left hc.le (by positivity)
    exact_mod_cast Nat.add_le_add_right hnm 1
  linarith
theorem Ici_eq_iInter (r c : ℝ) (hc : 0 < c) :
    Ici r = ⋂ n : ℕ, Ici (r - c / ((n : ℝ) + 1)) := by
  ext x
  simp only [mem_Ici, mem_iInter]
  constructor
  · intro hx n
    have : 0 < c / ((n : ℝ) + 1) := by positivity
    linarith
  · intro h
    by_contra hx
    push Not at hx
    obtain ⟨n, hn⟩ := exists_nat_gt (c / (r - x))
    have hxr : 0 < r - x := by linarith
    have : c / ((n : ℝ) + 1) < r - x := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hxr] at hn
      nlinarith
    have := h n
    linarith
theorem Ici_anti_seq (r c : ℝ) (hc : 0 < c) :
    Antitone fun n : ℕ => Ici (r - c / ((n : ℝ) + 1)) := by
  intro n m hnm
  apply Ici_subset_Ici.mpr
  have : c / ((m : ℝ) + 1) ≤ c / ((n : ℝ) + 1) := by
    apply div_le_div_of_nonneg_left hc.le (by positivity)
    exact_mod_cast Nat.add_le_add_right hnm 1
  linarith
theorem C1 (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (p : ℝ)
    (hlow : ∀ a ≤ p, μ₂ (Ici a) ≤ μ₁ (Ici a)) {W : Set ℝ} (hW : IsUpperSet W) (hp : p ∈ W) :
    μ₂ W ≤ μ₁ W := by
  rcases upper_classify hW with h | h | h | h
  · rw [h] at hp; exact absurd hp (notMem_empty p)
  · rw [h]; simp
  · rw [h] at hp ⊢; exact hlow _ hp
  · rw [h] at hp ⊢
    set l := sInf W
    have hlp : 0 < p - l := by simp only [mem_Ioi] at hp; linarith
    rw [Ioi_eq_iUnion l (p - l) hlp, (Ici_mono_seq l (p - l) hlp).measure_iUnion,
      (Ici_mono_seq l (p - l) hlp).measure_iUnion]
    refine iSup_mono fun n => hlow _ ?_
    have : (p - l) / ((n : ℝ) + 1) ≤ p - l :=
      div_le_self hlp.le (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
    linarith
theorem C2 (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (p : ℝ)
    (hhigh : ∀ a, p < a → μ₁ (Ioi a) ≤ μ₂ (Ici a)) {W : Set ℝ} (hW : IsUpperSet W)
    (hp : p ∉ W) : μ₁ W ≤ μ₂ W := by
  rcases upper_classify hW with h | h | h | h
  · rw [h]; simp
  · rw [h] at hp; exact absurd (mem_univ p) hp
  · rw [h] at hp ⊢
    set r := sInf W
    have hrp : 0 < r - p := by simp only [mem_Ici, not_le] at hp; linarith
    have hc : 0 < (r - p) / 2 := by linarith
    have key : μ₂ (Ici r) = ⨅ n : ℕ, μ₂ (Ici (r - (r - p) / 2 / ((n : ℝ) + 1))) := by
      rw [← (Ici_anti_seq r ((r - p) / 2) hc).measure_iInter
        (fun n => measurableSet_Ici.nullMeasurableSet) ⟨0, measure_ne_top _ _⟩,
        ← Ici_eq_iInter r ((r - p) / 2) hc]
    rw [key]
    refine le_iInf fun n => ?_
    have h1 : (r - p) / 2 / ((n : ℝ) + 1) ≤ (r - p) / 2 :=
      div_le_self hc.le (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
    have h2 : 0 < (r - p) / 2 / ((n : ℝ) + 1) := by positivity
    have hq : p < r - (r - p) / 2 / ((n : ℝ) + 1) := by linarith
    have hq' : r - (r - p) / 2 / ((n : ℝ) + 1) < r := by linarith
    calc μ₁ (Ici r) ≤ μ₁ (Ioi (r - (r - p) / 2 / ((n : ℝ) + 1))) :=
          measure_mono fun x hx => lt_of_lt_of_le hq' hx
      _ ≤ μ₂ (Ici (r - (r - p) / 2 / ((n : ℝ) + 1))) := hhigh _ hq
  · rw [h] at hp ⊢
    set r := sInf W
    have hrp : p ≤ r := by simp only [mem_Ioi, not_lt] at hp; exact hp
    rw [Ioi_eq_iUnion r 1 one_pos, (Ici_mono_seq r 1 one_pos).measure_iUnion]
    refine iSup_le fun n => ?_
    have hq : r < r + 1 / ((n : ℝ) + 1) := by
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    calc μ₁ (Ici (r + 1 / ((n : ℝ) + 1)))
        ≤ μ₁ (Ioi (r + 1 / ((n : ℝ) + 1) - (1 / ((n : ℝ) + 1)) / 2)) := by
          apply measure_mono
          intro x hx
          simp only [mem_Ici, mem_Ioi] at hx ⊢
          have : 0 < 1 / ((n : ℝ) + 1) := by positivity
          linarith
      _ ≤ μ₂ (Ici (r + 1 / ((n : ℝ) + 1) - (1 / ((n : ℝ) + 1)) / 2)) := by
          apply hhigh
          have : 0 < 1 / ((n : ℝ) + 1) := by positivity
          linarith
      _ ≤ μ₂ (⋃ n : ℕ, Ici (r + 1 / ((n : ℝ) + 1))) := by
          rw [← Ioi_eq_iUnion r 1 one_pos]
          apply measure_mono
          intro x hx
          simp only [mem_Ici, mem_Ioi] at hx ⊢
          have : 0 < 1 / ((n : ℝ) + 1) := by positivity
          linarith
theorem peak_max {Θ : Set ℝ} (D : MonotoneDP Θ) {θ : ℝ} (hθ : θ ∈ Θ) {a : ℝ} (ha : a ∈ D.A) :
    D.u a θ ≤ D.u (D.peak θ) θ := by
  have hp := D.peak_mem θ hθ
  rcases le_total a (D.peak θ) with h | h
  · exact (D.strictMonoOn_below θ hθ).monotoneOn ⟨ha, h⟩ ⟨hp, mem_Iic.mpr le_rfl⟩ h
  · exact (D.strictAntiOn_above θ hθ).antitoneOn ⟨hp, mem_Ici.mpr le_rfl⟩ ⟨ha, h⟩ h
theorem split_sets {Θ : Set ℝ} (D : MonotoneDP Θ) {θ : ℝ} (hθ : θ ∈ Θ) (s : ℝ)
    (hs : s < D.u (D.peak θ) θ) :
    ∃ W₁ W₂ : Set ℝ, IsUpperSet W₁ ∧ IsUpperSet W₂ ∧ D.peak θ ∈ W₁ ∧ D.peak θ ∉ W₂ ∧
      W₂ ⊆ W₁ ∧ {a | a ∈ D.A ∧ s < D.u a θ} = (W₁ \ W₂) ∩ D.A := by
  set p := D.peak θ
  have hpA := D.peak_mem θ hθ
  set T := {a | a ∈ D.A ∧ s < D.u a θ}
  set R := {a | a ∈ D.A ∧ p < a ∧ D.u a θ ≤ s}
  refine ⟨{x | ∃ t ∈ T, t ≤ x}, {x | ∃ r ∈ R, r ≤ x}, ?_, ?_, ⟨p, ⟨hpA, hs⟩, le_rfl⟩, ?_, ?_, ?_⟩
  · rintro x y hxy ⟨t, ht, htx⟩; exact ⟨t, ht, htx.trans hxy⟩
  · rintro x y hxy ⟨t, ht, htx⟩; exact ⟨t, ht, htx.trans hxy⟩
  · rintro ⟨r, hr, hrp⟩; exact absurd hr.2.1 (not_lt.mpr hrp)
  · rintro x ⟨r, hr, hrx⟩; exact ⟨p, ⟨hpA, hs⟩, hr.2.1.le.trans hrx⟩
  · ext a
    simp only [mem_ofPred_eq, mem_inter_iff, Set.mem_sdiff]
    constructor
    · rintro ⟨ha, hsa⟩
      refine ⟨⟨⟨a, ⟨ha, hsa⟩, le_rfl⟩, ?_⟩, ha⟩
      rintro ⟨r, ⟨hrA, hpr, hrs⟩, hra⟩
      have : D.u a θ ≤ D.u r θ :=
        (D.strictAntiOn_above θ hθ).antitoneOn ⟨hrA, hpr.le⟩ ⟨ha, hpr.le.trans hra⟩ hra
      linarith
    · rintro ⟨⟨⟨t, ⟨htA, hts⟩, hta⟩, hnR⟩, ha⟩
      refine ⟨ha, ?_⟩
      rcases le_or_gt a p with hap | hap
      · have : D.u t θ ≤ D.u a θ :=
          (D.strictMonoOn_below θ hθ).monotoneOn ⟨htA, hta.trans hap⟩ ⟨ha, hap⟩ hta
        linarith
      · by_contra hc
        exact hnR ⟨a, ⟨ha, hap, not_lt.mp hc⟩, le_rfl⟩
theorem measure_split (μ : Measure ℝ) [IsFiniteMeasure μ] {A W₁ W₂ : Set ℝ} (hA : μ Aᶜ = 0)
    (hW₂ : MeasurableSet W₂) (h21 : W₂ ⊆ W₁) :
    μ ((W₁ \ W₂) ∩ A) + μ W₂ = μ W₁ := by
  rw [measure_inter_conull hA, ← measure_union disjoint_sdiff_left hW₂,
    sdiff_union_of_subset h21]
theorem T_le {Θ : Set ℝ} (D : MonotoneDP Θ) {θ : ℝ} (hθ : θ ∈ Θ)
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : μ₁ D.Aᶜ = 0) (h₂ : μ₂ D.Aᶜ = 0)
    (hlow : ∀ a ≤ D.peak θ, μ₂ (Ici a) ≤ μ₁ (Ici a))
    (hhigh : ∀ a, D.peak θ < a → μ₁ (Ioi a) ≤ μ₂ (Ici a)) (s : ℝ) :
    μ₂ {a | a ∈ D.A ∧ s < D.u a θ} ≤ μ₁ {a | a ∈ D.A ∧ s < D.u a θ} := by
  by_cases hs : s < D.u (D.peak θ) θ
  · obtain ⟨W₁, W₂, hW₁, hW₂, hp1, hp2, h21, hT⟩ := split_sets D hθ s hs
    rw [hT]
    have m2 : MeasurableSet W₂ := hW₂.ordConnected.measurableSet
    have e1 := measure_split μ₁ h₁ m2 h21
    have e2 := measure_split μ₂ h₂ m2 h21
    have c1 := C1 μ₁ μ₂ _ hlow hW₁ hp1
    have c2 := C2 μ₁ μ₂ _ hhigh hW₂ hp2
    have : μ₂ ((W₁ \ W₂) ∩ D.A) + μ₂ W₂ ≤ μ₁ ((W₁ \ W₂) ∩ D.A) + μ₂ W₂ :=
      calc _ = μ₂ W₁ := e2
        _ ≤ μ₁ W₁ := c1
        _ = μ₁ ((W₁ \ W₂) ∩ D.A) + μ₁ W₂ := e1.symm
        _ ≤ _ := by gcongr
    exact (ENNReal.add_le_add_iff_right (measure_ne_top _ _)).mp this
  · have : {a | a ∈ D.A ∧ s < D.u a θ} = ∅ := by
      ext a
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
      intro ha
      exact (peak_max D hθ ha).trans (not_lt.mp hs)
    rw [this]; simp
theorem A_isCompact {Θ : Set ℝ} (D : MonotoneDP Θ) : IsCompact D.A := by
  rcases D.A_cases with ⟨hf, _⟩ | ⟨a₀, a₁, _, h⟩
  · exact hf.isCompact
  · rw [h]; exact isCompact_Icc
theorem A_measurableSet {Θ : Set ℝ} (D : MonotoneDP Θ) : MeasurableSet D.A :=
  (A_isCompact D).isClosed.measurableSet
theorem u_contOn {Θ : Set ℝ} (D : MonotoneDP Θ) {θ : ℝ} (hθ : θ ∈ Θ) :
    ContinuousOn (fun a => D.u a θ) D.A :=
  D.u_continuousOn.comp (f := fun a : ℝ => (a, θ))
    (Continuous.continuousOn (by fun_prop)) fun a ha => ⟨ha, hθ⟩
def gsh {Θ : Set ℝ} (D : MonotoneDP Θ) (θ M : ℝ) : ℝ → ℝ :=
  by classical exact D.A.piecewise (fun a => D.u a θ + M) (fun _ => 0)
theorem gsh_measurable {Θ : Set ℝ} (D : MonotoneDP Θ) {θ : ℝ} (hθ : θ ∈ Θ) (M : ℝ) :
    Measurable (gsh D θ M) := by
  classical
  unfold gsh
  exact ((u_contOn D hθ).add continuousOn_const).measurable_piecewise continuousOn_const
    (A_measurableSet D)
theorem gsh_of_mem {Θ : Set ℝ} (D : MonotoneDP Θ) (θ M : ℝ) {a : ℝ} (ha : a ∈ D.A) :
    gsh D θ M a = D.u a θ + M := by
  classical
  unfold gsh; rw [piecewise_eq_of_mem _ _ _ ha]
theorem gsh_of_not_mem {Θ : Set ℝ} (D : MonotoneDP Θ) (θ M : ℝ) {a : ℝ} (ha : a ∉ D.A) :
    gsh D θ M a = 0 := by
  classical
  unfold gsh; rw [piecewise_eq_of_notMem _ _ _ ha]
theorem integral_u_eq {Θ : Set ℝ} (D : MonotoneDP Θ) {θ : ℝ} (hθ : θ ∈ Θ) {M : ℝ}
    (hM : ∀ a ∈ D.A, |D.u a θ| ≤ M) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hA : μ D.Aᶜ = 0) :
    Integrable (gsh D θ M) μ ∧ (∀ a, 0 ≤ gsh D θ M a) ∧
      ∫ a, D.u a θ ∂μ = ∫ a, gsh D θ M a ∂μ - M := by
  have hnn : ∀ a, 0 ≤ gsh D θ M a := fun a => by
    by_cases ha : a ∈ D.A
    · rw [gsh_of_mem D θ M ha]; have := hM a ha; have := neg_abs_le (D.u a θ); linarith
    · rw [gsh_of_not_mem D θ M ha]
  have hint : Integrable (gsh D θ M) μ := by
    refine Integrable.of_bound (gsh_measurable D hθ M).aestronglyMeasurable (2 * M)
      (Filter.Eventually.of_forall fun a => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn a)]
    by_cases ha : a ∈ D.A
    · rw [gsh_of_mem D θ M ha]; have := hM a ha; have := le_abs_self (D.u a θ); linarith
    · rw [gsh_of_not_mem D θ M ha]; have := hM _ (D.peak_mem θ hθ)
      have := abs_nonneg (D.u (D.peak θ) θ); linarith
  refine ⟨hint, hnn, ?_⟩
  have hae : ∀ᵐ a ∂μ, a ∈ D.A := by rw [ae_iff]; exact hA
  have e : ∫ a, D.u a θ ∂μ = ∫ a, (gsh D θ M a - M) ∂μ := by
    refine integral_congr_ae (hae.mono fun a ha => ?_)
    simp only [gsh_of_mem D θ M ha]; ring
  rw [e, integral_sub hint (integrable_const M)]
  simp
theorem level_le {Θ : Set ℝ} (D : MonotoneDP Θ) {θ : ℝ} (hθ : θ ∈ Θ) (M : ℝ)
    (hnn : ∀ a, 0 ≤ gsh D θ M a)
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : μ₁ D.Aᶜ = 0) (h₂ : μ₂ D.Aᶜ = 0)
    (hlow : ∀ a ≤ D.peak θ, μ₂ (Ici a) ≤ μ₁ (Ici a))
    (hhigh : ∀ a, D.peak θ < a → μ₁ (Ioi a) ≤ μ₂ (Ici a)) (t : ℝ) :
    μ₂ {a | t < gsh D θ M a} ≤ μ₁ {a | t < gsh D θ M a} := by
  by_cases ht : t < 0
  · have : {a | t < gsh D θ M a} = univ := eq_univ_of_forall fun a => ht.trans_le (hnn a)
    rw [this]; simp
  · have : {a | t < gsh D θ M a} = {a | a ∈ D.A ∧ t - M < D.u a θ} := by
      ext a
      simp only [mem_ofPred_eq]
      by_cases ha : a ∈ D.A
      · rw [gsh_of_mem D θ M ha]
        constructor
        · intro h; exact ⟨ha, by linarith⟩
        · intro h; linarith [h.2]
      · rw [gsh_of_not_mem D θ M ha]
        constructor
        · intro h; exact absurd h ht
        · intro h; exact absurd h.1 ha
    rw [this]
    exact T_le D hθ μ₁ μ₂ h₁ h₂ hlow hhigh _
theorem exists_countable_coinitial (B : Set ℝ) :
    ∃ C : Set ℝ, C ⊆ B ∧ C.Countable ∧ ∀ b ∈ B, ∃ c ∈ C, c ≤ b := by
  classical
  let f : ℚ → Set ℝ := fun q => if h : (B ∩ Iio (q : ℝ)).Nonempty then {h.some} else ∅
  let L : Set ℝ := {b | b ∈ B ∧ ∀ b' ∈ B, b ≤ b'}
  refine ⟨(⋃ q, f q) ∪ L, ?_, ?_, ?_⟩
  · rintro c (hc | hc)
    · obtain ⟨q, hq⟩ := mem_iUnion.mp hc
      simp only [f] at hq
      split_ifs at hq with h
      · rw [mem_singleton_iff] at hq; rw [hq]; exact h.some_mem.1
      · exact absurd hq (notMem_empty c)
    · exact hc.1
  · refine (countable_iUnion fun q => ?_).union ?_
    · simp only [f]; split_ifs
      · exact countable_singleton _
      · exact countable_empty
    · refine Subsingleton.countable fun x hx y hy => le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
  · intro b hb
    by_cases hL : ∀ b' ∈ B, b ≤ b'
    · exact ⟨b, Or.inr ⟨hb, hL⟩, le_rfl⟩
    · push Not at hL
      obtain ⟨b', hb', hlt⟩ := hL
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      have h : (B ∩ Iio (q : ℝ)).Nonempty := ⟨b', hb', hq1⟩
      refine ⟨h.some, Or.inl (mem_iUnion.mpr ⟨q, ?_⟩), (h.some_mem.2.le.trans hq2.le)⟩
      simp only [f, dif_pos h, mem_singleton_iff]
def Lo {Θ : Set ℝ} (D : MonotoneDP Θ) (a : ℝ) : Set ℝ := {θ | θ ∈ Θ ∧ D.peak θ < a}
def tt {Θ : Set ℝ} (D : MonotoneDP Θ) (a : ℝ) : ℝ := sSup (Lo D a)
def Ea {X₂ : Type*} (σ : X₂ → ℝ) (N : Set X₂) (a : ℝ) : Set X₂ := {x | a ≤ σ x} \ N
def Ep {X₁ X₂ : Type*} [Preorder X₁] {Θ : Set ℝ} (D : MonotoneDP Θ) (φ : ℝ → X₂ → X₁)
    (σ : X₂ → ℝ) (N : Set X₂) (a : ℝ) : Set X₁ :=
  by classical exact
    if (Lo D a).Nonempty then (upperClosure (φ (tt D a) '' Ea σ N a) : Set X₁) else univ
def sig1 {X₁ X₂ : Type*} [Preorder X₁] {Θ : Set ℝ} (D : MonotoneDP Θ) (φ : ℝ → X₂ → X₁)
    (σ : X₂ → ℝ) (N : Set X₂) (x : X₁) : ℝ :=
  sSup {a | a ∈ D.A ∧ x ∈ Ep D φ σ N a}
theorem Ep_of_empty {X₁ X₂ : Type*} [Preorder X₁] {Θ : Set ℝ} (D : MonotoneDP Θ)
    (φ : ℝ → X₂ → X₁) (σ : X₂ → ℝ) (N : Set X₂) {a : ℝ} (h : ¬ (Lo D a).Nonempty) :
    Ep D φ σ N a = univ := by
  classical
  unfold Ep; rw [if_neg h]
theorem Ep_of_ne {X₁ X₂ : Type*} [Preorder X₁] {Θ : Set ℝ} (D : MonotoneDP Θ)
    (φ : ℝ → X₂ → X₁) (σ : X₂ → ℝ) (N : Set X₂) {a : ℝ} (h : (Lo D a).Nonempty) :
    Ep D φ σ N a = (upperClosure (φ (tt D a) '' Ea σ N a) : Set X₁) := by
  classical
  unfold Ep; rw [if_pos h]
theorem Lo_bdd {Θ : Set ℝ} (hΘ : IsCompact Θ) (D : MonotoneDP Θ) (a : ℝ) : BddAbove (Lo D a) :=
  hΘ.bddAbove.mono fun _ h => h.1
theorem tt_mem {Θ : Set ℝ} (hΘ : IsCompact Θ) (D : MonotoneDP Θ) {a : ℝ}
    (h : (Lo D a).Nonempty) : tt D a ∈ Θ := by
  have := csSup_mem_closure h (Lo_bdd hΘ D a)
  have hc : closure (Lo D a) ⊆ Θ := closure_minimal (fun _ h => h.1) hΘ.isClosed
  exact hc this
theorem tt_le {Θ : Set ℝ} (D : MonotoneDP Θ) {a θ : ℝ} (hθ : θ ∈ Θ) (ha : a ≤ D.peak θ)
    (h : (Lo D a).Nonempty) : tt D a ≤ θ := by
  refine csSup_le h fun θ' ⟨hθ', hlt⟩ => ?_
  by_contra hc
  push Not at hc
  have := D.peak_monotoneOn hθ hθ' hc.le
  linarith
theorem le_tt {Θ : Set ℝ} (hΘ : IsCompact Θ) (D : MonotoneDP Θ) {a θ : ℝ} (h : θ ∈ Lo D a) :
    θ ≤ tt D a :=
  le_csSup (Lo_bdd hΘ D a) h
theorem Lo_mono {Θ : Set ℝ} (D : MonotoneDP Θ) {a a' : ℝ} (h : a ≤ a') : Lo D a ⊆ Lo D a' :=
  fun _ hθ => ⟨hθ.1, hθ.2.trans_le h⟩
theorem Ep_anti {X₁ X₂ : Type*} [Preorder X₁] {Θ : Set ℝ} (hΘ : IsCompact Θ) (D : MonotoneDP Θ)
    (φ : ℝ → X₂ → X₁) (hφmono : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ' ≤ θ → ∀ x : X₂, φ θ' x ≤ φ θ x)
    (σ : X₂ → ℝ) (N : Set X₂) {a a' : ℝ} (h : a ≤ a') :
    Ep D φ σ N a' ⊆ Ep D φ σ N a := by
  by_cases ha : (Lo D a).Nonempty
  · have ha' : (Lo D a').Nonempty := ha.mono (Lo_mono D h)
    rw [Ep_of_ne D φ σ N ha, Ep_of_ne D φ σ N ha']
    intro z hz
    rw [SetLike.mem_coe, mem_upperClosure] at hz ⊢
    obtain ⟨_, ⟨x, hx, rfl⟩, hxz⟩ := hz
    have htt : tt D a ≤ tt D a' :=
      csSup_le_csSup (Lo_bdd hΘ D a') ha (Lo_mono D h)
    refine ⟨φ (tt D a) x, ⟨x, ⟨h.trans hx.1, hx.2⟩, rfl⟩, ?_⟩
    exact (hφmono _ (tt_mem hΘ D ha') _ (tt_mem hΘ D ha) htt x).trans hxz
  · rw [Ep_of_empty D φ σ N ha]; exact subset_univ _
theorem Ep_measurable {X₁ X₂ : Type*} [PartialOrder X₁] [MeasurableSpace X₁] {Θ : Set ℝ}
    (hΘ : IsCompact Θ) (D : MonotoneDP Θ) (φ : ℝ → X₂ → X₁) (σ : X₂ → ℝ) (N : Set X₂)
    (hmeas : ∀ θ ∈ Θ, ∀ a : ℝ,
      MeasurableSet (upperClosure (φ θ '' ({x | a ≤ σ x} \ N)) : Set X₁)) (a : ℝ) :
    MeasurableSet (Ep D φ σ N a) := by
  by_cases ha : (Lo D a).Nonempty
  · rw [Ep_of_ne D φ σ N ha]; exact hmeas _ (tt_mem hΘ D ha) a
  · rw [Ep_of_empty D φ σ N ha]; exact MeasurableSet.univ
theorem A_isCompact' {Θ : Set ℝ} (D : MonotoneDP Θ) : IsCompact D.A := by
  rcases D.A_cases with ⟨hf, _⟩ | ⟨a₀, a₁, _, h⟩
  · exact hf.isCompact
  · rw [h]; exact isCompact_Icc
theorem A_nonempty {Θ : Set ℝ} (D : MonotoneDP Θ) : D.A.Nonempty := by
  rcases D.A_cases with ⟨_, h⟩ | ⟨a₀, a₁, h0, h⟩
  · exact h
  · exact ⟨a₀, by rw [h]; exact ⟨le_rfl, h0⟩⟩
theorem S_nonempty {X₁ X₂ : Type*} [Preorder X₁] {Θ : Set ℝ} (D : MonotoneDP Θ)
    (φ : ℝ → X₂ → X₁) (σ : X₂ → ℝ) (N : Set X₂) (x : X₁) :
    {a | a ∈ D.A ∧ x ∈ Ep D φ σ N a}.Nonempty := by
  have hm := (A_isCompact' D).sInf_mem (A_nonempty D)
  refine ⟨sInf D.A, hm, ?_⟩
  rw [Ep_of_empty D φ σ N]
  · exact mem_univ x
  · rintro ⟨θ, hθ, hlt⟩
    have := csInf_le (A_isCompact' D).bddBelow (D.peak_mem θ hθ)
    linarith
theorem S_bdd {X₁ X₂ : Type*} [Preorder X₁] {Θ : Set ℝ} (D : MonotoneDP Θ)
    (φ : ℝ → X₂ → X₁) (σ : X₂ → ℝ) (N : Set X₂) (x : X₁) :
    BddAbove {a | a ∈ D.A ∧ x ∈ Ep D φ σ N a} :=
  (A_isCompact' D).bddAbove.mono fun _ h => h.1
theorem sig1_mem {X₁ X₂ : Type*} [Preorder X₁] {Θ : Set ℝ} (D : MonotoneDP Θ)
    (φ : ℝ → X₂ → X₁) (σ : X₂ → ℝ) (N : Set X₂) (x : X₁) : sig1 D φ σ N x ∈ D.A := by
  have := csSup_mem_closure (S_nonempty D φ σ N x) (S_bdd D φ σ N x)
  have hc : closure {a | a ∈ D.A ∧ x ∈ Ep D φ σ N a} ⊆ D.A :=
    closure_minimal (fun _ h => h.1) (A_isCompact' D).isClosed
  exact hc this
theorem le_sig1 {X₁ X₂ : Type*} [Preorder X₁] {Θ : Set ℝ} (D : MonotoneDP Θ)
    (φ : ℝ → X₂ → X₁) (σ : X₂ → ℝ) (N : Set X₂) {x : X₁} {a : ℝ} (ha : a ∈ D.A)
    (hx : x ∈ Ep D φ σ N a) : a ≤ sig1 D φ σ N x :=
  le_csSup (S_bdd D φ σ N x) ⟨ha, hx⟩
theorem mem_Ep_of_lt {X₁ X₂ : Type*} [Preorder X₁] {Θ : Set ℝ}
    (D : MonotoneDP Θ) (φ : ℝ → X₂ → X₁) (σ : X₂ → ℝ) (N : Set X₂) {x : X₁} {a : ℝ} (h : a < sig1 D φ σ N x) :
    ∃ b, b ∈ D.A ∧ a < b ∧ x ∈ Ep D φ σ N b := by
  obtain ⟨b, ⟨hbA, hb⟩, hab⟩ := exists_lt_of_lt_csSup (S_nonempty D φ σ N x) h
  exact ⟨b, hbA, hab, hb⟩
theorem sig1_measurable {X₁ X₂ : Type*} [PartialOrder X₁] [MeasurableSpace X₁] {Θ : Set ℝ}
    (hΘ : IsCompact Θ) (D : MonotoneDP Θ) (φ : ℝ → X₂ → X₁)
    (hφmono : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ' ≤ θ → ∀ x : X₂, φ θ' x ≤ φ θ x)
    (σ : X₂ → ℝ) (N : Set X₂)
    (hmeas : ∀ θ ∈ Θ, ∀ a : ℝ,
      MeasurableSet (upperClosure (φ θ '' ({x | a ≤ σ x} \ N)) : Set X₁)) :
    Measurable (sig1 D φ σ N) := by
  refine measurable_of_Ioi fun a => ?_
  obtain ⟨C, hCB, hCc, hC⟩ := exists_countable_coinitial (D.A ∩ Ioi a)
  have : sig1 D φ σ N ⁻¹' Ioi a = ⋃ c ∈ C, Ep D φ σ N c := by
    ext x
    simp only [mem_preimage, mem_Ioi, mem_iUnion, exists_prop]
    constructor
    · intro h
      obtain ⟨b, hbA, hab, hb⟩ := mem_Ep_of_lt D φ σ N h
      obtain ⟨c, hcC, hcb⟩ := hC b ⟨hbA, hab⟩
      exact ⟨c, hcC, Ep_anti hΘ D φ hφmono σ N hcb hb⟩
    · rintro ⟨c, hcC, hc⟩
      exact lt_of_lt_of_le (hCB hcC).2 (le_sig1 D φ σ N (hCB hcC).1 hc)
  rw [this]
  exact MeasurableSet.biUnion hCc fun c _ => Ep_measurable hΘ D φ σ N hmeas c
theorem B1_low {X₁ X₂ : Type*} [PartialOrder X₁] [MeasurableSpace X₁] [MeasurableSpace X₂]
    {Θ : Set ℝ} (hΘ : IsCompact Θ) (H₁ : ℝ → Measure X₁) (H₂ : ℝ → Measure X₂)
    (hprob₁ : ∀ θ ∈ Θ, IsProbabilityMeasure (H₁ θ))
    (hprob₂ : ∀ θ ∈ Θ, IsProbabilityMeasure (H₂ θ))
    (D : MonotoneDP Θ) (φ : ℝ → X₂ → X₁)
    (hφmono : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ' ≤ θ → ∀ x : X₂, φ θ' x ≤ φ θ x)
    (hrel : ∀ θ ∈ Θ, ∀ E : Set X₁, MeasurableSet E → H₁ θ E = H₂ θ (φ θ ⁻¹' E))
    (σ : X₂ → ℝ) (N : Set X₂)
    (hmeas : ∀ θ ∈ Θ, ∀ a : ℝ,
      MeasurableSet (upperClosure (φ θ '' ({x | a ≤ σ x} \ N)) : Set X₁))
    {θ a : ℝ} (hθ : θ ∈ Θ) (ha : a ≤ D.peak θ) :
    H₂ θ (Ea σ N a) ≤ H₁ θ (Ep D φ σ N a) := by
  by_cases hne : (Lo D a).Nonempty
  · rw [hrel θ hθ _ (Ep_measurable hΘ D φ σ N hmeas a)]
    apply measure_mono
    intro x hx
    rw [mem_preimage, Ep_of_ne D φ σ N hne, SetLike.mem_coe, mem_upperClosure]
    exact ⟨φ (tt D a) x, ⟨x, hx, rfl⟩,
      hφmono θ hθ _ (tt_mem hΘ D hne) (tt_le D hθ ha hne) x⟩
  · rw [Ep_of_empty D φ σ N hne]
    have := hprob₁ θ hθ; have := hprob₂ θ hθ
    simp only [measure_univ]
    exact prob_le_one
theorem B1_high {X₁ X₂ : Type*} [PartialOrder X₁] [PartialOrder X₂] [MeasurableSpace X₁]
    [MeasurableSpace X₂]
    {Θ : Set ℝ} (hΘ : IsCompact Θ) (H₁ : ℝ → Measure X₁) (H₂ : ℝ → Measure X₂)
    (D : MonotoneDP Θ) (φ : ℝ → X₂ → X₁)
    (hφemb : ∀ θ ∈ Θ, ∃ S : Set X₂, MeasurableSet S ∧ H₂ θ Sᶜ = 0 ∧
      ∀ z : X₂, ∀ x ∈ S, φ θ z ≤ φ θ x → z ≤ x)
    (hφmono : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ' ≤ θ → ∀ x : X₂, φ θ' x ≤ φ θ x)
    (hrel : ∀ θ ∈ Θ, ∀ E : Set X₁, MeasurableSet E → H₁ θ E = H₂ θ (φ θ ⁻¹' E))
    (σ : X₂ → ℝ) (N : Set X₂) (hmono : ∀ x z, z ≤ x → x ∉ N → z ∉ N → σ z ≤ σ x)
    (hmeas : ∀ θ ∈ Θ, ∀ a : ℝ,
      MeasurableSet (upperClosure (φ θ '' ({x | a ≤ σ x} \ N)) : Set X₁))
    {θ a : ℝ} (hθ : θ ∈ Θ) (ha : D.peak θ < a) (hN : H₂ θ N = 0) :
    H₁ θ (Ep D φ σ N a) ≤ H₂ θ {x | a ≤ σ x} := by
  have hLo : θ ∈ Lo D a := ⟨hθ, ha⟩
  have hne : (Lo D a).Nonempty := ⟨θ, hLo⟩
  obtain ⟨S, -, hS0, hS⟩ := hφemb θ hθ
  rw [hrel θ hθ _ (Ep_measurable hΘ D φ σ N hmeas a)]
  calc H₂ θ (φ θ ⁻¹' Ep D φ σ N a) ≤ H₂ θ ({x | a ≤ σ x} ∪ N ∪ Sᶜ) := by
        apply measure_mono
        intro x hx
        rw [mem_preimage, Ep_of_ne D φ σ N hne, SetLike.mem_coe, mem_upperClosure] at hx
        obtain ⟨_, ⟨z, hz, rfl⟩, hzx⟩ := hx
        by_cases hxN : x ∈ N
        · exact Or.inl (Or.inr hxN)
        by_cases hxS : x ∈ S
        · left; left
          have h1 : φ θ z ≤ φ (tt D a) z :=
            hφmono _ (tt_mem hΘ D hne) θ hθ (le_tt hΘ D hLo) z
          have hzx' : z ≤ x := hS z x hxS (h1.trans hzx)
          exact hz.1.trans (hmono x z hzx' hxN hz.2)
        · exact Or.inr hxS
    _ ≤ H₂ θ ({x | a ≤ σ x} ∪ N) + H₂ θ Sᶜ := measure_union_le _ _
    _ ≤ H₂ θ {x | a ≤ σ x} + H₂ θ N + H₂ θ Sᶜ := by gcongr; exact measure_union_le _ _
    _ = H₂ θ {x | a ≤ σ x} := by rw [hN, hS0]; simp
theorem u_aesm {Θ : Set ℝ} (D : MonotoneDP Θ) {θ : ℝ} (hθ : θ ∈ Θ) (μ : Measure ℝ)
    (hA : μ D.Aᶜ = 0) : AEStronglyMeasurable (fun a => D.u a θ) μ := by
  have hae : ∀ᵐ a ∂μ, a ∈ D.A := by rw [ae_iff]; exact hA
  refine (gsh_measurable D hθ 0).aestronglyMeasurable.congr (hae.mono fun a ha => ?_)
  simp only [gsh_of_mem D θ 0 ha, add_zero]
theorem exists_astar {Θ : Set ℝ} (D : MonotoneDP Θ) {θ a : ℝ} (hθ : θ ∈ Θ) (ha : a ≤ D.peak θ) :
    ∃ a' ∈ D.A, a ≤ a' ∧ a' ≤ D.peak θ ∧ ∀ b ∈ D.A, a ≤ b → a' ≤ b := by
  have hK : IsCompact (D.A ∩ Ici a) := (A_isCompact D).inter_right isClosed_Ici
  have hne : (D.A ∩ Ici a).Nonempty := ⟨D.peak θ, D.peak_mem θ hθ, ha⟩
  have hm := hK.sInf_mem hne
  refine ⟨sInf (D.A ∩ Ici a), hm.1, hm.2, csInf_le hK.bddBelow ⟨D.peak_mem θ hθ, ha⟩,
    fun b hb hab => csInf_le hK.bddBelow ⟨hb, hab⟩⟩
theorem preimage_Ici_eq {Y : Type*} {Θ : Set ℝ} (D : MonotoneDP Θ) (f : Y → ℝ)
    (hf : ∀ y, f y ∈ D.A) {a a' : ℝ} (haa : a ≤ a') (hmin : ∀ b ∈ D.A, a ≤ b → a' ≤ b) :
    f ⁻¹' Ici a = f ⁻¹' Ici a' := by
  ext y
  simp only [mem_preimage, mem_Ici]
  exact ⟨fun h => hmin _ (hf y) h, fun h => haa.trans h⟩
end AEL.PL2
namespace AEL
open AuctionsExperiments
theorem singlePeak_integral_le {Θ : Set ℝ} (D : MonotoneDP Θ) {θ : ℝ} (hθ : θ ∈ Θ)
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : μ₁ D.Aᶜ = 0) (h₂ : μ₂ D.Aᶜ = 0)
    (hlow : ∀ a ≤ D.peak θ, μ₂ (Ici a) ≤ μ₁ (Ici a))
    (hhigh : ∀ a, D.peak θ < a → μ₁ (Ioi a) ≤ μ₂ (Ici a)) :
    ∫ a, D.u a θ ∂μ₂ ≤ ∫ a, D.u a θ ∂μ₁ := by
  obtain ⟨M, hM⟩ := (PL2.A_isCompact D).exists_bound_of_continuousOn (PL2.u_contOn D hθ)
  simp only [Real.norm_eq_abs] at hM
  obtain ⟨i1, hnn, e1⟩ := PL2.integral_u_eq D hθ hM μ₁ h₁
  obtain ⟨i2, -, e2⟩ := PL2.integral_u_eq D hθ hM μ₂ h₂
  rw [e1, e2]
  suffices h : ∫ a, PL2.gsh D θ M a ∂μ₂ ≤ ∫ a, PL2.gsh D θ M a ∂μ₁ by linarith
  have hm := PL2.gsh_measurable D hθ M
  have nn : ∀ μ : Measure ℝ, 0 ≤ᵐ[μ] PL2.gsh D θ M := fun μ =>
    Filter.Eventually.of_forall hnn
  rw [integral_eq_lintegral_of_nonneg_ae (nn _) hm.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (nn _) hm.aestronglyMeasurable]
  apply ENNReal.toReal_mono i1.lintegral_lt_top.ne
  rw [lintegral_eq_lintegral_meas_lt μ₂ (nn _) hm.aemeasurable,
    lintegral_eq_lintegral_meas_lt μ₁ (nn _) hm.aemeasurable]
  exact lintegral_mono fun t => PL2.level_le D hθ M hnn μ₁ μ₂ h₁ h₂ hlow hhigh t
theorem transport {X₁ X₂ : Type*} [PartialOrder X₁] [PartialOrder X₂] [MeasurableSpace X₁]
    [MeasurableSpace X₂] {Θ : Set ℝ} (hΘ : IsCompact Θ) (H₁ : ℝ → Measure X₁)
    (H₂ : ℝ → Measure X₂) (hprob₁ : ∀ θ ∈ Θ, IsProbabilityMeasure (H₁ θ))
    (hprob₂ : ∀ θ ∈ Θ, IsProbabilityMeasure (H₂ θ))
    (φ : ℝ → X₂ → X₁) (hφm : ∀ θ ∈ Θ, Measurable (φ θ))
    (hφemb : ∀ θ ∈ Θ, ∃ S : Set X₂, MeasurableSet S ∧ H₂ θ Sᶜ = 0 ∧
      ∀ z : X₂, ∀ x ∈ S, φ θ z ≤ φ θ x → z ≤ x)
    (hφmono : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ' ≤ θ → ∀ x : X₂, φ θ' x ≤ φ θ x)
    (hrel : ∀ θ ∈ Θ, ∀ E : Set X₁, MeasurableSet E → H₁ θ E = H₂ θ (φ θ ⁻¹' E))
    (D : MonotoneDP Θ) (σ : X₂ → ℝ) (hσ : Measurable σ) (hσA : ∀ x, σ x ∈ D.A)
    (N : Set X₂) (hN : MeasurableSet N) (hmono : ∀ x z, z ≤ x → x ∉ N → z ∉ N → σ z ≤ σ x)
    (hmeas : ∀ θ ∈ Θ, ∀ a : ℝ,
      MeasurableSet (upperClosure (φ θ '' ({x | a ≤ σ x} \ N)) : Set X₁)) :
    ∃ σ₁ : X₁ → ℝ, Measurable σ₁ ∧ (∀ x, σ₁ x ∈ D.A) ∧
      ∀ θ ∈ Θ, H₂ θ N = 0 → ∫ x, D.u (σ x) θ ∂(H₂ θ) ≤ ∫ x, D.u (σ₁ x) θ ∂(H₁ θ) := by
  have hσ₁ := PL2.sig1_measurable hΘ D φ hφmono σ N hmeas
  have hσ₁A := PL2.sig1_mem D φ σ N
  refine ⟨PL2.sig1 D φ σ N, hσ₁, hσ₁A, ?_⟩
  intro θ hθ hN0
  have := hprob₁ θ hθ
  have := hprob₂ θ hθ
  set σ₁ := PL2.sig1 D φ σ N with hσ₁def
  have hAm := PL2.A_measurableSet D
  have : IsProbabilityMeasure ((H₁ θ).map σ₁) := Measure.isProbabilityMeasure_map hσ₁.aemeasurable
  have : IsProbabilityMeasure ((H₂ θ).map σ) := Measure.isProbabilityMeasure_map hσ.aemeasurable
  have h₁ : (H₁ θ).map σ₁ D.Aᶜ = 0 := by
    rw [Measure.map_apply hσ₁ hAm.compl]
    have : σ₁ ⁻¹' D.Aᶜ = ∅ := eq_empty_of_forall_notMem fun x hx => hx (hσ₁A x)
    rw [this, measure_empty]
  have h₂ : (H₂ θ).map σ D.Aᶜ = 0 := by
    rw [Measure.map_apply hσ hAm.compl]
    have : σ ⁻¹' D.Aᶜ = ∅ := eq_empty_of_forall_notMem fun x hx => hx (hσA x)
    rw [this, measure_empty]
  rw [← integral_map hσ₁.aemeasurable (PL2.u_aesm D hθ _ h₁),
    ← integral_map hσ.aemeasurable (PL2.u_aesm D hθ _ h₂)]
  apply singlePeak_integral_le D hθ _ _ h₁ h₂
  · intro a ha
    rw [Measure.map_apply hσ measurableSet_Ici, Measure.map_apply hσ₁ measurableSet_Ici]
    obtain ⟨a', ha'A, haa, ha'p, hmin⟩ := PL2.exists_astar D hθ ha
    rw [PL2.preimage_Ici_eq D σ hσA haa hmin, PL2.preimage_Ici_eq D σ₁ hσ₁A haa hmin]
    calc H₂ θ (σ ⁻¹' Ici a') ≤ H₂ θ (PL2.Ea σ N a' ∪ N) := by
          apply measure_mono
          intro x hx
          by_cases hxN : x ∈ N
          · exact Or.inr hxN
          · exact Or.inl ⟨hx, hxN⟩
      _ ≤ H₂ θ (PL2.Ea σ N a') + H₂ θ N := measure_union_le _ _
      _ = H₂ θ (PL2.Ea σ N a') := by rw [hN0, add_zero]
      _ ≤ H₁ θ (PL2.Ep D φ σ N a') :=
          PL2.B1_low hΘ H₁ H₂ hprob₁ hprob₂ D φ hφmono hrel σ N hmeas hθ ha'p
      _ ≤ H₁ θ (σ₁ ⁻¹' Ici a') := measure_mono fun x hx => PL2.le_sig1 D φ σ N ha'A hx
  · intro a ha
    rw [Measure.map_apply hσ measurableSet_Ici, Measure.map_apply hσ₁ measurableSet_Ioi]
    calc H₁ θ (σ₁ ⁻¹' Ioi a) ≤ H₁ θ (PL2.Ep D φ σ N a) := by
          apply measure_mono
          intro x hx
          obtain ⟨b, -, hab, hb⟩ := PL2.mem_Ep_of_lt D φ σ N (show a < σ₁ x from hx)
          exact PL2.Ep_anti hΘ D φ hφmono σ N hab.le hb
      _ ≤ H₂ θ {x | a ≤ σ x} :=
          PL2.B1_high hΘ H₁ H₂ D φ hφemb hφmono hrel σ N hmono hmeas hθ ha hN0
      _ = H₂ θ (σ ⁻¹' Ici a) := rfl
end AEL
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace AEL.PL3
open AuctionsExperiments
lemma A_isClosed {Θ : Set ℝ} (D : MonotoneDP Θ) : IsClosed D.A := by
  rcases D.A_cases with ⟨hf, -⟩ | ⟨a₀, a₁, -, h⟩
  · exact hf.isClosed
  · rw [h]; exact isClosed_Icc
lemma A_isCompact {Θ : Set ℝ} (D : MonotoneDP Θ) : IsCompact D.A := by
  rcases D.A_cases with ⟨hf, -⟩ | ⟨a₀, a₁, -, h⟩
  · exact hf.isCompact
  · rw [h]; exact isCompact_Icc
lemma bound {Θ : Set ℝ} (hΘ : IsCompact Θ) (D : MonotoneDP Θ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a ∈ D.A, ∀ θ ∈ Θ, |D.u a θ| ≤ M := by
  obtain ⟨C, hC⟩ := ((A_isCompact D).prod hΘ).exists_bound_of_continuousOn D.u_continuousOn
  refine ⟨max C 0, le_max_right _ _, fun a ha θ' hθ => ?_⟩
  have := hC (a, θ') ⟨ha, hθ⟩
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)
lemma u_contOn {Θ : Set ℝ} (D : MonotoneDP Θ) {c : ℝ} (hc : c ∈ D.A) :
    ContinuousOn (fun θ => D.u c θ) Θ :=
  D.u_continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hθ => ⟨hc, hθ⟩)
lemma ae_mem {Θ : Set ℝ} {q0 : Measure ℝ} (hq0 : q0 Θᶜ = 0) : ∀ᵐ θ ∂q0, θ ∈ Θ :=
  ae_iff.2 hq0
lemma u_aesm {Θ : Set ℝ} (hΘ : IsCompact Θ) {q0 : Measure ℝ} (hq0 : q0 Θᶜ = 0)
    (D : MonotoneDP Θ) {c : ℝ} (hc : c ∈ D.A) :
    AEStronglyMeasurable (fun θ => D.u c θ) q0 := by
  have := (u_contOn D hc).aestronglyMeasurable (μ := q0) hΘ.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem (ae_mem hq0)] at this
lemma integrable_mul {q0 : Measure ℝ} {f : ℝ → ℝ} (hf : AEStronglyMeasurable f q0) {C : ℝ}
    (hC : ∀ᵐ θ ∂q0, |f θ| ≤ C) {v : ℝ → ℝ≥0∞} (hv : Measurable v)
    (hvf : ∫⁻ θ, v θ ∂q0 ≠ ∞) :
    Integrable (fun θ => f θ * (v θ).toReal) q0 :=
  (integrable_toReal_of_lintegral_ne_top hv.aemeasurable hvf).bdd_mul hf
    (by simpa [Real.norm_eq_abs] using hC)
lemma split {q0 : Measure ℝ} {f : ℝ → ℝ} (hf : AEStronglyMeasurable f q0) {C : ℝ}
    (hC : ∀ᵐ θ ∂q0, |f θ| ≤ C) {v : ℝ → ℝ≥0∞} (hv : Measurable v)
    (hvf : ∫⁻ θ, v θ ∂q0 ≠ ∞) :
    ∫ θ, f θ * (v θ).toReal ∂q0 = (∫⁻ θ, ENNReal.ofReal (f θ) * v θ ∂q0).toReal
      - (∫⁻ θ, ENNReal.ofReal (-f θ) * v θ ∂q0).toReal := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_mul hf hC hv hvf)]
  have hlt := ae_lt_top hv hvf
  congr 2
  · apply lintegral_congr_ae
    filter_upwards [hlt] with θ hθ
    rw [ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hθ.ne]
  · apply lintegral_congr_ae
    filter_upwards [hlt] with θ hθ
    rw [← neg_mul, ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hθ.ne]
lemma fin {q0 : Measure ℝ} {f : ℝ → ℝ} {C : ℝ}
    (hC : ∀ᵐ θ ∂q0, |f θ| ≤ C) {v : ℝ → ℝ≥0∞} (hvf : ∫⁻ θ, v θ ∂q0 ≠ ∞) :
    ∫⁻ θ, ENNReal.ofReal (f θ) * v θ ∂q0 ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C)) hvf) ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hC] with θ hθ
  gcongr
  exact (le_abs_self _).trans hθ
lemma fin_neg {q0 : Measure ℝ} {f : ℝ → ℝ} {C : ℝ}
    (hC : ∀ᵐ θ ∂q0, |f θ| ≤ C) {v : ℝ → ℝ≥0∞} (hvf : ∫⁻ θ, v θ ∂q0 ≠ ∞) :
    ∫⁻ θ, ENNReal.ofReal (-f θ) * v θ ∂q0 ≠ ∞ :=
  fin (f := fun θ => -f θ) (by filter_upwards [hC] with θ hθ; rwa [abs_neg]) hvf
lemma min_mem' {A : Set ℝ} {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) : min x y ∈ A := by
  rcases min_choice x y with h | h <;> rw [h] <;> assumption
lemma max_mem' {A : Set ℝ} {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) : max x y ∈ A := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption
lemma A_bddBelow {Θ : Set ℝ} (D : MonotoneDP Θ) : BddBelow D.A :=
  (A_isCompact D).bddBelow
lemma exists_c {Θ : Set ℝ} (D : MonotoneDP Θ) {a b : ℝ} (ha : a ∈ D.A) (hb : b ∈ D.A)
    (hab : b < a) {U : Set ℝ} (hUΘ : U ⊆ Θ) (hUup : ∀ x ∈ U, ∀ y ∈ Θ, x ≤ y → y ∈ U) :
    ∃ c ∈ D.A, b ≤ c ∧ c ≤ a ∧ (∀ θ ∈ U, D.u b θ ≤ D.u c θ) ∧
      (∀ θ ∈ Θ, θ ∉ U → D.u a θ ≤ D.u c θ) := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact ⟨a, ha, hab.le, le_rfl, by simp, fun θ _ _ => le_rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = sInf (D.peak '' U) := ⟨_, rfl⟩
  have hsub : D.peak '' U ⊆ D.A := by
    rintro _ ⟨θ, hθ, rfl⟩; exact D.peak_mem θ (hUΘ hθ)
  have hbdd : BddBelow (D.peak '' U) := (A_bddBelow D).mono hsub
  have hc₀A : c₀ ∈ D.A := by
    rw [hc₀]
    exact (A_isClosed D).closure_subset_iff.2 hsub (csInf_mem_closure (hne.image _) hbdd)
  have hpU : ∀ θ ∈ U, c₀ ≤ D.peak θ := fun θ hθ => hc₀ ▸ csInf_le hbdd ⟨θ, hθ, rfl⟩
  have hpUc : ∀ θ ∈ Θ, θ ∉ U → D.peak θ ≤ c₀ := by
    intro θ hθ hθU
    rw [hc₀]
    apply le_csInf (hne.image _)
    rintro _ ⟨θ', hθ', rfl⟩
    apply D.peak_monotoneOn hθ (hUΘ hθ')
    by_contra hlt
    exact hθU (hUup θ' hθ' θ hθ (le_of_not_ge hlt))
  have hmA : min c₀ a ∈ D.A := min_mem' hc₀A ha
  refine ⟨max b (min c₀ a), max_mem' hb hmA, le_max_left _ _,
    max_le hab.le (min_le_right _ _), ?_, ?_⟩
  · intro θ hθ
    rcases max_choice b (min c₀ a) with h | h
    · rw [h]
    · rw [h]
      have hbm : b ≤ min c₀ a := h ▸ le_max_left b (min c₀ a)
      have hle : min c₀ a ≤ D.peak θ := (min_le_left _ _).trans (hpU θ hθ)
      exact (D.strictMonoOn_below θ (hUΘ hθ)).monotoneOn ⟨hb, hbm.trans hle⟩ ⟨hmA, hle⟩ hbm
  · intro θ hθ hθU
    rcases min_choice c₀ a with h | h
    · rw [h]
      have hpc : D.peak θ ≤ max b c₀ := (hpUc θ hθ hθU).trans (le_max_right _ _)
      have hca : max b c₀ ≤ a := by
        have := max_le hab.le (min_le_right c₀ a); rwa [h] at this
      exact (D.strictAntiOn_above θ hθ).antitoneOn ⟨max_mem' hb hc₀A, hpc⟩
        ⟨ha, hpc.trans hca⟩ hca
    · rw [h, max_eq_right hab.le]
lemma diff_aesm {Θ : Set ℝ} (hΘ : IsCompact Θ) {q0 : Measure ℝ} (hq0 : q0 Θᶜ = 0)
    (D : MonotoneDP Θ) {a c : ℝ} (ha : a ∈ D.A) (hc : c ∈ D.A) :
    AEStronglyMeasurable (fun θ => D.u a θ - D.u c θ) q0 :=
  (u_aesm hΘ hq0 D ha).sub (u_aesm hΘ hq0 D hc)
lemma diff_bound {Θ : Set ℝ} (hΘ : IsCompact Θ) {q0 : Measure ℝ} (hq0 : q0 Θᶜ = 0)
    (D : MonotoneDP Θ) {M : ℝ} (hM : ∀ a ∈ D.A, ∀ θ ∈ Θ, |D.u a θ| ≤ M)
    {a c : ℝ} (ha : a ∈ D.A) (hc : c ∈ D.A) :
    ∀ᵐ θ ∂q0, |D.u a θ - D.u c θ| ≤ 2 * M := by
  filter_upwards [ae_mem hq0] with θ hθ
  have h1 := hM a ha θ hθ
  have h2 := hM c hc θ hθ
  rw [abs_le] at *
  constructor <;> linarith
lemma integral_diff {Θ : Set ℝ} (hΘ : IsCompact Θ) {q0 : Measure ℝ} (hq0 : q0 Θᶜ = 0)
    (D : MonotoneDP Θ) {M : ℝ} (hM : ∀ a ∈ D.A, ∀ θ ∈ Θ, |D.u a θ| ≤ M)
    {v : ℝ → ℝ≥0∞} (hv : Measurable v) (hvf : ∫⁻ θ, v θ ∂q0 ≠ ∞)
    {a c : ℝ} (ha : a ∈ D.A) (hc : c ∈ D.A) :
    ∫ θ, (D.u a θ - D.u c θ) * (v θ).toReal ∂q0 =
      ∫ θ, D.u a θ * (v θ).toReal ∂q0 - ∫ θ, D.u c θ * (v θ).toReal ∂q0 := by
  have hbd : ∀ x ∈ D.A, ∀ᵐ θ ∂q0, |D.u x θ| ≤ M := fun x hx => by
    filter_upwards [ae_mem hq0] with θ hθ using hM x hx θ hθ
  simp_rw [sub_mul]
  exact integral_sub (integrable_mul (u_aesm hΘ hq0 D ha) (hbd a ha) hv hvf)
    (integrable_mul (u_aesm hΘ hq0 D hc) (hbd c hc) hv hvf)
lemma upper_real {Θ : Set ℝ} (hΘ : IsCompact Θ) (q0 : Measure ℝ)
    (hq0 : q0 Θᶜ = 0) (D : MonotoneDP Θ) (w' : ℝ → ℝ≥0∞)
    (hw' : Measurable w') (hw'f : ∫⁻ θ, w' θ ∂q0 ≠ ∞)
    {a b : ℝ} (ha : a ∈ D.A) (hb : b ∈ D.A) (hab : b < a)
    (hopt : ∀ c ∈ D.A, b ≤ c → c ≤ a →
      ∫ θ, D.u c θ * (w' θ).toReal ∂q0 ≤ ∫ θ, D.u a θ * (w' θ).toReal ∂q0)
    {U : Set ℝ} (hUm : MeasurableSet U) (hUΘ : U ⊆ Θ)
    (hUup : ∀ x ∈ U, ∀ y ∈ Θ, x ≤ y → y ∈ U) :
    0 ≤ ∫ θ in U, (D.u a θ - D.u b θ) * (w' θ).toReal ∂q0 := by
  obtain ⟨M, -, hM⟩ := bound hΘ D
  obtain ⟨c, hcA, hbc, hca, hU, hUc⟩ := exists_c D ha hb hab hUΘ hUup
  have hFint := integrable_mul (diff_aesm hΘ hq0 D ha hcA) (diff_bound hΘ hq0 D hM ha hcA) hw' hw'f
  have hΔint := integrable_mul (diff_aesm hΘ hq0 D ha hb) (diff_bound hΘ hq0 D hM ha hb) hw' hw'f
  have h0 : 0 ≤ ∫ θ, (D.u a θ - D.u c θ) * (w' θ).toReal ∂q0 := by
    rw [integral_diff hΘ hq0 D hM hw' hw'f ha hcA]
    linarith [hopt c hcA hbc hca]
  have hcompl : ∫ θ in Uᶜ, (D.u a θ - D.u c θ) * (w' θ).toReal ∂q0 ≤ 0 := by
    apply integral_nonpos_of_ae
    rw [Filter.EventuallyLE, ae_restrict_iff' hUm.compl]
    filter_upwards [ae_mem hq0] with θ hθ hθU
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hUc θ hθ hθU]) ENNReal.toReal_nonneg
  have hmono : ∫ θ in U, (D.u a θ - D.u c θ) * (w' θ).toReal ∂q0 ≤
      ∫ θ in U, (D.u a θ - D.u b θ) * (w' θ).toReal ∂q0 :=
    setIntegral_mono_on hFint.integrableOn hΔint.integrableOn hUm (fun θ hθ =>
      mul_le_mul_of_nonneg_right (by linarith [hU θ hθ]) ENNReal.toReal_nonneg)
  linarith [integral_add_compl hUm hFint]
lemma upper_lint {Θ : Set ℝ} (hΘ : IsCompact Θ) (q0 : Measure ℝ)
    (hq0 : q0 Θᶜ = 0) (D : MonotoneDP Θ) (w' : ℝ → ℝ≥0∞)
    (hw' : Measurable w') (hw'f : ∫⁻ θ, w' θ ∂q0 ≠ ∞)
    {a b : ℝ} (ha : a ∈ D.A) (hb : b ∈ D.A) (hab : b < a)
    (hopt : ∀ c ∈ D.A, b ≤ c → c ≤ a →
      ∫ θ, D.u c θ * (w' θ).toReal ∂q0 ≤ ∫ θ, D.u a θ * (w' θ).toReal ∂q0)
    {U : Set ℝ} (hUm : MeasurableSet U) (hUΘ : U ⊆ Θ)
    (hUup : ∀ x ∈ U, ∀ y ∈ Θ, x ≤ y → y ∈ U) :
    ∫⁻ θ, U.indicator (fun θ => ENNReal.ofReal (-(D.u a θ - D.u b θ)) * w' θ) θ ∂q0 ≤
      ∫⁻ θ, U.indicator (fun θ => ENNReal.ofReal (D.u a θ - D.u b θ) * w' θ) θ ∂q0 := by
  obtain ⟨M, hM0, hM⟩ := bound hΘ D
  have h := upper_real hΘ q0 hq0 D w' hw' hw'f ha hb hab hopt hUm hUΘ hUup
  set f : ℝ → ℝ := U.indicator (fun θ => D.u a θ - D.u b θ) with hf
  have hfm : AEStronglyMeasurable f q0 := (diff_aesm hΘ hq0 D ha hb).indicator hUm
  have hfb : ∀ᵐ θ ∂q0, |f θ| ≤ 2 * M := by
    filter_upwards [diff_bound hΘ hq0 D hM ha hb] with θ hθ
    by_cases hθU : θ ∈ U
    · simpa [hf, hθU] using hθ
    · simp [hf, hθU]; positivity
  have heq : ∫ θ in U, (D.u a θ - D.u b θ) * (w' θ).toReal ∂q0 =
      ∫ θ, f θ * (w' θ).toReal ∂q0 := by
    rw [← integral_indicator hUm]
    congr 1; funext θ
    by_cases hθU : θ ∈ U <;> simp [hf, hθU]
  rw [heq, split hfm hfb hw' hw'f] at h
  have e1 : ∀ θ, ENNReal.ofReal (f θ) * w' θ =
      U.indicator (fun θ => ENNReal.ofReal (D.u a θ - D.u b θ) * w' θ) θ := fun θ => by
    by_cases hθU : θ ∈ U <;> simp [hf, hθU]
  have e2 : ∀ θ, ENNReal.ofReal (-f θ) * w' θ =
      U.indicator (fun θ => ENNReal.ofReal (-(D.u a θ - D.u b θ)) * w' θ) θ := fun θ => by
    by_cases hθU : θ ∈ U <;> simp [hf, hθU]
  have fin1 := fin hfb hw'f
  have fin2 := fin_neg hfb hw'f
  simp_rw [e1, e2] at h fin1 fin2
  exact (ENNReal.toReal_le_toReal fin2 fin1).1 (by linarith)
lemma zero_region {Θ : Set ℝ} (hΘ : IsCompact Θ) (q0 : Measure ℝ)
    (hq0 : q0 Θᶜ = 0) (D : MonotoneDP Θ) (w w' : ℝ → ℝ≥0∞)
    (hw' : Measurable w') (hw'f : ∫⁻ θ, w' θ ∂q0 ≠ ∞)
    (hMLR : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ' < θ → w θ' * w' θ ≤ w θ * w' θ')
    (hpos : ∫⁻ θ, w' θ ∂q0 ≠ 0)
    {a b : ℝ} (ha : a ∈ D.A) (hb : b ∈ D.A) (hab : b < a)
    (hopt : ∀ c ∈ D.A, b ≤ c → c ≤ a →
      ∫ θ, D.u c θ * (w' θ).toReal ∂q0 ≤ ∫ θ, D.u a θ * (w' θ).toReal ∂q0)
    {θ : ℝ} (hθ : θ ∈ Θ) (h0 : w' θ = 0) (hwθ : w θ ≠ 0) :
    D.u b θ ≤ D.u a θ := by
  by_cases hpa : a ≤ D.peak θ
  · exact (D.strictMonoOn_below θ hθ).monotoneOn ⟨hb, hab.le.trans hpa⟩ ⟨ha, hpa⟩ hab.le
  exfalso
  rw [not_le] at hpa
  obtain ⟨M, -, hM⟩ := bound hΘ D
  obtain ⟨c, hc⟩ : ∃ c, c = max b (D.peak θ) := ⟨_, rfl⟩
  have hcA : c ∈ D.A := hc ▸ max_mem' hb (D.peak_mem θ hθ)
  have hca : c < a := hc ▸ max_lt hab hpa
  have hbc : b ≤ c := hc ▸ le_max_left _ _
  have key : ∀ x ∈ Θ, w' x ≠ 0 → D.u a x < D.u c x := by
    intro x hx hx0
    have hxθ : x < θ := by
      by_contra hge
      rw [not_lt] at hge
      rcases hge.eq_or_lt with heq | hlt
      · exact hx0 (heq ▸ h0)
      · have := hMLR x hx θ hθ hlt
        rw [h0, mul_zero, nonpos_iff_eq_zero, mul_eq_zero] at this
        tauto
    have hpx : D.peak x ≤ c := (D.peak_monotoneOn hx hθ hxθ.le).trans (hc ▸ le_max_right _ _)
    exact (D.strictAntiOn_above x hx) ⟨hcA, hpx⟩ ⟨ha, hpx.trans hca.le⟩ hca
  have hint := integrable_mul (diff_aesm hΘ hq0 D hcA ha) (diff_bound hΘ hq0 D hM hcA ha) hw' hw'f
  have hlt := ae_lt_top hw' hw'f
  have hpos' : 0 < ∫ x, (D.u c x - D.u a x) * (w' x).toReal ∂q0 := by
    rw [integral_pos_iff_support_of_nonneg_ae _ hint]
    · rw [pos_iff_ne_zero]
      intro hsupp
      apply hpos
      have hae : ∀ᵐ x ∂q0, (D.u c x - D.u a x) * (w' x).toReal = 0 := ae_iff.2 hsupp
      have : w' =ᵐ[q0] 0 := by
        filter_upwards [hae, ae_mem hq0, hlt] with x hx hxΘ hxt
        by_contra hne
        have h1 := key x hxΘ hne
        have h2 : 0 < (w' x).toReal := ENNReal.toReal_pos hne hxt.ne
        have : 0 < (D.u c x - D.u a x) * (w' x).toReal := mul_pos (by linarith) h2
        simp only [Pi.zero_apply] at *
        linarith
      rw [lintegral_congr_ae this]; simp
    · filter_upwards [ae_mem hq0] with x hxΘ
      by_cases hx0 : w' x = 0
      · simp [hx0]
      · exact mul_nonneg (by linarith [key x hxΘ hx0]) ENNReal.toReal_nonneg
  rw [integral_diff hΘ hq0 D hM hw' hw'f hcA ha] at hpos'
  linarith [hopt c hcA hbc hca.le]
def Pset (Θ : Set ℝ) (w w' : ℝ → ℝ≥0∞) : Set ℝ :=
  Θ ∩ w' ⁻¹' {0}ᶜ ∩ w' ⁻¹' {∞}ᶜ ∩ w ⁻¹' {∞}ᶜ
lemma mem_Pset {Θ : Set ℝ} {w w' : ℝ → ℝ≥0∞} {x : ℝ} :
    x ∈ Pset Θ w w' ↔ x ∈ Θ ∧ w' x ≠ 0 ∧ w' x ≠ ∞ ∧ w x ≠ ∞ := by
  simp [Pset, and_assoc]
lemma Pset_meas {Θ : Set ℝ} (hΘ : MeasurableSet Θ) {w w' : ℝ → ℝ≥0∞} (hw : Measurable w)
    (hw' : Measurable w') : MeasurableSet (Pset Θ w w') :=
  ((hΘ.inter (hw' (measurableSet_singleton 0)).compl).inter
    (hw' (measurableSet_singleton ∞)).compl).inter (hw (measurableSet_singleton ∞)).compl
lemma r_mono {Θ : Set ℝ} (w w' : ℝ → ℝ≥0∞)
    (hMLR : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ' < θ → w θ' * w' θ ≤ w θ * w' θ')
    {x y : ℝ} (hx : x ∈ Pset Θ w w') (hy : y ∈ Pset Θ w w') (hxy : x ≤ y) :
    (w x).toReal / (w' x).toReal ≤ (w y).toReal / (w' y).toReal := by
  obtain ⟨hxΘ, hx0, hxt, hwx⟩ := mem_Pset.1 hx
  obtain ⟨hyΘ, hy0, hyt, hwy⟩ := mem_Pset.1 hy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  have h := hMLR y hyΘ x hxΘ hlt
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top hwy hxt) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at h'
  rw [div_le_div_iff₀ (ENNReal.toReal_pos hx0 hxt) (ENNReal.toReal_pos hy0 hyt)]
  exact h'
lemma r_id {Θ : Set ℝ} {w w' : ℝ → ℝ≥0∞} {x : ℝ} (hx : x ∈ Pset Θ w w') :
    w' x * ENNReal.ofReal ((w x).toReal / (w' x).toReal) = w x := by
  obtain ⟨-, h0, ht, hwt⟩ := mem_Pset.1 hx
  calc w' x * ENNReal.ofReal ((w x).toReal / (w' x).toReal)
      = ENNReal.ofReal (w' x).toReal * ENNReal.ofReal ((w x).toReal / (w' x).toReal) := by
        rw [ENNReal.ofReal_toReal ht]
    _ = ENNReal.ofReal ((w' x).toReal * ((w x).toReal / (w' x).toReal)) :=
        (ENNReal.ofReal_mul ENNReal.toReal_nonneg).symm
    _ = w x := by
        rw [mul_div_cancel₀ _ (ENNReal.toReal_pos h0 ht).ne', ENNReal.ofReal_toReal hwt]
lemma layer (q0 : Measure ℝ) (P : Set ℝ) (hP : MeasurableSet P) (r : ℝ → ℝ) (hr : Measurable r)
    (hr0 : ∀ x, 0 ≤ r x) (w w' : ℝ → ℝ≥0∞) (hw' : Measurable w')
    (hid : ∀ x ∈ P, w' x * ENNReal.ofReal (r x) = w x)
    (ε : ℝ → ℝ≥0∞) (hε : AEMeasurable ε q0) :
    ∫⁻ x, P.indicator (fun x => ε x * w x) x ∂q0 =
      ∫⁻ t in Ioi 0, ∫⁻ x, ({x | t < r x} ∩ P).indicator (fun x => ε x * w' x) x ∂q0 := by
  have hg : AEMeasurable (P.indicator (fun x => ε x * w' x)) q0 :=
    (hε.mul hw'.aemeasurable).indicator hP
  have h1 := lintegral_eq_lintegral_meas_lt (q0.withDensity (P.indicator (fun x => ε x * w' x)))
    (f := r) (ae_of_all _ hr0) hr.aemeasurable
  rw [lintegral_withDensity_eq_lintegral_mul₀ hg hr.ennreal_ofReal.aemeasurable] at h1
  have e1 : ∀ x, P.indicator (fun x => ε x * w x) x =
      (P.indicator (fun x => ε x * w' x) * fun x => ENNReal.ofReal (r x)) x := by
    intro x
    by_cases hx : x ∈ P
    · simp [hx, mul_assoc, hid x hx]
    · simp [hx]
  rw [lintegral_congr e1, h1]
  refine lintegral_congr (fun t => ?_)
  rw [withDensity_apply _ (measurableSet_lt measurable_const hr), ← lintegral_indicator
    (measurableSet_lt measurable_const hr), indicator_indicator]
lemma level {Θ : Set ℝ} (hΘ : IsCompact Θ) (q0 : Measure ℝ)
    (hq0 : q0 Θᶜ = 0) (D : MonotoneDP Θ) (w w' : ℝ → ℝ≥0∞) (hw : Measurable w)
    (hw' : Measurable w') (hwf : ∫⁻ θ, w θ ∂q0 ≠ ∞) (hw'f : ∫⁻ θ, w' θ ∂q0 ≠ ∞)
    (hMLR : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ' < θ → w θ' * w' θ ≤ w θ * w' θ')
    {a b : ℝ} (ha : a ∈ D.A) (hb : b ∈ D.A) (hab : b < a)
    (hopt : ∀ c ∈ D.A, b ≤ c → c ≤ a →
      ∫ θ, D.u c θ * (w' θ).toReal ∂q0 ≤ ∫ θ, D.u a θ * (w' θ).toReal ∂q0) (t : ℝ) :
    ∫⁻ x, ({x | t < (w x).toReal / (w' x).toReal} ∩ Pset Θ w w').indicator
        (fun x => ENNReal.ofReal (-(D.u a x - D.u b x)) * w' x) x ∂q0 ≤
      ∫⁻ x, ({x | t < (w x).toReal / (w' x).toReal} ∩ Pset Θ w w').indicator
        (fun x => ENNReal.ofReal (D.u a x - D.u b x) * w' x) x ∂q0 := by
  set S := {x | t < (w x).toReal / (w' x).toReal} ∩ Pset Θ w w' with hS
  set U := Θ ∩ {y | ∃ s ∈ S, s ≤ y} with hU
  have hUm : MeasurableSet U := by
    refine hΘ.measurableSet.inter (IsUpperSet.ordConnected ?_).measurableSet
    rintro y z hyz ⟨s, hs, hsy⟩
    exact ⟨s, hs, hsy.trans hyz⟩
  have hUup : ∀ x ∈ U, ∀ y ∈ Θ, x ≤ y → y ∈ U := by
    rintro x ⟨-, s, hs, hsx⟩ y hy hxy
    exact ⟨hy, s, hs, hsx.trans hxy⟩
  have hae : ∀ ε : ℝ → ℝ≥0∞, S.indicator (fun x => ε x * w' x) =ᵐ[q0]
      U.indicator (fun x => ε x * w' x) := by
    intro ε
    filter_upwards [ae_mem hq0, ae_lt_top hw hwf, ae_lt_top hw' hw'f] with x hxΘ hwx hw'x
    by_cases hxS : x ∈ S
    · have hxU : x ∈ U := ⟨hxΘ, x, hxS, le_rfl⟩
      simp [hxS, hxU]
    · by_cases hxU : x ∈ U
      · by_cases h0 : w' x = 0
        · simp [hxS, hxU, h0]
        · exfalso
          apply hxS
          obtain ⟨s, hs, hsx⟩ := hxU.2
          have hxP : x ∈ Pset Θ w w' := mem_Pset.2 ⟨hxΘ, h0, hw'x.ne, hwx.ne⟩
          exact ⟨lt_of_lt_of_le hs.1 (r_mono w w' hMLR hs.2 hxP hsx), hxP⟩
      · simp [hxS, hxU]
  rw [lintegral_congr_ae (hae _), lintegral_congr_ae (hae _)]
  exact upper_lint hΘ q0 hq0 D w' hw' hw'f ha hb hab hopt hUm inter_subset_left hUup
end AEL.PL3
namespace AEL
open AuctionsExperiments
theorem argmax_shift {Θ : Set ℝ} (hΘ : IsCompact Θ) (q0 : Measure ℝ) [IsFiniteMeasure q0]
    (hq0 : q0 Θᶜ = 0) (D : MonotoneDP Θ) (w w' : ℝ → ℝ≥0∞) (hw : Measurable w)
    (hw' : Measurable w') (hwf : ∫⁻ θ, w θ ∂q0 ≠ ∞) (hw'f : ∫⁻ θ, w' θ ∂q0 ≠ ∞)
    (hMLR : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ' < θ → w θ' * w' θ ≤ w θ * w' θ')
    (hpos : ∫⁻ θ, w' θ ∂q0 ≠ 0)
    {a b : ℝ} (ha : a ∈ D.A) (hb : b ∈ D.A) (hab : b < a)
    (hopt : ∀ c ∈ D.A, b ≤ c → c ≤ a →
      ∫ θ, D.u c θ * (w' θ).toReal ∂q0 ≤ ∫ θ, D.u a θ * (w' θ).toReal ∂q0) :
    ∫ θ, D.u b θ * (w θ).toReal ∂q0 ≤ ∫ θ, D.u a θ * (w θ).toReal ∂q0 := by
  obtain ⟨M, -, hM⟩ := PL3.bound hΘ D
  have hlw := ae_lt_top hw hwf
  have hlw' := ae_lt_top hw' hw'f
  have hbd := PL3.diff_bound hΘ hq0 D hM ha hb
  have hsm := PL3.diff_aesm hΘ hq0 D ha hb
  rw [← sub_nonneg, ← PL3.integral_diff hΘ hq0 D hM hw hwf ha hb, PL3.split hsm hbd hw hwf,
    sub_nonneg, ENNReal.toReal_le_toReal (PL3.fin_neg hbd hwf) (PL3.fin hbd hwf)]
  have hPm := PL3.Pset_meas hΘ.measurableSet hw hw'
  have hrm : Measurable (fun x => (w x).toReal / (w' x).toReal) :=
    hw.ennreal_toReal.div hw'.ennreal_toReal
  have hr0 : ∀ x, 0 ≤ (w x).toReal / (w' x).toReal := fun x =>
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hεp : AEMeasurable (fun x => ENNReal.ofReal (D.u a x - D.u b x)) q0 :=
    hsm.aemeasurable.ennreal_ofReal
  have hεm : AEMeasurable (fun x => ENNReal.ofReal (-(D.u a x - D.u b x))) q0 :=
    hsm.aemeasurable.neg.ennreal_ofReal
  calc ∫⁻ x, ENNReal.ofReal (-(D.u a x - D.u b x)) * w x ∂q0
      = ∫⁻ x, (PL3.Pset Θ w w').indicator
          (fun x => ENNReal.ofReal (-(D.u a x - D.u b x)) * w x) x ∂q0 := by
        apply lintegral_congr_ae
        filter_upwards [PL3.ae_mem hq0, hlw, hlw'] with x hxΘ hwx hw'x
        by_cases hxP : x ∈ PL3.Pset Θ w w'
        · simp [hxP]
        · rw [indicator_of_notMem hxP]
          have h0 : w' x = 0 := by
            by_contra h0
            exact hxP (PL3.mem_Pset.2 ⟨hxΘ, h0, hw'x.ne, hwx.ne⟩)
          by_cases hw0 : w x = 0
          · simp [hw0]
          · have := PL3.zero_region hΘ q0 hq0 D w w' hw' hw'f hMLR hpos ha hb hab hopt hxΘ h0 hw0
            rw [ENNReal.ofReal_of_nonpos (by linarith), zero_mul]
    _ = ∫⁻ t in Ioi 0, ∫⁻ x, ({x | t < (w x).toReal / (w' x).toReal} ∩ PL3.Pset Θ w w').indicator
          (fun x => ENNReal.ofReal (-(D.u a x - D.u b x)) * w' x) x ∂q0 :=
        PL3.layer q0 _ hPm _ hrm hr0 w w' hw' (fun x hx => PL3.r_id hx) _ hεm
    _ ≤ ∫⁻ t in Ioi 0, ∫⁻ x, ({x | t < (w x).toReal / (w' x).toReal} ∩ PL3.Pset Θ w w').indicator
          (fun x => ENNReal.ofReal (D.u a x - D.u b x) * w' x) x ∂q0 :=
        lintegral_mono (fun t => PL3.level hΘ q0 hq0 D w w' hw hw' hwf hw'f hMLR ha hb hab hopt t)
    _ = ∫⁻ x, (PL3.Pset Θ w w').indicator
          (fun x => ENNReal.ofReal (D.u a x - D.u b x) * w x) x ∂q0 :=
        (PL3.layer q0 _ hPm _ hrm hr0 w w' hw' (fun x hx => PL3.r_id hx) _ hεp).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (D.u a x - D.u b x) * w x ∂q0 :=
        lintegral_mono (fun x => indicator_le_self _ _ x)
end AEL
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace AEL.PL4
open AuctionsExperiments
theorem A_compact {Θ : Set ℝ} (D : MonotoneDP Θ) : IsCompact D.A := by
  rcases D.A_cases with ⟨hf, -⟩ | ⟨a₀, a₁, -, h⟩
  · exact hf.isCompact
  · rw [h]; exact isCompact_Icc
theorem A_nonempty {Θ : Set ℝ} (D : MonotoneDP Θ) : D.A.Nonempty := by
  rcases D.A_cases with ⟨-, hn⟩ | ⟨a₀, a₁, h0, h⟩
  · exact hn
  · rw [h]; exact nonempty_Icc.mpr h0
open Classical in
def ub {Θ : Set ℝ} (D : MonotoneDP Θ) (a θ : ℝ) : ℝ :=
  (D.A ×ˢ Θ).piecewise (fun z : ℝ × ℝ => D.u z.1 z.2) 0 (a, θ)
theorem ub_eq {Θ : Set ℝ} (D : MonotoneDP Θ) {a θ : ℝ} (ha : a ∈ D.A) (hθ : θ ∈ Θ) :
    ub D a θ = D.u a θ := by
  unfold ub; rw [piecewise_eq_of_mem]; exact ⟨ha, hθ⟩
theorem ub_measurable {Θ : Set ℝ} (hΘ : IsCompact Θ) (D : MonotoneDP Θ) :
    Measurable (fun z : ℝ × ℝ => ub D z.1 z.2) := by
  classical
  have hm : MeasurableSet (D.A ×ˢ Θ) :=
    ((A_compact D).prod hΘ).isClosed.measurableSet
  have := ContinuousOn.measurable_piecewise (f := fun z : ℝ × ℝ => D.u z.1 z.2) (g := 0)
    D.u_continuousOn continuousOn_const hm
  convert this using 1
  funext z
  simp only [ub]
theorem ub_bound {Θ : Set ℝ} (hΘ : IsCompact Θ) (D : MonotoneDP Θ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a θ, |ub D a θ| ≤ M := by
  obtain ⟨M, hM⟩ := exists_bound hΘ D
  refine ⟨max M 0, le_max_right _ _, fun a θ => ?_⟩
  classical
  unfold ub
  by_cases h : (a, θ) ∈ D.A ×ˢ Θ
  · rw [piecewise_eq_of_mem _ _ _ h]; exact le_trans (hM a h.1 θ h.2) (le_max_left _ _)
  · rw [piecewise_eq_of_notMem _ _ _ h]; simp
theorem ub_cont {Θ : Set ℝ} (D : MonotoneDP Θ) {θ : ℝ} (hθ : θ ∈ Θ) :
    ContinuousOn (fun a => ub D a θ) D.A := by
  have h1 : ContinuousOn (fun a => D.u a θ) D.A :=
    D.u_continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn (fun a ha => ⟨ha, hθ⟩)
  exact h1.congr (fun a ha => ub_eq D ha hθ)
def amax (A : Set ℝ) (f : ℝ → ℝ) : ℝ := sSup {a ∈ A | ∀ c ∈ A, f c ≤ f a}
theorem amax_spec {A : Set ℝ} {f : ℝ → ℝ} (hA : IsCompact A) (hne : A.Nonempty)
    (hf : ContinuousOn f A) : amax A f ∈ A ∧ ∀ c ∈ A, f c ≤ f (amax A f) := by
  obtain ⟨a₀, ha₀, hmax⟩ := hA.exists_isMaxOn hne hf
  have hset : {a ∈ A | ∀ c ∈ A, f c ≤ f a} = A ∩ f ⁻¹' Ici (f a₀) := by
    ext a
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ici]
    constructor
    · rintro ⟨ha, h⟩; exact ⟨ha, h a₀ ha₀⟩
    · rintro ⟨ha, h⟩; exact ⟨ha, fun c hc => le_trans (hmax hc) h⟩
  have hcl : IsClosed (A ∩ f ⁻¹' Ici (f a₀)) :=
    hf.preimage_isClosed_of_isClosed hA.isClosed isClosed_Ici
  have hc : IsCompact (A ∩ f ⁻¹' Ici (f a₀)) := hA.of_isClosed_subset hcl inter_subset_left
  have hn : (A ∩ f ⁻¹' Ici (f a₀)).Nonempty := ⟨a₀, ha₀, (le_refl (f a₀) : f a₀ ∈ Ici (f a₀))⟩
  have := hc.sSup_mem hn
  unfold amax
  rw [hset]
  exact ⟨this.1, fun c hc' => le_trans (hmax hc') this.2⟩
theorem le_amax {A : Set ℝ} {f : ℝ → ℝ} (hA : IsCompact A) {a : ℝ} (ha : a ∈ A)
    (hmax : ∀ c ∈ A, f c ≤ f a) : a ≤ amax A f :=
  le_csSup (hA.bddAbove.mono (fun _ h => h.1)) ⟨ha, hmax⟩
theorem le_amax_iff {A : Set ℝ} {f : ℝ → ℝ} (hA : IsCompact A) (hne : A.Nonempty)
    (hf : ContinuousOn f A) (c : ℝ) {tA tc : Set ℝ} (htA : tA ⊆ A) (htA' : A ⊆ closure tA)
    (htc : tc ⊆ A ∩ Ici c) (htc' : A ∩ Ici c ⊆ closure tc) :
    c ≤ amax A f ↔ ∀ n : ℕ, ∃ a ∈ tc, ∀ c' ∈ tA, f c' ≤ f a + 1 / ((n : ℝ) + 1) := by
  obtain ⟨hmem, hmx⟩ := amax_spec hA hne hf
  constructor
  · intro hc n
    have hεpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hin : amax A f ∈ closure tc := htc' ⟨hmem, hc⟩
    have hcont : ContinuousWithinAt f tc (amax A f) :=
      (hf (amax A f) hmem).mono (fun x hx => (htc hx).1)
    have h1 := hcont.mem_closure_image hin
    rw [Metric.mem_closure_iff] at h1
    obtain ⟨y, ⟨a, ha, rfl⟩, hd⟩ := h1 _ hεpos
    refine ⟨a, ha, fun c' hc' => ?_⟩
    have := hmx c' (htA hc')
    rw [Real.dist_eq] at hd
    have := (abs_lt.mp hd).2
    linarith
  · intro H
    have hK : IsCompact (A ∩ Ici c) := hA.inter_right isClosed_Ici
    obtain ⟨a1, ha1, -⟩ := H 0
    obtain ⟨a₀, ha₀, hmax⟩ := hK.exists_isMaxOn ⟨a1, htc ha1⟩ (hf.mono inter_subset_left)
    have hle : ∀ c' ∈ tA, f c' ≤ f a₀ := by
      intro c' hc'
      refine le_of_forall_pos_lt_add (fun ε hε => ?_)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨a, ha, hfa⟩ := H n
      have := hmax (htc ha)
      have := hfa c' hc'
      simp only [mem_ofPred_eq] at *
      linarith
    have hall : ∀ c' ∈ A, f c' ≤ f a₀ := by
      intro c' hc'
      have hcont : ContinuousWithinAt f tA c' := (hf c' hc').mono htA
      have h1 := hcont.mem_closure_image (htA' hc')
      have h2 : f '' tA ⊆ Iic (f a₀) := by
        rintro _ ⟨y, hy, rfl⟩; exact hle y hy
      exact (isClosed_Iic.closure_subset_iff.mpr h2) h1
    exact le_trans ha₀.2 (le_amax hA ha₀.1 hall)
theorem ae_mem {Θ : Set ℝ} {q0 : Measure ℝ} (hq0 : q0 Θᶜ = 0) : ∀ᵐ θ ∂q0, θ ∈ Θ := by
  rw [ae_iff]; exact hq0
section dens
variable {X : Type*} [MeasurableSpace X]
theorem hmx {h : ℝ → X → ℝ≥0∞} (hh : Measurable (fun z : ℝ × X => h z.1 z.2)) (x : X) :
    Measurable (fun θ => h θ x) :=
  hh.comp (measurable_id.prodMk measurable_const)
theorem hmθ {h : ℝ → X → ℝ≥0∞} (hh : Measurable (fun z : ℝ × X => h z.1 z.2)) (θ : ℝ) :
    Measurable (h θ) :=
  hh.comp (measurable_const.prodMk measurable_id)
theorem lint_h {Θ : Set ℝ} (H : ℝ → Measure X) (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (H θ))
    (ν : Measure X) (h : ℝ → X → ℝ≥0∞) (hdens : ∀ θ ∈ Θ, H θ = ν.withDensity (h θ))
    {θ : ℝ} (hθ : θ ∈ Θ) : ∫⁻ x, h θ x ∂ν = 1 := by
  have := (hprob θ hθ).measure_univ
  rw [hdens θ hθ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  exact this
def m (q0 : Measure ℝ) (h : ℝ → X → ℝ≥0∞) (x : X) : ℝ≥0∞ := ∫⁻ θ, h θ x ∂q0
theorem m_meas (q0 : Measure ℝ) [IsProbabilityMeasure q0] {h : ℝ → X → ℝ≥0∞}
    (hh : Measurable (fun z : ℝ × X => h z.1 z.2)) : Measurable (m q0 h) :=
  hh.lintegral_prod_left'
theorem lint_prod {Θ : Set ℝ} (q0 : Measure ℝ) [IsProbabilityMeasure q0] (hq0 : q0 Θᶜ = 0)
    (H : ℝ → Measure X) (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (H θ))
    (ν : Measure X) [SigmaFinite ν] (h : ℝ → X → ℝ≥0∞)
    (hh : Measurable (fun z : ℝ × X => h z.1 z.2))
    (hdens : ∀ θ ∈ Θ, H θ = ν.withDensity (h θ)) :
    ∫⁻ z, h z.1 z.2 ∂(q0.prod ν) = 1 := by
  rw [lintegral_prod _ hh.aemeasurable]
  have : ∀ᵐ θ ∂q0, ∫⁻ x, h θ x ∂ν = 1 := by
    filter_upwards [ae_mem hq0] with θ hθ using lint_h H hprob ν h hdens hθ
  rw [lintegral_congr_ae this]; simp
theorem lint_m {Θ : Set ℝ} (q0 : Measure ℝ) [IsProbabilityMeasure q0] (hq0 : q0 Θᶜ = 0)
    (H : ℝ → Measure X) (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (H θ))
    (ν : Measure X) [SigmaFinite ν] (h : ℝ → X → ℝ≥0∞)
    (hh : Measurable (fun z : ℝ × X => h z.1 z.2))
    (hdens : ∀ θ ∈ Θ, H θ = ν.withDensity (h θ)) :
    ∫⁻ x, m q0 h x ∂ν = 1 := by
  unfold m
  rw [← lintegral_lintegral_swap hh.aemeasurable, ← lintegral_prod _ hh.aemeasurable]
  exact lint_prod q0 hq0 H hprob ν h hh hdens
def V {Θ : Set ℝ} (D : MonotoneDP Θ) (q0 : Measure ℝ) (h : ℝ → X → ℝ≥0∞) (x : X) (a : ℝ) : ℝ :=
  ∫ θ, ub D a θ * (h θ x).toReal ∂q0
theorem V_meas {Θ : Set ℝ} (hΘ : IsCompact Θ) (D : MonotoneDP Θ) (q0 : Measure ℝ)
    [IsProbabilityMeasure q0] {h : ℝ → X → ℝ≥0∞}
    (hh : Measurable (fun z : ℝ × X => h z.1 z.2)) (a : ℝ) :
    Measurable (fun x => V D q0 h x a) := by
  have hf : Measurable (Function.uncurry (fun (θ : ℝ) (x : X) => ub D a θ * (h θ x).toReal)) :=
    ((ub_measurable hΘ D).comp (measurable_const.prodMk measurable_fst)).mul
      hh.ennreal_toReal
  exact (hf.stronglyMeasurable.integral_prod_left (μ := q0)).measurable
omit [MeasurableSpace X] in
theorem V_eq_u {Θ : Set ℝ} (D : MonotoneDP Θ) (q0 : Measure ℝ) (hq0 : q0 Θᶜ = 0)
    (h : ℝ → X → ℝ≥0∞) (x : X) {a : ℝ} (ha : a ∈ D.A) :
    V D q0 h x a = ∫ θ, D.u a θ * (h θ x).toReal ∂q0 := by
  unfold V
  refine integral_congr_ae ?_
  filter_upwards [ae_mem hq0] with θ hθ
  rw [ub_eq D ha hθ]
theorem V_zero {Θ : Set ℝ} (D : MonotoneDP Θ) (q0 : Measure ℝ) {h : ℝ → X → ℝ≥0∞}
    (hh : Measurable (fun z : ℝ × X => h z.1 z.2)) {x : X} (hx : m q0 h x = 0) (a : ℝ) :
    V D q0 h x a = 0 := by
  unfold m at hx
  rw [lintegral_eq_zero_iff (hmx hh x)] at hx
  unfold V
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hx] with θ hθ
  simp only [Pi.zero_apply] at hθ
  simp [hθ]
theorem V_cont {Θ : Set ℝ} (hΘ : IsCompact Θ) (D : MonotoneDP Θ) (q0 : Measure ℝ)
    [IsProbabilityMeasure q0] (hq0 : q0 Θᶜ = 0) {h : ℝ → X → ℝ≥0∞}
    (hh : Measurable (fun z : ℝ × X => h z.1 z.2)) {x : X} (hx : m q0 h x ≠ ∞) :
    ContinuousOn (fun a => V D q0 h x a) D.A := by
  obtain ⟨M, -, hM⟩ := ub_bound hΘ D
  have hint : Integrable (fun θ => (h θ x).toReal) q0 :=
    integrable_toReal_of_lintegral_ne_top (hmx hh x).aemeasurable hx
  refine continuousOn_of_dominated (bound := fun θ => M * (h θ x).toReal) ?_ ?_
    (hint.const_mul M) ?_
  · intro a _
    exact (((ub_measurable hΘ D).comp (measurable_const.prodMk measurable_id)).mul
      (hmx hh x).ennreal_toReal).aestronglyMeasurable
  · intro a _
    refine Filter.Eventually.of_forall (fun θ => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_right (hM a θ) ENNReal.toReal_nonneg
  · filter_upwards [ae_mem hq0] with θ hθ
    exact (ub_cont D hθ).mul continuousOn_const
theorem payoff_eq {Θ : Set ℝ} (hΘ : IsCompact Θ) (q0 : Measure ℝ) [IsProbabilityMeasure q0]
    (hq0 : q0 Θᶜ = 0)
    (H : ℝ → Measure X) (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (H θ))
    (ν : Measure X) [SigmaFinite ν] (h : ℝ → X → ℝ≥0∞)
    (hh : Measurable (fun z : ℝ × X => h z.1 z.2))
    (hdens : ∀ θ ∈ Θ, H θ = ν.withDensity (h θ)) (D : MonotoneDP Θ)
    (σ : X → ℝ) (hσ : Measurable σ) (hσA : ∀ x, σ x ∈ D.A) :
    Integrable (fun x => V D q0 h x (σ x)) ν ∧ payoff D q0 H σ = ∫ x, V D q0 h x (σ x) ∂ν := by
  obtain ⟨M, -, hM⟩ := ub_bound hΘ D
  set F : ℝ → X → ℝ := fun θ x => ub D (σ x) θ * (h θ x).toReal with hF
  have hFm : Measurable (Function.uncurry F) :=
    ((ub_measurable hΘ D).comp ((hσ.comp measurable_snd).prodMk measurable_fst)).mul
      hh.ennreal_toReal
  have hg : Integrable (fun z : ℝ × X => (h z.1 z.2).toReal) (q0.prod ν) :=
    integrable_toReal_of_lintegral_ne_top hh.aemeasurable
      (by rw [lint_prod q0 hq0 H hprob ν h hh hdens]; exact ENNReal.one_ne_top)
  have hFi : Integrable (Function.uncurry F) (q0.prod ν) := by
    refine (hg.const_mul M).mono' hFm.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun z => ?_))
    simp only [Function.uncurry, hF]
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_right (hM _ _) ENNReal.toReal_nonneg
  refine ⟨hFi.integral_prod_right, ?_⟩
  have h1 : ∀ᵐ θ ∂q0, ∫ x, D.u (σ x) θ ∂(H θ) = ∫ x, F θ x ∂ν := by
    filter_upwards [ae_mem hq0] with θ hθ
    rw [hdens θ hθ, integral_withDensity_eq_integral_toReal_smul (hmθ hh θ)
      (ae_lt_top (hmθ hh θ) (by rw [lint_h H hprob ν h hdens hθ]; exact ENNReal.one_ne_top))]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    simp only [hF, smul_eq_mul, ub_eq D (hσA x) hθ, mul_comm]
  unfold payoff
  rw [integral_congr_ae h1, integral_integral_swap hFi]
  rfl
def Nset (q0 : Measure ℝ) (h : ℝ → X → ℝ≥0∞) : Set X := {x | m q0 h x = 0 ∨ m q0 h x = ∞}
open Classical in
def W {Θ : Set ℝ} (D : MonotoneDP Θ) (q0 : Measure ℝ) (h : ℝ → X → ℝ≥0∞) (x : X) (a : ℝ) : ℝ :=
  if x ∈ Nset q0 h then 0 else V D q0 h x a
theorem Nset_meas (q0 : Measure ℝ) [IsProbabilityMeasure q0] {h : ℝ → X → ℝ≥0∞}
    (hh : Measurable (fun z : ℝ × X => h z.1 z.2)) : MeasurableSet (Nset q0 h) := by
  have : Nset q0 h = m q0 h ⁻¹' {0, ∞} := by ext x; simp [Nset]
  rw [this]
  exact (m_meas q0 hh) ((measurableSet_singleton _).insert _)
omit [MeasurableSpace X] in
theorem W_eq {Θ : Set ℝ} (D : MonotoneDP Θ) (q0 : Measure ℝ) (h : ℝ → X → ℝ≥0∞) {x : X}
    (hx : x ∉ Nset q0 h) : W D q0 h x = V D q0 h x := by
  funext a; simp [W, hx]
theorem W_cont {Θ : Set ℝ} (hΘ : IsCompact Θ) (D : MonotoneDP Θ) (q0 : Measure ℝ)
    [IsProbabilityMeasure q0] (hq0 : q0 Θᶜ = 0) {h : ℝ → X → ℝ≥0∞}
    (hh : Measurable (fun z : ℝ × X => h z.1 z.2)) (x : X) :
    ContinuousOn (W D q0 h x) D.A := by
  by_cases hx : x ∈ Nset q0 h
  · have : W D q0 h x = fun _ => 0 := by funext a; simp [W, hx]
    rw [this]; exact continuousOn_const
  · rw [W_eq D q0 h hx]
    exact V_cont hΘ D q0 hq0 hh (fun h' => hx (Or.inr h'))
theorem W_meas {Θ : Set ℝ} (hΘ : IsCompact Θ) (D : MonotoneDP Θ) (q0 : Measure ℝ)
    [IsProbabilityMeasure q0] {h : ℝ → X → ℝ≥0∞}
    (hh : Measurable (fun z : ℝ × X => h z.1 z.2)) (a : ℝ) :
    Measurable (fun x => W D q0 h x a) := by
  classical
  unfold W
  exact Measurable.ite (Nset_meas q0 hh) measurable_const (V_meas hΘ D q0 hh a)
theorem sig_meas {Θ : Set ℝ} (hΘ : IsCompact Θ) (D : MonotoneDP Θ) (q0 : Measure ℝ)
    [IsProbabilityMeasure q0] (hq0 : q0 Θᶜ = 0) {h : ℝ → X → ℝ≥0∞}
    (hh : Measurable (fun z : ℝ × X => h z.1 z.2)) :
    Measurable (fun x => amax D.A (W D q0 h x)) := by
  refine measurable_of_Ici (fun c => ?_)
  obtain ⟨tA, htA, htAc, htA'⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace D.A).exists_countable_dense_subset
  obtain ⟨tc, htc, htcc, htc'⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace (D.A ∩ Ici c)).exists_countable_dense_subset
  have : (fun x => amax D.A (W D q0 h x)) ⁻¹' Ici c =
      ⋂ n : ℕ, ⋃ a ∈ tc, ⋂ c' ∈ tA,
        {x | W D q0 h x c' ≤ W D q0 h x a + 1 / ((n : ℝ) + 1)} := by
    ext x
    simp only [mem_preimage, mem_Ici, mem_iInter, mem_iUnion, mem_ofPred_eq, exists_prop]
    exact le_amax_iff (A_compact D) (A_nonempty D) (W_cont hΘ D q0 hq0 hh x) c htA htA' htc htc'
  rw [this]
  refine MeasurableSet.iInter (fun n => ?_)
  refine MeasurableSet.biUnion htcc (fun a _ => ?_)
  refine MeasurableSet.biInter htAc (fun c' _ => ?_)
  exact measurableSet_le (W_meas hΘ D q0 hh c') ((W_meas hΘ D q0 hh a).add_const _)
theorem m_ae_lt_top {Θ : Set ℝ} (q0 : Measure ℝ) [IsProbabilityMeasure q0] (hq0 : q0 Θᶜ = 0)
    (H : ℝ → Measure X) (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (H θ))
    (ν : Measure X) [SigmaFinite ν] (h : ℝ → X → ℝ≥0∞)
    (hh : Measurable (fun z : ℝ × X => h z.1 z.2))
    (hdens : ∀ θ ∈ Θ, H θ = ν.withDensity (h θ)) : ∀ᵐ x ∂ν, m q0 h x < ∞ :=
  ae_lt_top (m_meas q0 hh) (by rw [lint_m q0 hq0 H hprob ν h hh hdens]; exact ENNReal.one_ne_top)
theorem Nset_null {Θ : Set ℝ} (q0 : Measure ℝ) [IsProbabilityMeasure q0] (hq0 : q0 Θᶜ = 0)
    (H : ℝ → Measure X) (hH : Measurable H) (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (H θ))
    (ν : Measure X) [SigmaFinite ν] (h : ℝ → X → ℝ≥0∞)
    (hh : Measurable (fun z : ℝ × X => h z.1 z.2))
    (hdens : ∀ θ ∈ Θ, H θ = ν.withDensity (h θ)) : ∀ᵐ θ ∂q0, H θ (Nset q0 h) = 0 := by
  have hN := Nset_meas q0 hh
  have hmeas : Measurable (fun θ => H θ (Nset q0 h)) := (Measure.measurable_coe hN).comp hH
  have h1 : ∀ᵐ θ ∂q0, H θ (Nset q0 h) = ∫⁻ x, h θ x ∂(ν.restrict (Nset q0 h)) := by
    filter_upwards [ae_mem hq0] with θ hθ
    rw [hdens θ hθ, withDensity_apply _ hN]
  have h2 : ∫⁻ θ, H θ (Nset q0 h) ∂q0 = 0 := by
    rw [lintegral_congr_ae h1, lintegral_lintegral_swap hh.aemeasurable]
    change ∫⁻ x in Nset q0 h, m q0 h x ∂ν = 0
    rw [setLIntegral_congr_fun_ae (g := fun _ => 0) hN ?_]
    · simp
    filter_upwards [m_ae_lt_top q0 hq0 H hprob ν h hh hdens] with x hx hxN
    rcases hxN with h0 | hinf
    · exact h0
    · exact absurd hinf hx.ne
  have := (lintegral_eq_zero_iff hmeas).mp h2
  filter_upwards [this] with θ hθ
  exact hθ
end dens
end AEL.PL4
namespace AEL
open AuctionsExperiments
theorem bayes_density {X : Type*} [Lattice X] [MeasurableSpace X] {Θ : Set ℝ}
    (hΘ : IsCompact Θ) (q0 : Measure ℝ) [IsProbabilityMeasure q0] (hq0 : q0 Θᶜ = 0)
    (H : ℝ → Measure X) (hH : Measurable H) (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (H θ))
    (ν : Measure X) [SigmaFinite ν] (h : ℝ → X → ℝ≥0∞)
    (hh : Measurable (fun z : ℝ × X => h z.1 z.2))
    (hdens : ∀ θ ∈ Θ, H θ = ν.withDensity (h θ)) (haff : IsAffiliatedFamily Θ h)
    (D : MonotoneDP Θ) (σ : X → ℝ) (hσ : Measurable σ) (hσA : ∀ x, σ x ∈ D.A) :
    ∃ σ' : X → ℝ, Measurable σ' ∧ (∀ x, σ' x ∈ D.A) ∧
      ∃ N : Set X, MeasurableSet N ∧ (∀ᵐ θ ∂q0, H θ N = 0) ∧
        (∀ x z, z ≤ x → x ∉ N → z ∉ N → σ' z ≤ σ' x) ∧ payoff D q0 H σ ≤ payoff D q0 H σ' := by
  have hA := PL4.A_compact D
  have hAne := PL4.A_nonempty D
  have hspec := fun x => PL4.amax_spec hA hAne (PL4.W_cont hΘ D q0 hq0 hh x)
  refine ⟨fun x => PL4.amax D.A (PL4.W D q0 h x), PL4.sig_meas hΘ D q0 hq0 hh,
    fun x => (hspec x).1, PL4.Nset q0 h, PL4.Nset_meas q0 hh,
    PL4.Nset_null q0 hq0 H hH hprob ν h hh hdens, ?_, ?_⟩
  · intro x z hzx hx hz
    by_contra hlt
    rw [not_le] at hlt
    have hWx := PL4.W_eq D q0 h hx
    have hWz := PL4.W_eq D q0 h hz
    have hx' : PL4.m q0 h x ≠ ∞ := fun h' => hx (Or.inr h')
    have hz' : PL4.m q0 h z ≠ ∞ := fun h' => hz (Or.inr h')
    have hz0 : PL4.m q0 h z ≠ 0 := fun h' => hz (Or.inl h')
    set a := PL4.amax D.A (PL4.W D q0 h z) with ha_def
    set b := PL4.amax D.A (PL4.W D q0 h x) with hb_def
    have ha : a ∈ D.A := (hspec z).1
    have hb : b ∈ D.A := (hspec x).1
    have hMLR : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ' < θ →
        (fun θ => h θ x) θ' * (fun θ => h θ z) θ ≤ (fun θ => h θ x) θ * (fun θ => h θ z) θ' := by
      intro θ hθ θ' hθ' hlt'
      have := haff θ hθ θ' hθ' hlt' z x
      rw [inf_eq_left.mpr hzx, sup_eq_right.mpr hzx] at this
      simp only
      calc h θ' x * h θ z = h θ z * h θ' x := mul_comm _ _
        _ ≤ h θ' z * h θ x := this
        _ = h θ x * h θ' z := mul_comm _ _
    have hopt : ∀ c ∈ D.A, b ≤ c → c ≤ a →
        ∫ θ, D.u c θ * ((fun θ => h θ z) θ).toReal ∂q0 ≤
          ∫ θ, D.u a θ * ((fun θ => h θ z) θ).toReal ∂q0 := by
      intro c hc _ _
      simp only
      rw [← PL4.V_eq_u D q0 hq0 h z hc, ← PL4.V_eq_u D q0 hq0 h z ha, ← hWz]
      exact (hspec z).2 c hc
    have key := argmax_shift hΘ q0 hq0 D (fun θ => h θ x) (fun θ => h θ z) (PL4.hmx hh x)
      (PL4.hmx hh z) hx' hz' hMLR hz0 ha hb hlt hopt
    rw [← PL4.V_eq_u D q0 hq0 h x hb, ← PL4.V_eq_u D q0 hq0 h x ha, ← hWx] at key
    have hle : a ≤ b := by
      refine PL4.le_amax hA ha (fun c hc => le_trans ?_ key)
      exact (hspec x).2 c hc
    exact absurd hlt (not_lt.mpr hle)
  · obtain ⟨hi1, he1⟩ := PL4.payoff_eq hΘ q0 hq0 H hprob ν h hh hdens D σ hσ hσA
    obtain ⟨hi2, he2⟩ := PL4.payoff_eq hΘ q0 hq0 H hprob ν h hh hdens D _
      (PL4.sig_meas hΘ D q0 hq0 hh) (fun x => (hspec x).1)
    rw [he1, he2]
    refine integral_mono_ae hi1 hi2 ?_
    filter_upwards [PL4.m_ae_lt_top q0 hq0 H hprob ν h hh hdens] with x hxt
    by_cases hx : x ∈ PL4.Nset q0 h
    · have h0 : PL4.m q0 h x = 0 := by
        rcases hx with h0 | hinf
        · exact h0
        · exact absurd hinf hxt.ne
      simp only [PL4.V_zero D q0 hh h0, le_refl]
    · have := (hspec x).2 (σ x) (hσA x)
      rw [PL4.W_eq D q0 h hx] at this ⊢
      exact this
end AEL
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace AEL.PL5
open AuctionsExperiments
def binN (g : Finset ℝ) (t : ℝ) : ℕ := (g.filter (· < t)).card
lemma binN_lt (g : Finset ℝ) (t : ℝ) : binN g t < g.card + 1 :=
  Nat.lt_succ_of_le (Finset.card_filter_le _ _)
def bin (g : Finset ℝ) (t : ℝ) : Fin (g.card + 1) := ⟨binN g t, binN_lt g t⟩
def binv {n : ℕ} (g : Finset ℝ) (x : Fin n → ℝ) : Fin n → Fin (g.card + 1) :=
  fun i => bin g (x i)
lemma bin_mono (g : Finset ℝ) : Monotone (bin g) := by
  intro s t hst
  show binN g s ≤ binN g t
  exact Finset.card_le_card (fun r hr => by
    simp only [Finset.mem_filter] at hr ⊢; exact ⟨hr.1, hr.2.trans_le hst⟩)
lemma binv_mono {n : ℕ} (g : Finset ℝ) : Monotone (binv (n := n) g) :=
  fun _ _ h i => bin_mono g (h i)
lemma filter_eq_of_bin_eq (g : Finset ℝ) {s t : ℝ} (h : bin g s = bin g t) :
    g.filter (· < s) = g.filter (· < t) := by
  have hc : (g.filter (· < s)).card = (g.filter (· < t)).card := congrArg Fin.val h
  rcases le_total s t with hst | hst
  · exact Finset.eq_of_subset_of_card_le (fun r hr => by
      simp only [Finset.mem_filter] at hr ⊢; exact ⟨hr.1, hr.2.trans_le hst⟩) hc.ge
  · exact (Finset.eq_of_subset_of_card_le (fun r hr => by
      simp only [Finset.mem_filter] at hr ⊢; exact ⟨hr.1, hr.2.trans_le hst⟩) hc.le).symm
lemma bin_eq_iff (g : Finset ℝ) (s t : ℝ) : bin g s = bin g t ↔ ∀ r ∈ g, (s ≤ r ↔ t ≤ r) := by
  constructor
  · intro h r hr
    have := congrArg (r ∈ ·) (filter_eq_of_bin_eq g h)
    simp only [Finset.mem_filter, hr, true_and, eq_iff_iff] at this
    rw [← not_lt, ← not_lt, this]
  · intro h
    apply Fin.ext
    show binN g s = binN g t
    unfold binN
    congr 1
    apply Finset.filter_congr
    intro r hr
    rw [← not_le, ← not_le, h r hr]
lemma binv_eq_iff {n : ℕ} (g : Finset ℝ) (x y : Fin n → ℝ) :
    binv g x = binv g y ↔ ∀ i, ∀ r ∈ g, (x i ≤ r ↔ y i ≤ r) := by
  rw [funext_iff]
  exact forall_congr' fun i => bin_eq_iff g (x i) (y i)
lemma measurableSet_bin_preimage (g : Finset ℝ) (l : Fin (g.card + 1)) :
    MeasurableSet (bin g ⁻¹' {l}) := by
  apply Set.OrdConnected.measurableSet
  refine ⟨fun a ha b hb t ht => ?_⟩
  simp only [mem_preimage, mem_singleton_iff] at ha hb ⊢
  exact le_antisymm (hb ▸ bin_mono g ht.2) (ha ▸ bin_mono g ht.1)
lemma measurable_bin (g : Finset ℝ) : Measurable (bin g) :=
  measurable_to_countable' fun l => measurableSet_bin_preimage g l
lemma measurable_binv {n : ℕ} (g : Finset ℝ) : Measurable (binv (n := n) g) :=
  measurable_pi_lambda _ fun i => (measurable_bin g).comp (measurable_pi_apply i)
lemma binv_preimage {n : ℕ} (g : Finset ℝ) (k : Fin n → Fin (g.card + 1)) :
    binv g ⁻¹' {k} = univ.pi (fun i => bin g ⁻¹' {k i}) := by
  ext x; simp [binv, funext_iff]
lemma bin_le_of_mem {g : Finset ℝ} {l l' : Fin (g.card + 1)} (hl : l' < l) :
    ∀ x ∈ bin g ⁻¹' {l'}, ∀ y ∈ bin g ⁻¹' {l}, x ≤ y := by
  intro x hx y hy
  simp only [mem_preimage, mem_singleton_iff] at hx hy
  by_contra h
  have := bin_mono g (le_of_lt (not_le.mp h))
  rw [hx, hy] at this
  exact absurd hl (not_lt.mpr this)
def Sat {n : ℕ} (g : Finset ℝ) (s : Set (Fin n → ℝ)) : Prop :=
  ∀ x y : Fin n → ℝ, (∀ i, ∀ t ∈ g, (x i ≤ t ↔ y i ≤ t)) → (x ∈ s ↔ y ∈ s)
def gridSets (n : ℕ) : Set (Set (Fin n → ℝ)) := {s | ∃ g : Finset ℝ, Sat g s}
lemma Sat.mono {n : ℕ} {g g' : Finset ℝ} (hg : g ⊆ g') {s : Set (Fin n → ℝ)} (h : Sat g s) :
    Sat g' s :=
  fun x y hxy => h x y (fun i t ht => hxy i t (hg ht))
lemma isSetRing_gridSets (n : ℕ) : IsSetRing (gridSets n) where
  empty_mem := ⟨∅, fun _ _ _ => Iff.rfl⟩
  union_mem := by
    rintro s t ⟨g₁, h₁⟩ ⟨g₂, h₂⟩
    refine ⟨g₁ ∪ g₂, fun x y hxy => ?_⟩
    have a := (h₁.mono Finset.subset_union_left) x y hxy
    have b := (h₂.mono Finset.subset_union_right) x y hxy
    simp only [mem_union, a, b]
  sdiff_mem := by
    rintro s t ⟨g₁, h₁⟩ ⟨g₂, h₂⟩
    refine ⟨g₁ ∪ g₂, fun x y hxy => ?_⟩
    have a := (h₁.mono Finset.subset_union_left) x y hxy
    have b := (h₂.mono Finset.subset_union_right) x y hxy
    simp only [Set.mem_sdiff, a, b]
lemma Sat.eq_preimage {n : ℕ} {g : Finset ℝ} {s : Set (Fin n → ℝ)} (h : Sat g s) :
    s = binv g ⁻¹' (binv g '' s) := by
  ext x
  refine ⟨fun hx => ⟨x, hx, rfl⟩, ?_⟩
  rintro ⟨y, hy, hxy⟩
  exact (h y x ((binv_eq_iff g y x).mp hxy)).mp hy
lemma Sat.measurableSet {n : ℕ} {g : Finset ℝ} {s : Set (Fin n → ℝ)} (h : Sat g s) :
    MeasurableSet s := by
  rw [h.eq_preimage]
  exact measurable_binv g (Set.toFinite _).measurableSet
lemma pi_eq_generateFrom_gridSets (n : ℕ) :
    (MeasurableSpace.pi : MeasurableSpace (Fin n → ℝ)) =
      MeasurableSpace.generateFrom (gridSets n) := by
  apply le_antisymm
  · refine iSup_le fun i => ?_
    show MeasurableSpace.comap _ (borel ℝ) ≤ _
    rw [borel_eq_generateFrom_Iic, MeasurableSpace.comap_generateFrom]
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨{t}, fun x y hxy => ?_⟩
    simpa using hxy i t (Finset.mem_singleton_self t)
  · exact MeasurableSpace.generateFrom_le fun s ⟨g, hg⟩ => hg.measurableSet
lemma exists_grid_approx {n : ℕ} (ν : Measure (Fin n → ℝ)) [IsFiniteMeasure ν]
    {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ t : Set (Fin n → ℝ), (∃ g : Finset ℝ, Sat g t) ∧ ν (symmDiff t s) < η :=
  exists_measure_symmDiff_lt_of_generateFrom_isSetRing (isSetRing_gridSets n)
    ⟨{univ}, countable_singleton _, by
      simp only [singleton_subset_iff]; exact ⟨∅, fun _ _ _ => Iff.rfl⟩, by simp⟩
    (pi_eq_generateFrom_gridSets n) hs hη
lemma upperClosure_pi_image {n : ℕ} (T : ℝ → ℝ) (J : Fin n → Set ℝ) :
    (upperClosure ((fun y : Fin n → ℝ => fun i => T (y i)) '' univ.pi J) : Set (Fin n → ℝ)) =
      univ.pi (fun i => (upperClosure (T '' J i) : Set ℝ)) := by
  ext z
  simp only [SetLike.mem_coe, mem_upperClosure, mem_image, mem_univ_pi]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, hyz⟩ i
    exact ⟨T (y i), ⟨y i, hy i, rfl⟩, hyz i⟩
  · intro h
    choose b hb hbz using h
    choose y hy hyb using hb
    exact ⟨fun i => T (y i), ⟨y, hy, rfl⟩, fun i => by simpa only [hyb i] using hbz i⟩
lemma upperClosure_grid_measurable_aux (n : ℕ) (T : ℝ → ℝ)
    (σ : (Fin n → ℝ) → ℝ) (hgrid : AEL.GridRule n σ) (a : ℝ) :
    MeasurableSet (upperClosure ((fun y : Fin n → ℝ => fun i => T (y i)) '' {x | a ≤ σ x}) :
      Set (Fin n → ℝ)) := by
  obtain ⟨g, hg⟩ := hgrid
  have hcell : ∀ x y, binv g x = binv g y → σ x = σ y :=
    fun x y h => hg x y ((binv_eq_iff g x y).mp h)
  have hdecomp : {x | a ≤ σ x} =
      ⋃ k : Fin n → Fin (g.card + 1), {x | binv g x = k ∧ a ≤ σ x} := by
    ext x; simp
  rw [hdecomp, image_iUnion, upperClosure_iUnion, UpperSet.coe_iInf]
  refine MeasurableSet.iUnion fun k => ?_
  by_cases hk : ∃ x, binv g x = k ∧ a ≤ σ x
  · obtain ⟨x0, hx0, hax0⟩ := hk
    have : {x | binv g x = k ∧ a ≤ σ x} = univ.pi (fun i => bin g ⁻¹' {k i}) := by
      rw [← binv_preimage]
      ext x
      simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, and_iff_left_iff_imp]
      intro hx
      rw [hcell x x0 (hx.trans hx0.symm)]
      exact hax0
    rw [this, upperClosure_pi_image]
    exact MeasurableSet.univ_pi fun i => (upperClosure _).upper.ordConnected.measurableSet
  · have : {x | binv g x = k ∧ a ≤ σ x} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      intro h1
      by_contra h2
      exact hk ⟨x, h1, not_lt.mp h2⟩
    rw [this]
    simp
section Payoff
variable {Θ : Set ℝ} (hΘ : IsCompact Θ) (q0 : Measure ℝ) [IsProbabilityMeasure q0]
  (hq0 : q0 Θᶜ = 0) (G : ℝ → Measure ℝ) (hG : Measurable G)
  (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (G θ)) (D : MonotoneDP Θ)
omit [IsProbabilityMeasure q0] in
include hq0 in
lemma ae_mem : ∀ᵐ θ ∂q0, θ ∈ Θ := ae_iff.mpr hq0
include hprob in
lemma isProb_iidBids (n : ℕ) {θ : ℝ} (hθ : θ ∈ Θ) : IsProbabilityMeasure (iidBids n G θ) := by
  have := hprob θ hθ
  unfold iidBids
  infer_instance
lemma contA {θ : ℝ} (hθ : θ ∈ Θ) : ContinuousOn (fun a => D.u a θ) D.A :=
  ContinuousOn.comp (g := fun z : ℝ × ℝ => D.u z.1 z.2) (f := fun a : ℝ => (a, θ))
    D.u_continuousOn (by fun_prop) (fun _ ha => ⟨ha, hθ⟩)
lemma contΘ {a : ℝ} (ha : a ∈ D.A) : ContinuousOn (fun θ => D.u a θ) Θ :=
  ContinuousOn.comp (g := fun z : ℝ × ℝ => D.u z.1 z.2) (f := fun θ : ℝ => (a, θ))
    D.u_continuousOn (by fun_prop) (fun _ hθ => ⟨ha, hθ⟩)
lemma measurable_u_comp {θ : ℝ} (hθ : θ ∈ Θ) {X : Type*} [MeasurableSpace X] (σ : X → ℝ)
    (hσ : Measurable σ) (hσA : ∀ x, σ x ∈ D.A) : Measurable (fun x => D.u (σ x) θ) := by
  have : (fun x => D.u (σ x) θ) =
      D.A.domRestrict (fun a => D.u a θ) ∘ (fun x => (⟨σ x, hσA x⟩ : D.A)) := rfl
  rw [this]
  exact (contA D hθ).domRestrict.measurable.comp (hσ.subtype_mk)
lemma exists_bound' (hΘ : IsCompact Θ) (D : MonotoneDP Θ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a ∈ D.A, ∀ θ ∈ Θ, |D.u a θ| ≤ M := by
  obtain ⟨M, hM⟩ := exists_bound hΘ D
  exact ⟨max M 0, le_max_right _ _, fun a ha θ hθ => (hM a ha θ hθ).trans (le_max_left _ _)⟩
include hΘ hq0 hG hprob in
lemma integrable_inner (n : ℕ) (σ : (Fin n → ℝ) → ℝ) (hσ : Measurable σ)
    (hσA : ∀ x, σ x ∈ D.A) :
    Integrable (fun θ => ∫ x, D.u (σ x) θ ∂(iidBids n G θ)) q0 := by
  obtain ⟨M, -, hM⟩ := exists_bound' hΘ D
  refine Integrable.of_bound (payoff_integrand_aesm hΘ q0 hq0 D _
    (iidBids_measurable_on n hΘ.measurableSet G hG hprob) (fun θ hθ => isProb_iidBids G hprob n hθ)
    σ hσ hσA) M ?_
  filter_upwards [ae_mem q0 hq0] with θ hθ
  have := isProb_iidBids G hprob n hθ
  have := norm_integral_le_of_norm_le_const (μ := iidBids n G θ)
    (f := fun x => D.u (σ x) θ) (C := M)
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hM _ (hσA x) θ hθ)
  simpa using this
include hΘ hq0 hG hprob in
lemma payoff_le_add (n : ℕ) (σ₁ σ₂ : (Fin n → ℝ) → ℝ) (hσ₁ : Measurable σ₁)
    (hσ₁A : ∀ x, σ₁ x ∈ D.A) (hσ₂ : Measurable σ₂) (hσ₂A : ∀ x, σ₂ x ∈ D.A)
    (c : ℝ → ℝ) (hc : Integrable c q0)
    (h : ∀ θ ∈ Θ, ∫ x, D.u (σ₁ x) θ ∂(iidBids n G θ) ≤
      ∫ x, D.u (σ₂ x) θ ∂(iidBids n G θ) + c θ) :
    payoff D q0 (iidBids n G) σ₁ ≤ payoff D q0 (iidBids n G) σ₂ + ∫ θ, c θ ∂q0 := by
  unfold payoff
  rw [← integral_add (integrable_inner hΘ q0 hq0 G hG hprob D n σ₂ hσ₂ hσ₂A) hc]
  refine integral_mono_ae (integrable_inner hΘ q0 hq0 G hG hprob D n σ₁ hσ₁ hσ₁A)
    ((integrable_inner hΘ q0 hq0 G hG hprob D n σ₂ hσ₂ hσ₂A).add hc) ?_
  filter_upwards [ae_mem q0 hq0] with θ hθ using h θ hθ
def W {n : ℕ} (G : ℝ → Measure ℝ) (g : Finset ℝ) (θ : ℝ) (k : Fin n → Fin (g.card + 1)) : ℝ≥0∞ :=
  ∏ i, G θ (bin g ⁻¹' {k i})
include hG in
lemma measurable_W {n : ℕ} (g : Finset ℝ) (k : Fin n → Fin (g.card + 1)) :
    Measurable (fun θ => W G g θ k) :=
  Finset.measurable_prod _ fun i _ =>
    (Measure.measurable_coe (measurableSet_bin_preimage g (k i))).comp hG
include hprob in
lemma W_le_one {n : ℕ} (g : Finset ℝ) (k : Fin n → Fin (g.card + 1)) {θ : ℝ} (hθ : θ ∈ Θ) :
    W G g θ k ≤ 1 := by
  have := hprob θ hθ
  exact Finset.prod_le_one' fun i _ => prob_le_one
include hprob in
lemma iidBids_cell {n : ℕ} (g : Finset ℝ) (k : Fin n → Fin (g.card + 1)) {θ : ℝ} (hθ : θ ∈ Θ) :
    iidBids n G θ (binv g ⁻¹' {k}) = W G g θ k := by
  rw [binv_preimage]
  have := hprob θ hθ
  exact Measure.pi_pi _ _
include hprob in
lemma inner_grid {n : ℕ} (g : Finset ℝ) (τ : (Fin n → Fin (g.card + 1)) → ℝ) {θ : ℝ}
    (hθ : θ ∈ Θ) :
    ∫ x, D.u (τ (binv g x)) θ ∂(iidBids n G θ) =
      ∑ k, D.u (τ k) θ * (W G g θ k).toReal := by
  have := isProb_iidBids G hprob n hθ
  have hmap := integral_map (μ := iidBids n G θ) (φ := binv g) (f := fun k => D.u (τ k) θ)
    (measurable_binv g).aemeasurable (measurable_of_countable _).aestronglyMeasurable
  rw [← hmap, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul, mul_comm, Measure.real, Measure.map_apply (measurable_binv g)
    (measurableSet_singleton k), iidBids_cell G hprob g k hθ]
def V {n : ℕ} (q0 : Measure ℝ) (D : MonotoneDP Θ) (G : ℝ → Measure ℝ) (g : Finset ℝ)
    (k : Fin n → Fin (g.card + 1)) (a : ℝ) : ℝ :=
  ∫ θ, D.u a θ * (W G g θ k).toReal ∂q0
include hΘ hq0 hG hprob in
lemma integrable_V {n : ℕ} (g : Finset ℝ) (k : Fin n → Fin (g.card + 1)) {a : ℝ}
    (ha : a ∈ D.A) : Integrable (fun θ => D.u a θ * (W G g θ k).toReal) q0 := by
  obtain ⟨M, -, hM⟩ := exists_bound' hΘ D
  have hrest : q0.restrict Θ = q0 := Measure.restrict_eq_self_of_ae_mem (ae_mem q0 hq0)
  have h1 : AEStronglyMeasurable (fun θ => D.u a θ) q0 := by
    rw [← hrest]; exact (contΘ D ha).aestronglyMeasurable hΘ.measurableSet
  refine Integrable.of_bound (h1.mul (measurable_W G hG g k).ennreal_toReal.aestronglyMeasurable)
    M ?_
  filter_upwards [ae_mem q0 hq0] with θ hθ
  rw [Real.norm_eq_abs, abs_mul, ENNReal.abs_toReal]
  have h2 : (W G g θ k).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using W_le_one G hprob g k hθ)
  calc |D.u a θ| * (W G g θ k).toReal ≤ M * 1 :=
        mul_le_mul (hM a ha θ hθ) h2 ENNReal.toReal_nonneg ((abs_nonneg _).trans (hM a ha θ hθ))
    _ = M := mul_one M
include hΘ hq0 hG hprob in
lemma payoff_grid {n : ℕ} (g : Finset ℝ) (τ : (Fin n → Fin (g.card + 1)) → ℝ)
    (hτ : ∀ k, τ k ∈ D.A) :
    payoff D q0 (iidBids n G) (fun x => τ (binv g x)) = ∑ k, V q0 D G g k (τ k) := by
  unfold payoff V
  rw [integral_congr_ae (g := fun θ => ∑ k, D.u (τ k) θ * (W G g θ k).toReal)]
  · exact integral_finsetSum _ fun k _ => integrable_V hΘ q0 hq0 G hG hprob D g k (hτ k)
  · filter_upwards [ae_mem q0 hq0] with θ hθ using inner_grid G hprob D g τ hθ
include hΘ hq0 hG hprob in
lemma V_continuousOn {n : ℕ} (g : Finset ℝ) (k : Fin n → Fin (g.card + 1)) :
    ContinuousOn (V q0 D G g k) D.A := by
  obtain ⟨M, -, hM⟩ := exists_bound' hΘ D
  refine continuousOn_of_dominated (bound := fun _ => M)
    (fun a ha => (integrable_V hΘ q0 hq0 G hG hprob D g k ha).aestronglyMeasurable)
    (fun a ha => ?_) (integrable_const M) ?_
  · filter_upwards [ae_mem q0 hq0] with θ hθ
    rw [Real.norm_eq_abs, abs_mul, ENNReal.abs_toReal]
    have h2 : (W G g θ k).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using W_le_one G hprob g k hθ)
    calc |D.u a θ| * (W G g θ k).toReal ≤ M * 1 :=
          mul_le_mul (hM a ha θ hθ) h2 ENNReal.toReal_nonneg ((abs_nonneg _).trans (hM a ha θ hθ))
      _ = M := mul_one M
  · filter_upwards [ae_mem q0 hq0] with θ hθ
    exact (contA D hθ).mul continuousOn_const
def mass {n : ℕ} (q0 : Measure ℝ) (G : ℝ → Measure ℝ) (g : Finset ℝ)
    (k : Fin n → Fin (g.card + 1)) : ℝ≥0∞ :=
  ∫⁻ θ, W G g θ k ∂q0
include hq0 hprob in
lemma mass_ne_top {n : ℕ} (g : Finset ℝ) (k : Fin n → Fin (g.card + 1)) :
    mass q0 G g k ≠ ∞ := by
  refine ne_top_of_le_ne_top (b := ∫⁻ _, 1 ∂q0) (by simp) ?_
  refine lintegral_mono_ae ?_
  filter_upwards [ae_mem q0 hq0] with θ hθ using W_le_one G hprob g k hθ
omit [IsProbabilityMeasure q0] in
include hG in
lemma V_eq_zero {n : ℕ} (g : Finset ℝ) (k : Fin n → Fin (g.card + 1))
    (hm : mass q0 G g k = 0) (a : ℝ) : V q0 D G g k a = 0 := by
  have h := (lintegral_eq_zero_iff (measurable_W G hG g k)).mp hm
  unfold V
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h] with θ hθ
  simp only [Pi.zero_apply] at hθ
  simp [hθ]
lemma W_MLR (hLR : FamilyMLRP Θ G) {n : ℕ} (g : Finset ℝ)
    {k k' : Fin n → Fin (g.card + 1)} (hk : k' ≤ k) {θ θ' : ℝ} (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ)
    (hlt : θ' < θ) : W G g θ' k * W G g θ k' ≤ W G g θ k * W G g θ' k' := by
  unfold W
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod' fun i _ => ?_
  rcases (hk i).eq_or_lt with h | h
  · rw [h, mul_comm]
  · exact (LRle_setwise (hLR θ hθ θ' hθ' hlt) (measurableSet_bin_preimage g (k' i))
      (measurableSet_bin_preimage g (k i)) (bin_le_of_mem h)).trans_eq (mul_comm _ _)
lemma isCompact_A (D : MonotoneDP Θ) : IsCompact D.A := by
  rcases D.A_cases with ⟨hf, -⟩ | ⟨a₀, a₁, -, h⟩
  · exact hf.isCompact
  · rw [h]; exact isCompact_Icc
lemma nonempty_A (D : MonotoneDP Θ) : D.A.Nonempty := by
  rcases D.A_cases with ⟨-, hne⟩ | ⟨a₀, a₁, h01, h⟩
  · exact hne
  · rw [h]; exact nonempty_Icc.mpr h01
include hΘ hq0 hG hprob in
lemma bayes_finite (hLR : FamilyMLRP Θ G) {n : ℕ} (g : Finset ℝ) :
    ∃ τ : (Fin n → Fin (g.card + 1)) → ℝ, (∀ k, τ k ∈ D.A) ∧ Monotone τ ∧
      ∀ k, ∀ a ∈ D.A, V q0 D G g k a ≤ V q0 D G g k (τ k) := by
  classical
  have hmax : ∀ k : Fin n → Fin (g.card + 1), ∃ a ∈ D.A, IsMaxOn (V q0 D G g k) D.A a :=
    fun k => (isCompact_A D).exists_isMaxOn (nonempty_A D)
      (V_continuousOn hΘ q0 hq0 G hG hprob D g k)
  choose τs hτsA hτsmax using hmax
  set a0 := sInf D.A with ha0
  have ha0A : a0 ∈ D.A := (isCompact_A D).sInf_mem (nonempty_A D)
  have ha0le : ∀ a ∈ D.A, a0 ≤ a := fun a ha => csInf_le (isCompact_A D).bddBelow ha
  let S : (Fin n → Fin (g.card + 1)) → Finset (Fin n → Fin (g.card + 1)) :=
    fun k => Finset.univ.filter (fun k'' => k'' ≤ k ∧ mass q0 G g k'' ≠ 0)
  let τ : (Fin n → Fin (g.card + 1)) → ℝ :=
    fun k => (insert a0 ((S k).image τs)).max' (Finset.insert_nonempty _ _)
  have hτmem : ∀ k, τ k = a0 ∨ ∃ k'' ∈ S k, τs k'' = τ k := by
    intro k
    have := Finset.max'_mem (insert a0 ((S k).image τs)) (Finset.insert_nonempty _ _)
    rcases Finset.mem_insert.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (Finset.mem_image.mp h)
  refine ⟨τ, fun k => ?_, fun k' k hk => ?_, fun k a ha => ?_⟩
  · rcases hτmem k with h | ⟨k'', -, h⟩
    · rw [h]; exact ha0A
    · rw [← h]; exact hτsA k''
  · refine Finset.max'_subset _ (Finset.insert_subset_insert _ (Finset.image_subset_image ?_))
    intro k'' hk''
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk'' ⊢
    exact ⟨hk''.1.trans hk, hk''.2⟩
  · by_cases hm : mass q0 G g k = 0
    · rw [V_eq_zero q0 G hG D g k hm, V_eq_zero q0 G hG D g k hm]
    have hkS : k ∈ S k := by simp [S, hm]
    have h1 : τs k ≤ τ k := Finset.le_max' _ _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hkS))
    have hopt_k := isMaxOn_iff.mp (hτsmax k) a ha
    rcases h1.eq_or_lt with heq | hlt
    · rw [← heq]; exact hopt_k
    rcases hτmem k with h | ⟨k'', hk'', h⟩
    · exact absurd (h ▸ hlt) (not_lt.mpr (ha0le _ (hτsA k)))
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk''
    have hshift := argmax_shift hΘ q0 hq0 D (fun θ => W G g θ k) (fun θ => W G g θ k'')
      (measurable_W G hG g k) (measurable_W G hG g k'') (mass_ne_top q0 hq0 G hprob g k)
      (mass_ne_top q0 hq0 G hprob g k'')
      (fun θ hθ θ' hθ' hlt' => W_MLR G hLR g hk''.1 hθ hθ' hlt') hk''.2
      (hτsA k'') (hτsA k) (h ▸ hlt) (fun c hc _ _ => isMaxOn_iff.mp (hτsmax k'') c hc)
    calc V q0 D G g k a ≤ V q0 D G g k (τs k) := hopt_k
      _ ≤ V q0 D G g k (τs k'') := hshift
      _ = V q0 D G g k (τ k) := by rw [h]
include hprob in
lemma integrable_u_comp (hΘ : IsCompact Θ) {n : ℕ} {θ : ℝ} (hθ : θ ∈ Θ)
    (σ : (Fin n → ℝ) → ℝ) (hσ : Measurable σ) (hσA : ∀ x, σ x ∈ D.A) :
    Integrable (fun x => D.u (σ x) θ) (iidBids n G θ) := by
  have := isProb_iidBids G hprob n hθ
  obtain ⟨M, -, hM⟩ := exists_bound' hΘ D
  exact Integrable.of_bound (measurable_u_comp D hθ σ hσ hσA).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM _ (hσA x) θ hθ)
lemma integral_le_of_pointwise {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (f₁ f₂ : X → ℝ) (hf₁ : Integrable f₁ P) (hf₂ : Integrable f₂ P)
    (B : Set X) (hB : MeasurableSet B) (e K : ℝ)
    (h : ∀ x, f₁ x ≤ f₂ x + e + K * B.indicator (fun _ => (1 : ℝ)) x) :
    ∫ x, f₁ x ∂P ≤ ∫ x, f₂ x ∂P + e + K * P.real B := by
  have hi : Integrable (fun x => K * B.indicator (fun _ => (1 : ℝ)) x) P :=
    ((integrable_const (1 : ℝ)).indicator hB).const_mul K
  have h2 : Integrable (fun x => f₂ x + e) P := hf₂.add (integrable_const e)
  calc ∫ x, f₁ x ∂P ≤ ∫ x, (f₂ x + e + K * B.indicator (fun _ => (1 : ℝ)) x) ∂P :=
        integral_mono hf₁ (h2.add hi) h
    _ = ∫ x, f₂ x ∂P + e + K * P.real B := by
        rw [integral_add h2 hi, integral_add hf₂ (integrable_const e),
          integral_const, integral_const_mul, integral_indicator_const _ hB]
        simp
include hΘ hq0 hG hprob in
lemma approx_step {n : ℕ} (σ : (Fin n → ℝ) → ℝ) (hσ : Measurable σ) (hσA : ∀ x, σ x ∈ D.A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : Finset ℝ) (σ₂ : (Fin n → ℝ) → ℝ), Measurable σ₂ ∧ (∀ x, σ₂ x ∈ D.A) ∧
      (∀ x y, binv g x = binv g y → σ₂ x = σ₂ y) ∧
      payoff D q0 (iidBids n G) σ ≤ payoff D q0 (iidBids n G) σ₂ + ε := by
  classical
  obtain ⟨M, hM0, hM⟩ := exists_bound' hΘ D
  obtain ⟨H', hH', hH'eq⟩ := iidBids_measurable_on n hΘ.measurableSet G hG hprob
  have hH'prob : ∀ θ ∈ Θ, IsProbabilityMeasure (H' θ) := fun θ hθ => by
    rw [hH'eq θ hθ]; exact isProb_iidBids G hprob n hθ
  set ν := q0.bind H' with hνdef
  have hν : ∀ s, MeasurableSet s → ν s = ∫⁻ θ, H' θ s ∂q0 :=
    fun s hs => Measure.bind_apply hs hH'.aemeasurable
  have hH'le : ∀ s, ∀ᵐ θ ∂q0, H' θ s ≤ 1 := fun s => by
    filter_upwards [ae_mem q0 hq0] with θ hθ
    have := hH'prob θ hθ
    exact prob_le_one
  have hνfin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [hν univ MeasurableSet.univ]
    refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => (1 : ℝ≥0∞)) (hH'le univ)) ?_
    simp
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.mp
    (((isCompact_A D).prod hΘ).uniformContinuousOn_of_continuous D.u_continuousOn) (ε / 3) hε3
  have hclose : ∀ a ∈ D.A, ∀ b ∈ D.A, dist a b < δ → ∀ θ ∈ Θ, D.u a θ ≤ D.u b θ + ε / 3 := by
    intro a ha b hb hab θ hθ
    have := hδu (a, θ) ⟨ha, hθ⟩ (b, θ) ⟨hb, hθ⟩ (by rw [Prod.dist_eq, dist_self]; exact max_lt hab hδ)
    rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).2]
  obtain ⟨t, htA, htfin, hcover⟩ := (isCompact_A D).finite_cover_balls hδ
  set net := htfin.toFinset with hnet
  have hnetA : ∀ c ∈ net, c ∈ D.A := fun c hc => htA (htfin.mem_toFinset.mp hc)
  set E : ℝ → Set (Fin n → ℝ) := fun c => σ ⁻¹' Metric.ball c δ with hE
  have hEm : ∀ c, MeasurableSet (E c) := fun c => hσ Metric.isOpen_ball.measurableSet
  set K : ℝ := (net.card : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  set η : ℝ := ε / 3 / ((2 * M + 1) * (K + 1)) with hη
  have hηpos : 0 < η := by positivity
  have happ : ∀ c, ∃ T : Set (Fin n → ℝ), (∃ g : Finset ℝ, Sat g T) ∧
      ν (symmDiff T (E c)) < ENNReal.ofReal η :=
    fun c => exists_grid_approx ν (hEm c) (ENNReal.ofReal_pos.mpr hηpos)
  choose T hT hTν using happ
  choose gT hgT using hT
  set g : Finset ℝ := net.biUnion gT with hg
  have hTsat : ∀ c ∈ net, Sat g (T c) := fun c hc =>
    (hgT c).mono (Finset.subset_biUnion_of_mem gT hc)
  have hTm : ∀ c, MeasurableSet (T c) := fun c => (hgT c).measurableSet
  obtain ⟨a0, ha0⟩ := nonempty_A D
  let F : Finset ℝ → ℝ := fun s => if h : s.Nonempty then s.min' h else a0
  let σ₂ : (Fin n → ℝ) → ℝ := fun x => F (net.filter (fun c => x ∈ T c))
  have hF1 : ∀ x, (net.filter (fun c => x ∈ T c)).Nonempty → σ₂ x ∈ net ∧ x ∈ T (σ₂ x) := by
    intro x h
    have := Finset.min'_mem _ h
    simp only [σ₂, F, h, dif_pos]
    simpa only [Finset.mem_filter] using this
  have hF2 : ∀ x, ¬ (net.filter (fun c => x ∈ T c)).Nonempty → σ₂ x = a0 := by
    intro x h
    simp only [σ₂, F, h, dif_neg, not_false_eq_true]
  have hσ₂A : ∀ x, σ₂ x ∈ D.A := fun x => by
    by_cases h : (net.filter (fun c => x ∈ T c)).Nonempty
    · exact hnetA _ (hF1 x h).1
    · rw [hF2 x h]; exact ha0
  have hσ₂grid : ∀ x y, binv g x = binv g y → σ₂ x = σ₂ y := by
    intro x y hxy
    have hf : net.filter (fun c => x ∈ T c) = net.filter (fun c => y ∈ T c) :=
      Finset.filter_congr fun c hc => hTsat c hc x y ((binv_eq_iff g x y).mp hxy)
    simp only [σ₂, hf]
  let τ₂ : (Fin n → Fin (g.card + 1)) → ℝ :=
    fun k => if h : ∃ x, binv g x = k then σ₂ h.choose else a0
  have hσ₂τ : ∀ x, σ₂ x = τ₂ (binv g x) := by
    intro x
    have h : ∃ y, binv g y = binv g x := ⟨x, rfl⟩
    simp only [τ₂, h, dif_pos]
    exact hσ₂grid _ _ h.choose_spec.symm
  have hσ₂m : Measurable σ₂ := by
    have : σ₂ = fun x => τ₂ (binv g x) := funext hσ₂τ
    rw [this]
    exact (measurable_of_countable τ₂).comp (measurable_binv g)
  set Bad : Set (Fin n → ℝ) := ⋃ c ∈ net, symmDiff (T c) (E c) with hBad
  have hBadm : MeasurableSet Bad :=
    Finset.measurableSet_biUnion _ fun c _ => (hTm c).symmDiff (hEm c)
  have hgood : ∀ x, x ∉ Bad → dist (σ x) (σ₂ x) < δ := by
    intro x hx
    have hx' : ∀ c ∈ net, (x ∈ T c ↔ x ∈ E c) := by
      intro c hc
      by_contra hne
      apply hx
      simp only [hBad, mem_iUnion, exists_prop]
      refine ⟨c, hc, ?_⟩
      rw [Set.mem_symmDiff]
      tauto
    obtain ⟨c, hct, hcb⟩ : ∃ c ∈ t, σ x ∈ Metric.ball c δ := by
      have := hcover (hσA x)
      simpa only [mem_iUnion, exists_prop] using this
    have hcn : c ∈ net := htfin.mem_toFinset.mpr hct
    have hxT : x ∈ T c := (hx' c hcn).mpr hcb
    have hne : (net.filter (fun c => x ∈ T c)).Nonempty :=
      ⟨c, Finset.mem_filter.mpr ⟨hcn, hxT⟩⟩
    have h := hF1 x hne
    exact (hx' _ h.1).mp h.2
  have hνBad : (ν Bad).toReal ≤ K * η := by
    apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg hK0 hηpos.le)
    calc ν Bad ≤ ∑ c ∈ net, ν (symmDiff (T c) (E c)) := measure_biUnion_finset_le _ _
      _ ≤ ∑ c ∈ net, ENNReal.ofReal η := Finset.sum_le_sum fun c _ => (hTν c).le
      _ = ENNReal.ofReal (K * η) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul hK0, ENNReal.ofReal_natCast]
  have hKη : 2 * M * (K * η) ≤ ε / 3 := by
    rw [hη, show 2 * M * (K * (ε / 3 / ((2 * M + 1) * (K + 1)))) =
      (2 * M * K) / ((2 * M + 1) * (K + 1)) * (ε / 3) by field_simp]
    exact mul_le_of_le_one_left hε3.le (div_le_one_of_le₀ (by nlinarith) (mul_pos (by linarith) (by linarith)).le)
  set c : ℝ → ℝ := fun θ => ε / 3 + 2 * M * (H' θ Bad).toReal with hc
  have hHm' : Measurable (fun θ => H' θ Bad) := (Measure.measurable_coe hBadm).comp hH'
  have hHi : Integrable (fun θ => (H' θ Bad).toReal) q0 := by
    refine Integrable.of_bound hHm'.ennreal_toReal.aestronglyMeasurable 1 ?_
    filter_upwards [hH'le Bad] with θ hθ
    rw [Real.norm_eq_abs, ENNReal.abs_toReal]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hθ)
  have hci : Integrable c q0 := (integrable_const _).add (hHi.const_mul _)
  have hcint : ∫ θ, c θ ∂q0 = ε / 3 + 2 * M * (ν Bad).toReal := by
    simp only [hc]
    rw [integral_add (integrable_const _) (hHi.const_mul _), integral_const, integral_const_mul,
      integral_toReal hHm'.aemeasurable, ← hν Bad hBadm]
    · simp
    · filter_upwards [hH'le Bad] with θ hθ using lt_of_le_of_lt hθ ENNReal.one_lt_top
  have hpay := payoff_le_add hΘ q0 hq0 G hG hprob D n σ σ₂ hσ hσA hσ₂m hσ₂A c hci ?_
  · refine ⟨g, σ₂, hσ₂m, hσ₂A, hσ₂grid, ?_⟩
    rw [hcint] at hpay
    have : 2 * M * (ν Bad).toReal ≤ 2 * M * (K * η) :=
      mul_le_mul_of_nonneg_left hνBad (by linarith)
    linarith
  · intro θ hθ
    have := isProb_iidBids G hprob n hθ
    have hP := integral_le_of_pointwise (iidBids n G θ) (fun x => D.u (σ x) θ)
      (fun x => D.u (σ₂ x) θ) (integrable_u_comp G hprob D hΘ hθ σ hσ hσA)
      (integrable_u_comp G hprob D hΘ hθ σ₂ hσ₂m hσ₂A) Bad hBadm (ε / 3) (2 * M) ?_
    · simp only [hc, hH'eq θ hθ]
      rw [Measure.real] at hP
      linarith
    · intro x
      by_cases hx : x ∈ Bad
      · rw [indicator_of_mem hx]
        have h1 := abs_le.mp (hM _ (hσA x) θ hθ)
        have h2 := abs_le.mp (hM _ (hσ₂A x) θ hθ)
        linarith
      · rw [indicator_of_notMem hx]
        have := hclose _ (hσA x) _ (hσ₂A x) (hgood x hx) θ hθ
        linarith
end Payoff
end AEL.PL5
namespace AEL
open AuctionsExperiments
theorem bayes_iid (n : ℕ) {Θ : Set ℝ} (hΘ : IsCompact Θ) (q0 : Measure ℝ)
    [IsProbabilityMeasure q0] (hq0 : q0 Θᶜ = 0) (G : ℝ → Measure ℝ) (hG : Measurable G)
    (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (G θ)) (hLR : FamilyMLRP Θ G) (D : MonotoneDP Θ)
    (σ : (Fin n → ℝ) → ℝ) (hσ : Measurable σ) (hσA : ∀ x, σ x ∈ D.A) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ' : (Fin n → ℝ) → ℝ, Measurable σ' ∧ (∀ x, σ' x ∈ D.A) ∧ Monotone σ' ∧
      GridRule n σ' ∧ payoff D q0 (iidBids n G) σ ≤ payoff D q0 (iidBids n G) σ' + ε := by
  classical
  obtain ⟨g, σ₂, -, hσ₂A, hσ₂grid, hpay⟩ :=
    PL5.approx_step hΘ q0 hq0 G hG hprob D σ hσ hσA hε
  obtain ⟨τ, hτA, hτmono, hτopt⟩ := PL5.bayes_finite hΘ q0 hq0 G hG hprob D hLR (n := n) g
  obtain ⟨a0, ha0⟩ := PL5.nonempty_A D
  let τ₂ : (Fin n → Fin (g.card + 1)) → ℝ :=
    fun k => if h : ∃ x, PL5.binv g x = k then σ₂ h.choose else a0
  have hτ₂A : ∀ k, τ₂ k ∈ D.A := fun k => by
    simp only [τ₂]
    split_ifs
    exacts [hσ₂A _, ha0]
  have hσ₂τ : σ₂ = fun x => τ₂ (PL5.binv g x) := funext fun x => by
    have h : ∃ y, PL5.binv g y = PL5.binv g x := ⟨x, rfl⟩
    simp only [τ₂, h, dif_pos]
    exact hσ₂grid _ _ h.choose_spec.symm
  refine ⟨fun x => τ (PL5.binv g x), (measurable_of_countable τ).comp (PL5.measurable_binv g),
    fun x => hτA _, hτmono.comp (PL5.binv_mono g),
    ⟨g, fun x y hxy => congrArg τ ((PL5.binv_eq_iff g x y).mpr hxy)⟩, ?_⟩
  have h1 : payoff D q0 (iidBids n G) σ₂ ≤
      payoff D q0 (iidBids n G) (fun x => τ (PL5.binv g x)) := by
    rw [hσ₂τ, PL5.payoff_grid hΘ q0 hq0 G hG hprob D g τ₂ hτ₂A,
      PL5.payoff_grid hΘ q0 hq0 G hG hprob D g τ hτA]
    exact Finset.sum_le_sum fun k _ => hτopt k _ (hτ₂A k)
  linarith
theorem upperClosure_grid_measurable (n : ℕ) (T : ℝ → ℝ) (hT : Monotone T)
    (σ : (Fin n → ℝ) → ℝ) (hgrid : GridRule n σ) (a : ℝ) :
    MeasurableSet (upperClosure ((fun y : Fin n → ℝ => fun i => T (y i)) '' {x | a ≤ σ x}) :
      Set (Fin n → ℝ)) :=
  PL5.upperClosure_grid_measurable_aux n T σ hgrid a
end AEL
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace AEL.PA2
open AuctionsExperiments AEL
def Tf (E : ValueFamily) (β β' : ℝ → ℝ → ℝ) (θ y : ℝ) : ℝ :=
  kap (rightInv (bidLaw E β θ) (cdfOf (bidLaw E β' θ) y))
theorem iid_prob (n : ℕ) {Θ : Set ℝ} (G : ℝ → Measure ℝ)
    (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (G θ)) :
    ∀ θ ∈ Θ, IsProbabilityMeasure (iidBids n G θ) := by
  intro θ hθ
  have := hprob θ hθ
  unfold iidBids
  infer_instance
theorem u_comp_measurable {X : Type*} [MeasurableSpace X] {Θ : Set ℝ} (D : MonotoneDP Θ)
    {θ : ℝ} (hθ : θ ∈ Θ) (σ : X → ℝ) (hσ : Measurable σ) (hσA : ∀ x, σ x ∈ D.A) :
    Measurable (fun x => D.u (σ x) θ) := by
  have hc : ContinuousOn (fun a => D.u a θ) D.A :=
    D.u_continuousOn.comp (continuousOn_id.prodMk continuousOn_const) (fun a ha => ⟨ha, hθ⟩)
  have hr : Continuous (D.A.domRestrict (fun a => D.u a θ)) := hc.domRestrict
  have hs : Measurable (fun x => (⟨σ x, hσA x⟩ : D.A)) := hσ.subtype_mk
  exact hr.measurable.comp hs
theorem stepB (n : ℕ) {Θ : Set ℝ} (hΘ : IsCompact Θ) (q0 : Measure ℝ) [IsProbabilityMeasure q0]
    (hq0 : q0 Θᶜ = 0) (D : MonotoneDP Θ) (G : ℝ → Measure ℝ)
    (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (G θ)) (g : ℝ → ℝ) (hg : Measurable g) :
    valueOfInfo D q0 (iidBids n (fun θ => (G θ).map g)) ≤ valueOfInfo D q0 (iidBids n G) := by
  refine valueOfInfo_le_of_approx hΘ q0 hq0 D (iidBids n G) (iidBids n (fun θ => (G θ).map g))
    (iid_prob n G hprob) ?_
  intro σ₂ hσ₂ hσ₂A ε hε
  have hgg : Measurable (fun x : Fin n → ℝ => fun i => g (x i)) :=
    measurable_pi_lambda _ (fun i => hg.comp (measurable_pi_apply i))
  refine ⟨fun x => σ₂ (fun i => g (x i)), hσ₂.comp hgg, fun x => hσ₂A _, ?_⟩
  have heq : payoff D q0 (iidBids n (fun θ => (G θ).map g)) σ₂ =
      payoff D q0 (iidBids n G) (fun x => σ₂ (fun i => g (x i))) := by
    unfold payoff
    apply integral_congr_ae
    filter_upwards [(mem_ae_iff.mpr hq0 : ∀ᵐ θ ∂q0, θ ∈ Θ)] with θ hθ
    have := hprob θ hθ
    have : IsProbabilityMeasure ((G θ).map g) :=
      Measure.isProbabilityMeasure_map hg.aemeasurable
    have hpi := Measure.pi_map_pi (μ := fun _ : Fin n => G θ) (f := fun _ => g)
      (fun _ => hg.aemeasurable)
    show ∫ x, D.u (σ₂ x) θ ∂(Measure.pi fun _ : Fin n => (G θ).map g) =
      ∫ x, D.u (σ₂ (fun i => g (x i))) θ ∂(Measure.pi fun _ : Fin n => G θ)
    rw [← hpi, integral_map hgg.aemeasurable
      (u_comp_measurable D hθ σ₂ hσ₂ hσ₂A).aestronglyMeasurable]
  rw [heq]
  linarith
theorem stepA (E : ValueFamily) (n : ℕ) (hΘ : IsCompact E.Θ) (q0 : Measure ℝ)
    [IsProbabilityMeasure q0] (hq0 : q0 E.Θᶜ = 0) (D : MonotoneDP E.Θ) (β β' : ℝ → ℝ → ℝ)
    (hβ : GoodBid E β) (hβ' : GoodBid E β') (hm : Measurable (bidLaw E β))
    (hm' : Measurable (bidLaw E β')) (hacc : MoreAccurate E.Θ (bidLaw E β) (bidLaw E β'))
    (hLR : FamilyMLRP E.Θ (bidLaw E β')) :
    valueOfInfo D q0 (iidBids n (bidLaw E β')) ≤
      valueOfInfo D q0 (iidBids n (fun θ => (bidLaw E β θ).map Real.arctan)) := by
  obtain ⟨hF1, hF2, hF3, hF4⟩ := iid_family E β β' hβ hβ' hacc
  have hTmono : ∀ θ ∈ E.Θ, Monotone (Tf E β β' θ) := hF1
  have hTemb : ∀ θ ∈ E.Θ, ∃ S : Set ℝ, MeasurableSet S ∧ bidLaw E β' θ Sᶜ = 0 ∧
      ∀ z : ℝ, ∀ x ∈ S, Tf E β β' θ z ≤ Tf E β β' θ x → z ≤ x := hF2
  have hTθ : ∀ θ ∈ E.Θ, ∀ θ' ∈ E.Θ, θ' ≤ θ → ∀ y : ℝ, Tf E β β' θ' y ≤ Tf E β β' θ y := hF3
  have hTmap : ∀ θ ∈ E.Θ, (bidLaw E β' θ).map (Tf E β β' θ) =
      (bidLaw E β θ).map Real.arctan := hF4
  set G₁ : ℝ → Measure ℝ := fun θ => (bidLaw E β θ).map Real.arctan with hG₁
  have hprob : ∀ θ ∈ E.Θ, IsProbabilityMeasure (bidLaw E β θ) :=
    fun θ hθ => bidLaw_isProb E β hβ hθ
  have hprob' : ∀ θ ∈ E.Θ, IsProbabilityMeasure (bidLaw E β' θ) :=
    fun θ hθ => bidLaw_isProb E β' hβ' hθ
  have hprob₁ : ∀ θ ∈ E.Θ, IsProbabilityMeasure (G₁ θ) := fun θ hθ => by
    have := hprob θ hθ
    exact Measure.isProbabilityMeasure_map Real.measurable_arctan.aemeasurable
  have hG₁m : Measurable G₁ := (Measure.measurable_map _ Real.measurable_arctan).comp hm
  refine valueOfInfo_le_of_approx hΘ q0 hq0 D (iidBids n G₁) (iidBids n (bidLaw E β'))
    (iid_prob n G₁ hprob₁) ?_
  intro σ₂ hσ₂ hσ₂A ε hε
  obtain ⟨σ', hσ', hσ'A, hσ'mono, hgrid, hpay⟩ :=
    bayes_iid n hΘ q0 hq0 (bidLaw E β') hm' hprob' hLR D σ₂ hσ₂ hσ₂A hε
  have hφm : ∀ θ ∈ E.Θ, Measurable (fun (y : Fin n → ℝ) (i : Fin n) => Tf E β β' θ (y i)) :=
    fun θ hθ => measurable_pi_lambda _
      (fun i => (hTmono θ hθ).measurable.comp (measurable_pi_apply i))
  have hφemb : ∀ θ ∈ E.Θ, ∃ S : Set (Fin n → ℝ), MeasurableSet S ∧ iidBids n (bidLaw E β') θ Sᶜ = 0 ∧
      ∀ z : Fin n → ℝ, ∀ x ∈ S, (fun i => Tf E β β' θ (z i)) ≤ (fun i => Tf E β β' θ (x i)) →
        z ≤ x := by
    intro θ hθ
    obtain ⟨S, hS, hS0, hSemb⟩ := hTemb θ hθ
    have := hprob' θ hθ
    refine ⟨Set.univ.pi (fun _ => S), MeasurableSet.univ_pi (fun _ => hS), ?_, ?_⟩
    · have hae : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => bidLaw E β' θ), ∀ i, x i ∈ S := by
        rw [ae_all_iff]
        intro i
        exact Measure.tendsto_eval_ae_ae (mem_ae_iff.mpr hS0)
      have hset : (Set.univ.pi fun _ : Fin n => S) = {x | ∀ i, x i ∈ S} := by
        ext x; simp
      rw [hset]
      exact mem_ae_iff.mp hae
    · intro z x hx hle i
      exact hSemb (z i) (x i) (hx i (mem_univ i)) (hle i)
  have hφmono : ∀ θ ∈ E.Θ, ∀ θ' ∈ E.Θ, θ' ≤ θ → ∀ x : Fin n → ℝ,
      (fun i => Tf E β β' θ' (x i)) ≤ (fun i => Tf E β β' θ (x i)) :=
    fun θ hθ θ' hθ' hle x i => hTθ θ hθ θ' hθ' hle (x i)
  have hrel : ∀ θ ∈ E.Θ, ∀ E' : Set (Fin n → ℝ), MeasurableSet E' →
      iidBids n G₁ θ E' = iidBids n (bidLaw E β') θ
        ((fun (y : Fin n → ℝ) (i : Fin n) => Tf E β β' θ (y i)) ⁻¹' E') := by
    intro θ hθ E' hE'
    have := hprob' θ hθ
    have : IsProbabilityMeasure ((bidLaw E β' θ).map (Tf E β β' θ)) :=
      Measure.isProbabilityMeasure_map (hTmono θ hθ).measurable.aemeasurable
    have hpi := Measure.pi_map_pi (μ := fun _ : Fin n => bidLaw E β' θ)
      (f := fun _ => Tf E β β' θ) (fun _ => (hTmono θ hθ).measurable.aemeasurable)
    rw [hTmap θ hθ] at hpi
    show Measure.pi (fun _ : Fin n => G₁ θ) E' =
      Measure.pi (fun _ : Fin n => bidLaw E β' θ) _
    rw [hG₁, ← hpi, Measure.map_apply (hφm θ hθ) hE']
  obtain ⟨σ₁, hσ₁, hσ₁A, hcmp⟩ := transport hΘ (iidBids n G₁) (iidBids n (bidLaw E β'))
    (iid_prob n G₁ hprob₁) (iid_prob n _ hprob')
    (fun θ (y : Fin n → ℝ) (i : Fin n) => Tf E β β' θ (y i)) hφm hφemb hφmono hrel D σ' hσ'
    hσ'A ∅ MeasurableSet.empty (fun x z hzx _ _ => hσ'mono hzx)
    (fun θ hθ a => by
      rw [sdiff_empty]
      exact upperClosure_grid_measurable n (Tf E β β' θ) (hTmono θ hθ) σ' hgrid a)
  refine ⟨σ₁, hσ₁, hσ₁A, ?_⟩
  have h2 : payoff D q0 (iidBids n (bidLaw E β')) σ' ≤ payoff D q0 (iidBids n G₁) σ₁ :=
    payoff_le_of_ae hΘ q0 hq0 D (iidBids n G₁) (iidBids n (bidLaw E β'))
      (iidBids_measurable_on n E.measurableSet_Θ G₁ hG₁m hprob₁)
      (iidBids_measurable_on n E.measurableSet_Θ _ hm' hprob')
      (iid_prob n G₁ hprob₁) (iid_prob n _ hprob') σ₁ hσ₁ hσ₁A σ' hσ' hσ'A (by
        filter_upwards [(mem_ae_iff.mpr hq0 : ∀ᵐ θ ∂q0, θ ∈ E.Θ)] with θ hθ
        exact hcmp θ hθ measure_empty)
  linarith
theorem part1 (E : ValueFamily) (n : ℕ) (hΘ : IsCompact E.Θ) (q0 : Measure ℝ)
    [IsProbabilityMeasure q0] (hq0 : q0 E.Θᶜ = 0) (D : MonotoneDP E.Θ) (β β' : ℝ → ℝ → ℝ)
    (hβ : GoodBid E β) (hβ' : GoodBid E β') (hm : Measurable (bidLaw E β))
    (hm' : Measurable (bidLaw E β')) (hacc : MoreAccurate E.Θ (bidLaw E β) (bidLaw E β'))
    (hLR : FamilyMLRP E.Θ (bidLaw E β')) :
    valueOfInfo D q0 (iidBids n (bidLaw E β')) ≤ valueOfInfo D q0 (iidBids n (bidLaw E β)) :=
  le_trans (stepA E n hΘ q0 hq0 D β β' hβ hβ' hm hm' hacc hLR)
    (stepB n hΘ q0 hq0 D (bidLaw E β) (fun _ hθ => bidLaw_isProb E β hβ hθ) Real.arctan
      Real.measurable_arctan)
theorem goodBid_of_eq (E : ValueFamily) (n : ℕ) (ψ : Fin n → (Fin n → ℝ) → ℝ) (tb : TieBreak n)
    (β : ℝ → ℝ → ℝ) (h : IsSymMonoEq E n ψ tb β) : GoodBid E β :=
  fun θ hθ => ⟨(h θ hθ).1, (h θ hθ).2.1, (h θ hθ).2.2.1⟩
end AEL.PA2
namespace AEL
open AuctionsExperiments
theorem theorem_B_1_main {X₁ X₂ : Type*} [Lattice X₁] [Lattice X₂] [MeasurableSpace X₁]
    [MeasurableSpace X₂] (Θ : Set ℝ) (hΘ : IsCompact Θ) (q0 : Measure ℝ) [IsProbabilityMeasure q0]
    (hq0 : q0 Θᶜ = 0) (H₁ : ℝ → Measure X₁) (H₂ : ℝ → Measure X₂)
    (hH₁ : Measurable H₁) (hH₂ : Measurable H₂)
    (hprob₁ : ∀ θ ∈ Θ, IsProbabilityMeasure (H₁ θ)) (hprob₂ : ∀ θ ∈ Θ, IsProbabilityMeasure (H₂ θ))
    (ν₂ : Measure X₂) [SigmaFinite ν₂] (h₂ : ℝ → X₂ → ℝ≥0∞)
    (hh₂ : Measurable (fun z : ℝ × X₂ => h₂ z.1 z.2))
    (hdens : ∀ θ ∈ Θ, H₂ θ = ν₂.withDensity (h₂ θ))
    (φ : ℝ → X₂ → X₁) (hφ : IsMonotoneFamily Θ H₂ φ)
    (hrel : ∀ θ ∈ Θ, ∀ E : Set X₁, MeasurableSet E → H₁ θ E = H₂ θ (φ θ ⁻¹' E))
    (haff : IsAffiliatedFamily Θ h₂) (D : MonotoneDP Θ) :
    valueOfInfo D q0 H₂ ≤ valueOfInfo D q0 H₁ := by
  refine valueOfInfo_le_of_approx hΘ q0 hq0 D H₁ H₂ hprob₁ ?_
  intro σ₂ hσ₂ hσ₂A ε hε
  obtain ⟨σ', hσ', hσ'A, N, hN, hNae, hmono, hpay⟩ :=
    bayes_density hΘ q0 hq0 H₂ hH₂ hprob₂ ν₂ h₂ hh₂ hdens haff D σ₂ hσ₂ hσ₂A
  obtain ⟨σ₁, hσ₁, hσ₁A, hcmp⟩ := transport hΘ H₁ H₂ hprob₁ hprob₂ φ hφ.1 hφ.2.1 hφ.2.2.1 hrel
    D σ' hσ' hσ'A N hN hmono
    (fun θ hθ a => hφ.2.2.2 θ hθ _ ((measurableSet_le measurable_const hσ').diff hN))
  refine ⟨σ₁, hσ₁, hσ₁A, ?_⟩
  have h2 : payoff D q0 H₂ σ' ≤ payoff D q0 H₁ σ₁ :=
    payoff_le_of_ae hΘ q0 hq0 D H₁ H₂ ⟨H₁, hH₁, fun _ _ => rfl⟩ ⟨H₂, hH₂, fun _ _ => rfl⟩
      hprob₁ hprob₂ σ₁ hσ₁ hσ₁A σ' hσ' hσ'A (by
        filter_upwards [hNae, (mem_ae_iff.mpr hq0 : ∀ᵐ θ ∂q0, θ ∈ Θ)] with θ hθN hθ
        exact hcmp θ hθ hθN)
  linarith
theorem corollary_1_main (E : ValueFamily) (hE : E.MLRP) (n : ℕ) (hn : 2 ≤ n)
    (hΘ : IsCompact E.Θ) (q0 : Measure ℝ) [IsProbabilityMeasure q0] (hq0 : q0 E.Θᶜ = 0)
    (D : MonotoneDP E.Θ) :
    (∀ (ψ ψ' : Fin n → (Fin n → ℝ) → ℝ) (tb tb' : TieBreak n) (β β' : ℝ → ℝ → ℝ),
      IsStandardAuction ψ → IsStandardAuction ψ' →
      IsSymMonoEq E n ψ tb β → IsSymMonoEq E n ψ' tb' β' →
      Measurable (bidLaw E β) → Measurable (bidLaw E β') →
      MoreAccurate E.Θ (bidLaw E β) (bidLaw E β') → FamilyMLRP E.Θ (bidLaw E β') →
      valueOfInfo D q0 (iidBids n (bidLaw E β')) ≤ valueOfInfo D q0 (iidBids n (bidLaw E β))) ∧
    (∀ (ψ' : Fin n → (Fin n → ℝ) → ℝ) (tb₁ tb' : TieBreak n) (β₁ β' : ℝ → ℝ → ℝ),
      IsStandardAuction ψ' →
      IsSymMonoEq E n (kthPrice n 1) tb₁ β₁ → IsSymMonoEq E n ψ' tb' β' →
      Measurable (bidLaw E β₁) → Measurable (bidLaw E β') → FamilyMLRP E.Θ (bidLaw E β') →
      valueOfInfo D q0 (iidBids n (bidLaw E β')) ≤ valueOfInfo D q0 (iidBids n (bidLaw E β₁))) := by
  refine ⟨?_, ?_⟩
  · intro ψ ψ' tb tb' β β' _ _ hβ hβ' hm hm' hacc hLR
    exact PA2.part1 E n hΘ q0 hq0 D β β' (PA2.goodBid_of_eq E n ψ tb β hβ)
      (PA2.goodBid_of_eq E n ψ' tb' β' hβ') hm hm' hacc hLR
  · intro ψ' tb₁ tb' β₁ β' hψ' h₁ hβ' hm₁ hm' hLR
    exact PA2.part1 E n hΘ q0 hq0 D β₁ β' (PA2.goodBid_of_eq E n _ tb₁ β₁ h₁)
      (PA2.goodBid_of_eq E n ψ' tb' β' hβ') hm₁ hm'
      (theorem_1_main E hE n hn ψ' hψ' tb₁ tb' β₁ β' h₁ hβ' hLR) hLR
end AEL
open AuctionsExperiments
theorem solution (E : ValueFamily) (hE : E.MLRP) (n : ℕ) (hn : 2 ≤ n)
    (hΘ : IsCompact E.Θ) (q0 : Measure ℝ) [IsProbabilityMeasure q0] (hq0 : q0 E.Θᶜ = 0)
    (D : MonotoneDP E.Θ) :
    (∀ (ψ ψ' : Fin n → (Fin n → ℝ) → ℝ) (tb tb' : TieBreak n) (β β' : ℝ → ℝ → ℝ),
      IsStandardAuction ψ → IsStandardAuction ψ' →
      IsSymMonoEq E n ψ tb β → IsSymMonoEq E n ψ' tb' β' →
      Measurable (bidLaw E β) → Measurable (bidLaw E β') →
      MoreAccurate E.Θ (bidLaw E β) (bidLaw E β') → FamilyMLRP E.Θ (bidLaw E β') →
      valueOfInfo D q0 (iidBids n (bidLaw E β')) ≤ valueOfInfo D q0 (iidBids n (bidLaw E β))) ∧
    (∀ (ψ' : Fin n → (Fin n → ℝ) → ℝ) (tb₁ tb' : TieBreak n) (β₁ β' : ℝ → ℝ → ℝ),
      IsStandardAuction ψ' →
      IsSymMonoEq E n (kthPrice n 1) tb₁ β₁ → IsSymMonoEq E n ψ' tb' β' →
      Measurable (bidLaw E β₁) → Measurable (bidLaw E β') → FamilyMLRP E.Θ (bidLaw E β') →
      valueOfInfo D q0 (iidBids n (bidLaw E β')) ≤ valueOfInfo D q0 (iidBids n (bidLaw E β₁))) :=
  AEL.corollary_1_main E hE n hn hΘ q0 hq0 D
