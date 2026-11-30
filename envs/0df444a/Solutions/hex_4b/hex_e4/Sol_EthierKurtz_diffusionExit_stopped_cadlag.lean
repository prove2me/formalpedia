-- Prove2me | solution 1 for EthierKurtz.diffusionExit_stopped_cadlag
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:19:12.850376+00:00
-- url     : https://prove2.me/submissions/86ff7095-4a51-46a3-b978-7f4de0b544d5

import Definitions.hex_34.hex_f7.Def_EthierKurtz_HasCadlagPaths
import Definitions.hex_31.hex_ed.Def_EthierKurtz_diffusionExit
import Definitions.hex_3a.hex_84.Def_EthierKurtz_diffusionMatrixOperator
import Definitions.hex_7b.hex_37.Def_EthierKurtz_IsContinuousDiffusionLaw

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace EthierKurtz.Iaux

variable {E : Type*} [NormedAddCommGroup E]

lemma exists_lt_iff_rat {y : ℝ≥0 → E} (hy : ∀ t, ContinuousWithinAt y (Set.Ici t) t)
    {g : E → ℝ} (hg : Continuous g) (c : ℝ) (T : ℝ≥0) :
    (∃ t, t ≤ T ∧ c < g (y t)) ↔
      (c < g (y T) ∨ ∃ q : ℚ, (q : ℝ).toNNReal ≤ T ∧ c < g (y (q : ℝ).toNNReal)) := by
  constructor
  · rintro ⟨t, htT, ht⟩
    rcases eq_or_lt_of_le htT with h | h
    · exact Or.inl (h ▸ ht)
    · right
      have hc : ContinuousWithinAt (fun u => g (y u)) (Set.Ici t) t :=
        hg.continuousAt.comp_continuousWithinAt (hy t)
      have hev : ∀ᶠ u in 𝓝[Set.Ici t] t, c < g (y u) :=
        hc.eventually (isOpen_Ioi.mem_nhds ht)
      obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhdsWithin_iff.1 hev
      have hlt : (t : ℝ) < min ((t : ℝ) + δ) (T : ℝ) := by
        apply lt_min (by linarith) (by exact_mod_cast h)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      have hq0 : (0 : ℝ) ≤ q := le_trans t.2 hq1.le
      refine ⟨q, ?_, ?_⟩
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]
        exact le_trans hq2.le (min_le_right _ _)
      · apply hδ'
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, NNReal.dist_eq, Real.coe_toNNReal _ hq0,
            abs_of_nonneg (by linarith)]
          linarith [min_le_left ((t : ℝ) + δ) (T : ℝ)]
        · show t ≤ (q : ℝ).toNNReal
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]; exact hq1.le
  · rintro (h | ⟨q, hq, h⟩)
    · exact ⟨T, le_rfl, h⟩
    · exact ⟨_, hq, h⟩

/-- The measurable path event `∃ t ≤ T, c < g (y t)`, written through countably many times. -/
def evGt (g : E → ℝ) (c : ℝ) (T : ℝ≥0) : Set (ℝ≥0 → E) :=
  {y | c < g (y T)} ∪ ⋃ q : ℚ, {y | (q : ℝ).toNNReal ≤ T ∧ c < g (y (q : ℝ).toNNReal)}

lemma measurableSet_evGt [MeasurableSpace E] [OpensMeasurableSpace E] {g : E → ℝ}
    (hg : Continuous g) (c : ℝ) (T : ℝ≥0) : MeasurableSet (evGt g c T) := by
  unfold evGt
  refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun q => ?_)
  · exact measurableSet_lt measurable_const (hg.measurable.comp (measurable_pi_apply T))
  · by_cases hq : (q : ℝ).toNNReal ≤ T
    · simp only [hq, true_and]
      exact measurableSet_lt measurable_const
        (hg.measurable.comp (measurable_pi_apply _))
    · simp [hq]

lemma mem_evGt_iff {y : ℝ≥0 → E} (hy : ∀ t, ContinuousWithinAt y (Set.Ici t) t)
    {g : E → ℝ} (hg : Continuous g) (c : ℝ) (T : ℝ≥0) :
    y ∈ evGt g c T ↔ ∃ t, t ≤ T ∧ c < g (y t) := by
  rw [exists_lt_iff_rat hy hg]
  simp [evGt]


section exit
variable {d : ℕ} {Ω : Type*}

lemma lt_exit_of_le (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (w : Ω)
    (hr : ∀ t, ContinuousWithinAt (fun s => X s w) (Set.Ici t) t)
    (hl : ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 a))
    {c r : ℝ} (hcr : c < r) {s0 : ℝ≥0} (h : ∀ u, u ≤ s0 → ‖X u w‖ ≤ c) :
    (s0 : WithTop ℝ≥0) < diffusionExit X r w := by
  set m := (c + r) / 2 with hm
  have hcm : c < m := by rw [hm]; linarith
  have hmr : m < r := by rw [hm]; linarith
  have hc : ContinuousWithinAt (fun u => ‖X u w‖) (Set.Ici s0) s0 :=
    continuous_norm.continuousAt.comp_continuousWithinAt (hr s0)
  have hev : ∀ᶠ u in 𝓝[Set.Ici s0] s0, ‖X u w‖ < m :=
    hc.eventually (Iio_mem_nhds (lt_of_le_of_lt (h s0 le_rfl) hcm))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hbound : ∀ u : ℝ≥0, (u : ℝ) < s0 + δ → ‖X u w‖ ≤ m := by
    intro u hu
    rcases le_or_gt u s0 with h1 | h1
    · exact (h u h1).trans hcm.le
    · refine (hδ' ⟨?_, h1.le⟩).le
      rw [Metric.mem_ball, NNReal.dist_eq, abs_of_nonneg (by
        have := NNReal.coe_lt_coe.2 h1; linarith)]
      linarith
  set s1 : ℝ≥0 := s0 + (δ / 2).toNNReal with hs1
  have hs1r : (s1 : ℝ) = s0 + δ / 2 := by
    rw [hs1, NNReal.coe_add, Real.coe_toNNReal _ (by linarith)]
  have hlt : (s0 : WithTop ℝ≥0) < s1 := by
    exact_mod_cast (show s0 < s1 by
      rw [← NNReal.coe_lt_coe, hs1r]; linarith)
  refine lt_of_lt_of_le hlt ?_
  unfold diffusionExit
  refine le_sInf ?_
  rintro _ ⟨s, rfl, hs⟩
  by_contra hcon
  have hss : (s : ℝ) < s1 := by exact_mod_cast (not_le.1 hcon)
  have hsδ : (s : ℝ) < s0 + δ := by linarith
  rcases hs with hs | ⟨hs0, hs⟩
  · linarith [hbound s hsδ]
  · obtain ⟨a, ha⟩ := hl s hs0
    have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs0⟩
    have hlim : Function.leftLim (fun u => X u w) s = a := leftLim_eq_of_tendsto ha
    have hna : ‖a‖ ≤ m := by
      have := ha.norm
      refine le_of_tendsto this ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact hbound u (by have : (u : ℝ) < s := hu; linarith)
    rw [hlim] at hs
    linarith

lemma local_bound {y : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hr : ∀ t, ContinuousWithinAt y (Set.Ici t) t)
    (hl : ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto y (𝓝[<] t) (𝓝 a)) {r : ℝ} (u : ℝ≥0)
    (hu : ‖y u‖ < r) (hlu : 0 < u → ‖Function.leftLim y u‖ < r) :
    ∃ c < r, ∀ᶠ v in 𝓝 u, ‖y v‖ ≤ c := by
  set a := (‖y u‖ + r) / 2 with ha_def
  have har : a < r := by rw [ha_def]; linarith
  have hR : ∀ᶠ v in 𝓝[Set.Ici u] u, ‖y v‖ < a :=
    (continuous_norm.continuousAt.comp_continuousWithinAt (hr u)).eventually
      (Iio_mem_nhds (by rw [ha_def]; simp only [Function.comp]; linarith))
  obtain ⟨b, hbr, hL⟩ : ∃ b < r, ∀ᶠ v in 𝓝[<] u, ‖y v‖ < b := by
    rcases eq_zero_or_pos u with h0 | h0
    · refine ⟨a, har, Filter.mem_of_superset self_mem_nhdsWithin (fun v hv => ?_)⟩
      rw [h0] at hv; simp at hv
    · obtain ⟨L, hLt⟩ := hl u h0
      have hne : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
      have hlim : Function.leftLim y u = L := leftLim_eq_of_tendsto hLt
      have hLr : ‖L‖ < r := hlim ▸ hlu h0
      refine ⟨(‖L‖ + r) / 2, by linarith, (hLt.norm).eventually (Iio_mem_nhds (by linarith))⟩
  refine ⟨max a b, max_lt har hbr, ?_⟩
  rw [← nhdsLT_sup_nhdsGE]
  refine Filter.mem_sup.2 ⟨?_, ?_⟩
  · exact Filter.mem_of_superset hL (fun v (hv : ‖y v‖ < b) =>
      show ‖y v‖ ≤ max a b from (lt_of_lt_of_le hv (le_max_right _ _)).le)
  · exact Filter.mem_of_superset hR (fun v (hv : ‖y v‖ < a) =>
      show ‖y v‖ ≤ max a b from (lt_of_lt_of_le hv (le_max_left _ _)).le)

lemma exit_gt_imp (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (w : Ω)
    (hr : ∀ t, ContinuousWithinAt (fun s => X s w) (Set.Ici t) t)
    (hl : ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 a))
    {r : ℝ} {s0 : ℝ≥0} (h : (s0 : WithTop ℝ≥0) < diffusionExit X r w) :
    ∃ c < r, ∀ u, u ≤ s0 → ‖X u w‖ ≤ c := by
  have hnot : ∀ u, u ≤ s0 → ‖X u w‖ < r ∧
      (0 < u → ‖Function.leftLim (fun s => X s w) u‖ < r) := by
    intro u hu
    have hle : ∀ hyp : r ≤ ‖X u w‖ ∨ (0 < u ∧ r ≤ ‖Function.leftLim (fun s => X s w) u‖),
        False := by
      intro hyp
      have : diffusionExit X r w ≤ u := sInf_le ⟨u, rfl, hyp⟩
      exact absurd (lt_of_le_of_lt this (lt_of_le_of_lt (by exact_mod_cast hu) h))
        (lt_irrefl _)
    refine ⟨not_le.1 (fun h' => hle (Or.inl h')), fun hu0 => not_le.1
      (fun h' => hle (Or.inr ⟨hu0, h'⟩))⟩
  have hK : IsCompact (Set.Iic s0) := by rw [← Set.Icc_bot]; exact isCompact_Icc
  have := hK.induction_on (p := fun S => ∃ c < r, ∀ v ∈ S, ‖X v w‖ ≤ c)
    ⟨r - 1, by linarith, by simp⟩
    (fun S T hST ⟨c, hc, hT⟩ => ⟨c, hc, fun v hv => hT v (hST hv)⟩)
    (fun S T ⟨c, hc, hS⟩ ⟨c', hc', hT⟩ => ⟨max c c', max_lt hc hc', fun v hv => by
      rcases hv with hv | hv
      · exact (hS v hv).trans (le_max_left _ _)
      · exact (hT v hv).trans (le_max_right _ _)⟩)
    (fun x hx => by
      obtain ⟨c, hc, hev⟩ := local_bound hr hl x (hnot x hx).1 (hnot x hx).2
      exact ⟨{v | ‖X v w‖ ≤ c}, mem_nhdsWithin_of_mem_nhds hev, c, hc, fun v hv => hv⟩)
  obtain ⟨c, hc, hS⟩ := this
  exact ⟨c, hc, fun u hu => hS u hu⟩

lemma measurableSet_exit_gt [MeasurableSpace Ω] (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hXmeas : ∀ t, Measurable (X t)) (hXpath : HasCadlagPaths X) (r : ℝ) (s0 : ℝ≥0) :
    MeasurableSet {w | (s0 : WithTop ℝ≥0) < diffusionExit X r w} := by
  have hpm : Measurable (fun w : Ω => fun s => X s w) := measurable_pi_lambda _ hXmeas
  have heq : {w | (s0 : WithTop ℝ≥0) < diffusionExit X r w} =
      ⋃ q : {q : ℚ // (q : ℝ) < r},
        (fun w : Ω => fun s => X s w) ⁻¹' (evGt (fun x => ‖x‖) (q : ℝ) s0)ᶜ := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_compl_iff]
    constructor
    · intro h
      obtain ⟨c, hc, hb⟩ := exit_gt_imp X w (hXpath w).1 (hXpath w).2 h
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hc
      refine ⟨⟨q, hq2⟩, ?_⟩
      rw [mem_evGt_iff (hXpath w).1 continuous_norm]
      rintro ⟨t, ht, hlt⟩
      linarith [hb t ht]
    · rintro ⟨⟨q, hq⟩, hmem⟩
      rw [mem_evGt_iff (hXpath w).1 continuous_norm] at hmem
      refine lt_exit_of_le X w (hXpath w).1 (hXpath w).2 hq (fun u hu => ?_)
      by_contra hcon
      exact hmem ⟨u, hu, not_le.1 hcon⟩
  rw [heq]
  exact MeasurableSet.iUnion fun q =>
    ((measurableSet_evGt continuous_norm (q : ℝ) s0).compl).preimage hpm

noncomputable def dy (k : ℕ) (u : ℝ≥0) : ℝ≥0 := (⌈(u : ℝ) * 2 ^ k⌉₊ : ℝ≥0) / 2 ^ k

lemma dyadic_tendsto (u : ℝ≥0) :
    Tendsto (fun m : ℕ => dy m u) atTop (𝓝[Set.Ici u] u) := by
  unfold dy
  set g : ℕ → ℝ≥0 → ℝ≥0 := fun m u => (⌈(u : ℝ) * 2 ^ m⌉₊ : ℝ≥0) / 2 ^ m with hg
  have hge : ∀ m, u ≤ g m u := by
    intro m
    rw [← NNReal.coe_le_coe, hg]
    simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
    rw [le_div_iff₀ (by positivity)]
    exact Nat.le_ceil _
  have hle : ∀ m, (g m u : ℝ) ≤ u + 1 / 2 ^ m := by
    intro m
    rw [hg]
    simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
    rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity)]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  show Tendsto (fun m => g m u) atTop (𝓝[Set.Ici u] u)
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hge⟩
  rw [← NNReal.tendsto_coe]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun m => NNReal.coe_le_coe.2 (hge m)) hle
  have : Tendsto (fun m : ℕ => (u : ℝ) + 1 / 2 ^ m) atTop (𝓝 (u + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
  simpa using this

end exit

end EthierKurtz.Iaux

open EthierKurtz EthierKurtz.Iaux

theorem solution {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (hXmeas : ∀ t, Measurable (X t))
    (hXpath : HasCadlagPaths X) (r : ℝ) :
    (∀ t, Measurable (stoppedProcess X (diffusionExit X r) t)) ∧
    HasCadlagPaths (stoppedProcess X (diffusionExit X r)) := by
  set τ := diffusionExit X r with hτ_def
  refine ⟨fun t => ?_, fun w => ?_⟩
  · set m : Ω → ℝ≥0 := fun w => (min (t : WithTop ℝ≥0) (τ w)).untopA with hm_def
    have hm_coe : ∀ w, ((m w : ℝ≥0) : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (τ w) := by
      intro w
      simp only [hm_def]
      cases h : τ w with
      | top => rw [min_top_right]; rfl
      | coe x => rw [← WithTop.coe_min]; rfl
    have hm : Measurable m := by
      refine measurable_of_Ioi fun s => ?_
      by_cases hst : s < t
      · convert measurableSet_exit_gt X hXmeas hXpath r s using 1
        ext w
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq]
        rw [← WithTop.coe_lt_coe, hm_coe, lt_min_iff]
        exact ⟨fun h => h.2, fun h => ⟨by exact_mod_cast hst, h⟩⟩
      · convert MeasurableSet.empty
        ext w
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false]
        intro hsw
        have h1 : m w ≤ t := by
          have := hm_coe w ▸ (min_le_left (t : WithTop ℝ≥0) (τ w))
          exact_mod_cast this
        exact hst (lt_of_lt_of_le hsw h1)
    show Measurable (fun w => X (m w) w)
    clear_value m
    have hgm : ∀ k : ℕ, Measurable (fun w => X (dy k (m w)) w) := by
      intro k
      have h1 : Measurable (fun w => ⌈((m w : ℝ≥0) : ℝ) * 2 ^ k⌉₊) :=
        ((measurable_coe_nnreal_real.comp hm).mul_const _).nat_ceil
      have h2 : Measurable (fun p : Ω × ℕ => X ((p.2 : ℝ≥0) / 2 ^ k) p.1) := by
        apply measurable_from_prod_countable_left
        intro j
        exact hXmeas ((j : ℝ≥0) / 2 ^ k)
      have h4 := Measurable.comp (g := fun p : Ω × ℕ => X ((p.2 : ℝ≥0) / 2 ^ k) p.1)
        (f := fun w => (w, ⌈((m w : ℝ≥0) : ℝ) * 2 ^ k⌉₊)) h2 (measurable_id.prodMk h1)
      have e : (fun w => X (dy k (m w)) w) = (fun p : Ω × ℕ => X ((p.2 : ℝ≥0) / 2 ^ k) p.1) ∘
          (fun w => (w, ⌈((m w : ℝ≥0) : ℝ) * 2 ^ k⌉₊)) := by
        funext w; simp only [Function.comp, dy]
      rw [e]; exact h4
    refine measurable_of_tendsto_metrizable hgm (tendsto_pi_nhds.2 fun w => ?_)
    exact ((hXpath w).1 (m w)).tendsto.comp (dyadic_tendsto (m w))
  · cases h : τ w with
    | top =>
      have : (fun s => stoppedProcess X τ s w) = fun s => X s w := by
        funext s
        show X (min (s : WithTop ℝ≥0) (τ w)).untopA w = X s w
        rw [h, min_top_right]; rfl
      rw [this]
      exact hXpath w
    | coe x =>
      have : (fun s => stoppedProcess X τ s w) = fun s => X (min s x) w := by
        funext s
        show X (min (s : WithTop ℝ≥0) (τ w)).untopA w = X (min s x) w
        rw [h, ← WithTop.coe_min]; rfl
      rw [this]
      refine ⟨fun v => ?_, fun v hv => ?_⟩
      · exact ContinuousWithinAt.comp (f := fun s => min s x) (g := fun u => X u w)
          ((hXpath w).1 (min v x))
          ((Continuous.min continuous_id continuous_const :
            Continuous fun v' : ℝ≥0 => min v' x).continuousWithinAt)
          (fun v' (hv' : v ≤ v') => (min_le_min_right x hv' : min v x ≤ min v' x))
      · by_cases hvx : v ≤ x
        · obtain ⟨a, ha⟩ := (hXpath w).2 v hv
          refine ⟨a, ha.congr' ?_⟩
          filter_upwards [self_mem_nhdsWithin] with v' hv'
          show X v' w = X (min v' x) w
          rw [min_eq_left (le_trans (le_of_lt hv') hvx)]
        · push Not at hvx
          refine ⟨X x w, tendsto_const_nhds.congr' ?_⟩
          filter_upwards [Ioo_mem_nhdsLT hvx] with v' hv'
          show X x w = X (min v' x) w
          rw [min_eq_right hv'.1.le]
