-- Prove2me | solution 1 for EthierKurtz.diffusionExit_isStoppingTime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:50:27.154104+00:00
-- url     : https://prove2.me/submissions/2212f857-f135-4cec-9bb3-8043d55f833f

import Definitions.hex_34.hex_f7.Def_EthierKurtz_HasCadlagPaths
import Definitions.hex_31.hex_ed.Def_EthierKurtz_diffusionExit

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace EthierKurtz.Xaux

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

end EthierKurtz.Xaux

open EthierKurtz EthierKurtz.Xaux

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : ∀ t, Measurable[ℱ t] (X t)) (hXpath : HasCadlagPaths X) (r : ℝ) :
    IsStoppingTime ℱ (diffusionExit X r) := by
  intro t
  -- `{t < τ}` is a countable union of `ℱ t`-measurable events
  have hgt : MeasurableSet[ℱ t] {w | (t : WithTop ℝ≥0) < diffusionExit X r w} := by
    have heq : {w | (t : WithTop ℝ≥0) < diffusionExit X r w} =
        ⋃ q : {q : ℚ // (q : ℝ) < r},
          ({w | ‖X t w‖ ≤ (q : ℝ)} ∩ ⋂ q' : ℚ,
            {w | (q' : ℝ).toNNReal ≤ t → ‖X (q' : ℝ).toNNReal w‖ ≤ (q : ℝ)}) := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · intro h
        obtain ⟨c, hc, hb⟩ := exit_gt_imp X w (hXpath w).1 (hXpath w).2 h
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hc
        exact ⟨⟨q, hq2⟩, (hb t le_rfl).trans hq1.le,
          fun q' hq' => (hb _ hq').trans hq1.le⟩
      · rintro ⟨⟨q, hq⟩, h1, h2⟩
        refine lt_exit_of_le X w (hXpath w).1 (hXpath w).2 hq (fun u hu => ?_)
        by_contra hcon
        push Not at hcon
        have hex : ∃ s, s ≤ t ∧ (q : ℝ) < ‖X s w‖ := ⟨u, hu, hcon⟩
        rw [exists_lt_iff_rat (hXpath w).1 continuous_norm] at hex
        rcases hex with h | ⟨q', hq', h⟩
        · exact absurd h1 (not_le.2 h)
        · exact absurd (h2 q' hq') (not_le.2 h)
    rw [heq]
    refine MeasurableSet.iUnion (m := ℱ t) fun q => ?_
    refine MeasurableSet.inter (m := ℱ t) ((continuous_norm.measurable.comp (hX t)) measurableSet_Iic)
      (MeasurableSet.iInter (m := ℱ t) fun q' => ?_)
    by_cases hq' : (q' : ℝ).toNNReal ≤ t
    · simp only [hq', true_implies]
      exact (continuous_norm.measurable.comp ((hX _).mono (ℱ.mono hq') le_rfl))
        measurableSet_Iic
    · simp only [hq', false_implies, Set.setOf_true]
      exact MeasurableSet.univ (m := ℱ t)
  have : {w | diffusionExit X r w ≤ (t : WithTop ℝ≥0)} =
      {w | (t : WithTop ℝ≥0) < diffusionExit X r w}ᶜ := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
  rw [this]
  exact MeasurableSet.compl (m := ℱ t) hgt
