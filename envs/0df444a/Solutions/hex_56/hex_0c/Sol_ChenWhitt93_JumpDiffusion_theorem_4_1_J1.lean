-- Prove2me | solution 1 for ChenWhitt93.JumpDiffusion.theorem_4_1_J1
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T11:48:26.690695+00:00
-- url     : https://prove2.me/submissions/49e5b64d-11cc-47e2-8d4d-15a04428471a

import Mathlib
import Definitions.hex_b1.hex_5a.Def_ChenWhitt93_JumpDiffusion_HeavyTraffic
import Definitions.hex_a8.hex_02.Def_ChenWhitt93_JumpDiffusion_M1
import Theorems.hex_1c.hex_55.Thm_ChenWhitt93_JumpDiffusion_downScaled_at_nonjump

set_option autoImplicit false


open Filter Topology MeasureTheory

namespace ChenWhitt93.JumpDiffusion

-- The conditional-kernel construction is from the accepted Prove2Me proof of Theorem 5.2,
-- submission 68259307-f01e-4cdc-b2dd-1842dac43eff.
theorem couple_with_countable_code : ∀ (E G : Type) [MeasurableSpace E] [MeasurableSpace G] [StandardBorelSpace G] [Nonempty G]
    (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (Q : Measure Ω₀) (_ : IsProbabilityMeasure Q)
    (V : ℕ → Ω₀ → E) (_ : ∀ n, Measurable (V n)) (ρ : ℕ → Measure (E × G)) (_ : ∀ n, IsFiniteMeasure (ρ n)),
    ∃ (Q₁ : Measure (Ω₀ × (ℕ → unitInterval))) (W : ℕ → Ω₀ × (ℕ → unitInterval) → G),
      IsProbabilityMeasure Q₁ ∧ (∀ n, Measurable (W n)) ∧ Q₁.map Prod.fst = Q ∧
      ∀ n, (ρ n).fst = Q.map (V n) → Q₁.map (fun w => (V n w.1, W n w)) = ρ n := by
  intro E G _ _ _ _ Ω₀ mΩ₀ Q hQ V hV ρ hρ
  have hf := fun n => ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval ((ρ n).condKernel)
  choose f hfm hfmap using hf
  let ν : Measure (ℕ → unitInterval) := Measure.infinitePi (fun _ => (volume : Measure unitInterval))
  refine ⟨Q.prod ν, fun n w => f n (V n w.1) (w.2 n), inferInstance, ?_, ?_, ?_⟩
  · intro n
    exact (hfm n).comp (((hV n).comp measurable_fst).prodMk ((measurable_pi_apply n).comp measurable_snd))
  · rw [Measure.map_fst_prod]; simp
  · intro n hn
    have hev : ν.map (fun u => u n) = volume := Measure.infinitePi_map_eval _ n
    have hmeasW : Measurable (fun w : Ω₀ × (ℕ → unitInterval) => f n (V n w.1) (w.2 n)) :=
      (hfm n).comp (((hV n).comp measurable_fst).prodMk ((measurable_pi_apply n).comp measurable_snd))
    have hm : Measurable (fun w : Ω₀ × (ℕ → unitInterval) => (V n w.1, f n (V n w.1) (w.2 n))) :=
      ((hV n).comp measurable_fst).prodMk hmeasW
    have key : ((ρ n).fst.compProd (ρ n).condKernel) = ρ n := (ρ n).disintegrate _
    rw [← key, hn]
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    rw [lintegral_map hg hm, lintegral_prod (fun w : Ω₀ × (ℕ → unitInterval) => g (V n w.1, f n (V n w.1) (w.2 n))) ((hg.comp hm).aemeasurable),
      Measure.lintegral_compProd hg, lintegral_map hg.lintegral_kernel_prod_right' (hV n)]
    refine lintegral_congr fun ω => ?_
    dsimp only
    rw [← hfmap n (V n ω), ← hev, Measure.map_map (hfm n).of_uncurry_left (measurable_pi_apply n)]
    exact (lintegral_map (f := fun b => g (V n ω, b)) (hg.comp measurable_prodMk_left)
      ((hfm n).of_uncurry_left.comp (measurable_pi_apply n))).symm

noncomputable instance : MeasurableSpace C(ℝ,ℝ) := borel _
instance : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

/-- Countably many evaluations determine the Borel measurable continuous path. -/
theorem continuousMap_measurable_eval {Ω : Type*} [MeasurableSpace Ω] (x : Ω → C(ℝ,ℝ))
    (hx : ∀ q : ℚ, Measurable (fun ω => x ω q)) : Measurable x := by
  let ev (f : C(ℝ,ℝ)) (q : ℚ) := f q
  have hev : Measurable ev := measurable_pi_lambda _ fun q => (continuous_eval_const (q:ℝ)).measurable
  have hE : MeasurableEmbedding ev := hev.measurableEmbedding (by
    intro f g h
    apply ContinuousMap.ext
    exact congr_fun ((Rat.denseRange_cast (𝕜 := ℝ)).equalizer f.continuous g.continuous
      (funext fun q => congr_fun h q)))
  have hh : Measurable (fun ω => hE.invFun (ev (x ω))) := hE.measurable_invFun.comp (measurable_pi_lambda _ hx)
  convert hh using 1
  exact (funext fun ω => hE.leftInverse_invFun (x ω)).symm

/-- Package a path which is almost surely continuous on nonnegative times as a random continuous
map by extending continuously to negative times and using zero on a measurable null set. -/
theorem package_continuous_path {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω)
    (x : Ω → ℝ → ℝ) (hm : ∀ t, 0 ≤ t → Measurable (fun ω => x ω t))
    (hc : ∀ᵐ ω ∂Pr, ContinuousOn (x ω) (Set.Ici 0)) :
    ∃ X : Ω → C(ℝ,ℝ), Measurable X ∧ ∀ᵐ ω ∂Pr, ∀ t, X ω t = x ω (max 0 t) := by
  classical
  obtain ⟨s,hs,hsm,hs0⟩ := exists_measurable_superset_of_null (ae_iff.1 hc)
  have hg (ω : Ω) (hω : ω ∉ s) : ContinuousOn (x ω) (Set.Ici 0) := by
    by_contra h
    exact hω (hs h)
  let X (ω : Ω) : C(ℝ,ℝ) := if hω : ω ∈ s then 0 else
    ⟨fun t => x ω (max 0 t),continuousOn_univ.1 ((hg ω hω).comp
      (continuous_const.max continuous_id).continuousOn (fun _ _ => Set.mem_Ici.2 (le_max_left _ _)))⟩
  have hX (t : ℝ) : (fun ω => X ω t) = s.piecewise (fun _ => 0) (fun ω => x ω (max 0 t)) := by
    funext ω
    by_cases hω : ω ∈ s <;> simp [X,Set.piecewise,hω]
  refine ⟨X,continuousMap_measurable_eval X (fun q => ?_),?_⟩
  · rw [hX q]
    exact measurable_const.piecewise hsm (hm _ (le_max_left _ _))
  · have hae : ∀ᵐ ω ∂Pr, ω ∉ s := ae_iff.2 (by simpa using hs0)
    filter_upwards [hae] with ω hω t
    simp [X,hω]

/-- Extend countable values by the minimum of the values at strictly later rational times.
The minimum exists even for arbitrary input. -/
noncomputable def countFromRationals (f : ℚ → ℕ) (t : ℝ) : ℕ :=
  sInf (f '' {q : ℚ | t < (q:ℝ)})

private theorem countFromRationals_attains (f : ℚ → ℕ) (t : ℝ) :
    ∃ q : ℚ, t < (q:ℝ) ∧ f q = countFromRationals f t := by
  have hnon : (f '' {q : ℚ | t < (q:ℝ)}).Nonempty := by
    obtain ⟨q,hq,_⟩ := exists_rat_btwn (lt_add_one t)
    exact ⟨f q,q,hq,rfl⟩
  exact Nat.sInf_mem hnon

private theorem countFromRationals_le (f : ℚ → ℕ) {t : ℝ} {q : ℚ} (h : t < (q:ℝ)) :
    countFromRationals f t ≤ f q := Nat.sInf_le ⟨q,h,rfl⟩

theorem countFromRationals_mono (f : ℚ → ℕ) : Monotone (countFromRationals f) := by
  intro s t hst
  obtain ⟨q,hq,he⟩ := countFromRationals_attains f t
  rw [← he]
  exact countFromRationals_le f (hst.trans_lt hq)

theorem countFromRationals_right (f : ℚ → ℕ) (t : ℝ) :
    ∀ᶠ s in 𝓝[≥] t, countFromRationals f s = countFromRationals f t := by
  obtain ⟨q,hq,hq'⟩ := countFromRationals_attains f t
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hq), self_mem_nhdsWithin] with s hs hs'
  exact le_antisymm ((countFromRationals_le f hs).trans_eq hq') (countFromRationals_mono f hs')

theorem countFromRationals_eq (f : ℝ → ℕ) (hm : MonotoneOn f (Set.Ici 0))
    (hr : ∀ t, 0 ≤ t → ContinuousWithinAt (fun s => (f s:ℝ)) (Set.Ici t) t)
    (t : ℝ) (ht : 0 ≤ t) :
    countFromRationals (fun q => f q) t = f t := by
  obtain ⟨q,hq,he⟩ := countFromRationals_attains (fun q => f q) t
  apply le_antisymm _ (he ▸ hm ht (ht.trans hq.le) hq.le)
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousWithinAt_iff.1 (hr t ht) 1 zero_lt_one
  obtain ⟨p,hpt,hpδ⟩ := exists_rat_btwn (lt_add_of_pos_right t hδ)
  have hdist : dist (p:ℝ) t < δ := by
    rw [Real.dist_eq,abs_of_pos (sub_pos.2 hpt)]
    linarith
  have hval := hnear hpt.le hdist
  have hmon := hm ht (ht.trans hpt.le) hpt.le
  have heq : f p = f t := by
    by_contra hne
    have hh : (f t:ℝ) + 1 ≤ (f p:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (lt_of_le_of_ne hmon (Ne.symm hne)))
    rw [Real.dist_eq] at hval
    linarith [(abs_lt.1 hval).2]
  exact (countFromRationals_le _ hpt).trans_eq heq

theorem measurable_countFromRationals :
    Measurable (fun p : (ℚ → ℕ) × ℝ => countFromRationals p.1 p.2) := by
  apply measurable_to_countable'
  intro k
  have hle (k : ℕ) : MeasurableSet {p : (ℚ → ℕ) × ℝ | countFromRationals p.1 p.2 ≤ k} := by
    have he : {p : (ℚ → ℕ) × ℝ | countFromRationals p.1 p.2 ≤ k} =
        ⋃ q : ℚ, {p | p.2 < (q:ℝ) ∧ p.1 q ≤ k} := by
      ext p
      constructor
      · intro hp
        obtain ⟨q,hq,he⟩ := countFromRationals_attains p.1 p.2
        exact Set.mem_iUnion.2 ⟨q,hq,he ▸ hp⟩
      · intro hp
        obtain ⟨q,hq,hk⟩ := Set.mem_iUnion.1 hp
        exact (countFromRationals_le _ hq).trans hk
    rw [he]
    exact MeasurableSet.iUnion (fun q => (measurableSet_lt measurable_snd measurable_const).inter
      (measurableSet_le ((measurable_pi_apply q).comp measurable_fst) measurable_const))
  have hlt : MeasurableSet {p : (ℚ → ℕ) × ℝ | countFromRationals p.1 p.2 < k} := by
    cases k with
    | zero => simp
    | succ k => simpa only [Nat.lt_succ_iff] using hle k
  change MeasurableSet {p : (ℚ → ℕ) × ℝ | countFromRationals p.1 p.2 = k}
  convert (hle k).diff hlt using 1
  ext p
  simp only [Set.mem_setOf_eq,Set.mem_diff]
  omega

end ChenWhitt93.JumpDiffusion


open Filter Topology MeasureTheory
open scoped NNReal

namespace ChenWhitt93.JumpDiffusion

/-- The cumulative volume of a fixed set over nonnegative times is nondecreasing and
1-Lipschitz. The bound also holds for sets given by an outer measure. -/
theorem cumulativeVolume_monotone_lipschitz (S : Set ℝ) :
    let y (t : ℝ) := volume.real (Set.Icc 0 t ∩ S)
    Monotone y ∧ LipschitzWith 1 y := by
  let A (t : ℝ) := Set.Icc 0 t ∩ S
  change Monotone (fun t => volume.real (A t)) ∧ LipschitzWith 1 (fun t => volume.real (A t))
  have hfinite (t : ℝ) : volume (A t) ≠ ⊤ := by
    have hle : volume (A t) ≤ volume (Set.Icc 0 t) := measure_mono Set.inter_subset_left
    exact ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) hle
  have hmono : Monotone (fun t => volume.real (A t)) := by
    intro s t hst
    exact measureReal_mono (fun _ hx => ⟨⟨hx.1.1, hx.1.2.trans hst⟩, hx.2⟩) (hfinite t)
  have hinc (s t : ℝ) (hst : s ≤ t) : volume.real (A t) ≤ volume.real (A s) + (t-s) := by
    have hsub : A t ⊆ A s ∪ Set.Ioc s t := by
      intro v hv
      by_cases hs : v ≤ s
      · exact Or.inl ⟨⟨hv.1.1,hs⟩,hv.2⟩
      · exact Or.inr ⟨lt_of_not_ge hs,hv.1.2⟩
    have hfinUnion : volume (A s ∪ Set.Ioc s t) ≠ ⊤ := by
      apply ne_top_of_le_ne_top _ (measure_union_le _ _)
      simp [hfinite, Real.volume_Ioc]
    calc
      volume.real (A t) ≤ volume.real (A s ∪ Set.Ioc s t) := measureReal_mono hsub hfinUnion
      _ ≤ volume.real (A s) + volume.real (Set.Ioc s t) := measureReal_union_le _ _
      _ = volume.real (A s) + (t-s) := by rw [Real.volume_real_Ioc_of_le hst]
  refine ⟨hmono, LipschitzWith.of_dist_le_mul fun s t => ?_⟩
  change dist (volume.real (A s)) (volume.real (A t)) ≤ (1 : ℝ) * dist s t
  wlog hst : s ≤ t generalizing s t
  · simpa only [dist_comm] using this t s (le_of_not_ge hst)
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (hmono hst)),
    abs_of_nonpos (sub_nonpos.2 hst), one_mul]
  linarith [hinc s t hst]

/-- Cumulative down time is nondecreasing and 1-Lipschitz. -/
theorem downTime_monotone_lipschitz {J : ℕ} (I : Interruptions J) (j : Fin J) :
    Monotone (I.downTime j) ∧ LipschitzWith 1 (I.downTime j) :=
  cumulativeVolume_monotone_lipschitz {s | I.IsDown j s}

theorem downScaled_monotone_continuous {J : ℕ} (I : Interruptions J) (j : Fin J) (n : ℕ) :
    Monotone (fun t => downScaled I n t j) ∧ Continuous (fun t => downScaled I n t j) := by
  have h := downTime_monotone_lipschitz I j
  refine ⟨?_, ?_⟩
  · intro s t hst
    exact div_le_div_of_nonneg_right (h.1 (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n)))
      (Real.sqrt_nonneg _)
  · exact (h.2.continuous.comp (continuous_const.mul continuous_id)).div_const _

private theorem countHat_eq_cut {J : ℕ} (u : Fin J → ℕ → ℝ) (j : Fin J)
    (hu : ∀ k, 0 ≤ u j k) {m : ℕ} {t : ℝ}
    (hlo : (∑ k ∈ Finset.range m, u j k) ≤ t)
    (hhi : t < ∑ k ∈ Finset.range (m+1), u j k) :
    countHat u j t = m := by
  have hmono : Monotone (fun m => ∑ k ∈ Finset.range m, u j k) := by
    apply monotone_nat_of_le_succ
    intro k
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (hu k)
  have hupper : ∀ v : ℕ, (∑ k ∈ Finset.range v, u j k) ≤ t → v ≤ m := by
    intro v hv
    by_contra! hmv
    exact (not_le_of_gt (hhi.trans_le (hmono (Nat.succ_le_of_lt hmv)))) hv
  unfold countHat
  exact le_antisymm (csSup_le ⟨m,hlo⟩ hupper) (le_csSup ⟨m,hupper⟩ hlo)

private theorem exists_countHat_cut {J : ℕ} (u : Fin J → ℕ → ℝ) (j : Fin J)
    (hsum : Tendsto (fun m => ∑ k ∈ Finset.range m, u j k) atTop atTop)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ m : ℕ, (∑ k ∈ Finset.range m, u j k) ≤ t ∧
      t < ∑ k ∈ Finset.range (m+1), u j k := by
  obtain ⟨l,hl⟩ := (hsum.eventually_gt_atTop t).exists
  have hex : ∃ l : ℕ, t < ∑ k ∈ Finset.range l, u j k := ⟨l,hl⟩
  have hfind := Nat.find_spec hex
  cases hm : Nat.find hex with
  | zero => simp [hm, not_lt_of_ge ht] at hfind
  | succ m =>
    exact ⟨m, le_of_not_gt (Nat.find_min hex (by omega)), by simpa only [hm] using hfind⟩

private theorem positive_set_cut_bdd {J : ℕ} (u : Fin J → ℕ → ℝ) (j : Fin J) (t : ℝ)
    (hsum : Tendsto (fun m => ∑ k ∈ Finset.range m, u j k) atTop atTop) :
    BddAbove {m | (∑ k ∈ Finset.range m, u j k) ≤ t} := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hsum.eventually_gt_atTop t)
  exact ⟨m,fun v hv => le_of_not_ge fun hmv => (not_le_of_gt (hm v hmv)) hv⟩

/-- With nonnegative durations the limit down time is nondecreasing and is locally constant
to the right at every nonnegative time. -/
theorem downHat_mono_right {J : ℕ} (u d : Fin J → ℕ → ℝ) (j : Fin J)
    (hu : ∀ k, 0 ≤ u j k) (hd : ∀ k, 0 ≤ d j k)
    (hsum : Tendsto (fun m => ∑ k ∈ Finset.range m, u j k) atTop atTop) :
    Monotone (fun t => downHat u d t j) ∧
      ∀ t, 0 ≤ t → ContinuousWithinAt (fun s => downHat u d s j) (Set.Ici t) t := by
  have hnonneg (t : ℝ) : 0 ≤ downHat u d t j := Finset.sum_nonneg fun k _ => hd k
  constructor
  · intro s t hst
    by_cases hs : 0 ≤ s
    · have hne : {m : ℕ | (∑ k ∈ Finset.range m, u j k) ≤ s}.Nonempty := ⟨0,by simpa using hs⟩
      have ht : countHat u j s ≤ countHat u j t :=
        csSup_le_csSup (positive_set_cut_bdd u j t hsum) hne (fun _ hv => hv.trans hst)
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.2 ht) (fun k _ _ => hd k)
    · have hempty : {m : ℕ | (∑ k ∈ Finset.range m, u j k) ≤ s} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro m hm
        exact hs ((Finset.sum_nonneg fun k _ => hu k).trans hm)
      simpa [downHat, countHat, hempty]
        using hnonneg t
  · intro t ht
    obtain ⟨m,hlo,hhi⟩ := exists_countHat_cut u j hsum ht
    have hcount := countHat_eq_cut u j hu hlo hhi
    apply continuousWithinAt_const.congr_of_eventuallyEq (f := fun _ => downHat u d t j)
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hhi), self_mem_nhdsWithin] with s h₁ h₂
      have hc := countHat_eq_cut u j hu (hlo.trans h₂) h₁
      simp only [downHat, hc, hcount]
    · rfl

end ChenWhitt93.JumpDiffusion


open Filter Topology MeasureTheory Matrix

namespace ChenWhitt93.JumpDiffusion

/-- The nonnegative running deficit for the one-dimensional reflection problem. -/
noncomputable def runningDeficit (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup (insert 0 ((fun s => -x s) '' Set.Icc 0 t))

private theorem runningDeficit_eq_of_upper_and_contact
    (x y z : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hbalance : ∀ s, 0 ≤ s → z s = x s + c * y s ∧ 0 ≤ z s)
    (hyn : ∀ s, 0 ≤ s → 0 ≤ y s) (hym : MonotoneOn y (Set.Ici 0))
    (hcontact : ∀ t a : ℝ, 0 ≤ t → 0 ≤ a →
      (∀ s ∈ Set.Icc 0 t, a < y s → 0 < z s) → y t ≤ a)
    (t : ℝ) (ht : 0 ≤ t) :
    c * y t = runningDeficit x t := by
  let S : Set ℝ := insert 0 ((fun s => -x s) '' Set.Icc 0 t)
  have h0 : 0 ∈ S := Set.mem_insert _ _
  have hupper : ∀ a ∈ S, a ≤ c * y t := by
    intro a ha
    rcases (Set.mem_insert_iff.1 ha) with rfl | ⟨s,hs,rfl⟩
    · exact mul_nonneg hc.le (hyn t ht)
    · have hz := hbalance s hs.1
      have hy := mul_le_mul_of_nonneg_left (hym hs.1 ht hs.2) hc.le
      linarith
  have hbd : BddAbove S := ⟨c * y t, hupper⟩
  have hsup : 0 ≤ sSup S := le_csSup hbd h0
  have hpre : sSup S ≤ c * y t := csSup_le ⟨0,h0⟩ hupper
  have hpost : y t ≤ sSup S / c := by
    apply hcontact t (sSup S / c) ht (div_nonneg hsup hc.le)
    intro s hs hless
    have hdef : -x s ≤ sSup S := le_csSup hbd (Set.mem_insert_of_mem _ ⟨s,hs,rfl⟩)
    have hmul : sSup S < c * y s := by
      simpa only [mul_comm] using (div_lt_iff₀ hc).1 hless
    rw [(hbalance s hs.1).1]
    linarith
  change c * y t = sSup S
  exact le_antisymm (by simpa only [mul_comm] using (le_div_iff₀ hc).1 hpost) hpre

/-- The one-dimensional reflection regulator for a continuous idle clock. -/
theorem continuous_regulator_eq_runningDeficit (x y z : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hbalance : ∀ s, 0 ≤ s → z s = x s + c * y s ∧ 0 ≤ z s)
    (hzero : y 0 = 0) (hym : MonotoneOn y (Set.Ici 0))
    (hyc : ContinuousOn y (Set.Ici 0))
    (hflat : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      (∀ r ∈ Set.Ioc s t, 0 < z r) → y t = y s)
    (t : ℝ) (ht : 0 ≤ t) :
    c * y t = runningDeficit x t := by
  have hnonneg (s : ℝ) (hs : 0 ≤ s) : 0 ≤ y s := hzero ▸ hym (by simp) hs hs
  apply runningDeficit_eq_of_upper_and_contact x y z c hc hbalance hnonneg hym _ t ht
  intro t a ht ha hpos
  by_contra! hlt
  let b := (a + y t) / 2
  have hmid : b ∈ Set.Icc (y 0) (y t) := by
    rw [hzero]
    exact ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
  obtain ⟨s,hs,hys⟩ := intermediate_value_Icc ht (hyc.mono Set.Icc_subset_Ici_self) hmid
  have hf := hflat s t hs.1 hs.2 (fun r hr => hpos r ⟨hs.1.trans hr.1.le,hr.2⟩ (by
    have hle : y s ≤ y r := hym hs.1 (hs.1.trans hr.1.le) hr.1.le
    rw [hys] at hle
    dsimp [b] at hle
    linarith))
  rw [hys] at hf
  dsimp [b] at hf
  linarith

-- The Stieltjes contact argument follows Nickrobbins95’s Prove2Me proof of Proposition 2.3.
private theorem stieltjes_contact (F : StieltjesFunction ℝ) (z : ℝ → ℝ)
    (hzero : ∀ s < 0, F s = 0) (hsupport : F.measure {s | 0 ≤ s ∧ 0 < z s} = 0)
    (t a : ℝ) (ha : 0 ≤ a)
    (hpos : ∀ s ∈ Set.Icc 0 t, a < F s → 0 < z s) :
    F t ≤ a := by
  by_contra! hlt
  let S : Set ℝ := {s | s ≤ t ∧ a < F s}
  have htS : t ∈ S := ⟨le_rfl,hlt⟩
  have hsnonneg : ∀ s ∈ S, 0 ≤ s := by
    intro s hs
    by_contra! hs0
    have hl : a < F s := hs.2
    rw [hzero s hs0] at hl
    exact (not_lt_of_ge ha) hl
  have hsub : S ⊆ {s | 0 ≤ s ∧ 0 < z s} := by
    intro s hs
    exact ⟨hsnonneg s hs, hpos s ⟨hsnonneg s hs,hs.1⟩ hs.2⟩
  have hS0 : F.measure S = 0 := measure_mono_null hsub hsupport
  have hbd : BddBelow S := ⟨0,hsnonneg⟩
  let r := sInf S
  have hrt : r ≤ t := csInf_le hbd htS
  have hIoc : Set.Ioc r t ⊆ S := by
    intro s hs
    obtain ⟨v,hv,hvs⟩ := exists_lt_of_csInf_lt ⟨t,htS⟩ hs.1
    exact ⟨hs.2, hv.2.trans_le (F.mono hvs.le)⟩
  by_cases hrS : r ∈ S
  · have hIcc : Set.Icc r t ⊆ S := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with he | hlt
      · simpa [← he] using hrS
      · exact hIoc ⟨hlt,hs.2⟩
    have h0 := measure_mono_null hIcc hS0
    rw [StieltjesFunction.measure_Icc, ENNReal.ofReal_eq_zero] at h0
    have hleft : Function.leftLim F r ≤ a := by
      apply le_of_tendsto (F.mono.tendsto_leftLim r)
      apply eventually_nhdsWithin_of_forall
      intro s hs
      by_contra! hv
      exact (not_le_of_gt hs) (csInf_le hbd ⟨hs.le.trans hrt, hv⟩)
    linarith
  · have h0 := measure_mono_null hIoc hS0
    rw [StieltjesFunction.measure_Ioc, ENNReal.ofReal_eq_zero] at h0
    have ha' : F r ≤ a := by
      by_contra! hs
      exact hrS ⟨hrt,hs⟩
    linarith

theorem stieltjes_regulator_eq_runningDeficit (x z : ℝ → ℝ) (F : StieltjesFunction ℝ)
    (c : ℝ) (hc : 0 < c)
    (hbalance : ∀ s, 0 ≤ s → z s = x s + c * F s ∧ 0 ≤ z s)
    (hzero : ∀ s < 0, F s = 0) (hsupport : F.measure {s | 0 ≤ s ∧ 0 < z s} = 0)
    (t : ℝ) (ht : 0 ≤ t) :
    c * F t = runningDeficit x t := by
  have hn (s : ℝ) (hs : 0 ≤ s) : 0 ≤ F s := by
    rw [← hzero (-1) (by norm_num)]
    exact F.mono (by linarith)
  exact runningDeficit_eq_of_upper_and_contact x F z c hc hbalance hn (F.mono.monotoneOn _)
    (fun t a _ => stieltjes_contact F z hzero hsupport t a) t ht

/-- The scalar reflection specified in the mission has the usual running-supremum form. -/
theorem reflection_fin_one_regulator (P : Matrix (Fin 1) (Fin 1) ℝ)
    (x y z : ℝ → Fin 1 → ℝ)
    (hp : P 0 0 < 1)
    (h : IsReflection P.transpose x y z) (t : ℝ) (ht : 0 ≤ t) :
    (1 - P 0 0) * y t 0 = runningDeficit (fun s => x s 0) t := by
  obtain ⟨F,hF,hμ⟩ := h.2 0
  have hF' (s : ℝ) (hs : 0 ≤ s) : F s = y s 0 := by simpa [not_lt.mpr hs] using hF s
  rw [← hF' t ht]
  apply stieltjes_regulator_eq_runningDeficit _ (fun s => z s 0) F _ (sub_pos.2 hp)
    _ (fun s hs => by simp [hF,hs]) hμ t ht
  intro s hs
  obtain ⟨he,hn⟩ := h.1 s hs
  refine ⟨?_,hn 0⟩
  rw [hF' s hs,he]
  simp [Matrix.mulVec, dotProduct]

end ChenWhitt93.JumpDiffusion


open Filter Topology MeasureTheory Matrix
open scoped NNReal

namespace ChenWhitt93.JumpDiffusion

private theorem cumulativeVolume_increment (S : Set ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    volume.real (Set.Icc 0 t ∩ S) - volume.real (Set.Icc 0 s ∩ S) =
      volume.real (Set.Ioc s t ∩ S) := by
  have h₁ : (Set.Icc 0 t ∩ S) ∩ Set.Ioc s t = Set.Ioc s t ∩ S := by
    ext r
    constructor
    · exact fun hr => ⟨hr.2,hr.1.2⟩
    · exact fun hr => ⟨⟨⟨hs.trans hr.1.1.le,hr.1.2⟩,hr.2⟩,hr.1⟩
  have h₂ : (Set.Icc 0 t ∩ S) \ Set.Ioc s t = Set.Icc 0 s ∩ S := by
    ext r
    constructor
    · rintro ⟨⟨hr,hS⟩,hn⟩
      exact ⟨⟨hr.1, le_of_not_gt fun h => hn ⟨h,hr.2⟩⟩,hS⟩
    · rintro ⟨hr,hS⟩
      exact ⟨⟨⟨hr.1,hr.2.trans hst⟩,hS⟩,fun h => (not_lt_of_ge hr.2) h.1⟩
  have hfin : volume (Set.Icc 0 t ∩ S) ≠ ⊤ :=
    measure_ne_top_of_subset Set.inter_subset_left measure_Icc_lt_top.ne
  have h := measureReal_inter_add_sdiff (μ := volume) (s := Set.Icc 0 t ∩ S)
    (t := Set.Ioc s t) measurableSet_Ioc hfin
  rw [h₁,h₂] at h
  linarith

private theorem up_down_partition {J : ℕ} (I : Interruptions J) (hI : I.IsValid) (j : Fin J)
    (t : ℝ) (ht : 0 ≤ t) : I.IsUp j t ↔ ¬ I.IsDown j t := by
  have hstart (k : ℕ) : I.cycleStart j (k+1) =
      I.cycleStart j k + (I.up j k + I.down j k) := Finset.sum_range_succ _ _
  have hmono : Monotone (I.cycleStart j) := by
    apply monotone_nat_of_le_succ
    intro k
    rw [hstart]
    exact le_add_of_nonneg_right (add_nonneg (hI.1 j k).1 (hI.1 j k).2)
  constructor
  · rintro ⟨k,hk₁,hk₂⟩ ⟨l,hl₁,hl₂⟩
    rcases lt_trichotomy k l with hlt | rfl | hgt
    · have h := hmono (Nat.succ_le_of_lt hlt)
      rw [hstart] at h
      linarith [(hI.1 j k).2,(hI.1 j l).1]
    · linarith
    · have h := hmono (Nat.succ_le_of_lt hgt)
      linarith
  · intro hnd
    have hE : ∃ n, t < I.cycleStart j n := ((hI.2 j).eventually_gt_atTop t).exists
    have hfind := Nat.find_spec hE
    cases hn : Nat.find hE with
    | zero =>
      change t < I.cycleStart j (Nat.find hE) at hfind
      rw [hn] at hfind
      simp [Interruptions.cycleStart, not_lt_of_ge ht] at hfind
    | succ n =>
      have hlo : I.cycleStart j n ≤ t := le_of_not_gt (Nat.find_min hE (by omega))
      refine ⟨n,hlo,?_⟩
      by_contra! hh
      exact hnd ⟨n,hh,by simpa only [hn] using hfind⟩

private theorem measurableSet_isDown {J : ℕ} (I : Interruptions J) (j : Fin J) :
    MeasurableSet {s | I.IsDown j s} := by
  have heq : {s | I.IsDown j s} =
      ⋃ l, Set.Ico (I.cycleStart j l + I.up j l) (I.cycleStart j (l+1)) := by
    ext s
    simp [Interruptions.IsDown]
  rw [heq]
  exact MeasurableSet.iUnion (fun _ => measurableSet_Ico)

theorem queue_busyTime_continuous {J : ℕ} (χ : Fin J → Fin J → ℕ → Bool) (N : NetworkData J)
    (Z : ℝ → Fin J → ℤ) (B : ℝ → Fin J → ℝ) (hsol : IsQueueSolution χ N Z B)
    (j : Fin J) :
    MonotoneOn (fun t => B t j) (Set.Ici 0) ∧ ContinuousOn (fun t => B t j) (Set.Ici 0) := by
  let S := {s | 0 < Z s j ∧ N.IsUp j s}
  have h := cumulativeVolume_monotone_lipschitz S
  have heq (t : ℝ) (ht : t ∈ Set.Ici (0:ℝ)) :
      B t j = volume.real (Set.Icc 0 t ∩ S) := (hsol t ht j).2.2
  exact ⟨fun s hs t ht hst => by
      change B s j ≤ B t j
      rw [heq s hs, heq t ht]
      exact h.1 hst,
    h.2.continuous.continuousOn.congr heq⟩

theorem queue_idleTime_properties {J : ℕ} (χ : Fin J → Fin J → ℕ → Bool) (N : NetworkData J)
    (hN : N.IsValid χ) (Z : ℝ → Fin J → ℤ) (B : ℝ → Fin J → ℝ)
    (hsol : IsQueueSolution χ N Z B) (j : Fin J) :
    let y (t : ℝ) := idleTime N B t j
    y 0 = 0 ∧ MonotoneOn y (Set.Ici 0) ∧ ContinuousOn y (Set.Ici 0) ∧
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → (∀ t ∈ Set.Ioc a b, 0 < Z t j) → y b = y a := by
  let busy := {s | 0 < Z s j ∧ N.IsUp j s}
  let down := {s | N.IsDown j s}
  let y (t : ℝ) := idleTime N B t j
  have hB (t : ℝ) (ht : 0 ≤ t) : B t j = volume.real (Set.Icc 0 t ∩ busy) := (hsol t ht j).2.2
  have hD (t : ℝ) : N.downTime j t = volume.real (Set.Icc 0 t ∩ down) := rfl
  have hy0 : y 0 = 0 := by
    have h0 (S : Set ℝ) : volume.real (Set.Icc 0 0 ∩ S) = 0 := by
      have h : volume (Set.Icc (0 : ℝ) 0 ∩ S) ≤ volume (Set.Icc (0 : ℝ) 0) :=
        measure_mono Set.inter_subset_left
      rw [Real.volume_Icc, sub_self, ENNReal.ofReal_zero] at h
      change (volume (Set.Icc (0 : ℝ) 0 ∩ S)).toReal = 0
      rw [nonpos_iff_eq_zero.mp h, ENNReal.toReal_zero]
    unfold y idleTime Interruptions.upTime
    rw [hB 0 le_rfl,hD 0,h0 _,h0 _]
    ring
  have hinc (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      y b - y a = volume.real (Set.Ioc a b \ down) - volume.real (Set.Ioc a b ∩ busy) := by
    have hsum := measureReal_inter_add_sdiff (μ := volume) (s := Set.Ioc a b) (t := down)
      (measurableSet_isDown N.toInterruptions j) measure_Ioc_lt_top.ne
    rw [Real.volume_real_Ioc_of_le hab] at hsum
    have hBinc := cumulativeVolume_increment busy ha hab
    have hDinc := cumulativeVolume_increment down ha hab
    rw [← hB b (ha.trans hab), ← hB a ha] at hBinc
    rw [← hD b,← hD a] at hDinc
    unfold y idleTime Interruptions.upTime
    linarith
  have hsub (a b : ℝ) (ha : 0 ≤ a) : Set.Ioc a b ∩ busy ⊆ Set.Ioc a b \ down := by
    intro t ht
    have ht0 := ha.trans ht.1.1.le
    exact ⟨ht.1,(up_down_partition N.toInterruptions hN.1 j t ht0).1 ht.2.2⟩
  refine ⟨hy0, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    have hfin : volume (Set.Ioc a b \ down) ≠ ⊤ :=
      measure_ne_top_of_subset Set.sdiff_subset measure_Ioc_lt_top.ne
    exact sub_nonneg.1 ((hinc a b ha hab).symm ▸ sub_nonneg.2 (measureReal_mono (hsub a b ha) hfin))
  · exact (continuousOn_id.sub (downTime_monotone_lipschitz N.toInterruptions j).2.continuous.continuousOn).sub
      (queue_busyTime_continuous χ N Z B hsol j).2
  · intro a b ha hab hpos
    have he : Set.Ioc a b ∩ busy = Set.Ioc a b \ down := by
      refine Set.Subset.antisymm (hsub a b ha) ?_
      intro t ht
      exact ⟨ht.1,hpos t ht.1,(up_down_partition N.toInterruptions hN.1 j t
        (ha.trans ht.1.1.le)).2 ht.2⟩
    have h := hinc a b ha hab
    rw [he,sub_self] at h
    exact sub_eq_zero.1 h

theorem queue_fin_one_balance (χ : Fin 1 → Fin 1 → ℕ → Bool) (N : NetworkData 1)
    (Z : ℝ → Fin 1 → ℤ) (B : ℝ → Fin 1 → ℝ) (hsol : IsQueueSolution χ N Z B)
    (lam mu : Fin 1 → ℝ) (P : Matrix (Fin 1) (Fin 1) ℝ)
    (t : ℝ) (ht : 0 ≤ t) :
    (Z t 0 : ℝ) = freeProcess χ N lam mu P B t 0 +
      ((1 - P 0 0) * mu 0) * idleTime N B t 0 := by
  rw [(hsol t ht 0).2.1]
  push_cast
  simp only [freeProcess,xi,eta,idleTime,Interruptions.upTime,Fin.sum_univ_one]
  ring

theorem queue_fin_one_idle_regulator (χ : Fin 1 → Fin 1 → ℕ → Bool) (N : NetworkData 1)
    (hN : N.IsValid χ) (Z : ℝ → Fin 1 → ℤ) (B : ℝ → Fin 1 → ℝ)
    (hsol : IsQueueSolution χ N Z B) (lam mu : Fin 1 → ℝ) (P : Matrix (Fin 1) (Fin 1) ℝ)
    (hμ : 0 < mu 0) (hp : P 0 0 < 1) (t : ℝ) (ht : 0 ≤ t) :
    ((1 - P 0 0) * mu 0) * idleTime N B t 0 =
      runningDeficit (fun s => freeProcess χ N lam mu P B s 0) t := by
  obtain ⟨h0,hm,hc,hf⟩ := queue_idleTime_properties χ N hN Z B hsol 0
  apply continuous_regulator_eq_runningDeficit _ _ (fun s => (Z s 0 : ℝ)) _
    (mul_pos (sub_pos.2 hp) hμ) _ h0 hm hc _ t ht
  · exact fun s hs => ⟨queue_fin_one_balance χ N Z B hsol lam mu P s hs,
      Int.cast_nonneg (hsol s hs 0).1⟩
  · exact fun a b ha hab hz => hf a b ha hab (fun s hs => Int.cast_pos.1 (hz s hs))

end ChenWhitt93.JumpDiffusion


open Filter Topology MeasureTheory Matrix

namespace ChenWhitt93.JumpDiffusion

abbrev PreCode :=
  (ℚ → ℕ) × (ℚ → ℕ) × C(ℝ,ℝ) × (ℕ → Bool) × ℕ × (ℕ → ℝ × ℝ)

namespace PreCode

def chi (p : PreCode) : Fin 1 → Fin 1 → ℕ → Bool := fun _ _ k => p.2.2.2.1 k

noncomputable def net (p : PreCode) : NetworkData 1 where
  A t _ := countFromRationals p.1 t
  S t _ := countFromRationals p.2.1 t
  Z0 _ := p.2.2.2.2.1
  up _ k := (p.2.2.2.2.2 k).1
  down _ k := (p.2.2.2.2.2 k).2

noncomputable def B (p : PreCode) (t : ℝ) : Fin 1 → ℝ := fun _ => p.2.2.1 t

noncomputable def Z (p : PreCode) (t : ℝ) : Fin 1 → ℤ :=
  fun _ => (p.net.Z0 0 : ℤ) + (p.net.A t 0 : ℤ) +
    (routingCount p.chi 0 0 (p.net.S (p.B t 0) 0):ℤ) - (p.net.S (p.B t 0) 0:ℤ)

theorem measurable_up (k : ℕ) : Measurable (fun p : PreCode => p.net.up 0 k) :=
  measurable_fst.comp ((measurable_pi_apply k).comp (by fun_prop))

theorem measurable_down (k : ℕ) : Measurable (fun p : PreCode => p.net.down 0 k) :=
  measurable_snd.comp ((measurable_pi_apply k).comp (by fun_prop))

theorem measurable_cycleStart (k : ℕ) :
    Measurable (fun p : PreCode => p.net.cycleStart 0 k) := by
  change Measurable (fun p : PreCode => ∑ l ∈ Finset.range k, (p.net.up 0 l + p.net.down 0 l))
  exact Finset.measurable_fun_sum _ (fun l _ => (measurable_up l).add (measurable_down l))

theorem measurable_evalB : Measurable (fun p : PreCode × ℝ => p.1.B p.2 0) := by
  let φ (p : PreCode × ℝ) := (p.1.2.2.1,p.2)
  exact (continuous_eval : Continuous fun x : C(ℝ,ℝ) × ℝ => x.1 x.2).measurable.comp
    (show Measurable φ by dsimp [φ]; fun_prop)

theorem measurable_evalA : Measurable (fun p : PreCode × ℝ => p.1.net.A p.2 0) :=
  measurable_countFromRationals.comp (show Measurable (fun p : PreCode × ℝ => (p.1.1,p.2)) by fun_prop)

theorem measurable_evalS : Measurable (fun p : PreCode × ℝ => p.1.net.S p.2 0) :=
  measurable_countFromRationals.comp (show Measurable (fun p : PreCode × ℝ => (p.1.2.1,p.2)) by fun_prop)

theorem measurable_routing (m : ℕ) : Measurable (fun p : PreCode => routingCount p.chi 0 0 m) := by
  classical
  have h (l : ℕ) : Measurable (fun p : PreCode => if p.chi 0 0 l = true then (1:ℕ) else 0) :=
    measurable_const.ite (measurableSet_eq_fun
      ((measurable_pi_apply l).comp (show Measurable (fun p : PreCode => p.2.2.2.1) by fun_prop))
      measurable_const) measurable_const
  have he (p : PreCode) : routingCount p.chi 0 0 m =
      ∑ l ∈ Finset.Icc 1 m, if p.chi 0 0 l = true then (1:ℕ) else 0 := by
    simp [routingCount,Finset.sum_boole]
  simp_rw [he]
  exact Finset.measurable_fun_sum _ (fun l _ => h l)

theorem measurable_evalZ : Measurable (fun p : PreCode × ℝ => p.1.Z p.2 0) := by
  let services (p : PreCode × ℝ) := p.1.net.S (p.1.B p.2 0) 0
  have hserv : Measurable services := measurable_evalS.comp (measurable_fst.prodMk measurable_evalB)
  have hroutes : Measurable (fun p : PreCode × ℝ => routingCount p.1.chi 0 0 (services p)) := by
    have hm : Measurable (fun q : PreCode × ℕ => routingCount q.1.chi 0 0 q.2) :=
      measurable_from_prod_countable_left (fun m => measurable_routing m)
    exact hm.comp (measurable_fst.prodMk hserv)
  have h₀ : Measurable (fun p : PreCode × ℝ => ((p.1.net.Z0 0:ℕ):ℤ)) :=
    ((Measurable.of_discrete : Measurable ((↑) : ℕ → ℤ))).comp
      (show Measurable (fun p : PreCode × ℝ => p.1.2.2.2.2.1) by fun_prop)
  exact ((h₀.add (Measurable.of_discrete.comp measurable_evalA)).add
    (Measurable.of_discrete.comp hroutes)).sub (Measurable.of_discrete.comp hserv)

theorem measurable_isUp : MeasurableSet {p : PreCode × ℝ | p.1.net.IsUp 0 p.2} := by
  change MeasurableSet {p : PreCode × ℝ | ∃ k : ℕ, p.1.net.cycleStart 0 k ≤ p.2 ∧
    p.2 < p.1.net.cycleStart 0 k + p.1.net.up 0 k}
  exact measurableSet_setOf.2 (Measurable.exists fun k => measurableSet_setOf.1
    ((measurableSet_le ((measurable_cycleStart k).comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd
        (((measurable_cycleStart k).add (measurable_up k)).comp measurable_fst))))

theorem measurable_isDown : MeasurableSet {p : PreCode × ℝ | p.1.net.IsDown 0 p.2} := by
  change MeasurableSet {p : PreCode × ℝ | ∃ k : ℕ, p.1.net.cycleStart 0 k + p.1.net.up 0 k ≤ p.2 ∧
    p.2 < p.1.net.cycleStart 0 (k+1)}
  exact measurableSet_setOf.2 (Measurable.exists fun k => measurableSet_setOf.1
    ((measurableSet_le (((measurable_cycleStart k).add (measurable_up k)).comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd ((measurable_cycleStart (k+1)).comp measurable_fst))))

theorem measurable_busy_measure (t : ℝ) :
    Measurable (fun p : PreCode => volume.real {s | s ∈ Set.Icc 0 t ∧ 0 < p.Z s 0 ∧ p.net.IsUp 0 s}) := by
  have hs : MeasurableSet {p : PreCode × ℝ | p.2 ∈ Set.Icc 0 t ∧ 0 < p.1.Z p.2 0 ∧ p.1.net.IsUp 0 p.2} :=
    (measurable_snd measurableSet_Icc).inter ((measurableSet_lt measurable_const measurable_evalZ).inter measurable_isUp)
  exact (measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hs).ennreal_toReal

theorem measurable_downTime (t : ℝ) : Measurable (fun p : PreCode => p.net.downTime 0 t) := by
  have hs : MeasurableSet {p : PreCode × ℝ | p.2 ∈ Set.Icc 0 t ∧ p.1.net.IsDown 0 p.2} :=
    (measurable_snd measurableSet_Icc).inter measurable_isDown
  exact (measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hs).ennreal_toReal

def Good (p : PreCode) : Prop :=
  (∀ k, 0 ≤ p.net.up 0 k ∧ 0 ≤ p.net.down 0 k) ∧
  (∀ M : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → (M:ℝ) ≤ p.net.cycleStart 0 k) ∧
  (∀ q r : ℚ, q ≤ r → p.B q 0 ≤ p.B r 0) ∧
  ∀ q : ℚ, 0 ≤ q → 0 ≤ p.Z q 0 ∧
    p.B q 0 = volume.real {s | s ∈ Set.Icc 0 (q:ℝ) ∧ 0 < p.Z s 0 ∧ p.net.IsUp 0 s}

theorem measurable_good : MeasurableSet {p : PreCode | p.Good} := by
  have hB (t : ℝ) := measurable_evalB.comp (measurable_id.prodMk (measurable_const (a := t)))
  have hZ (t : ℝ) := measurable_evalZ.comp (measurable_id.prodMk (measurable_const (a := t)))
  apply measurableSet_setOf.2
  unfold Good
  refine (Measurable.forall fun k => ?_).and ((Measurable.forall fun M => Measurable.exists fun K =>
    Measurable.forall fun k => ?_).and ((Measurable.forall fun q => Measurable.forall fun r => ?_).and
      (Measurable.forall fun q => ?_)))
  · exact measurableSet_setOf.1 ((measurableSet_le measurable_const (measurable_up k)).inter
      (measurableSet_le measurable_const (measurable_down k)))
  · by_cases hk : K ≤ k
    · simpa [hk] using (measurableSet_setOf.1 (measurableSet_le measurable_const (measurable_cycleStart k)))
    · simp [hk]
  · by_cases hqr : q ≤ r
    · simpa [hqr] using (measurableSet_setOf.1 (measurableSet_le (hB q) (hB r)))
    · simp [hqr]
  · by_cases hq : 0 ≤ q
    · simp only [hq,true_implies]
      exact (measurableSet_setOf.1 (measurableSet_le measurable_const (hZ q))).and
        (measurableSet_setOf.1 (measurableSet_eq_fun (hB q) (measurable_busy_measure q)))
    · simp [hq]

theorem valid_of_good {p : PreCode} (h : p.Good) : p.net.IsValid p.chi := by
  refine ⟨⟨fun j k => ?_,fun j => ?_⟩,fun j => ?_,fun j t ht => ?_,fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact h.1 k
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rw [tendsto_atTop]
    intro b
    obtain ⟨M,hM⟩ := exists_nat_ge b
    obtain ⟨K,hK⟩ := h.2.1 M
    filter_upwards [eventually_ge_atTop K] with k hk
    exact hM.trans (hK k hk)
  · exact ⟨(countFromRationals_mono _).monotoneOn _,(countFromRationals_mono _).monotoneOn _⟩
  · constructor
    · exact continuousWithinAt_const.congr_of_eventuallyEq
        ((countFromRationals_right p.1 t).mono (fun _ h => congrArg (fun n : ℕ => (n:ℝ)) h)) rfl
    · exact continuousWithinAt_const.congr_of_eventuallyEq
        ((countFromRationals_right p.2.1 t).mono (fun _ h => congrArg (fun n : ℕ => (n:ℝ)) h)) rfl

private theorem monotone_of_rational_mono (f : ℝ → ℝ) (hf : Continuous f)
    (hr : ∀ q r : ℚ, q ≤ r → f q ≤ f r) : Monotone f := by
  intro s t hst
  by_contra! hf'
  have hs : s < t := lt_of_le_of_ne hst (fun h => (lt_irrefl (f t)) (h ▸ hf'))
  let m := (s+t)/2
  let v := (f s+f t)/2
  let S := Set.Iio m ∩ f ⁻¹' Set.Ioi v
  let T := Set.Ioi m ∩ f ⁻¹' Set.Iio v
  have hSo : IsOpen S := isOpen_Iio.inter (isOpen_Ioi.preimage hf)
  have hTo : IsOpen T := isOpen_Ioi.inter (isOpen_Iio.preimage hf)
  have hS : s ∈ S := ⟨by change s < m; dsimp [m]; linarith,by change v < f s; dsimp [v]; linarith⟩
  have hT : t ∈ T := ⟨by change m < t; dsimp [m]; linarith,by change f t < v; dsimp [v]; linarith⟩
  have hD := Rat.denseRange_cast (𝕜 := ℝ)
  obtain ⟨_,hq,⟨q,rfl⟩⟩ := hD.inter_open_nonempty S hSo ⟨s,hS⟩
  obtain ⟨_,hr',⟨r,rfl⟩⟩ := hD.inter_open_nonempty T hTo ⟨t,hT⟩
  have hqm : (q:ℝ) < m := hq.1
  have hmr : m < (r:ℝ) := hr'.1
  have hqr : q ≤ r := Rat.cast_le.1 (hqm.le.trans hmr.le)
  exact (not_lt_of_ge (hr q r hqr)) (hr'.2.trans hq.2)

theorem solution_of_good {p : PreCode} (h : p.Good) : IsQueueSolution p.chi p.net p.Z p.B := by
  let b (t : ℝ) := p.B t 0
  have hb : Continuous b := p.2.2.1.continuous
  have hm : Monotone b := monotone_of_rational_mono b hb h.2.2.1
  have hz (t : ℝ) : ∀ᶠ s in 𝓝[≥] t, p.Z s 0 = p.Z t 0 := by
    have ht : Tendsto b (𝓝[≥] t) (𝓝[≥] b t) := tendsto_nhdsWithin_iff.2
      ⟨hb.continuousWithinAt.tendsto, eventually_nhdsWithin_of_forall fun _ hs => hm hs⟩
    filter_upwards [countFromRationals_right p.1 t, ht.eventually (countFromRationals_right p.2.1 (b t))]
      with s hs₁ hs₂
    change countFromRationals p.2.1 (b s) = countFromRationals p.2.1 (b t) at hs₂
    simp only [Z,net,B,b] at *
    rw [hs₁,hs₂]
  let F (t : ℝ) := volume.real {s | s ∈ Set.Icc 0 t ∧ 0 < p.Z s 0 ∧ p.net.IsUp 0 s}
  have hF : Continuous F :=
    (cumulativeVolume_monotone_lipschitz {s | 0 < p.Z s 0 ∧ p.net.IsUp 0 s}).2.continuous
  intro t ht j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  refine ⟨?_,by simp [Z,Fin.sum_univ_one],?_⟩
  · have hq := hz t
    obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhdsWithin_iff.1 hq
    obtain ⟨q,hqt,hqε⟩ := exists_rat_btwn (lt_add_of_pos_right t hε)
    have hh : (q:ℝ) ∈ Metric.ball t ε ∩ Set.Ici t := by
      refine ⟨?_,hqt.le⟩
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.2 hqt)]
      linarith
    have he := hBall hh
    rw [← he]
    exact (h.2.2.2 q ((Rat.cast_nonneg (K := ℝ)).1 (ht.trans hqt.le))).1
  · change b t = F t
    have hQ : Set.EqOn b F ((Set.range ((↑) : ℚ → ℝ)) ∩ Set.Ici 0) := by
      rintro _ ⟨⟨q,rfl⟩,hq⟩
      exact (h.2.2.2 q ((Rat.cast_nonneg (K := ℝ)).1 hq)).2
    apply hQ.closure hb hF
    apply Metric.mem_closure_iff.2
    intro ε hε
    obtain ⟨q,hq,hqε⟩ := exists_rat_btwn (lt_add_of_pos_right t hε)
    refine ⟨q,⟨⟨q,rfl⟩,ht.trans hq.le⟩,?_⟩
    rw [Real.dist_eq,abs_of_neg (sub_neg.2 hq)]
    linarith

end PreCode

end ChenWhitt93.JumpDiffusion


open Filter Topology MeasureTheory Matrix

namespace ChenWhitt93.JumpDiffusion
namespace PreCode

def Agrees (p : PreCode) (χ : Fin 1 → Fin 1 → ℕ → Bool) (N : NetworkData 1)
    (Z : ℝ → Fin 1 → ℤ) (B : ℝ → Fin 1 → ℝ) : Prop :=
  p.chi = χ ∧ p.net.Z0 = N.Z0 ∧ p.net.toInterruptions = N.toInterruptions ∧
  Set.EqOn p.net.A N.A (Set.Ici 0) ∧ Set.EqOn p.net.S N.S (Set.Ici 0) ∧
  Set.EqOn p.Z Z (Set.Ici 0) ∧ Set.EqOn p.B B (Set.Ici 0)

theorem Agrees.primitives {p : PreCode} {χ : Fin 1 → Fin 1 → ℕ → Bool} {N : NetworkData 1}
    {Z : ℝ → Fin 1 → ℤ} {B : ℝ → Fin 1 → ℝ} (h : p.Agrees χ N Z B)
    (lam mu : Fin 1 → ℝ) (P : Matrix (Fin 1) (Fin 1) ℝ) (n : ℕ) :
    scaledPrimitives p.chi p.net lam mu P n = scaledPrimitives χ N lam mu P n := by
  rcases h with ⟨hχ,h0,hI,hA,hS,_,_⟩
  simp only [scaledPrimitives,hχ,h0]
  congr 3
  · funext t j
    by_cases ht : t < 0
    · simp [ht]
    · simp [ht,hA (Set.mem_Ici.2 (mul_nonneg (Nat.cast_nonneg _) (le_of_not_gt ht)))]
  · funext t j
    by_cases ht : t < 0
    · simp [ht]
    · simp [ht,hS (Set.mem_Ici.2 (mul_nonneg (Nat.cast_nonneg _) (le_of_not_gt ht)))]
  · apply Prod.ext
    · rfl
    · change (fun j k => (p.net.toInterruptions.up j k/n,p.net.toInterruptions.down j k/Real.sqrt n)) =
        (fun j k => (N.toInterruptions.up j k/n,N.toInterruptions.down j k/Real.sqrt n))
      rw [hI]

theorem Agrees.joint {p : PreCode} {χ : Fin 1 → Fin 1 → ℕ → Bool} {N : NetworkData 1}
    {Z : ℝ → Fin 1 → ℤ} {B : ℝ → Fin 1 → ℝ} (h : p.Agrees χ N Z B) (n : ℕ) :
    jointScaled p.net p.Z p.B n = jointScaled N Z B n := by
  rcases h with ⟨_,_,hI,_,_,hZ,hB⟩
  funext t
  by_cases ht : t < 0
  · simp [jointScaled,ht]
  · have hnt : (n:ℝ)*t ∈ Set.Ici 0 := Set.mem_Ici.2 (mul_nonneg (Nat.cast_nonneg _) (le_of_not_gt ht))
    simp [jointScaled,ht,hZ hnt,hB hnt,hI,downScaled,idleTime,Interruptions.upTime]

theorem pack {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω)
    (χ : Ω → Fin 1 → Fin 1 → ℕ → Bool) (net : ℕ → Ω → NetworkData 1)
    (Z : ℕ → Ω → ℝ → Fin 1 → ℤ) (B : ℕ → Ω → ℝ → Fin 1 → ℝ)
    (hrand : IsRandomNetwork χ net)
    (hvalid : ∀ n, ∀ᵐ ω ∂Pr, (net n ω).IsValid (χ ω))
    (hsol : ∀ n, ∀ᵐ ω ∂Pr, IsQueueSolution (χ ω) (net n ω) (Z n ω) (B n ω))
    (hBmeas : ∀ n t, 0 ≤ t → ∀ j, Measurable (fun ω => B n ω t j)) :
    ∃ pre : ℕ → Ω → PreCode, (∀ n, Measurable (pre n)) ∧
      ∀ n, ∀ᵐ ω ∂Pr, (pre n ω).Good ∧ (pre n ω).Agrees (χ ω) (net n ω) (Z n ω) (B n ω) := by
  have hC (n : ℕ) : ∀ᵐ ω ∂Pr, ContinuousOn (fun t => B n ω t 0) (Set.Ici 0) := by
    filter_upwards [hsol n] with ω hω
    exact (queue_busyTime_continuous (χ ω) (net n ω) (Z n ω) (B n ω) hω 0).2
  choose Bc hBcm hBc using (fun n => package_continuous_path Pr
    (fun ω t => B n ω t 0) (fun t ht => hBmeas n t ht 0) (hC n))
  let pre (n : ℕ) (ω : Ω) : PreCode :=
    (fun q => (net n ω).A (max 0 (q:ℝ)) 0, fun q => (net n ω).S (max 0 (q:ℝ)) 0,
      Bc n ω, χ ω 0 0, (net n ω).Z0 0, fun k => ((net n ω).up 0 k,(net n ω).down 0 k))
  have hpre (n : ℕ) : Measurable (pre n) := (measurable_pi_lambda _ (fun q =>
    (hrand.2 n).2.1 _ (le_max_left _ _) 0)).prodMk
      ((measurable_pi_lambda _ (fun q => (hrand.2 n).2.2.1 _ (le_max_left _ _) 0)).prodMk
        ((hBcm n).prodMk ((measurable_pi_lambda _ (hrand.1 0 0)).prodMk
          (((hrand.2 n).1 0).prodMk (measurable_pi_lambda _ (fun k =>
            ((hrand.2 n).2.2.2.1 0 k).prodMk ((hrand.2 n).2.2.2.2 0 k)))))))
  refine ⟨pre,hpre,fun n => ?_⟩
  filter_upwards [hvalid n,hsol n,hBc n] with ω hv hs hb
  let p := pre n ω
  let N := net n ω
  have hχ : p.chi = χ ω := by
    funext i j k
    rw [show i = 0 from Subsingleton.elim _ _,show j = 0 from Subsingleton.elim _ _]
    rfl
  have h0 : p.net.Z0 = N.Z0 := by
    funext i
    rw [show i = 0 from Subsingleton.elim _ _]
    rfl
  have hI : p.net.toInterruptions = N.toInterruptions := by
    have hup : p.net.up = N.up := by
      funext i k
      rw [show i = 0 from Subsingleton.elim _ _]
      rfl
    have hd : p.net.down = N.down := by
      funext i k
      rw [show i = 0 from Subsingleton.elim _ _]
      rfl
    cases hp : p.net.toInterruptions with
    | mk a b =>
      cases hN : N.toInterruptions with
      | mk c d =>
        have ha := congrArg Interruptions.up hp
        have hb := congrArg Interruptions.down hp
        have hc := congrArg Interruptions.up hN
        have hd' := congrArg Interruptions.down hN
        simp only at ha hb hc hd'
        rw [← ha,← hb,← hc,← hd',hup,hd]
  have hClamp (f : ℝ → ℕ) (t : ℝ) (ht : 0 ≤ t) :
      countFromRationals (fun q => f (max 0 (q:ℝ))) t =
        countFromRationals (fun q => f (q:ℝ)) t := by
    unfold countFromRationals
    congr 1
    exact Set.image_congr (fun q hq => congrArg f (max_eq_right (ht.trans hq.le)))
  have hA : Set.EqOn p.net.A N.A (Set.Ici 0) := by
    intro t ht
    funext j
    have h0t : 0 ≤ t := ht
    rw [show j = 0 from Subsingleton.elim _ _]
    change countFromRationals (fun q => N.A (max 0 (q:ℝ)) 0) t = N.A t 0
    rw [hClamp (fun s => N.A s 0) t h0t]
    exact countFromRationals_eq _ (hv.2.1 0).1 (fun s hs => (hv.2.2.1 0 s hs).1) t h0t
  have hS : Set.EqOn p.net.S N.S (Set.Ici 0) := by
    intro t ht
    funext j
    have h0t : 0 ≤ t := ht
    rw [show j = 0 from Subsingleton.elim _ _]
    change countFromRationals (fun q => N.S (max 0 (q:ℝ)) 0) t = N.S t 0
    rw [hClamp (fun s => N.S s 0) t h0t]
    exact countFromRationals_eq _ (hv.2.1 0).2 (fun s hs => (hv.2.2.1 0 s hs).2) t h0t
  have hB : Set.EqOn p.B (B n ω) (Set.Ici 0) := by
    intro t ht
    funext j
    rw [show j = 0 from Subsingleton.elim _ _]
    exact (hb t).trans (congrArg (fun s => B n ω s 0) (max_eq_right ht))
  have hZ : Set.EqOn p.Z (Z n ω) (Set.Ici 0) := by
    intro t ht
    funext j
    rw [show j = 0 from Subsingleton.elim _ _]
    have hB0 : (B n ω t 0) ∈ Set.Ici 0 := Set.mem_Ici.2 (by
      rw [(hs t ht 0).2.2]
      exact ENNReal.toReal_nonneg)
    change (p.net.Z0 0 : ℤ)+(p.net.A t 0:ℤ) +
      (routingCount p.chi 0 0 (p.net.S (p.B t 0) 0):ℤ) - (p.net.S (p.B t 0) 0:ℤ) = Z n ω t 0
    rw [h0,hχ,hA ht,hB ht,hS hB0,(hs t ht 0).2.1,Fin.sum_univ_one]
  refine ⟨⟨fun k => ?_,fun M => ?_,fun q r hqr => ?_,fun q hq => ?_⟩,hχ,h0,hI,hA,hS,hZ,hB⟩
  · have h := hv.1.1 0 k
    change 0 ≤ p.net.toInterruptions.up 0 k ∧ 0 ≤ p.net.toInterruptions.down 0 k
    rw [hI]
    exact h
  · change ∃ K : ℕ, ∀ k : ℕ, K ≤ k → (M:ℝ) ≤ p.net.toInterruptions.cycleStart 0 k
    rw [hI]
    obtain ⟨K,hK⟩ := eventually_atTop.1 (tendsto_atTop.1 (hv.1.2 0) M)
    exact ⟨K,hK⟩
  · change Bc n ω q ≤ Bc n ω r
    rw [hb,hb]
    exact (queue_busyTime_continuous _ _ _ _ hs 0).1
      (Set.mem_Ici.2 (le_max_left _ _)) (Set.mem_Ici.2 (le_max_left _ _))
      (max_le_max_left 0 (Rat.cast_le.2 hqr))
  · have hq' : (q:ℝ) ∈ Set.Ici 0 := Set.mem_Ici.2 (Rat.cast_nonneg.2 hq)
    have hsQ := hs q hq' 0
    rw [hZ hq',hB hq']
    refine ⟨hsQ.1,hsQ.2.2.trans (congrArg volume.real ?_)⟩
    ext t
    change (t ∈ Set.Icc 0 (q:ℝ) ∧ 0 < Z n ω t 0 ∧ N.toInterruptions.IsUp 0 t) ↔
      (t ∈ Set.Icc 0 (q:ℝ) ∧ 0 < p.Z t 0 ∧ p.net.toInterruptions.IsUp 0 t)
    by_cases ht : t ∈ Set.Icc 0 (q:ℝ)
    · simp only [ht,true_and,hZ (Set.mem_Ici.2 ht.1),hI]
    · simp [ht]

end PreCode
end ChenWhitt93.JumpDiffusion


open Filter Topology
open scoped NNReal

namespace ChenWhitt93.JumpDiffusion

private theorem monotone_left_le (x : ℝ → ℝ) (hm : Monotone x) (a t : ℝ) :
    leftLimFrom a x t ≤ x t := by
  by_cases h : t = a
  · simp [leftLimFrom, h]
  · rw [leftLimFrom, if_neg h]
    exact hm.leftLim_le le_rfl

private theorem le_monotone_left (x : ℝ → ℝ) (hm : Monotone x) (a s t : ℝ)
    (h : s < t) : x s ≤ leftLimFrom a x t := by
  by_cases ha : t = a
  · simpa [leftLimFrom, ha] using hm h.le
  · rw [leftLimFrom, if_neg ha]
    exact hm.le_leftLim h

theorem completedGraph_mono_iff {x : ℝ → ℝ} (hm : Monotone x)
    {a b : ℝ} {t z : ℝ} :
    (t,z) ∈ completedGraph a b x ↔ t ∈ Set.Icc a b ∧ leftLimFrom a x t ≤ z ∧ z ≤ x t := by
  have hl := monotone_left_le x hm a t
  constructor
  · rintro ⟨ht, θ, hθ, hz⟩
    change z = θ * leftLimFrom a x t + (1 - θ) * x t at hz
    refine ⟨ht, ?_, ?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.2 hθ.2) (sub_nonneg.2 hl)]
    · nlinarith [mul_nonneg hθ.1 (sub_nonneg.2 hl)]
  · rintro ⟨ht, hz₁, hz₂⟩
    refine ⟨ht, ?_⟩
    rcases eq_or_lt_of_le hl with heq | hlt
    · refine ⟨0, by norm_num, ?_⟩
      change z = (0 : ℝ) * leftLimFrom a x t + (1 - 0) * x t
      linarith
    · let θ := (x t - z) / (x t - leftLimFrom a x t)
      have hpos : 0 < x t - leftLimFrom a x t := sub_pos.2 hlt
      refine ⟨θ, ⟨div_nonneg (sub_nonneg.2 hz₂) hpos.le, (div_le_iff₀ hpos).2 ?_⟩, ?_⟩
      · linarith
      · change z = θ * leftLimFrom a x t + (1 - θ) * x t
        have hmul : θ * (x t - leftLimFrom a x t) = x t - z := by
          exact div_mul_cancel₀ _ hpos.ne'
        nlinarith only [hmul]

private theorem graph_point_of_sum {x : ℝ → ℝ} (hm : Monotone x)
    {a b : ℝ} (hab : a ≤ b) (hr : ∀ t ∈ Set.Icc a b, ContinuousWithinAt x (Set.Ici t) t)
    (c : ℝ) (hc : c ∈ Set.Icc (a+x a) (b+x b)) :
    ∃ p ∈ completedGraph a b x, p.1 + p.2 = c := by
  let S := {s : ℝ | s ∈ Set.Icc a b ∧ c ≤ s + x s}
  have hbS : b ∈ S := ⟨⟨hab, le_rfl⟩, hc.2⟩
  have hne : S.Nonempty := ⟨b, hbS⟩
  have hbelow : BddBelow S := ⟨a, fun _ hs => hs.1.1⟩
  let r : ℝ := sInf S
  have har : a ≤ r := le_csInf hne (fun _ hs => hs.1.1)
  have hrb : r ≤ b := csInf_le hbelow hbS
  have hleft : r + leftLimFrom a x r ≤ c := by
    rcases eq_or_lt_of_le har with heq | hlt
    · have hre : r = a := heq.symm
      simpa [leftLimFrom, hre] using hc.1
    · rw [leftLimFrom, if_neg hlt.ne']
      have htend : Tendsto (fun s : ℝ => s + x s) (𝓝[<] r) (𝓝 (r + Function.leftLim x r)) :=
        ((continuous_id.continuousAt : ContinuousAt id r).tendsto.mono_left
          nhdsWithin_le_nhds).add (hm.tendsto_leftLim r)
      apply le_of_tendsto htend
      filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
      apply le_of_lt
      by_contra! he
      exact (not_le_of_gt hs.2) (csInf_le hbelow ⟨⟨hs.1.le, hs.2.le.trans hrb⟩, he⟩)
  have hright : c ≤ r + x r := by
    rcases eq_or_lt_of_le hrb with heq | hlt
    · simpa [heq] using hc.2
    · have htend : Tendsto (fun s : ℝ => s + x s) (𝓝[>] r) (𝓝 (r + x r)) :=
        ((continuous_id.continuousAt : ContinuousAt id r).tendsto.mono_left
          nhdsWithin_le_nhds).add ((hr r ⟨har, hrb⟩).mono Set.Ioi_subset_Ici_self).tendsto
      apply ge_of_tendsto htend
      filter_upwards [Ioo_mem_nhdsGT hlt] with s hs
      obtain ⟨v, hv, hvs⟩ := exists_lt_of_csInf_lt hne hs.1
      exact hv.2.trans (add_le_add hvs.le (hm hvs.le))
  refine ⟨(r,c-r), completedGraph_mono_iff hm |>.2 ⟨⟨har,hrb⟩, ?_, ?_⟩, ?_⟩ <;> linarith

private theorem graph_separated_coordinates {x : ℝ → ℝ} (hm : Monotone x)
    {a b : ℝ} {p q : ℝ × ℝ}
    (hp : p ∈ completedGraph a b x) (hq : q ∈ completedGraph a b x) (ht : p.1 < q.1) :
    p.2 ≤ q.2 := by
  have h₁ := (completedGraph_mono_iff hm (t := p.1) (z := p.2)).1 hp
  have h₂ := (completedGraph_mono_iff hm (t := q.1) (z := q.2)).1 hq
  exact h₁.2.2.trans ((le_monotone_left x hm a p.1 q.1 ht).trans h₂.2.1)

theorem graph_coordinates_le_of_sum_le {x : ℝ → ℝ} (hm : Monotone x)
    {a b : ℝ} {p q : ℝ × ℝ}
    (hp : p ∈ completedGraph a b x) (hq : q ∈ completedGraph a b x)
    (hs : p.1 + p.2 ≤ q.1 + q.2) :
    p.1 ≤ q.1 ∧ p.2 ≤ q.2 := by
  have htime : p.1 ≤ q.1 := by
    by_contra! h
    linarith [graph_separated_coordinates hm hq hp h]
  refine ⟨htime, ?_⟩
  rcases eq_or_lt_of_le htime with heq | hlt
  · linarith
  · exact graph_separated_coordinates hm hp hq hlt

theorem monotone_graph_has_paramRep {x : ℝ → ℝ} (hm : Monotone x)
    {a b : ℝ} (hab : a < b) (hr : ∀ t ∈ Set.Icc a b, ContinuousWithinAt x (Set.Ici t) t) :
    ∃ r u : ℝ → ℝ, IsParamRep a b x r u ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, r s + u s = (a+x a) + ((b+x b)-(a+x a)) * s) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
        dist (r s,u s) (r v,u v) ≤ ((b+x b)-(a+x a)) * dist s v := by
  classical
  let lo := a+x a
  let hi := b+x b
  have hlt : lo < hi := add_lt_add_of_lt_of_le hab (hm hab.le)
  let c (s : ℝ) := lo + (hi-lo)*s
  have hc (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : c s ∈ Set.Icc lo hi := by
    refine ⟨?_, ?_⟩
    · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hlt.le) hs.1)
    · have := mul_le_of_le_one_right (sub_nonneg.2 hlt.le) hs.2
      dsimp [c]
      linarith
  let point (s : ℝ) : ℝ × ℝ :=
    if hs : s ∈ Set.Icc (0 : ℝ) 1 then (graph_point_of_sum hm hab.le hr (c s) (hc s hs)).choose
    else (a,x a)
  have hpoint (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      point s ∈ completedGraph a b x ∧ (point s).1 + (point s).2 = c s := by
    simpa only [point, dif_pos hs] using (graph_point_of_sum hm hab.le hr (c s) (hc s hs)).choose_spec
  have hinc (s v : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) (hsv : s ≤ v) :
      (point s).1 ≤ (point v).1 ∧ (point s).2 ≤ (point v).2 := by
    apply graph_coordinates_le_of_sum_le hm (hpoint s hs).1 (hpoint v hv).1
    rw [(hpoint s hs).2, (hpoint v hv).2]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hsv (sub_nonneg.2 hlt.le)) lo
  have hdist (s v : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
      dist (point s) (point v) ≤ (hi-lo)*dist s v := by
    wlog hs_le : s ≤ v generalizing s v
    · rw [dist_comm (point s), dist_comm s]
      exact this v s hv hs (le_of_not_ge hs_le)
    have h₁ := (hinc s v hs hv hs_le).1
    have h₂ := (hinc s v hs hv hs_le).2
    have hsum₁ := (hpoint s hs).2
    have hsum₂ := (hpoint v hv).2
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 h₁),
      abs_of_nonpos (sub_nonpos.2 h₂), abs_of_nonpos (sub_nonpos.2 hs_le), max_le_iff]
    dsimp [c] at hsum₁ hsum₂
    constructor <;> linarith
  have hcont : ContinuousOn point (Set.Icc (0 : ℝ) 1) := by
    let K : ℝ≥0 := ⟨hi-lo, sub_nonneg.2 hlt.le⟩
    have hLip : LipschitzOnWith K point (Set.Icc (0 : ℝ) 1) :=
      LipschitzOnWith.of_dist_le_mul fun s hs v hv => hdist s v hs hv
    exact hLip.continuousOn
  refine ⟨fun s => (point s).1, fun s => (point s).2, ⟨hcont.fst, hcont.snd, ?_, ?_⟩, ?_, ?_⟩
  · change point '' Set.Icc (0 : ℝ) 1 = completedGraph a b x
    apply Set.Subset.antisymm
    · rintro _ ⟨s,hs,rfl⟩
      exact (hpoint s hs).1
    · intro p hp
      have hbounds := (completedGraph_mono_iff hm (t := p.1) (z := p.2)).1 hp
      have hl : x a ≤ leftLimFrom a x p.1 := by
        rcases eq_or_lt_of_le hbounds.1.1 with heq | hlt
        · simp [leftLimFrom, heq]
        · exact le_monotone_left x hm a a p.1 hlt
      have hlow : lo ≤ p.1 + p.2 := add_le_add hbounds.1.1 (hl.trans hbounds.2.1)
      have htop : p.1 + p.2 ≤ hi :=
        add_le_add hbounds.1.2 (hbounds.2.2.trans (hm hbounds.1.2))
      have hpos : 0 < hi-lo := sub_pos.2 hlt
      let s := (p.1+p.2-lo)/(hi-lo)
      have hs : s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.2 hlow) hpos.le, (div_le_iff₀ hpos).2 (by linarith)⟩
      have hcs : c s = p.1+p.2 := by
        dsimp [c, s]
        rw [mul_div_cancel₀ _ hpos.ne']
        ring
      have hsame := (hpoint s hs).2.trans hcs
      have hpq := graph_coordinates_le_of_sum_le hm (hpoint s hs).1 hp hsame.le
      have hqp := graph_coordinates_le_of_sum_le hm hp (hpoint s hs).1 hsame.ge
      exact ⟨s, hs, Prod.ext (le_antisymm hpq.1 hqp.1) (le_antisymm hpq.2 hqp.2)⟩
  · intro s hs v hv hsv
    have hi := hinc s v hs hv hsv
    rcases eq_or_lt_of_le hi.1 with heq | hlt
    · right
      refine ⟨heq, ?_⟩
      change ‖(point s).2 - leftLimFrom a x (point s).1‖ ≤
        ‖(point v).2 - leftLimFrom a x (point v).1‖
      have hs' := ((completedGraph_mono_iff hm (t := (point s).1) (z := (point s).2)).1
        (hpoint s hs).1).2.1
      have hv' := ((completedGraph_mono_iff hm (t := (point v).1) (z := (point v).2)).1
        (hpoint v hv).1).2.1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hs'),
        abs_of_nonneg (sub_nonneg.2 hv'), heq]
      exact sub_le_sub_right hi.2 _
    · exact Or.inl hlt
  · intro s hs
    exact (hpoint s hs).2
  · intro s hs v hv
    exact hdist s v hs hv

private theorem graph_top {x : ℝ → ℝ} (hm : Monotone x) {a b t : ℝ}
    (ht : t ∈ Set.Icc a b) : (t,x t) ∈ completedGraph a b x :=
  (completedGraph_mono_iff hm).2 ⟨ht, monotone_left_le x hm a t, le_rfl⟩

/-- For monotone paths the ordered completed graph has an arc parameter given by time plus
space. Pointwise convergence on a dense subset and at the endpoints gives uniform convergence
of the normalized graph parametrizations. -/
theorem monotone_matchedParamReps_of_dense {a b : ℝ} (hab : a < b)
    (xs : ℕ → ℝ → ℝ) (x : ℝ → ℝ) (hmon : ∀ n, Monotone (xs n)) (hm : Monotone x)
    (hrn : ∀ n t, t ∈ Set.Icc a b → ContinuousWithinAt (xs n) (Set.Ici t) t)
    (hr : ∀ t ∈ Set.Icc a b, ContinuousWithinAt x (Set.Ici t) t)
    (ha : Tendsto (fun n => xs n a) atTop (𝓝 (x a)))
    (hb : Tendsto (fun n => xs n b) atTop (𝓝 (x b)))
    (D : Set ℝ) (hdense : Dense D)
    (hD : ∀ t ∈ D, t ∈ Set.Ioo a b → Tendsto (fun n => xs n t) atTop (𝓝 (x t))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∃ (r' : ℝ → ℝ) (u' : ℝ → ℝ) (r : ℝ → ℝ) (u : ℝ → ℝ),
        IsParamRep a b (xs n) r' u' ∧ IsParamRep a b x r u ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖u' s - u s‖ < ε ∧ |r' s - r s| < ε) ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1,
          r' s + u' s = (a + xs n a) + ((b + xs n b) - (a + xs n a)) * s := by
  classical
  let affine (y : ℝ → ℝ) (s : ℝ) := (a + y a) + ((b + y b) - (a + y a)) * s
  choose rₙ uₙ hnRep hnSum hnLip using
    fun n => monotone_graph_has_paramRep (hmon n) hab (hrn n)
  obtain ⟨r,u,hRep,hSum,_⟩ := monotone_graph_has_paramRep hm hab hr
  have hp (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      (r s,u s) ∈ completedGraph a b x := by
    rw [← hRep.2.2.1]
    exact ⟨s,hs,rfl⟩
  have hpn (n : ℕ) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      (rₙ n s,uₙ n s) ∈ completedGraph a b (xs n) := by
    rw [← (hnRep n).2.2.1]
    exact ⟨s,hs,rfl⟩
  have hc (s : ℝ) : Tendsto (fun n => affine (xs n) s) atTop (𝓝 (affine x s)) := by
    exact (tendsto_const_nhds.add ha).add
      (((tendsto_const_nhds.add hb).sub (tendsto_const_nhds.add ha)).mul_const s)
  have ht (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      Tendsto (fun n => rₙ n s) atTop (𝓝 (r s)) := by
    have htime := ((completedGraph_mono_iff hm).1 (hp s hs)).1
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro l hl
      by_cases hla : l < a
      · exact Eventually.of_forall fun n => hla.trans_le
          ((completedGraph_mono_iff (hmon n)).1 (hpn n s hs)).1.1
      have hnempty : (Set.Ioo l (r s)).Nonempty := Set.nonempty_Ioo.2 hl
      obtain ⟨v,hv,hvD⟩ := hdense.inter_open_nonempty _ isOpen_Ioo hnempty
      have hvab : v ∈ Set.Ioo a b := ⟨(le_of_not_gt hla).trans_lt hv.1, hv.2.trans_le htime.2⟩
      have hlim := graph_separated_coordinates hm (graph_top hm ⟨hvab.1.le,hvab.2.le⟩) (hp s hs) hv.2
      have hcl : v + x v < affine x s := by
        rw [← (show r s + u s = affine x s from hSum s hs)]
        exact add_lt_add_of_lt_of_le hv.2 hlim
      filter_upwards [((tendsto_const_nhds.add (hD v hvD hvab)).eventually_lt (hc s) hcl)]
        with n hn
      have hns : v + xs n v ≤ rₙ n s + uₙ n s := by
        rw [hnSum n s hs]
        exact hn.le
      exact hv.1.trans_le (graph_coordinates_le_of_sum_le (hmon n)
        (graph_top (hmon n) ⟨hvab.1.le,hvab.2.le⟩) (hpn n s hs) hns).1
    · intro l hl
      by_cases hbl : b < l
      · exact Eventually.of_forall fun n =>
          ((completedGraph_mono_iff (hmon n)).1 (hpn n s hs)).1.2.trans_lt hbl
      have hnempty : (Set.Ioo (r s) l).Nonempty := Set.nonempty_Ioo.2 hl
      obtain ⟨v,hv,hvD⟩ := hdense.inter_open_nonempty _ isOpen_Ioo hnempty
      have hvab : v ∈ Set.Ioo a b := ⟨htime.1.trans_lt hv.1, hv.2.trans_le (le_of_not_gt hbl)⟩
      have hlim := graph_separated_coordinates hm (hp s hs) (graph_top hm ⟨hvab.1.le,hvab.2.le⟩) hv.1
      have hcu : affine x s < v + x v := by
        rw [← (show r s + u s = affine x s from hSum s hs)]
        exact add_lt_add_of_lt_of_le hv.1 hlim
      filter_upwards [((hc s).eventually_lt (tendsto_const_nhds.add (hD v hvD hvab)) hcu)]
        with n hn
      have hns : rₙ n s + uₙ n s ≤ v + xs n v := by
        rw [hnSum n s hs]
        exact hn.le
      exact (graph_coordinates_le_of_sum_le (hmon n) (hpn n s hs)
        (graph_top (hmon n) ⟨hvab.1.le,hvab.2.le⟩) hns).1.trans_lt hv.2
  let J := Set.Icc (0 : ℝ) 1
  let : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  let f (n : ℕ) (s : J) := (rₙ n s, uₙ n s)
  let g (s : J) := (r s, u s)
  have hpt : Tendsto f atTop (𝓝 g) := by
    apply tendsto_pi_nhds.2
    intro s
    refine (ht s s.2).prodMk_nhds ?_
    have h := (hc s).sub (ht s s.2)
    have he : affine x s - r s = u s := by linarith [hSum s s.2]
    rw [he] at h
    apply h.congr'
    exact Eventually.of_forall fun n => by dsimp; linarith [hnSum n s s.2]
  have hconstants : BddAbove (Set.range (fun n => (b+xs n b)-(a+xs n a))) :=
    ((tendsto_const_nhds.add hb).sub (tendsto_const_nhds.add ha)).bddAbove_range
  obtain ⟨K,hK⟩ := hconstants
  have hKpos : 0 < K :=
    (sub_pos.2 (add_lt_add_of_lt_of_le hab (hmon 0 hab.le))).trans_le (hK (Set.mem_range_self 0))
  have heq : UniformEquicontinuous f := by
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    refine ⟨ε/K, div_pos hε hKpos, fun s v hsv n => ?_⟩
    have hLip := hnLip n s s.2 v v.2
    have hnK := hK (Set.mem_range_self n)
    have hdist : dist (f n s) (f n v) ≤ K * dist s v :=
      hLip.trans (mul_le_mul_of_nonneg_right hnK dist_nonneg)
    have hlt := (lt_div_iff₀ hKpos).mp hsv
    exact hdist.trans_lt (by simpa [mul_comm] using hlt)
  have hu := (heq.equicontinuous.tendsto_uniformFun_iff_pi atTop g).2 hpt
  rw [UniformFun.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff] at hu
  intro ε hε
  filter_upwards [hu ε hε] with n hn
  refine ⟨rₙ n,uₙ n,r,u,hnRep n,hRep,?_,hnSum n⟩
  intro s hs
  have h := hn ⟨s,hs⟩
  change dist (r s,u s) (rₙ n s,uₙ n s) < ε at h
  rw [dist_comm (r s,u s), Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at h
  simpa [Real.norm_eq_abs] using And.comm.mp h

theorem monotone_M1TendstoOn_of_dense {a b : ℝ} (hab : a < b)
    (xs : ℕ → ℝ → ℝ) (x : ℝ → ℝ) (hmon : ∀ n, Monotone (xs n)) (hm : Monotone x)
    (hrn : ∀ n t, t ∈ Set.Icc a b → ContinuousWithinAt (xs n) (Set.Ici t) t)
    (hr : ∀ t ∈ Set.Icc a b, ContinuousWithinAt x (Set.Ici t) t)
    (ha : Tendsto (fun n => xs n a) atTop (𝓝 (x a)))
    (hb : Tendsto (fun n => xs n b) atTop (𝓝 (x b)))
    (D : Set ℝ) (hdense : Dense D)
    (hD : ∀ t ∈ D, t ∈ Set.Ioo a b → Tendsto (fun n => xs n t) atTop (𝓝 (x t))) :
    M1TendstoOn a b xs x := by
  intro ε hε
  filter_upwards [monotone_matchedParamReps_of_dense hab xs x hmon hm hrn hr ha hb D hdense hD ε hε]
    with n hn
  obtain ⟨rn,un,r,u,hrn,hr,hclose,_⟩ := hn
  exact ⟨rn,un,r,u,hrn,hr,hclose⟩

end ChenWhitt93.JumpDiffusion


open Filter Topology

namespace ChenWhitt93.JumpDiffusion

theorem monotone_convergence_at_continuity {xs : ℕ → ℝ → ℝ} {x : ℝ → ℝ}
    (hmon : ∀ n, Monotone (xs n)) (D : Set ℝ) (hdense : Dense D)
    (hD : ∀ s ∈ D, 0 < s → Tendsto (fun n => xs n s) atTop (𝓝 (x s)))
    {t : ℝ} (ht : 0 < t) (hct : ContinuousAt x t) :
    Tendsto (fun n => xs n t) atTop (𝓝 (x t)) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro l hl
    have hnb : {s | l < x s} ∈ 𝓝 t := hct.tendsto (Ioi_mem_nhds hl)
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.1 hnb
    have hlt : max 0 (t-r) < t := max_lt ht (by linarith)
    obtain ⟨s,hs,hsD⟩ := hdense.inter_open_nonempty _ isOpen_Ioo (Set.nonempty_Ioo.2 hlt)
    have hs0 : 0 < s := (le_max_left _ _).trans_lt hs.1
    have hst : s < t := hs.2
    have hdist : s ∈ Metric.ball t r := by
      change dist s t < r
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 hst)]
      have := (le_max_right 0 (t-r)).trans_lt hs.1
      linarith
    filter_upwards [(hD s hsD hs0).eventually_const_lt (hball hdist)] with n hn
    exact hn.trans_le (hmon n hst.le)
  · intro l hl
    have hnb : {s | x s < l} ∈ 𝓝 t := hct.tendsto (Iio_mem_nhds hl)
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.1 hnb
    have hlt : t < t+r := lt_add_of_pos_right _ hr
    obtain ⟨s,hs,hsD⟩ := hdense.inter_open_nonempty _ isOpen_Ioo (Set.nonempty_Ioo.2 hlt)
    have hst : t < s := hs.1
    have hs0 : 0 < s := ht.trans hst
    have hdist : s ∈ Metric.ball t r := by
      change dist s t < r
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hst)]
      have : s < t+r := hs.2
      linarith
    filter_upwards [(hD s hsD hs0).eventually_lt_const (hball hdist)] with n hn
    exact (hmon n hst.le).trans_lt hn

/-- The one-coordinate pathwise version of the cumulative downtime limit. -/
theorem downScaled_M1_coordinate {J : ℕ} (I : ℕ → Interruptions J)
    (u d : Fin J → ℕ → ℝ) (hI : ∀ n, (I n).IsValid)
    (hconv : ∀ j k, Tendsto (fun n => (I n).up j k / (n : ℝ)) atTop (𝓝 (u j k)) ∧
      Tendsto (fun n => (I n).down j k / Real.sqrt n) atTop (𝓝 (d j k)))
    (j : Fin J) (hsum : Tendsto (fun m => ∑ k ∈ Finset.range m, u j k) atTop atTop) :
    M1Tendsto (fun n t => downScaled (I n) n t j) (fun t => downHat u d t j) := by
  let D := (Set.range fun m : ℕ => ∑ k ∈ Finset.range (m+1), u j k)ᶜ
  have hD : Dense D := Set.Countable.dense_compl ℝ (Set.countable_range _)
  have hu (k : ℕ) : 0 ≤ u j k :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hconv j k).1
      (fun n => div_nonneg ((hI n).1 j k).1 (Nat.cast_nonneg n))
  have hd (k : ℕ) : 0 ≤ d j k :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hconv j k).2
      (fun n => div_nonneg ((hI n).1 j k).2 (Real.sqrt_nonneg _))
  obtain ⟨hm,hr⟩ := downHat_mono_right u d j hu hd hsum
  have hn (n : ℕ) := downScaled_monotone_continuous (I n) j n
  have hconvD (t : ℝ) (htD : t ∈ D) (ht : 0 < t) :
      Tendsto (fun n => downScaled (I n) n t j) atTop (𝓝 (downHat u d t j)) := by
    apply downScaled_at_nonjump I u d hI hconv j hsum t ht
    intro m h
    exact htD ⟨m,h.symm⟩
  refine ⟨?_,?_,?_⟩
  · intro n t _
    exact ⟨(hn n).2.continuousAt.continuousWithinAt,
      ⟨_, (hn n).2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩⟩
  · intro t ht
    exact ⟨hr t ht.le, ⟨_,hm.tendsto_leftLim t⟩⟩
  · intro a b ha hab hca hcb
    have hb : 0 < b := ha.trans hab
    apply monotone_M1TendstoOn_of_dense hab _ _ (fun n => (hn n).1) hm
      (fun n _ _ => (hn n).2.continuousAt.continuousWithinAt)
      (fun _ hx => hr _ (ha.le.trans hx.1))
      (monotone_convergence_at_continuity (fun n => (hn n).1) D hD hconvD ha hca)
      (monotone_convergence_at_continuity (fun n => (hn n).1) D hD hconvD hb hcb) D hD
    intro t htD htab
    exact hconvD t htD (ha.trans htab.1)

end ChenWhitt93.JumpDiffusion


open Filter Topology MeasureTheory Matrix

namespace ChenWhitt93.JumpDiffusion

/-- The rowwise version of the pathwise assumptions. Coupling preserves the law of each row
separately, so a copy can have different routing trajectories in different rows. -/
def PathwiseHypRows {J : ℕ} (χ : ℕ → Fin J → Fin J → ℕ → Bool) (net : ℕ → NetworkData J)
    (lamn mun : ℕ → Fin J → ℝ) (lam mu clam cmu : Fin J → ℝ)
    (P : Matrix (Fin J) (Fin J) ℝ) (L : LimitData J) : Prop :=
  (∀ n, (net n).IsValid (χ n)) ∧ ParamHyp lamn mun lam mu clam cmu P ∧
  PrimConv (fun n => scaledPrimitives (χ n) (net n) (lamn n) (mun n) P n) L.toPrim ∧
  LimitRegular L

end ChenWhitt93.JumpDiffusion

-- Specialization of the accepted Eq. (4.24) proof, theorem 43512750-192e-4875-bb34-85a352c3c560.
namespace ChenWhitt93.JumpDiffusion.RowsCentered
open ChenWhitt93.JumpDiffusion

lemma cycleStart_succ {J : ℕ} (I : Interruptions J) (j : Fin J) (l : ℕ) :
    I.cycleStart j (l + 1) = I.cycleStart j l + (I.up j l + I.down j l) := by
  unfold Interruptions.cycleStart
  rw [Finset.sum_range_succ]

lemma cycleStart_zero {J : ℕ} (I : Interruptions J) (j : Fin J) : I.cycleStart j 0 = 0 := by
  unfold Interruptions.cycleStart
  simp

lemma cycleStart_mono {J : ℕ} (I : Interruptions J) (hI : I.IsValid) (j : Fin J) :
    Monotone (I.cycleStart j) := by
  apply monotone_nat_of_le_succ
  intro l
  rw [cycleStart_succ]
  linarith [(hI.1 j l).1, (hI.1 j l).2]

lemma up_of_not_down {J : ℕ} (I : Interruptions J) (hI : I.IsValid) (j : Fin J) (v : ℝ)
    (hv : 0 ≤ v) (hd : ¬ I.IsDown j v) : I.IsUp j v := by
  classical
  have hex : ∃ l, v < I.cycleStart j l :=
    ((hI.2 j).eventually (eventually_gt_atTop v)).exists
  have hspec := Nat.find_spec hex
  have hmin : ∀ m, m < Nat.find hex → ¬ v < I.cycleStart j m := fun m hm => Nat.find_min hex hm
  generalize Nat.find hex = l0 at hspec hmin
  cases l0 with
  | zero =>
    rw [cycleStart_zero] at hspec
    linarith
  | succ l =>
    have hle : I.cycleStart j l ≤ v := not_lt.mp (hmin l (Nat.lt_succ_self l))
    by_cases hup : v < I.cycleStart j l + I.up j l
    · exact ⟨l, hle, hup⟩
    · exact absurd ⟨l, not_lt.mp hup, hspec⟩ hd

lemma downTime_mono {J : ℕ} (I : Interruptions J) (j : Fin J) {a b : ℝ} (hab : a ≤ b) :
    I.downTime j a ≤ I.downTime j b := by
  unfold Interruptions.downTime
  exact measureReal_mono (fun x hx => ⟨Set.Icc_subset_Icc_right hab hx.1, hx.2⟩)
    (measure_ne_top_of_subset Set.inter_subset_left measure_Icc_lt_top.ne)

lemma downTime_nonneg {J : ℕ} (I : Interruptions J) (j : Fin J) (a : ℝ) :
    0 ≤ I.downTime j a := measureReal_nonneg

lemma downTime_le_sum {J : ℕ} (I : Interruptions J) (hI : I.IsValid) (j : Fin J) (τ : ℝ)
    (m : ℕ) (hm : τ < ∑ l ∈ Finset.range m, I.up j l) :
    I.downTime j τ ≤ ∑ l ∈ Finset.range m, I.down j l := by
  unfold Interruptions.downTime
  have hsub : Set.Icc 0 τ ∩ {s | I.IsDown j s} ⊆
      ⋃ l ∈ Finset.range m, Set.Ico (I.cycleStart j l + I.up j l) (I.cycleStart j (l + 1)) := by
    rintro v ⟨hv, l, hl1, hl2⟩
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_Ico]
    refine ⟨l, ?_, hl1, hl2⟩
    by_contra hlm
    push_neg at hlm
    have h1 : I.cycleStart j m ≤ I.cycleStart j l := cycleStart_mono I hI j hlm
    have h2 : ∑ l ∈ Finset.range m, I.up j l ≤ I.cycleStart j m := by
      unfold Interruptions.cycleStart
      apply Finset.sum_le_sum
      intro i _
      linarith [(hI.1 j i).2]
    have h3 : 0 ≤ I.up j l := (hI.1 j l).1
    linarith [hv.2]
  have hfin : volume (⋃ l ∈ Finset.range m,
      Set.Ico (I.cycleStart j l + I.up j l) (I.cycleStart j (l + 1))) ≠ ⊤ :=
    ((measure_biUnion_finset_le _ _).trans_lt
      (ENNReal.sum_lt_top.2 fun l _ => measure_Ico_lt_top)).ne
  calc volume.real (Set.Icc 0 τ ∩ {s | I.IsDown j s})
      ≤ volume.real (⋃ l ∈ Finset.range m,
          Set.Ico (I.cycleStart j l + I.up j l) (I.cycleStart j (l + 1))) :=
        measureReal_mono hsub hfin
    _ ≤ ∑ l ∈ Finset.range m,
          volume.real (Set.Ico (I.cycleStart j l + I.up j l) (I.cycleStart j (l + 1))) :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ l ∈ Finset.range m, I.down j l := by
        apply Finset.sum_congr rfl
        intro l _
        have hle : I.cycleStart j l + I.up j l ≤ I.cycleStart j (l + 1) := by
          rw [cycleStart_succ]; linarith [(hI.1 j l).2]
        rw [Real.volume_real_Ico_of_le hle, cycleStart_succ]
        ring

lemma B_bounds {J : ℕ} (χ : Fin J → Fin J → ℕ → Bool) (N : NetworkData J)
    (Z : ℝ → Fin J → ℤ) (B : ℝ → Fin J → ℝ) (hsol : IsQueueSolution χ N Z B)
    (τ : ℝ) (hτ : 0 ≤ τ) (i : Fin J) : 0 ≤ B τ i ∧ B τ i ≤ τ := by
  rw [(hsol τ hτ i).2.2]
  refine ⟨measureReal_nonneg, ?_⟩
  calc _ ≤ volume.real (Set.Icc 0 τ) :=
        measureReal_mono (fun s hs => hs.1) measure_Icc_lt_top.ne
    _ = τ := by rw [Real.volume_real_Icc_of_le hτ, sub_zero]

lemma key_last_zero {J : ℕ} (χ : Fin J → Fin J → ℕ → Bool) (N : NetworkData J)
    (hN : N.IsValid χ) (Z : ℝ → Fin J → ℤ) (B : ℝ → Fin J → ℝ)
    (hsol : IsQueueSolution χ N Z B) (j : Fin J) (τ : ℝ) (hτ : 0 ≤ τ) :
    (τ - B τ j ≤ N.downTime j τ) ∨
    (∀ δ > 0, ∃ u ∈ Set.Icc 0 τ, Z u j = 0 ∧
      τ - B τ j ≤ u - B u j + δ + N.downTime j τ) := by
  have hBτ := (hsol τ hτ j).2.2
  have hfinG : ∀ a, volume ({s | s ∈ Set.Icc 0 τ ∧ 0 < Z s j ∧ N.IsUp j s} \ Set.Iic a) ≠ ⊤ :=
    fun a => measure_ne_top_of_subset (fun s hs => hs.1.1) measure_Icc_lt_top.ne
  have F1 : ∀ a, 0 ≤ a → a ≤ τ → (∀ v ∈ Set.Ioc a τ, 0 < Z v j) →
      τ - a - N.downTime j τ ≤
        volume.real ({s | s ∈ Set.Icc 0 τ ∧ 0 < Z s j ∧ N.IsUp j s} \ Set.Iic a) := by
    intro a ha0 haτ hpos
    have hsub1 : Set.Ioc a τ \ {s | N.IsDown j s} ⊆
        {s | s ∈ Set.Icc 0 τ ∧ 0 < Z s j ∧ N.IsUp j s} \ Set.Iic a := by
      rintro v ⟨⟨hv1, hv2⟩, hvD⟩
      refine ⟨⟨⟨by linarith, hv2⟩, hpos v ⟨hv1, hv2⟩,
        up_of_not_down N.toInterruptions hN.1 j v (by linarith) hvD⟩, ?_⟩
      simp only [Set.mem_Iic, not_le]
      exact hv1
    have hsub2 : Set.Ioc a τ ∩ {s | N.IsDown j s} ⊆ Set.Icc 0 τ ∩ {s | N.IsDown j s} :=
      fun v hv => ⟨⟨by linarith [hv.1.1], hv.1.2⟩, hv.2⟩
    have hcov : Set.Ioc a τ ⊆
        (Set.Ioc a τ \ {s | N.IsDown j s}) ∪ (Set.Ioc a τ ∩ {s | N.IsDown j s}) := by
      intro v hv
      by_cases h : v ∈ {s | N.IsDown j s}
      · exact Or.inr ⟨hv, h⟩
      · exact Or.inl ⟨hv, h⟩
    have e1 : volume.real (Set.Ioc a τ) = τ - a := Real.volume_real_Ioc_of_le haτ
    have e2 : volume.real (Set.Ioc a τ) ≤ volume.real
        ((Set.Ioc a τ \ {s | N.IsDown j s}) ∪ (Set.Ioc a τ ∩ {s | N.IsDown j s})) :=
      measureReal_mono hcov (measure_ne_top_of_subset (by
        rintro v (hv | hv)
        · exact hv.1
        · exact hv.1) measure_Ioc_lt_top.ne)
    have e3 := measureReal_union_le (μ := volume) (Set.Ioc a τ \ {s | N.IsDown j s})
      (Set.Ioc a τ ∩ {s | N.IsDown j s})
    have e4 := measureReal_mono (μ := volume) hsub1 (hfinG a)
    have e5 : volume.real (Set.Ioc a τ ∩ {s | N.IsDown j s}) ≤ N.downTime j τ :=
      measureReal_mono hsub2 (measure_ne_top_of_subset Set.inter_subset_left measure_Icc_lt_top.ne)
    linarith
  by_cases hU : ∃ u ∈ Set.Icc 0 τ, Z u j = 0
  · right
    intro δ hδ
    let U : Set ℝ := {u | u ∈ Set.Icc 0 τ ∧ Z u j = 0}
    have hmemU : ∀ v, v ∈ U ↔ (v ∈ Set.Icc 0 τ ∧ Z v j = 0) := fun v => Iff.rfl
    have hUne : U.Nonempty := by
      obtain ⟨u, hu, hz⟩ := hU
      exact ⟨u, (hmemU u).2 ⟨hu, hz⟩⟩
    have hUbdd : BddAbove U := ⟨τ, fun u hu => ((hmemU u).1 hu).1.2⟩
    have hsle : sSup U ≤ τ := csSup_le hUne (fun u hu => ((hmemU u).1 hu).1.2)
    obtain ⟨u, huU, hlt⟩ := exists_lt_of_lt_csSup hUne (show sSup U - δ < sSup U by linarith)
    have hus : u ≤ sSup U := le_csSup hUbdd huU
    have huU' := (hmemU u).1 huU
    have hs0 : 0 ≤ sSup U := le_trans huU'.1.1 hus
    refine ⟨u, huU'.1, huU'.2, ?_⟩
    have hpos : ∀ v ∈ Set.Ioc (sSup U) τ, 0 < Z v j := by
      intro v hv
      have hv0 : 0 ≤ v := by linarith [hv.1]
      rcases (hsol v hv0 j).1.lt_or_eq with h | h
      · exact h
      · exfalso
        have hvU : v ∈ U := (hmemU v).2 ⟨⟨hv0, hv.2⟩, h.symm⟩
        have := le_csSup hUbdd hvU
        linarith [hv.1]
    have hF := F1 (sSup U) hs0 hsle hpos
    have hBu := (hsol u huU'.1.1 j).2.2
    have hsplit := measureReal_inter_add_sdiff (μ := volume)
      (s := {s | s ∈ Set.Icc 0 τ ∧ 0 < Z s j ∧ N.IsUp j s}) (t := Set.Iic u) measurableSet_Iic
      (measure_ne_top_of_subset (fun s hs => hs.1) measure_Icc_lt_top.ne)
    have hinter : {s | s ∈ Set.Icc 0 τ ∧ 0 < Z s j ∧ N.IsUp j s} ∩ Set.Iic u =
        {s | s ∈ Set.Icc 0 u ∧ 0 < Z s j ∧ N.IsUp j s} := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Icc, Set.mem_Iic]
      constructor
      · rintro ⟨⟨⟨h1, _⟩, h3, h4⟩, h5⟩
        exact ⟨⟨h1, h5⟩, h3, h4⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        exact ⟨⟨⟨h1, h2.trans huU'.1.2⟩, h3, h4⟩, h2⟩
    have hmono : volume.real ({s | s ∈ Set.Icc 0 τ ∧ 0 < Z s j ∧ N.IsUp j s} \ Set.Iic (sSup U))
        ≤ volume.real ({s | s ∈ Set.Icc 0 τ ∧ 0 < Z s j ∧ N.IsUp j s} \ Set.Iic u) :=
      measureReal_mono (Set.diff_subset_diff_right (Set.Iic_subset_Iic.2 hus)) (hfinG u)
    rw [hinter, ← hBu, ← hBτ] at hsplit
    linarith
  · left
    push_neg at hU
    have hpos : ∀ v ∈ Set.Ioc 0 τ, 0 < Z v j := by
      intro v hv
      exact lt_of_le_of_ne (hsol v hv.1.le j).1 (fun h => hU v ⟨hv.1.le, hv.2⟩ h.symm)
    have hF := F1 0 le_rfl hτ hpos
    have hmono : volume.real ({s | s ∈ Set.Icc 0 τ ∧ 0 < Z s j ∧ N.IsUp j s} \ Set.Iic 0)
        ≤ B τ j := by
      rw [hBτ]
      exact measureReal_mono Set.diff_subset
        (measure_ne_top_of_subset (fun s hs => hs.1) measure_Icc_lt_top.ne)
    linarith

def Cst (J : ℕ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => (J : ℝ) * Cst J m + 1

lemma Cst_nonneg (J m : ℕ) : 0 ≤ Cst J m := by
  induction m with
  | zero => simp [Cst]
  | succ m ih =>
    simp only [Cst]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg J) ih) zero_le_one

lemma tmul_apply {J : ℕ} (P : Matrix (Fin J) (Fin J) ℝ) (w : Fin J → ℝ) (k : Fin J) :
    (P.transpose *ᵥ w) k = ∑ i, P i k * w i := rfl

lemma pow_succ_mulVec {J : ℕ} (P : Matrix (Fin J) (Fin J) ℝ) (v : Fin J → ℝ) (m : ℕ) :
    (P.transpose ^ (m + 1)) *ᵥ v = P.transpose *ᵥ ((P.transpose ^ m) *ᵥ v) := by
  rw [pow_succ', Matrix.mulVec_mulVec]

lemma powvec_nonneg {J : ℕ} (P : Matrix (Fin J) (Fin J) ℝ) (hP0 : ∀ i j, 0 ≤ P i j)
    (v : Fin J → ℝ) (hv : ∀ k, 0 ≤ v k) (m : ℕ) : ∀ k, 0 ≤ ((P.transpose ^ m) *ᵥ v) k := by
  induction m with
  | zero =>
    intro k
    simpa using hv k
  | succ m ih =>
    intro k
    rw [pow_succ_mulVec, tmul_apply]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hP0 i k) (ih i)

lemma Z_identity {J : ℕ} (χ : Fin J → Fin J → ℕ → Bool) (N : NetworkData J)
    (Z : ℝ → Fin J → ℤ) (B : ℝ → Fin J → ℝ) (hsol : IsQueueSolution χ N Z B)
    (lamv muv : Fin J → ℝ) (P : Matrix (Fin J) (Fin J) ℝ) (τ : ℝ) (hτ : 0 ≤ τ) (k : Fin J) :
    (Z τ k : ℝ) = ((N.Z0 k : ℝ) + xi χ N lamv muv P B τ k
        + (lamv k - muv k + ∑ i, P i k * muv i) * τ)
      + muv k * (τ - B τ k) - ∑ i, P i k * (muv i * (τ - B τ i)) := by
  have h := (hsol τ hτ k).2.1
  have h' : (Z τ k : ℝ) = (N.Z0 k : ℝ) + (N.A τ k : ℝ)
      + ∑ i, (routingCount χ i k (N.S (B τ i) i) : ℝ) - (N.S (B τ k) k : ℝ) := by
    rw [h]
    push_cast
    try ring
  rw [h']
  simp only [xi, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_sub, Finset.sum_mul,
    add_mul, sub_mul, mul_assoc]
  ring

lemma reflection_bound {J : ℕ} (χ : Fin J → Fin J → ℕ → Bool) (N : NetworkData J)
    (hN : N.IsValid χ) (Z : ℝ → Fin J → ℤ) (B : ℝ → Fin J → ℝ)
    (hsol : IsQueueSolution χ N Z B)
    (P : Matrix (Fin J) (Fin J) ℝ) (hP0 : ∀ i j, 0 ≤ P i j) (hPsum : ∀ k, ∑ i, P i k ≤ (J : ℝ))
    (μ : Fin J → ℝ) (hμ0 : ∀ k, 0 ≤ μ k) (μmax : ℝ) (hμmax0 : 0 ≤ μmax)
    (hμmax : ∀ k, μ k ≤ μmax)
    (x : ℝ → Fin J → ℝ)
    (hx : ∀ τ, 0 ≤ τ → ∀ k, (Z τ k : ℝ) =
      x τ k + μ k * (τ - B τ k) - ∑ i, P i k * (μ i * (τ - B τ i)))
    (τ0 E Dn : ℝ) (hE0 : 0 ≤ E) (hDn0 : 0 ≤ Dn)
    (hE : ∀ τ ∈ Set.Icc 0 τ0, ∀ k, |x τ k| ≤ E)
    (hD : ∀ k, N.downTime k τ0 ≤ Dn) :
    ∀ m : ℕ, ∀ τ ∈ Set.Icc 0 τ0, ∀ k, μ k * (τ - B τ k) ≤
      ((P.transpose ^ m) *ᵥ (fun _ : Fin J => μmax * τ0)) k + Cst J m * (E + μmax * Dn) := by
  have hF0 : 0 ≤ E + μmax * Dn := add_nonneg hE0 (mul_nonneg hμmax0 hDn0)
  intro m
  induction m with
  | zero =>
    intro τ hτ k
    obtain ⟨hB0, _⟩ := B_bounds χ N Z B hsol τ hτ.1 k
    simp only [pow_zero, Matrix.one_mulVec, Cst, zero_mul, add_zero]
    nlinarith [mul_nonneg (hμ0 k) hB0, mul_nonneg (sub_nonneg.2 (hμmax k)) hτ.1,
      mul_nonneg hμmax0 (sub_nonneg.2 hτ.2)]
  | succ m ih =>
    intro τ hτ k
    have hnn := powvec_nonneg P hP0 (fun _ : Fin J => μmax * τ0)
      (fun _ => mul_nonneg hμmax0 (hτ.1.trans hτ.2)) (m + 1) k
    have hdτ : N.downTime k τ ≤ Dn := (downTime_mono N.toInterruptions k hτ.2).trans (hD k)
    have hCs : Cst J (m + 1) = J * Cst J m + 1 := rfl
    have hC0 := Cst_nonneg J m
    have hJC : 0 ≤ (J : ℝ) * Cst J m * (E + μmax * Dn) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg J) hC0) hF0
    rcases key_last_zero χ N hN Z B hsol k τ hτ.1 with h1 | h1
    · have h2 : μ k * (τ - B τ k) ≤ μmax * Dn := by
        calc μ k * (τ - B τ k) ≤ μ k * N.downTime k τ := mul_le_mul_of_nonneg_left h1 (hμ0 k)
          _ ≤ μmax * Dn := mul_le_mul (hμmax k) hdτ (downTime_nonneg _ _ _) hμmax0
      rw [hCs]
      nlinarith
    · by_contra hcon
      push_neg at hcon
      obtain ⟨g, hg⟩ : ∃ g, g = μ k * (τ - B τ k) -
          (((P.transpose ^ (m + 1)) *ᵥ (fun _ : Fin J => μmax * τ0)) k
            + Cst J (m + 1) * (E + μmax * Dn)) := ⟨_, rfl⟩
      have hgpos : 0 < g := by rw [hg]; linarith
      have hne : μmax + 1 ≠ 0 := by linarith
      obtain ⟨u, hu, hZu, hτu⟩ := h1 ((g / 2) / (μmax + 1)) (div_pos (by linarith) (by linarith))
      have hδ : (μmax + 1) * ((g / 2) / (μmax + 1)) = g / 2 := mul_div_cancel₀ _ hne
      have hδ0 : 0 ≤ (g / 2) / (μmax + 1) := (div_pos (by linarith) (by linarith)).le
      have hu0 : u ∈ Set.Icc 0 τ0 := ⟨hu.1, hu.2.trans hτ.2⟩
      have hid := hx u hu0.1 k
      rw [hZu, Int.cast_zero] at hid
      have hxu := abs_le.mp (hE u hu0 k)
      have hIH : ∀ i, μ i * (u - B u i) ≤
          ((P.transpose ^ m) *ᵥ (fun _ : Fin J => μmax * τ0)) i + Cst J m * (E + μmax * Dn) :=
        fun i => ih u hu0 i
      have hwm : ((P.transpose ^ (m + 1)) *ᵥ (fun _ : Fin J => μmax * τ0)) k =
          ∑ i, P i k * ((P.transpose ^ m) *ᵥ (fun _ : Fin J => μmax * τ0)) i := by
        rw [pow_succ_mulVec, tmul_apply]
      have hsumP : ∑ i, P i k * (μ i * (u - B u i)) ≤
          ((P.transpose ^ (m + 1)) *ᵥ (fun _ : Fin J => μmax * τ0)) k
            + J * (Cst J m * (E + μmax * Dn)) := by
        calc ∑ i, P i k * (μ i * (u - B u i))
            ≤ ∑ i, P i k * (((P.transpose ^ m) *ᵥ (fun _ : Fin J => μmax * τ0)) i
                + Cst J m * (E + μmax * Dn)) :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hIH i) (hP0 i k)
          _ = ∑ i, P i k * ((P.transpose ^ m) *ᵥ (fun _ : Fin J => μmax * τ0)) i
                + (∑ i, P i k) * (Cst J m * (E + μmax * Dn)) := by
              simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
          _ ≤ _ := by
              rw [hwm]
              have := mul_le_mul_of_nonneg_right (hPsum k) (mul_nonneg hC0 hF0)
              linarith
      have ha : μ k * (τ - B τ k) ≤ μ k * (u - B u k) + μ k * ((g / 2) / (μmax + 1))
          + μ k * N.downTime k τ := by
        have := mul_le_mul_of_nonneg_left hτu (hμ0 k)
        calc _ ≤ μ k * (u - B u k + (g / 2) / (μmax + 1) + N.downTime k τ) := this
          _ = _ := by ring
      have hb : μ k * ((g / 2) / (μmax + 1)) ≤ g / 2 := by
        have h1 : μ k * ((g / 2) / (μmax + 1)) ≤ (μmax + 1) * ((g / 2) / (μmax + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith [hμmax k]) hδ0
        linarith [hδ]
      have hc : μ k * N.downTime k τ ≤ μmax * Dn :=
        mul_le_mul (hμmax k) hdτ (downTime_nonneg _ _ _) hμmax0
      rw [hCs] at hg
      have hJ : (J : ℝ) * (Cst J m * (E + μmax * Dn)) = J * Cst J m * (E + μmax * Dn) := by ring
      linarith

lemma xi_bound {J : ℕ} (χ : Fin J → Fin J → ℕ → Bool) (N : NetworkData J)
    (lamv muv : Fin J → ℝ)
    (P : Matrix (Fin J) (Fin J) ℝ) (hP0 : ∀ i j, 0 ≤ P i j) (hP1 : ∀ i j, P i j ≤ 1)
    (B : ℝ → Fin J → ℝ) (τ : ℝ) (k : Fin J) (KA KR KS : ℝ)
    (hA : |(N.A τ k : ℝ) - lamv k * τ| ≤ KA)
    (hR : ∀ i, |(routingCount χ i k (N.S (B τ i) i) : ℝ) - P i k * (N.S (B τ i) i : ℝ)| ≤ KR)
    (hS : ∀ i, |(N.S (B τ i) i : ℝ) - muv i * B τ i| ≤ KS) :
    |xi χ N lamv muv P B τ k| ≤ KA + J * KR + J * KS + KS := by
  have h1 : |∑ i, ((routingCount χ i k (N.S (B τ i) i) : ℝ) - P i k * (N.S (B τ i) i : ℝ))|
      ≤ J * KR := by
    calc _ ≤ ∑ i, |(routingCount χ i k (N.S (B τ i) i) : ℝ) - P i k * (N.S (B τ i) i : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin J, KR := Finset.sum_le_sum fun i _ => hR i
      _ = J * KR := by simp
  have h2 : |∑ i, P i k * ((N.S (B τ i) i : ℝ) - muv i * B τ i)| ≤ J * KS := by
    calc _ ≤ ∑ i, |P i k * ((N.S (B τ i) i : ℝ) - muv i * B τ i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin J, KS := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, abs_of_nonneg (hP0 i k)]
          calc P i k * |(N.S (B τ i) i : ℝ) - muv i * B τ i| ≤ 1 * KS :=
                mul_le_mul (hP1 i k) (hS i) (abs_nonneg _) zero_le_one
            _ = KS := one_mul _
      _ = J * KS := by simp
  have h3 := abs_le.mp (hS k)
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  have hA' := abs_le.mp hA
  show |(N.A τ k : ℝ) - lamv k * τ
      + ∑ i, ((routingCount χ i k (N.S (B τ i) i) : ℝ) - P i k * (N.S (B τ i) i : ℝ))
      + ∑ i, P i k * ((N.S (B τ i) i : ℝ) - muv i * B τ i)
      - ((N.S (B τ k) k : ℝ) - muv k * B τ k)| ≤ _
  rw [abs_le]
  constructor <;> linarith

lemma uoc_bound {E : Type*} [NormedAddCommGroup E] {f : ℕ → ℝ → E} {g : ℝ → E}
    (h : UocTendsto f g) (T : ℝ) (hg : ContinuousOn g (Set.Icc 0 T)) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ t ∈ Set.Icc 0 T, ‖f n t‖ ≤ K := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine ⟨|C| + 1, by positivity, ?_⟩
  filter_upwards [h T 1 one_pos] with n hn t ht
  have h1 := hn t ht
  have h2 := hC t ht
  have h3 := norm_sub_norm_le (f n t) (g t)
  linarith [le_abs_self C]

lemma div_sqrt_bound {X K : ℝ} {n : ℕ} (hn : 1 ≤ n) (h : |X / Real.sqrt n| ≤ K) :
    |X| ≤ K * Real.sqrt n := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))
  rw [abs_div, abs_of_pos hs, div_le_iff₀ hs] at h
  exact h

lemma rate_conv {J : ℕ} (a : ℕ → Fin J → ℝ) (a0 c : Fin J → ℝ)
    (h : Tendsto (fun n : ℕ => Real.sqrt n • (a n - a0)) atTop (𝓝 c)) :
    Tendsto a atTop (𝓝 a0) := by
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsqrt
  have h2 : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹ • (Real.sqrt n • (a n - a0))) atTop
      (𝓝 ((0 : ℝ) • c)) := hinv.smul h
  rw [zero_smul] at h2
  have h3 : Tendsto (fun n : ℕ => a0 + (Real.sqrt n)⁻¹ • (Real.sqrt n • (a n - a0))) atTop
      (𝓝 (a0 + 0)) := tendsto_const_nhds.add h2
  rw [add_zero] at h3
  apply h3.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))).ne'
  rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
  abel


theorem lemma42 {J : ℕ} (χ : ℕ → Fin J → Fin J → ℕ → Bool) (net : ℕ → NetworkData J)
    (lamn mun : ℕ → Fin J → ℝ) (lam mu clam cmu : Fin J → ℝ) (P : Matrix (Fin J) (Fin J) ℝ)
    (L : LimitData J) (Z : ℕ → ℝ → Fin J → ℤ) (B : ℕ → ℝ → Fin J → ℝ)
    (hH : PathwiseHypRows χ net lamn mun lam mu clam cmu P L)
    (hsol : ∀ n, IsQueueSolution (χ n) (net n) (Z n) (B n)) :
    ∀ j : Fin J, UocTendsto (fun (n : ℕ) (t : ℝ) => B n (n * t) j / n) (fun t => t) := by
  unfold PathwiseHypRows at hH
  obtain ⟨hvalid, hpar, hprim, hreg⟩ := hH
  unfold ParamHyp at hpar
  obtain ⟨hlam, -, hmu, hmu0, hlamEq, hPT⟩ := hpar
  unfold IsTransientSubstochastic at hPT
  obtain ⟨hP0, hP1row, hPk⟩ := hPT
  unfold PrimConv at hprim
  obtain ⟨hZ0, hA, hS, hR, hUD⟩ := hprim
  unfold LimitRegular at hreg
  obtain ⟨hAc, hSc, hRc, hsum, -⟩ := hreg
  have hP1 : ∀ i j, P i j ≤ 1 := fun i j =>
    (Finset.single_le_sum (f := fun j' => P i j') (fun j' _ => hP0 i j')
      (Finset.mem_univ j)).trans (hP1row i)
  have hPsum : ∀ k, ∑ i, P i k ≤ (J : ℝ) := by
    intro k
    calc ∑ i, P i k ≤ ∑ _i : Fin J, (1 : ℝ) := Finset.sum_le_sum fun i _ => hP1 i k
      _ = J := by simp
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlamc := rate_conv lamn lam clam hlam
  have hmuc := rate_conv mun mu cmu hmu
  have hc : ∀ k, Tendsto (fun n => lamn n k - mun n k + ∑ i, P i k * mun n i) atTop (𝓝 0) := by
    intro k
    have e : lam k - mu k + ∑ i, P i k * mu i = 0 := by
      have h := congrFun hlamEq k
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, tmul_apply] at h
      rw [h]
      ring
    rw [← e]
    exact ((tendsto_pi_nhds.1 hlamc k).sub (tendsto_pi_nhds.1 hmuc k)).add
      (tendsto_finset_sum _ fun i _ => (tendsto_pi_nhds.1 hmuc i).const_mul (P i k))
  have hupc : ∀ k l, Tendsto (fun n : ℕ => (net n).up k l / (n : ℝ)) atTop (𝓝 (L.up k l)) := by
    intro k l
    have h1 := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hUD k) l
    exact (continuous_fst.tendsto _).comp h1
  have hdnc : ∀ k l, Tendsto (fun n : ℕ => (net n).down k l / Real.sqrt n) atTop
      (𝓝 (L.down k l)) := by
    intro k l
    have h1 := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hUD k) l
    exact (continuous_snd.tendsto _).comp h1
  intro j0 T ε hε
  obtain ⟨T1, hT1⟩ : ∃ T1, T1 = max T 0 := ⟨_, rfl⟩
  have hT10 : 0 ≤ T1 := by rw [hT1]; exact le_max_right T 0
  have hTT1 : T ≤ T1 := by rw [hT1]; exact le_max_left T 0
  obtain ⟨μmax, hμmaxdef⟩ : ∃ μmax : ℝ, μmax = ∑ k, (mu k + 1) := ⟨_, rfl⟩
  have hμmaxk : ∀ k, mu k + 1 ≤ μmax := fun k => by
    rw [hμmaxdef]
    exact Finset.single_le_sum (f := fun k => mu k + 1) (fun i _ => by linarith [hmu0 i])
      (Finset.mem_univ k)
  have hμmax0 : 0 ≤ μmax := by
    rw [hμmaxdef]
    exact Finset.sum_nonneg fun i _ => by linarith [hmu0 i]
  have hmuev : ∀ᶠ n in atTop, ∀ k, mu k / 2 < mun n k ∧ mun n k < mu k + 1 := by
    rw [eventually_all]
    intro k
    have h := tendsto_pi_nhds.1 hmuc k
    exact (h.eventually (lt_mem_nhds (by linarith [hmu0 k]))).and
      (h.eventually (gt_mem_nhds (by linarith)))
  obtain ⟨γ, hγdef⟩ : ∃ γ, γ = mu j0 / 2 * ε := ⟨_, rfl⟩
  have hγ : 0 < γ := by rw [hγdef]; exact mul_pos (half_pos (hmu0 j0)) hε
  -- choice of m
  have hPm : Tendsto (fun m : ℕ => ((P ^ m).transpose *ᵥ (fun _ : Fin J => μmax * T1)) j0)
      atTop (𝓝 0) := by
    have hcont : Continuous (fun M : Matrix (Fin J) (Fin J) ℝ =>
        (M.transpose *ᵥ (fun _ : Fin J => μmax * T1)) j0) :=
      (continuous_apply j0).comp
        (Continuous.matrix_mulVec (Continuous.matrix_transpose continuous_id) continuous_const)
    have h : Tendsto (fun m : ℕ => ((P ^ m).transpose *ᵥ (fun _ : Fin J => μmax * T1)) j0)
        atTop (𝓝 (((0 : Matrix (Fin J) (Fin J) ℝ).transpose *ᵥ
          (fun _ : Fin J => μmax * T1)) j0)) := (hcont.tendsto 0).comp hPk
    have e : ((0 : Matrix (Fin J) (Fin J) ℝ).transpose *ᵥ (fun _ : Fin J => μmax * T1)) j0 = 0 := by
      simp
    rwa [e] at h
  obtain ⟨m, hm⟩ := (hPm.eventually (gt_mem_nhds (half_pos hγ))).exists
  rw [Matrix.transpose_pow] at hm
  -- choice of η
  have hC0 := Cst_nonneg J m
  have hD : 0 < (Cst J m + 1) * (1 + μmax) := mul_pos (by linarith) (by linarith)
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = γ / (4 * ((Cst J m + 1) * (1 + μmax))) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; exact div_pos hγ (by linarith)
  have hCη : Cst J m * (η + μmax * η) < γ / 2 := by
    have h1 : Cst J m * (η + μmax * η) ≤ ((Cst J m + 1) * (1 + μmax)) * η := by
      nlinarith [mul_nonneg hμmax0 hη.le]
    have h2 : ((Cst J m + 1) * (1 + μmax)) * η = γ / 4 := by
      rw [hηdef, mul_div_assoc', div_eq_div_iff (mul_pos (by norm_num : (0:ℝ) < 4) hD).ne'
        (by norm_num : (4:ℝ) ≠ 0)]
      ring
    linarith
  -- uniform bounds on the primitives
  have hAg : ContinuousOn L.toPrim.2.1 (Set.Icc 0 T1) :=
    (hAc.mono Set.Icc_subset_Ici_self).congr (fun t ht => by
      show (if t < 0 then (0 : Fin J → ℝ) else L.A t) = L.A t
      rw [if_neg (not_lt.mpr ht.1)])
  have hSg : ContinuousOn L.toPrim.2.2.1 (Set.Icc 0 T1) :=
    (hSc.mono Set.Icc_subset_Ici_self).congr (fun t ht => by
      show (if t < 0 then (0 : Fin J → ℝ) else L.S t) = L.S t
      rw [if_neg (not_lt.mpr ht.1)])
  obtain ⟨KA, hKA0, hKA⟩ := uoc_bound hA T1 hAg
  obtain ⟨KS, hKS0, hKS⟩ := uoc_bound hS T1 hSg
  obtain ⟨T', hT'⟩ : ∃ T' : ℝ, T' = μmax * T1 + KS := ⟨_, rfl⟩
  have hRg : ContinuousOn L.toPrim.2.2.2.1 (Set.Icc 0 T') :=
    (hRc.mono Set.Icc_subset_Ici_self).congr (fun t ht => by
      show (if t < 0 then (0 : Fin J → Fin J → ℝ) else L.R t) = L.R t
      rw [if_neg (not_lt.mpr ht.1)])
  obtain ⟨KR, hKR0, hKR⟩ := uoc_bound hR T' hRg
  have hAn : ∀ᶠ n in atTop, ∀ t ∈ Set.Icc 0 T1, ∀ k,
      |((net n).A ((n : ℝ) * t) k : ℝ) - lamn n k * n * t| ≤ KA * Real.sqrt n := by
    filter_upwards [hKA, eventually_ge_atTop 1] with n hn hn1 t ht k
    have h1 : ‖(if t < 0 then (0 : ℝ) else
        (((net n).A ((n : ℝ) * t) k : ℝ) - lamn n k * n * t) / Real.sqrt n)‖ ≤ KA :=
      (norm_le_pi_norm ((scaledPrimitives (χ n) (net n) (lamn n) (mun n) P n).2.1 t) k).trans
        (hn t ht)
    rw [if_neg (not_lt.mpr ht.1), Real.norm_eq_abs] at h1
    exact div_sqrt_bound hn1 h1
  have hSn : ∀ᶠ n in atTop, ∀ t ∈ Set.Icc 0 T1, ∀ k,
      |((net n).S ((n : ℝ) * t) k : ℝ) - mun n k * n * t| ≤ KS * Real.sqrt n := by
    filter_upwards [hKS, eventually_ge_atTop 1] with n hn hn1 t ht k
    have h1 : ‖(if t < 0 then (0 : ℝ) else
        (((net n).S ((n : ℝ) * t) k : ℝ) - mun n k * n * t) / Real.sqrt n)‖ ≤ KS :=
      (norm_le_pi_norm ((scaledPrimitives (χ n) (net n) (lamn n) (mun n) P n).2.2.1 t) k).trans
        (hn t ht)
    rw [if_neg (not_lt.mpr ht.1), Real.norm_eq_abs] at h1
    exact div_sqrt_bound hn1 h1
  have hRn : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc 0 T', ∀ i k,
      |(routingCount (χ n) i k ⌊(n : ℝ) * t⌋₊ : ℝ) - P i k * n * t| ≤ KR * Real.sqrt n := by
    filter_upwards [hKR, eventually_ge_atTop 1] with n hn hn1 t ht i k
    have h1 : ‖(if t < 0 then (0 : ℝ) else
        ((routingCount (χ n) i k ⌊(n : ℝ) * t⌋₊ : ℝ) - P i k * n * t) / Real.sqrt n)‖ ≤ KR :=
      (norm_le_pi_norm ((scaledPrimitives (χ n) (net n) (lamn n) (mun n) P n).2.2.2.1 t i) k).trans
        ((norm_le_pi_norm ((scaledPrimitives (χ n) (net n) (lamn n) (mun n) P n).2.2.2.1 t) i).trans
          (hn t ht))
    rw [if_neg (not_lt.mpr ht.1), Real.norm_eq_abs] at h1
    exact div_sqrt_bound hn1 h1
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = ‖L.toPrim.1‖ + 1 := ⟨_, rfl⟩
  have hZ0n : ∀ᶠ n in atTop, ∀ k, |((net n).Z0 k : ℝ)| ≤ K0 * Real.sqrt n := by
    filter_upwards [hZ0.norm.eventually (gt_mem_nhds (lt_add_one ‖L.toPrim.1‖)),
      eventually_ge_atTop 1] with n hn hn1 k
    have h1 : ‖((net n).Z0 k : ℝ) / Real.sqrt n‖ ≤ K0 := by
      rw [hK0]
      exact (norm_le_pi_norm (scaledPrimitives (χ n) (net n) (lamn n) (mun n) P n).1 k).trans hn.le
    rw [Real.norm_eq_abs] at h1
    exact div_sqrt_bound hn1 h1
  have hK0nn : 0 ≤ K0 := by rw [hK0]; positivity
  obtain ⟨Kxi, hKxi⟩ : ∃ Kxi : ℝ, Kxi = KA + J * KR + J * KS + KS := ⟨_, rfl⟩
  have hsq : ∀ᶠ n : ℕ in atTop, 2 * (K0 + Kxi) ≤ Real.sqrt n * η := by
    filter_upwards [hsqrt.eventually (eventually_ge_atTop (2 * (K0 + Kxi) / η))] with n hn
    rwa [div_le_iff₀ hη] at hn
  have hcn : ∀ᶠ n in atTop, ∀ k, |lamn n k - mun n k + ∑ i, P i k * mun n i| * T1 ≤ η / 2 := by
    rw [eventually_all]
    intro k
    have hr : 0 < η / (2 * (T1 + 1)) := div_pos hη (by linarith)
    filter_upwards [(hc k).eventually (Ioo_mem_nhds (show -(η / (2 * (T1 + 1))) < 0 by linarith) hr)]
      with n hn
    have h1 : |lamn n k - mun n k + ∑ i, P i k * mun n i| < η / (2 * (T1 + 1)) :=
      abs_lt.mpr ⟨hn.1, hn.2⟩
    rw [lt_div_iff₀ (show (0:ℝ) < 2 * (T1 + 1) by linarith)] at h1
    nlinarith [abs_nonneg (lamn n k - mun n k + ∑ i, P i k * mun n i)]
  have hdown : ∀ᶠ n in atTop, ∀ k, (net n).downTime k (n * T1) ≤ n * η := by
    rw [eventually_all]
    intro k
    obtain ⟨M, hM⟩ := ((hsum k).eventually (eventually_gt_atTop (T1 + 1))).exists
    have hup_sum : Tendsto (fun n : ℕ => ∑ l ∈ Finset.range M, (net n).up k l / (n : ℝ)) atTop
        (𝓝 (∑ l ∈ Finset.range M, L.up k l)) := tendsto_finset_sum _ fun l _ => hupc k l
    have hdn_sum : Tendsto (fun n : ℕ => ∑ l ∈ Finset.range M, (net n).down k l / Real.sqrt n)
        atTop (𝓝 (∑ l ∈ Finset.range M, L.down k l)) := tendsto_finset_sum _ fun l _ => hdnc k l
    filter_upwards [hup_sum.eventually (lt_mem_nhds (show T1 < ∑ l ∈ Finset.range M, L.up k l by
        linarith)),
      hdn_sum.eventually (gt_mem_nhds (lt_add_one (∑ l ∈ Finset.range M, L.down k l))),
      hsqrt.eventually (eventually_ge_atTop ((∑ l ∈ Finset.range M, L.down k l + 1) / η)),
      eventually_ge_atTop 1] with n h1 h2 h3 hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
    rw [← Finset.sum_div, lt_div_iff₀ hnpos] at h1
    rw [← Finset.sum_div, div_lt_iff₀ hs] at h2
    rw [div_le_iff₀ hη] at h3
    have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnpos.le
    calc (net n).downTime k (n * T1) ≤ ∑ l ∈ Finset.range M, (net n).down k l :=
          downTime_le_sum _ (hvalid n).1 k _ M (by linarith)
      _ ≤ (∑ l ∈ Finset.range M, L.down k l + 1) * Real.sqrt n := h2.le
      _ ≤ (Real.sqrt n * η) * Real.sqrt n := mul_le_mul_of_nonneg_right h3 hs.le
      _ = n * η := by
          rw [show Real.sqrt n * η * Real.sqrt n = (Real.sqrt n * Real.sqrt n) * η by ring, hss]
  filter_upwards [eventually_ge_atTop 1, hmuev, hcn, hZ0n, hAn, hSn, hRn, hdown, hsq]
    with n hn1 hmun hcn' hZ0' hA' hS' hR' hdown' hsq'
  intro t ht
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnpos.le
  have hs1 : 1 ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn1)
  have hsn : Real.sqrt n ≤ n := by nlinarith [mul_le_mul_of_nonneg_left hs1 hs.le]
  have hmun0 : ∀ k, 0 ≤ mun n k := fun k => by linarith [(hmun k).1, hmu0 k]
  have hmunmax : ∀ k, mun n k ≤ μmax := fun k => by linarith [(hmun k).2, hμmaxk k]
  -- the bound on the free part
  have hE : ∀ τ ∈ Set.Icc 0 ((n : ℝ) * T1), ∀ k,
      |((net n).Z0 k : ℝ) + xi (χ n) (net n) (lamn n) (mun n) P (B n) τ k
        + (lamn n k - mun n k + ∑ i, P i k * mun n i) * τ| ≤ n * η := by
    intro τ hτ k
    have hτn : τ / n ∈ Set.Icc 0 T1 :=
      ⟨div_nonneg hτ.1 hnpos.le, (div_le_iff₀ hnpos).2 (by linarith [hτ.2])⟩
    have hA1 := hA' (τ / n) hτn k
    have e1 : lamn n k * n * (τ / n) = lamn n k * τ := by rw [mul_assoc, mul_div_cancel₀ τ hn0]
    rw [e1, mul_div_cancel₀ τ hn0] at hA1
    have hSi : ∀ i, |((net n).S (B n τ i) i : ℝ) - mun n i * B n τ i| ≤ KS * Real.sqrt n := by
      intro i
      obtain ⟨hB0, hB1⟩ := B_bounds (χ n) (net n) (Z n) (B n) (hsol n) τ hτ.1 i
      have hBn : B n τ i / n ∈ Set.Icc 0 T1 :=
        ⟨div_nonneg hB0 hnpos.le, (div_le_iff₀ hnpos).2 (by linarith [hτ.2])⟩
      have h1 := hS' (B n τ i / n) hBn i
      have e2 : mun n i * n * (B n τ i / n) = mun n i * B n τ i := by
        rw [mul_assoc, mul_div_cancel₀ _ hn0]
      rw [e2, mul_div_cancel₀ _ hn0] at h1
      exact h1
    have hRi : ∀ i, |(routingCount (χ n) i k ((net n).S (B n τ i) i) : ℝ)
        - P i k * ((net n).S (B n τ i) i : ℝ)| ≤ KR * Real.sqrt n := by
      intro i
      obtain ⟨hB0, hB1⟩ := B_bounds (χ n) (net n) (Z n) (B n) (hsol n) τ hτ.1 i
      have hSb := abs_le.mp (hSi i)
      have hmB : mun n i * B n τ i ≤ μmax * (n * T1) :=
        mul_le_mul (hmunmax i) (by linarith [hτ.2]) hB0 hμmax0
      have hKS : KS * Real.sqrt n ≤ KS * n := mul_le_mul_of_nonneg_left hsn hKS0
      have hmem : ((net n).S (B n τ i) i : ℝ) / n ∈ Set.Icc 0 T' := by
        refine ⟨div_nonneg (Nat.cast_nonneg _) hnpos.le, (div_le_iff₀ hnpos).2 ?_⟩
        rw [hT']
        linarith [hSb.2]
      have h1 := hR' _ hmem i k
      have e3 : P i k * n * (((net n).S (B n τ i) i : ℝ) / n) = P i k * ((net n).S (B n τ i) i : ℝ) := by
        rw [mul_assoc, mul_div_cancel₀ _ hn0]
      rw [e3, mul_div_cancel₀ _ hn0, Nat.floor_natCast] at h1
      exact h1
    have hxi := xi_bound (χ n) (net n) (lamn n) (mun n) P hP0 hP1 (B n) τ k
      (KA * Real.sqrt n) (KR * Real.sqrt n) (KS * Real.sqrt n) hA1 hRi hSi
    have hxi' : |xi (χ n) (net n) (lamn n) (mun n) P (B n) τ k| ≤ Kxi * Real.sqrt n := by
      rw [hKxi]
      calc _ ≤ KA * Real.sqrt n + J * (KR * Real.sqrt n) + J * (KS * Real.sqrt n)
            + KS * Real.sqrt n := hxi
        _ = _ := by ring
    have hcτ : |(lamn n k - mun n k + ∑ i, P i k * mun n i) * τ| ≤ n * (η / 2) := by
      rw [abs_mul, abs_of_nonneg hτ.1]
      have h1 := mul_le_mul_of_nonneg_left (hcn' k) hnpos.le
      have h2 : |lamn n k - mun n k + ∑ i, P i k * mun n i| * τ
          ≤ |lamn n k - mun n k + ∑ i, P i k * mun n i| * (n * T1) :=
        mul_le_mul_of_nonneg_left hτ.2 (abs_nonneg _)
      linarith
    have hZk := abs_le.mp (hZ0' k)
    have hxi2 := abs_le.mp hxi'
    have hc2 := abs_le.mp hcτ
    have hsq2 : 2 * (K0 + Kxi) * Real.sqrt n ≤ Real.sqrt n * η * Real.sqrt n :=
      mul_le_mul_of_nonneg_right hsq' hs.le
    have hsq3 : Real.sqrt n * η * Real.sqrt n = n * η := by
      rw [show Real.sqrt n * η * Real.sqrt n = (Real.sqrt n * Real.sqrt n) * η by ring, hss]
    rw [abs_le]
    constructor <;> linarith
  have hbound := reflection_bound (χ n) (net n) (hvalid n) (Z n) (B n) (hsol n) P hP0 hPsum
    (mun n) hmun0 μmax hμmax0 hmunmax
    (fun τ k => ((net n).Z0 k : ℝ) + xi (χ n) (net n) (lamn n) (mun n) P (B n) τ k
        + (lamn n k - mun n k + ∑ i, P i k * mun n i) * τ)
    (fun τ hτ k => Z_identity (χ n) (net n) (Z n) (B n) (hsol n) (lamn n) (mun n) P τ hτ k)
    ((n : ℝ) * T1) (n * η) (n * η) (mul_nonneg hnpos.le hη.le) (mul_nonneg hnpos.le hη.le)
    hE hdown' m
  have htT : (n : ℝ) * t ∈ Set.Icc 0 ((n : ℝ) * T1) :=
    ⟨mul_nonneg hnpos.le ht.1, mul_le_mul_of_nonneg_left (ht.2.trans hTT1) hnpos.le⟩
  have hb := hbound ((n : ℝ) * t) htT j0
  have hfun : (fun _ : Fin J => μmax * ((n : ℝ) * T1)) = (n : ℝ) • (fun _ : Fin J => μmax * T1) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfun, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hb
  obtain ⟨hB0, hB1⟩ := B_bounds (χ n) (net n) (Z n) (B n) (hsol n) ((n : ℝ) * t) htT.1 j0
  have hmunj : mu j0 / 2 < mun n j0 := (hmun j0).1
  have hγle : γ ≤ mun n j0 * ε := by
    rw [hγdef]; nlinarith [mul_lt_mul_of_pos_right hmunj hε]
  have hb2 : mun n j0 * ((n : ℝ) * t - B n ((n : ℝ) * t) j0) < n * γ := by
    have h1 : Cst J m * (n * η + μmax * (n * η)) = n * (Cst J m * (η + μmax * η)) := by ring
    rw [h1] at hb
    have h2 := mul_lt_mul_of_pos_left hm hnpos
    have h3 := mul_lt_mul_of_pos_left hCη hnpos
    linarith
  have hkey : (n : ℝ) * t - B n ((n : ℝ) * t) j0 < n * ε := by
    have hmpos : 0 < mun n j0 := by linarith [hmu0 j0]
    by_contra hcon
    push_neg at hcon
    have h1 := mul_le_mul_of_nonneg_left hcon hmpos.le
    have h2 := mul_le_mul_of_nonneg_left hγle hnpos.le
    linarith
  show ‖B n ((n : ℝ) * t) j0 / n - t‖ < ε
  rw [Real.norm_eq_abs, show B n ((n : ℝ) * t) j0 / n - t = (B n ((n : ℝ) * t) j0 - n * t) / n by
    rw [sub_div, mul_div_cancel_left₀ t hn0], abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos,
    abs_lt]
  have hεn : 0 < ε * n := mul_pos hε hnpos
  constructor <;> linarith


end ChenWhitt93.JumpDiffusion.RowsCentered

open ChenWhitt93.JumpDiffusion ChenWhitt93.JumpDiffusion.RowsCentered in
theorem ChenWhitt93.JumpDiffusion.eq_4_24_rows {J : ℕ} (χ : ℕ → Fin J → Fin J → ℕ → Bool) (net : ℕ → NetworkData J)
    (lamn mun : ℕ → Fin J → ℝ) (lam mu clam cmu : Fin J → ℝ) (P : Matrix (Fin J) (Fin J) ℝ)
    (L : LimitData J) (Z : ℕ → ℝ → Fin J → ℤ) (B : ℕ → ℝ → Fin J → ℝ)
    (hH : PathwiseHypRows χ net lamn mun lam mu clam cmu P L)
    (hsol : ∀ n, IsQueueSolution (χ n) (net n) (Z n) (B n)) :
    UocTendsto (fun (n : ℕ) (t : ℝ) => (Real.sqrt n)⁻¹ • xi (χ n) (net n) (lamn n) (mun n) P (B n) (n * t))
      (xiHat L mu P) ∧
    ContinuousOn (xiHat L mu P) (Set.Ici 0) := by
  have h42 := lemma42 χ net lamn mun lam mu clam cmu P L Z B hH hsol
  unfold PathwiseHypRows at hH
  obtain ⟨hvalid, hpar, hprim, hreg⟩ := hH
  unfold ParamHyp at hpar
  obtain ⟨hlam, -, hmu, hmu0, hlamEq, hPT⟩ := hpar
  unfold IsTransientSubstochastic at hPT
  obtain ⟨hP0, hP1row, hPk⟩ := hPT
  unfold PrimConv at hprim
  obtain ⟨hZ0, hA, hS, hR, hUD⟩ := hprim
  unfold LimitRegular at hreg
  obtain ⟨hAc, hSc, hRc, hsum, -⟩ := hreg
  have hP1 : ∀ i j, P i j ≤ 1 := fun i j =>
    (Finset.single_le_sum (f := fun j' => P i j') (fun j' _ => hP0 i j')
      (Finset.mem_univ j)).trans (hP1row i)
  have hmuc := rate_conv mun mu cmu hmu
  have hRmu : ∀ k, ContinuousOn (fun t => L.R (mu k * t)) (Set.Ici 0) := fun k =>
    hRc.comp (continuous_mul_left (mu k)).continuousOn
      (fun t ht => mul_nonneg (hmu0 k).le ht)
  refine ⟨?_, ?_⟩
  swap
  · apply continuousOn_pi.2
    intro j
    show ContinuousOn
      (fun t => L.A t j + ∑ k, (L.R (mu k * t) k j + P k j * L.S t k) - L.S t j) (Set.Ici 0)
    have cA : ContinuousOn (fun t => L.A t j) (Set.Ici 0) :=
      (continuous_apply j).comp_continuousOn hAc
    have cS : ∀ k, ContinuousOn (fun t => L.S t k) (Set.Ici 0) := fun k =>
      (continuous_apply k).comp_continuousOn hSc
    have cR : ∀ k, ContinuousOn (fun t => L.R (mu k * t) k j) (Set.Ici 0) := fun k => by
      have hc : Continuous (fun f : Fin J → Fin J → ℝ => f k j) :=
        continuous_apply_apply k j
      exact hc.comp_continuousOn (hRmu k)
    have cSum : ContinuousOn (fun t => ∑ k, (L.R (mu k * t) k j + P k j * L.S t k)) (Set.Ici 0) :=
      continuousOn_finset_sum _ fun k _ => (cR k).add (continuousOn_const.mul (cS k))
    exact (cA.add cSum).sub (cS j)
  intro T ε hε
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨T1, hT1⟩ : ∃ T1, T1 = max T 0 := ⟨_, rfl⟩
  have hT10 : 0 ≤ T1 := by rw [hT1]; exact le_max_right T 0
  have hTT1 : T ≤ T1 := by rw [hT1]; exact le_max_left T 0
  obtain ⟨μmax, hμmaxdef⟩ : ∃ μmax : ℝ, μmax = ∑ k, (mu k + 1) := ⟨_, rfl⟩
  have hμmaxk : ∀ k, mu k + 1 ≤ μmax := fun k => by
    rw [hμmaxdef]
    exact Finset.single_le_sum (f := fun k => mu k + 1) (fun i _ => by linarith [hmu0 i])
      (Finset.mem_univ k)
  have hμmax0 : 0 ≤ μmax := by
    rw [hμmaxdef]
    exact Finset.sum_nonneg fun i _ => by linarith [hmu0 i]
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  obtain ⟨ε', hε'def⟩ : ∃ ε' : ℝ, ε' = ε / (2 * J + 3) := ⟨_, rfl⟩
  have hε' : 0 < ε' := by rw [hε'def]; exact div_pos hε (by linarith)
  have hεε : (2 * J + 2) * ε' < ε := by
    rw [hε'def, mul_div_assoc', div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * J + 3)]
    nlinarith
  have hSg : ContinuousOn L.toPrim.2.2.1 (Set.Icc 0 T1) :=
    (hSc.mono Set.Icc_subset_Ici_self).congr (fun t ht => by
      show (if t < 0 then (0 : Fin J → ℝ) else L.S t) = L.S t
      rw [if_neg (not_lt.mpr ht.1)])
  obtain ⟨KS, hKS0, hKS⟩ := uoc_bound hS T1 hSg
  obtain ⟨T', hT'⟩ : ∃ T' : ℝ, T' = μmax * T1 + KS := ⟨_, rfl⟩
  obtain ⟨δS, hδS, hδSc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hSc.mono (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) T1 ⊆ Set.Ici 0))) (ε' / 2) (half_pos hε')
  obtain ⟨δR, hδR, hδRc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hRc.mono (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) T' ⊆ Set.Ici 0))) (ε' / 2) (half_pos hε')
  obtain ⟨η1, hη1def⟩ : ∃ η1 : ℝ, η1 = min δS (δR / 3 / (μmax + 1)) := ⟨_, rfl⟩
  have hη1 : 0 < η1 := by
    rw [hη1def]
    exact lt_min hδS (div_pos (by linarith) (by linarith))
  have hη1S : η1 ≤ δS := by rw [hη1def]; exact min_le_left _ _
  have hη1R : (μmax + 1) * η1 ≤ δR / 3 := by
    have h1 : η1 ≤ δR / 3 / (μmax + 1) := by rw [hη1def]; exact min_le_right _ _
    calc (μmax + 1) * η1 ≤ (μmax + 1) * (δR / 3 / (μmax + 1)) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = δR / 3 := mul_div_cancel₀ _ (show (0 : ℝ) < μmax + 1 by linarith).ne'
  have hAu : ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc 0 T1, ∀ k,
      |(((net n).A ((n : ℝ) * s) k : ℝ) - lamn n k * n * s) / Real.sqrt n - L.A s k| < ε' := by
    filter_upwards [hA T1 ε' hε'] with n hn s hs k
    have hs' : ¬ s < 0 := not_lt.mpr hs.1
    have h1 : ‖(if s < 0 then (0 : ℝ) else
        (((net n).A ((n : ℝ) * s) k : ℝ) - lamn n k * n * s) / Real.sqrt n)
          - (if s < 0 then (0 : Fin J → ℝ) else L.A s) k‖ < ε' :=
      lt_of_le_of_lt (norm_le_pi_norm ((scaledPrimitives (χ n) (net n) (lamn n) (mun n) P n).2.1 s
        - L.toPrim.2.1 s) k) (hn s hs)
    rw [if_neg hs', if_neg hs', Real.norm_eq_abs] at h1
    exact h1
  have hSu : ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc 0 T1, ∀ k,
      |(((net n).S ((n : ℝ) * s) k : ℝ) - mun n k * n * s) / Real.sqrt n - L.S s k| < ε' / 2 := by
    filter_upwards [hS T1 (ε' / 2) (half_pos hε')] with n hn s hs k
    have hs' : ¬ s < 0 := not_lt.mpr hs.1
    have h1 : ‖(if s < 0 then (0 : ℝ) else
        (((net n).S ((n : ℝ) * s) k : ℝ) - mun n k * n * s) / Real.sqrt n)
          - (if s < 0 then (0 : Fin J → ℝ) else L.S s) k‖ < ε' / 2 :=
      lt_of_le_of_lt (norm_le_pi_norm ((scaledPrimitives (χ n) (net n) (lamn n) (mun n) P n).2.2.1 s
        - L.toPrim.2.2.1 s) k) (hn s hs)
    rw [if_neg hs', if_neg hs', Real.norm_eq_abs] at h1
    exact h1
  have hRu : ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc 0 T', ∀ i k,
      |((routingCount (χ n) i k ⌊(n : ℝ) * s⌋₊ : ℝ) - P i k * n * s) / Real.sqrt n - L.R s i k|
        < ε' / 2 := by
    filter_upwards [hR T' (ε' / 2) (half_pos hε')] with n hn s hs i k
    have hs' : ¬ s < 0 := not_lt.mpr hs.1
    have h1 : ‖(if s < 0 then (0 : ℝ) else
        ((routingCount (χ n) i k ⌊(n : ℝ) * s⌋₊ : ℝ) - P i k * n * s) / Real.sqrt n)
          - (if s < 0 then (0 : Fin J → Fin J → ℝ) else L.R s) i k‖ < ε' / 2 :=
      lt_of_le_of_lt ((norm_le_pi_norm (((scaledPrimitives (χ n) (net n) (lamn n) (mun n) P n).2.2.2.1 s
        - L.toPrim.2.2.2.1 s) i) k).trans
          (norm_le_pi_norm ((scaledPrimitives (χ n) (net n) (lamn n) (mun n) P n).2.2.2.1 s
            - L.toPrim.2.2.2.1 s) i)) (hn s hs)
    rw [if_neg hs', if_neg hs', Real.norm_eq_abs] at h1
    exact h1
  have hSn : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc 0 T1, ∀ k,
      |((net n).S ((n : ℝ) * t) k : ℝ) - mun n k * n * t| ≤ KS * Real.sqrt n := by
    filter_upwards [hKS, eventually_ge_atTop 1] with n hn hn1 t ht k
    have h1 : ‖(if t < 0 then (0 : ℝ) else
        (((net n).S ((n : ℝ) * t) k : ℝ) - mun n k * n * t) / Real.sqrt n)‖ ≤ KS :=
      (norm_le_pi_norm ((scaledPrimitives (χ n) (net n) (lamn n) (mun n) P n).2.2.1 t) k).trans
        (hn t ht)
    rw [if_neg (not_lt.mpr ht.1), Real.norm_eq_abs] at h1
    exact div_sqrt_bound hn1 h1
  have hBu : ∀ᶠ n : ℕ in atTop, ∀ k, ∀ t ∈ Set.Icc 0 T1, |B n (n * t) k / n - t| < η1 := by
    rw [eventually_all]
    intro k
    filter_upwards [h42 k T1 η1 hη1] with n hn t ht
    have h1 := hn t ht
    rw [Real.norm_eq_abs] at h1
    exact h1
  have hmuev : ∀ᶠ n : ℕ in atTop, ∀ k, mu k / 2 < mun n k ∧ mun n k < mu k + 1 := by
    rw [eventually_all]
    intro k
    have h := tendsto_pi_nhds.1 hmuc k
    exact (h.eventually (lt_mem_nhds (by linarith [hmu0 k]))).and
      (h.eventually (gt_mem_nhds (by linarith)))
  have hmud : ∀ᶠ n : ℕ in atTop, ∀ k, |mun n k - mu k| * T1 ≤ δR / 3 := by
    rw [eventually_all]
    intro k
    have hr : 0 < δR / (3 * (T1 + 1)) := div_pos hδR (by linarith)
    filter_upwards [(tendsto_pi_nhds.1 hmuc k).eventually
      (Ioo_mem_nhds (show mu k - δR / (3 * (T1 + 1)) < mu k by linarith)
        (show mu k < mu k + δR / (3 * (T1 + 1)) by linarith))] with n hn
    have h1 : |mun n k - mu k| < δR / (3 * (T1 + 1)) :=
      abs_sub_lt_iff.2 ⟨by linarith [hn.2], by linarith [hn.1]⟩
    rw [lt_div_iff₀ (show (0 : ℝ) < 3 * (T1 + 1) by linarith)] at h1
    nlinarith [abs_nonneg (mun n k - mu k)]
  have hsq : ∀ᶠ n : ℕ in atTop, 3 * KS < Real.sqrt n * δR := by
    filter_upwards [hsqrt.eventually (eventually_gt_atTop (3 * KS / δR))] with n hn
    rwa [div_lt_iff₀ hδR] at hn
  filter_upwards [eventually_ge_atTop 1, hAu, hSu, hRu, hSn, hBu, hmuev, hmud, hsq]
    with n hn1 hAu' hSu' hRu' hSn' hBu' hmuev' hmud' hsq'
  intro t ht
  have htT1 : t ∈ Set.Icc 0 T1 := ⟨ht.1, ht.2.trans hTT1⟩
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnpos.le
  have hnt : 0 ≤ (n : ℝ) * t := mul_nonneg hnpos.le htT1.1
  have hBk : ∀ k, 0 ≤ B n (n * t) k ∧ B n (n * t) k ≤ n * t := fun k =>
    B_bounds (χ n) (net n) (Z n) (B n) (hsol n) (n * t) hnt k
  have hntT : (n : ℝ) * t ≤ n * T1 := mul_le_mul_of_nonneg_left htT1.2 hnpos.le
  have hsk : ∀ k, B n (n * t) k / n ∈ Set.Icc 0 T1 := fun k =>
    ⟨div_nonneg (hBk k).1 hnpos.le, (div_le_iff₀ hnpos).2 (by linarith [(hBk k).2])⟩
  have hmunmax : ∀ k, mun n k ≤ μmax := fun k => by linarith [(hmuev' k).2, hμmaxk k]
  have hSb : ∀ k, |((net n).S (B n (n * t) k) k : ℝ) - mun n k * B n (n * t) k|
      ≤ KS * Real.sqrt n := by
    intro k
    have h1 := hSn' (B n (n * t) k / n) (hsk k) k
    have e2 : mun n k * n * (B n (n * t) k / n) = mun n k * B n (n * t) k := by
      rw [mul_assoc, mul_div_cancel₀ _ hn0]
    rw [e2, mul_div_cancel₀ _ hn0] at h1
    exact h1
  have hSp : ∀ k, |(((net n).S (B n (n * t) k) k : ℝ) - mun n k * B n (n * t) k) / Real.sqrt n
      - L.S t k| < ε' := by
    intro k
    have h1 := hSu' (B n (n * t) k / n) (hsk k) k
    have e2 : mun n k * n * (B n (n * t) k / n) = mun n k * B n (n * t) k := by
      rw [mul_assoc, mul_div_cancel₀ _ hn0]
    rw [e2, mul_div_cancel₀ _ hn0] at h1
    have h2 : |L.S (B n (n * t) k / n) k - L.S t k| < ε' / 2 := by
      have hd := hδSc (B n (n * t) k / n) (hsk k) t htT1
        (by rw [Real.dist_eq]; exact lt_of_lt_of_le (hBu' k t htT1) hη1S)
      refine lt_of_le_of_lt ?_ hd
      rw [← Real.dist_eq]
      exact dist_le_pi_dist _ _ k
    have h3 := abs_sub_le ((((net n).S (B n (n * t) k) k : ℝ) - mun n k * B n (n * t) k)
      / Real.sqrt n) (L.S (B n (n * t) k / n) k) (L.S t k)
    linarith
  show ‖(Real.sqrt n)⁻¹ • xi (χ n) (net n) (lamn n) (mun n) P (B n) (n * t) - xiHat L mu P t‖ < ε
  rw [pi_norm_lt_iff hε]
  intro j
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
  have hRr : ∀ k, |((routingCount (χ n) k j ((net n).S (B n (n * t) k) k) : ℝ)
      - P k j * ((net n).S (B n (n * t) k) k : ℝ)) / Real.sqrt n - L.R (mu k * t) k j| < ε' := by
    intro k
    have hB1 : |B n (n * t) k - n * t| < η1 * n := by
      have h := hBu' k t htT1
      rw [show B n (n * t) k / n - t = (B n (n * t) k - n * t) / n by
        rw [sub_div, mul_div_cancel_left₀ t hn0], abs_div, abs_of_pos hnpos,
        div_lt_iff₀ hnpos] at h
      exact h
    have hSbk := abs_le.mp (hSb k)
    have hsn : Real.sqrt n ≤ n := by
      have hs1 : 1 ≤ Real.sqrt n := by
        rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hn1)
      nlinarith [mul_le_mul_of_nonneg_left hs1 hs.le]
    have hq : ((net n).S (B n (n * t) k) k : ℝ) / n ∈ Set.Icc 0 T' := by
      have hmB : mun n k * B n (n * t) k ≤ μmax * (n * T1) :=
        mul_le_mul (hmunmax k) (by linarith [(hBk k).2]) (hBk k).1 hμmax0
      have hKSn : KS * Real.sqrt n ≤ KS * n := mul_le_mul_of_nonneg_left hsn hKS0
      refine ⟨div_nonneg (Nat.cast_nonneg _) hnpos.le, (div_le_iff₀ hnpos).2 ?_⟩
      rw [hT']
      linarith [hSbk.2]
    have hmt : mu k * t ∈ Set.Icc 0 T' := by
      refine ⟨mul_nonneg (hmu0 k).le htT1.1, ?_⟩
      have : mu k * t ≤ μmax * T1 :=
        mul_le_mul (by linarith [hμmaxk k]) htT1.2 htT1.1 hμmax0
      rw [hT']
      linarith
    have hclose : |((net n).S (B n (n * t) k) k : ℝ) / n - mu k * t| < δR := by
      have ha : 3 * KS * Real.sqrt n < δR * n := by
        have h1 := mul_lt_mul_of_pos_right hsq' hs
        have e : Real.sqrt n * δR * Real.sqrt n = δR * n := by
          rw [show Real.sqrt n * δR * Real.sqrt n = δR * (Real.sqrt n * Real.sqrt n) by ring, hss]
        linarith
      have hb : |(mun n k - mu k) * B n (n * t) k| ≤ n * (δR / 3) := by
        rw [abs_mul, abs_of_nonneg (hBk k).1]
        have h1 : |mun n k - mu k| * B n (n * t) k ≤ |mun n k - mu k| * (n * T1) :=
          mul_le_mul_of_nonneg_left (by linarith [(hBk k).2]) (abs_nonneg _)
        have h2 := mul_le_mul_of_nonneg_left (hmud' k) hnpos.le
        linarith
      have hc : |mu k * (B n (n * t) k - n * t)| ≤ n * (δR / 3) := by
        rw [abs_mul, abs_of_nonneg (hmu0 k).le]
        have h1 : mu k * |B n (n * t) k - n * t| ≤ mu k * (η1 * n) :=
          mul_le_mul_of_nonneg_left hB1.le (hmu0 k).le
        have h2 : mu k * η1 ≤ δR / 3 := by
          have := mul_le_mul_of_nonneg_right (show mu k ≤ μmax + 1 by linarith [hμmaxk k]) hη1.le
          linarith
        have h3 := mul_le_mul_of_nonneg_left h2 hnpos.le
        linarith
      have hb' := abs_le.mp hb
      have hc' := abs_le.mp hc
      have htot : |((net n).S (B n (n * t) k) k : ℝ) - mu k * (n * t)| < δR * n := by
        rw [abs_lt]
        constructor <;> linarith
      rw [show ((net n).S (B n (n * t) k) k : ℝ) / n - mu k * t
          = (((net n).S (B n (n * t) k) k : ℝ) - mu k * (n * t)) / n by
        rw [sub_div, mul_comm (n : ℝ) t, ← mul_assoc, mul_div_cancel_right₀ _ hn0],
        abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos]
      exact htot
    have h1 := hRu' _ hq k j
    have e3 : P k j * n * (((net n).S (B n (n * t) k) k : ℝ) / n)
        = P k j * ((net n).S (B n (n * t) k) k : ℝ) := by
      rw [mul_assoc, mul_div_cancel₀ _ hn0]
    rw [e3, mul_div_cancel₀ _ hn0, Nat.floor_natCast] at h1
    have h2 : |L.R (((net n).S (B n (n * t) k) k : ℝ) / n) k j - L.R (mu k * t) k j|
        < ε' / 2 := by
      have hd := hδRc _ hq _ hmt (by rw [Real.dist_eq]; exact hclose)
      refine lt_of_le_of_lt ?_ hd
      rw [← Real.dist_eq]
      exact (dist_le_pi_dist _ _ j).trans (dist_le_pi_dist _ _ k)
    have h3 := abs_sub_le (((routingCount (χ n) k j ((net n).S (B n (n * t) k) k) : ℝ)
      - P k j * ((net n).S (B n (n * t) k) k : ℝ)) / Real.sqrt n)
      (L.R (((net n).S (B n (n * t) k) k : ℝ) / n) k j) (L.R (mu k * t) k j)
    linarith
  have hxi : (Real.sqrt n)⁻¹ * xi (χ n) (net n) (lamn n) (mun n) P (B n) (n * t) j
      = (((net n).A ((n : ℝ) * t) j : ℝ) - lamn n j * n * t) / Real.sqrt n
        + (∑ k, ((routingCount (χ n) k j ((net n).S (B n (n * t) k) k) : ℝ)
            - P k j * ((net n).S (B n (n * t) k) k : ℝ))) / Real.sqrt n
        + (∑ k, P k j * (((net n).S (B n (n * t) k) k : ℝ) - mun n k * B n (n * t) k))
            / Real.sqrt n
        - (((net n).S (B n (n * t) j) j : ℝ) - mun n j * B n (n * t) j) / Real.sqrt n := by
    show (Real.sqrt n)⁻¹ * ((((net n).A ((n : ℝ) * t) j : ℝ) - lamn n j * (n * t)
      + ∑ k, ((routingCount (χ n) k j ((net n).S (B n (n * t) k) k) : ℝ)
            - P k j * ((net n).S (B n (n * t) k) k : ℝ))
      + ∑ k, P k j * (((net n).S (B n (n * t) k) k : ℝ) - mun n k * B n (n * t) k)
      - (((net n).S (B n (n * t) j) j : ℝ) - mun n j * B n (n * t) j))) = _
    ring
  have hxh : xiHat L mu P t j = L.A t j + ∑ k, L.R (mu k * t) k j
      + ∑ k, P k j * L.S t k - L.S t j := by
    show L.A t j + ∑ k, (L.R (mu k * t) k j + P k j * L.S t k) - L.S t j = _
    rw [Finset.sum_add_distrib]
    ring
  have hsumR : |(∑ k, ((routingCount (χ n) k j ((net n).S (B n (n * t) k) k) : ℝ)
            - P k j * ((net n).S (B n (n * t) k) k : ℝ))) / Real.sqrt n
        - ∑ k, L.R (mu k * t) k j| ≤ J * ε' := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ k, |((routingCount (χ n) k j ((net n).S (B n (n * t) k) k) : ℝ)
            - P k j * ((net n).S (B n (n * t) k) k : ℝ)) / Real.sqrt n - L.R (mu k * t) k j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin J, ε' := Finset.sum_le_sum fun k _ => (hRr k).le
      _ = J * ε' := by simp
  have hsumS : |(∑ k, P k j * (((net n).S (B n (n * t) k) k : ℝ) - mun n k * B n (n * t) k))
        / Real.sqrt n - ∑ k, P k j * L.S t k| ≤ J * ε' := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ k, |P k j * (((net n).S (B n (n * t) k) k : ℝ) - mun n k * B n (n * t) k)
            / Real.sqrt n - P k j * L.S t k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin J, ε' := Finset.sum_le_sum fun k _ => by
          rw [mul_div_assoc, ← mul_sub, abs_mul, abs_of_nonneg (hP0 k j)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hP1 k j)).trans (hSp k).le
      _ = J * ε' := by simp
  rw [hxi, hxh]
  have hAa := abs_lt.mp (hAu' t htT1 j)
  have hR' := abs_le.mp hsumR
  have hS' := abs_le.mp hsumS
  have hSj := abs_lt.mp (hSp j)
  rw [abs_lt]
  constructor <;> linarith



open Filter Topology MeasureTheory Matrix

namespace ChenWhitt93.JumpDiffusion

theorem transient_fin_one_lt_one (P : Matrix (Fin 1) (Fin 1) ℝ)
    (hp : IsTransientSubstochastic P) : P 0 0 < 1 := by
  have hp1 : P 0 0 ≤ 1 := by simpa using hp.2.1 0
  refine lt_of_le_of_ne hp1 fun heq => ?_
  have hP : P = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simpa using heq
  have hlim : Tendsto (fun _ : ℕ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) atTop (𝓝 0) := by
    simpa [hP] using hp.2.2
  have he : (1 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  have he' := congr_fun (congr_fun he 0) 0
  norm_num at he'

private theorem tendsto_unscale_perturbation (f : ℕ → ℝ) (l c : ℝ)
    (h : Tendsto (fun (n : ℕ) => Real.sqrt n * (f n - l)) atTop (𝓝 c)) :
    Tendsto f atTop (𝓝 l) := by
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hh := ((tendsto_inv_atTop_zero.comp hsqrt).mul h).const_add l
  simp only [zero_mul, add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.2 hn
  change l + (Real.sqrt n)⁻¹ * (Real.sqrt n * (f n - l)) = f n
  rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hn0).ne', one_mul]
  ring

theorem single_station_rate_limits (lamn mun : ℕ → Fin 1 → ℝ)
    (lam mu clam cmu : Fin 1 → ℝ) (P : Matrix (Fin 1) (Fin 1) ℝ)
    (h : ParamHyp lamn mun lam mu clam cmu P) :
    Tendsto (fun n => mun n 0) atTop (𝓝 (mu 0)) ∧
    Tendsto (fun (n : ℕ) => Real.sqrt n * (lamn n 0 - (1-P 0 0) * mun n 0)) atTop
      (𝓝 (clam 0 - (1-P 0 0) * cmu 0)) := by
  have hla : Tendsto (fun (n : ℕ) => Real.sqrt n * (lamn n 0 - lam 0)) atTop (𝓝 (clam 0)) := by
    simpa [Function.comp_def,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] using (continuous_apply 0).continuousAt.tendsto.comp h.1
  have hmu : Tendsto (fun (n : ℕ) => Real.sqrt n * (mun n 0 - mu 0)) atTop (𝓝 (cmu 0)) := by
    simpa [Function.comp_def,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] using (continuous_apply 0).continuousAt.tendsto.comp h.2.2.1
  have hbalance : lam 0 = (1-P 0 0) * mu 0 := by
    have he := congr_fun h.2.2.2.2.1 0
    simpa [Matrix.mulVec,dotProduct] using he
  refine ⟨tendsto_unscale_perturbation _ _ _ hmu,?_⟩
  apply (hla.sub (hmu.const_mul (1-P 0 0))).congr'
  refine Eventually.of_forall fun (n : ℕ) => ?_
  change Real.sqrt n * (lamn n 0 - lam 0) - (1-P 0 0) * (Real.sqrt n * (mun n 0 - mu 0)) = _
  rw [hbalance]
  ring

noncomputable def regularFreeRow (χ : ℕ → Fin 1 → Fin 1 → ℕ → Bool) (net : ℕ → NetworkData 1)
    (lamn mun : ℕ → Fin 1 → ℝ) (P : Matrix (Fin 1) (Fin 1) ℝ)
    (B : ℕ → ℝ → Fin 1 → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ((net n).Z0 0 : ℝ) / Real.sqrt n +
    (Real.sqrt n)⁻¹ * xi (χ n) (net n) (lamn n) (mun n) P (B n) (n*t) 0 +
    (Real.sqrt n * (lamn n 0 - (1-P 0 0) * mun n 0)) * t

noncomputable def regularFreeLimit (L : LimitData 1) (mu clam cmu : Fin 1 → ℝ)
    (P : Matrix (Fin 1) (Fin 1) ℝ) (t : ℝ) : ℝ :=
  L.Z0 0 + xiHat L mu P t 0 + (clam 0 - (1-P 0 0)*cmu 0)*t

theorem scaled_free_eq_regular_add_down (χ : ℕ → Fin 1 → Fin 1 → ℕ → Bool)
    (net : ℕ → NetworkData 1) (lamn mun : ℕ → Fin 1 → ℝ) (P : Matrix (Fin 1) (Fin 1) ℝ)
    (B : ℕ → ℝ → Fin 1 → ℝ) (n : ℕ) (hn : 0 < n) (t : ℝ) :
    freeProcess (χ n) (net n) (lamn n) (mun n) P (B n) (n*t) 0 / Real.sqrt n =
      regularFreeRow χ net lamn mun P B n t +
        ((1-P 0 0)*mun n 0) * downScaled (net n).toInterruptions n t 0 := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.2 hn
  have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn').ne'
  simp only [freeProcess,regularFreeRow,eta,Fin.sum_univ_one,downScaled]
  field_simp [hs]
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn'.le
  nlinarith only [hsq,
    congrArg (fun r : ℝ => r * (lamn n 0 - (1-P 0 0)*mun n 0) * t) hsq]

theorem XHat_eq_regular_add_down (L : LimitData 1) (mu clam cmu : Fin 1 → ℝ)
    (P : Matrix (Fin 1) (Fin 1) ℝ) (t : ℝ) :
    XHat L mu clam cmu P t 0 =
      regularFreeLimit L mu clam cmu P t + ((1-P 0 0)*mu 0)*downHat L.up L.down t 0 := by
  simp [XHat,etaHat,regularFreeLimit,Matrix.mulVec,dotProduct]
  ring

theorem regular_free_uoc (χ : ℕ → Fin 1 → Fin 1 → ℕ → Bool) (net : ℕ → NetworkData 1)
    (lamn mun : ℕ → Fin 1 → ℝ) (lam mu clam cmu : Fin 1 → ℝ)
    (P : Matrix (Fin 1) (Fin 1) ℝ) (L : LimitData 1)
    (Z : ℕ → ℝ → Fin 1 → ℤ) (B : ℕ → ℝ → Fin 1 → ℝ)
    (hH : PathwiseHypRows χ net lamn mun lam mu clam cmu P L)
    (hsol : ∀ n, IsQueueSolution (χ n) (net n) (Z n) (B n)) :
    UocTendsto (regularFreeRow χ net lamn mun P B) (regularFreeLimit L mu clam cmu P) ∧
      ContinuousOn (regularFreeLimit L mu clam cmu P) (Set.Ici 0) := by
  obtain ⟨hxi,hxc⟩ := eq_4_24_rows χ net lamn mun lam mu clam cmu P L Z B hH hsol
  have h0 : Tendsto (fun n => ((net n).Z0 0 : ℝ) / Real.sqrt n) atTop (𝓝 (L.Z0 0)) :=
    (continuous_apply 0).continuousAt.tendsto.comp hH.2.2.1.1
  have hcoeff := (single_station_rate_limits lamn mun lam mu clam cmu P hH.2.1).2
  refine ⟨?_,?_⟩
  · intro T ε hε
    have hden : 0 < max (1:ℝ) T := zero_lt_one.trans_le (le_max_left _ _)
    have hε' : 0 < ε/3 := by positivity
    have hε'' : 0 < ε/(3*max (1:ℝ) T) := by positivity
    filter_upwards [(Metric.tendsto_nhds.1 h0) (ε/3) hε',hxi T (ε/3) hε',
      (Metric.tendsto_nhds.1 hcoeff) (ε/(3*max (1:ℝ) T)) hε''] with n hn0 hnxi hnc
    intro t ht
    have hx := (norm_le_pi_norm
      ((Real.sqrt n)⁻¹ • xi (χ n) (net n) (lamn n) (mun n) P (B n) (n*t) - xiHat L mu P t) 0).trans_lt
        (hnxi t ht)
    rw [Real.dist_eq] at hn0 hnc
    have hT : t ≤ max (1:ℝ) T := ht.2.trans (le_max_right _ _)
    have hmul : |(Real.sqrt n * (lamn n 0 - (1-P 0 0)*mun n 0) -
        (clam 0 - (1-P 0 0)*cmu 0))*t| < ε/3 := by
      rw [abs_mul,abs_of_nonneg ht.1]
      refine (mul_le_mul_of_nonneg_left hT (abs_nonneg _)).trans_lt ?_
      calc
        _ < ε / (3*max (1:ℝ) T) * max (1:ℝ) T := mul_lt_mul_of_pos_right hnc hden
        _ = ε/3 := by field_simp
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs] at hx
    rw [regularFreeRow,regularFreeLimit,Real.norm_eq_abs]
    have he :
        (((net n).Z0 0 : ℝ) / Real.sqrt n + (Real.sqrt n)⁻¹ *
          xi (χ n) (net n) (lamn n) (mun n) P (B n) (n*t) 0 +
          (Real.sqrt n * (lamn n 0 - (1-P 0 0)*mun n 0))*t) -
          (L.Z0 0 + xiHat L mu P t 0 + (clam 0-(1-P 0 0)*cmu 0)*t) =
        (((net n).Z0 0 : ℝ) / Real.sqrt n - L.Z0 0) +
          ((Real.sqrt n)⁻¹ * xi (χ n) (net n) (lamn n) (mun n) P (B n) (n*t) 0 - xiHat L mu P t 0) +
          (Real.sqrt n * (lamn n 0 - (1-P 0 0)*mun n 0) - (clam 0-(1-P 0 0)*cmu 0))*t := by ring
    rw [he]
    refine (abs_add_le _ _).trans_lt ?_
    have hsum := abs_add_le (((net n).Z0 0 : ℝ) / Real.sqrt n - L.Z0 0)
      ((Real.sqrt n)⁻¹ * xi (χ n) (net n) (lamn n) (mun n) P (B n) (n*t) 0 - xiHat L mu P t 0)
    linarith
  · exact (continuousOn_const.add ((continuous_apply 0).comp_continuousOn hxc)).add
      (continuousOn_const.mul continuousOn_id)

end ChenWhitt93.JumpDiffusion


open Filter Topology

namespace ChenWhitt93.JumpDiffusion

private abbrev DeficitValues (x : ℝ → ℝ) (t : ℝ) :=
  insert (0 : ℝ) ((fun s => -x s) '' Set.Icc 0 t)

private theorem deficit_nonneg (x : ℝ → ℝ) (t : ℝ) (hb : BddAbove (DeficitValues x t)) :
    0 ≤ runningDeficit x t := le_csSup hb (Set.mem_insert _ _)

private theorem deficit_ge (x : ℝ → ℝ) (t : ℝ) (hb : BddAbove (DeficitValues x t))
    {s : ℝ} (hs : s ∈ Set.Icc 0 t) : -x s ≤ runningDeficit x t :=
  le_csSup hb (Set.mem_insert_of_mem _ ⟨s,hs,rfl⟩)

private theorem deficit_le (x : ℝ → ℝ) (t M : ℝ) (hM : 0 ≤ M)
    (h : ∀ s ∈ Set.Icc 0 t, -x s ≤ M) : runningDeficit x t ≤ M := by
  apply csSup_le (show (DeficitValues x t).Nonempty from ⟨0,Set.mem_insert _ _⟩)
  rintro _ (rfl | ⟨s,hs,rfl⟩)
  · exact hM
  · exact h s hs

private theorem deficit_bounded (g d : ℝ → ℝ)
    (hg : ContinuousOn g (Set.Ici 0)) (hd : Monotone d) (t : ℝ) :
    BddAbove (DeficitValues (fun s => g s + d s) t) := by
  obtain ⟨l,hl⟩ := isCompact_Icc.bddBelow_image (hg.mono Set.Icc_subset_Ici_self :
    ContinuousOn g (Set.Icc 0 t))
  refine ⟨max 0 (-l-d 0),?_⟩
  rintro _ (rfl | ⟨s,hs,rfl⟩)
  · exact le_max_left _ _
  · have hgs : l ≤ g s := hl ⟨s,hs,rfl⟩
    exact (show -(g s + d s) ≤ -l-d 0 by linarith [hd hs.1]).trans (le_max_right _ _)

private theorem deficit_mono {x : ℝ → ℝ}
    (hb : ∀ t, BddAbove (DeficitValues x t)) : Monotone (runningDeficit x) := by
  intro s t hst
  exact csSup_le_csSup (hb t) ⟨0,Set.mem_insert _ _⟩
    (Set.insert_subset_insert (Set.image_mono (Set.Icc_subset_Icc_right hst)))

private theorem deficit_modulus (g d : ℝ → ℝ)
    (hg : ContinuousOn g (Set.Ici 0)) (hd : Monotone d)
    {s t k : ℝ} (hs : 0 ≤ s) (_hst : s ≤ t) (hk : 0 ≤ k)
    (h : ∀ v ∈ Set.Icc s t, |g v - g s| ≤ k) :
    runningDeficit (fun v => g v + d v) t ≤ runningDeficit (fun v => g v + d v) s + k := by
  let x (v : ℝ) := g v + d v
  have hb := deficit_bounded g d hg hd s
  apply deficit_le _ _ _ (add_nonneg (deficit_nonneg x s hb) hk)
  intro v hv
  rcases le_or_gt v s with hv' | hv'
  · exact (deficit_ge x s hb ⟨hv.1,hv'⟩).trans (le_add_of_nonneg_right hk)
  · have hle := (abs_le.1 (h v ⟨hv'.le,hv.2⟩)).1
    have hv0 := deficit_ge x s hb ⟨hs,le_rfl⟩
    dsimp [x] at hv0
    linarith [hd hv'.le]

/-- Increasing outages add no downward jumps to the free input. Its running deficit is
continuous, with increments controlled by the modulus of the continuous input. -/
theorem deficit_continuousOn (g d : ℝ → ℝ) (hg : ContinuousOn g (Set.Ici 0))
    (hd : Monotone d) : ContinuousOn (runningDeficit (fun s => g s+d s)) (Set.Ici 0) := by
  let R := runningDeficit (fun s => g s+d s)
  have hmono : Monotone R := deficit_mono (deficit_bounded g d hg hd)
  intro t ht
  have ht0 : 0 ≤ t := ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (hg.mono Set.Icc_subset_Ici_self : ContinuousOn g (Set.Icc 0 (t+1)))
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ,hδ,huc⟩ := huc (ε/2) (by positivity)
  refine ⟨min δ 1, lt_min hδ zero_lt_one,?_⟩
  intro s hs hsd
  rw [Real.dist_eq] at hsd ⊢
  have hs0 : 0 ≤ s := hs
  have hsT : s ≤ t+1 := by linarith [(abs_lt.1 (hsd.trans_le (min_le_right _ _))).2]
  have htT : t ≤ t+1 := by linarith
  have hsd' := hsd.trans_le (min_le_left δ 1)
  rcases le_or_gt s t with hst | hst
  · have hbound := deficit_modulus g d hg hd hs0 hst (show 0 ≤ ε/2 by positivity) (fun v hv => by
      have hvt : dist v s < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hv.1)]
        rw [abs_of_nonpos (sub_nonpos.2 hst)] at hsd'
        linarith [hv.2]
      simpa only [Real.dist_eq] using (huc v ⟨hs0.trans hv.1,hv.2.trans htT⟩ s ⟨hs0,hsT⟩ hvt).le)
    have hm := hmono hst
    rw [abs_of_nonpos (sub_nonpos.2 hm)]
    change R t ≤ R s + ε/2 at hbound
    linarith
  · have hbound := deficit_modulus g d hg hd ht0 hst.le (show 0 ≤ ε/2 by positivity) (fun v hv => by
      have hvt : dist v t < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hv.1)]
        rw [abs_of_pos (sub_pos.2 hst)] at hsd'
        linarith [hv.2]
      simpa only [Real.dist_eq] using (huc v ⟨ht0.trans hv.1,hv.2.trans hsT⟩ t ⟨ht0,htT⟩ hvt).le)
    have hm := hmono hst.le
    rw [abs_of_nonneg (sub_nonneg.2 hm)]
    change R s ≤ R t + ε/2 at hbound
    linarith

/-- Convergence of running deficits when a continuous free input is perturbed by increasing
nonnegative outages that converge on a dense set of positive times. -/
theorem deficit_tendsto_at
    (gn dn : ℕ → ℝ → ℝ) (g d : ℝ → ℝ)
    (hg : ContinuousOn g (Set.Ici 0)) (hg0 : 0 ≤ g 0)
    (hd : Monotone d) (hd0 : 0 ≤ d 0)
    (hgm : UocTendsto gn g) (hdm : ∀ n, Monotone (dn n))
    (hdn0 : ∀ n, 0 ≤ dn n 0)
    (D : Set ℝ) (hD : Dense D)
    (hdd : ∀ s ∈ D, 0 < s → Tendsto (fun n => dn n s) atTop (𝓝 (d s)))
    (t : ℝ) (_ht : 0 ≤ t) :
    Tendsto (fun n => runningDeficit (fun s => gn n s+dn n s) t) atTop
      (𝓝 (runningDeficit (fun s => g s+d s) t)) := by
  let x (s : ℝ) := g s+d s
  let xn (n : ℕ) (s : ℝ) := gn n s+dn n s
  let R := runningDeficit x t
  have hb : BddAbove (DeficitValues x t) := deficit_bounded g d hg hd t
  have hR0 : 0 ≤ R := deficit_nonneg x t hb
  have hbEventually : ∀ᶠ n in atTop, BddAbove (DeficitValues (xn n) t) := by
    obtain ⟨l,hl⟩ := isCompact_Icc.bddBelow_image (hg.mono Set.Icc_subset_Ici_self :
      ContinuousOn g (Set.Icc 0 t))
    filter_upwards [hgm t 1 zero_lt_one] with n hn
    refine ⟨max 0 (1-l),?_⟩
    rintro _ (rfl | ⟨s,hs,rfl⟩)
    · exact le_max_left _ _
    · have hgs : l ≤ g s := hl ⟨s,hs,rfl⟩
      have hs' := hn s hs
      rw [Real.norm_eq_abs, abs_lt] at hs'
      have hdns := (hdn0 n).trans (hdm n hs.1)
      exact (show -xn n s ≤ 1-l by dsimp [xn]; linarith [hs'.1]).trans (le_max_right _ _)
  have hcomm (s : ℝ) (hs : s ∈ Set.Icc 0 t) : Tendsto (fun n => gn n s) atTop (𝓝 (g s)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hgm t ε hε] with n hn
    simpa [Real.dist_eq, Real.norm_eq_abs] using hn s hs
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro l hl
    by_cases hl0 : l < 0
    · filter_upwards [hbEventually] with n hn
      exact hl0.trans_le (deficit_nonneg (xn n) t hn)
    obtain ⟨a,ha,hla⟩ := exists_lt_of_lt_csSup
      (show (DeficitValues x t).Nonempty from ⟨0,Set.mem_insert _ _⟩) hl
    rcases (Set.mem_insert_iff.1 ha) with rfl | ⟨s,hs,he⟩
    · exact (hl0 hla).elim
    rw [← he] at hla
    have hs0 : 0 < s := by
      rcases eq_or_lt_of_le hs.1 with h | h
      · subst s
        exfalso
        dsimp [x] at hla
        linarith [le_of_not_gt hl0]
      · exact h
    have hnear : {v | l < -(g v + d s)} ∈ 𝓝[Set.Ici (0:ℝ)] s := by
      have hc : ContinuousWithinAt (fun v => -(g v + d s)) (Set.Ici 0) s :=
        ((hg s hs.1).add continuousWithinAt_const).neg
      exact hc.tendsto (Ioi_mem_nhds hla)
    obtain ⟨U,hU,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hnear
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.1 hU
    have hslt : max 0 (s-δ) < s := max_lt hs0 (by linarith)
    obtain ⟨q,hq,hqD⟩ := hD.inter_open_nonempty _ isOpen_Ioo (Set.nonempty_Ioo.2 hslt)
    have hq0 : 0 < q := (le_max_left _ _).trans_lt hq.1
    have hqt : q ≤ t := hq.2.le.trans hs.2
    have hqb : q ∈ Metric.ball s δ := by
      change dist q s < δ
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 hq.2)]
      have := (le_max_right 0 (s-δ)).trans_lt hq.1
      linarith
    have hgq : l < -(g q + d s) := hsub ⟨hball hqb,hq0.le⟩
    have hxq : l < -(x q) := by dsimp [x]; linarith [hd hq.2.le]
    have hconv := (((hcomm q ⟨hq0.le,hqt⟩).add (hdd q hqD hq0)).neg).eventually_const_lt hxq
    filter_upwards [hconv,hbEventually] with n hn hbn
    exact hn.trans_le (deficit_ge (xn n) t hbn ⟨hq0.le,hqt⟩)
  · intro l hl
    let ε := (l-R)/5
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hloc : ∀ s ∈ Set.Icc (0:ℝ) t,
        ∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝 s,
          p.2 ∈ Set.Icc (0:ℝ) t → -xn p.1 p.2 ≤ R + 4*ε := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with h | hs0
      · subst s
        have hnear : {q | g 0-ε < g q} ∈ 𝓝[Set.Ici (0:ℝ)] 0 :=
          (hg 0 (Set.mem_Ici.mpr le_rfl)).tendsto (Ioi_mem_nhds (by linarith))
        obtain ⟨U,hU,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hnear
        refine eventually_prod_iff.2 ⟨_,hgm t ε hε,U,hU,?_⟩
        intro n hn q hq hqt
        have hgn := hn q hqt
        rw [Real.norm_eq_abs, abs_lt] at hgn
        have hgq : g 0-ε < g q := hsub ⟨hq,hqt.1⟩
        have hdq := (hdn0 n).trans (hdm n hqt.1)
        dsimp [xn]
        linarith [hgn.1]
      · have hnear : {q | |g q-g s| < ε} ∈ 𝓝[Set.Ici (0:ℝ)] s := by
          have hc := (hg s hs.1).tendsto
          exact hc (by simpa only [Real.dist_eq] using Metric.ball_mem_nhds (g s) hε)
        obtain ⟨U,hU,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hnear
        obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.1 hU
        have hlt : max 0 (s-δ) < s := max_lt hs0 (by linarith)
        obtain ⟨q,hq,hqD⟩ := hD.inter_open_nonempty _ isOpen_Ioo (Set.nonempty_Ioo.2 hlt)
        have hq0 : 0 < q := (le_max_left _ _).trans_lt hq.1
        have hqb : q ∈ Metric.ball s δ := by
          change dist q s < δ
          rw [Real.dist_eq, abs_of_neg (sub_neg.2 hq.2)]
          have := (le_max_right 0 (s-δ)).trans_lt hq.1
          linarith
        have hgq : |g q-g s| < ε := hsub ⟨hball hqb,hq0.le⟩
        have hR := deficit_ge x t hb ⟨hq0.le,hq.2.le.trans hs.2⟩
        have hde := (hdd q hqD hq0).eventually_const_lt
          (show d q-ε < d q by linarith)
        refine eventually_prod_iff.2 ⟨_,(hgm t ε hε).and hde, (fun v => v ∈ U ∩ Set.Ioi q),
          inter_mem hU (Ioi_mem_nhds hq.2),?_⟩
        intro n hn v hv hvt
        have hg := hn.1 v hvt
        rw [Real.norm_eq_abs,abs_lt] at hg
        have hgv : |g v-g s| < ε := hsub ⟨hv.1,hvt.1⟩
        have hdn := (show d q-ε < dn n q from hn.2).trans_le (hdm n hv.2.le)
        change -(g q + d q) ≤ R at hR
        dsimp [xn]
        linarith [(abs_lt.1 hgq).2,(abs_lt.1 hgv).1,hg.1]
    have hall := isCompact_Icc.mem_prod_nhdsSet_of_forall hloc
    obtain ⟨A,hA,U,hU,hsub⟩ := eventually_prod_iff.1 hall
    filter_upwards [hA] with n hn
    have hbound : runningDeficit (xn n) t ≤ R+4*ε := by
      apply deficit_le _ _ _ (by positivity)
      intro s hs
      exact hsub hn (hU.self_of_nhdsSet s hs) hs
    exact hbound.trans_lt (by dsimp [ε]; linarith)

/-- Monotonicity in time upgrades pointwise convergence to uniform convergence on compact
intervals when the limit is continuous. -/
theorem monotone_uoc_of_pointwise (yn : ℕ → ℝ → ℝ) (y : ℝ → ℝ)
    (hm : ∀ n, MonotoneOn (yn n) (Set.Ici 0)) (hc : ContinuousOn y (Set.Ici 0))
    (hpt : ∀ s, 0 ≤ s → Tendsto (fun n => yn n s) atTop (𝓝 (y s))) :
    UocTendsto yn y := by
  intro T ε hε
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (hc.mono Set.Icc_subset_Ici_self : ContinuousOn y (Set.Icc 0 T))
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ,hδ,huc⟩ := huc (ε/2) (by positivity)
  have hloc : ∀ s ∈ Set.Icc (0:ℝ) T,
      ∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝 s,
        p.2 ∈ Set.Icc (0:ℝ) T → |yn p.1 p.2-y p.2| < ε := by
    intro s hs
    let a := max 0 (s-δ/2)
    let b := min T (s+δ/2)
    have has : a ≤ s := max_le hs.1 (by linarith)
    have hsb : s ≤ b := le_min hs.2 (by linarith)
    have ha0 : 0 ≤ a := le_max_left _ _
    have hb0 : 0 ≤ b := hs.1.trans hsb
    have haT : a ≤ T := has.trans hs.2
    have hbT : b ≤ T := min_le_left _ _
    have hae := (Metric.tendsto_nhds.1 (hpt a ha0)) (ε/2) (by positivity)
    have hbe := (Metric.tendsto_nhds.1 (hpt b hb0)) (ε/2) (by positivity)
    refine eventually_prod_iff.2 ⟨_,hae.and hbe,Metric.ball s (δ/2),
      Metric.ball_mem_nhds _ (by positivity),?_⟩
    intro n hn v hv hvT
    have hv' : dist v s < δ/2 := hv
    rw [Real.dist_eq,abs_lt] at hv'
    have hav : a ≤ v := max_le hvT.1 (by linarith [hv'.1])
    have hvb : v ≤ b := le_min hvT.2 (by linarith [hv'.2])
    have hda : dist a v < δ := by
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.2 hav)]
      linarith [le_max_right (0:ℝ) (s-δ/2),hv'.2]
    have hdb : dist b v < δ := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.2 hvb)]
      linarith [min_le_right T (s+δ/2),hv'.1]
    have hya := huc a ⟨ha0,haT⟩ v hvT hda
    have hyb := huc b ⟨hb0,hbT⟩ v hvT hdb
    rw [Real.dist_eq,abs_lt] at hya hyb
    obtain ⟨hna,hnb⟩ := hn
    rw [Real.dist_eq,abs_lt] at hna hnb
    have hnlo := hm n (Set.mem_Ici.2 ha0) (Set.mem_Ici.2 hvT.1) hav
    have hnhi := hm n (Set.mem_Ici.2 hvT.1) (Set.mem_Ici.2 hb0) hvb
    rw [abs_lt]
    constructor <;> linarith
  have hbox := isCompact_Icc.mem_prod_nhdsSet_of_forall hloc
  obtain ⟨A,hA,U,hU,hsub⟩ := eventually_prod_iff.1 hbox
  filter_upwards [hA] with n hn
  intro s hs
  rw [Real.norm_eq_abs]
  exact hsub hn (hU.self_of_nhdsSet s hs) hs

end ChenWhitt93.JumpDiffusion


open Filter Topology MeasureTheory Matrix

namespace ChenWhitt93.JumpDiffusion

theorem scaledDurations_limits (χ : ℕ → Fin 1 → Fin 1 → ℕ → Bool) (net : ℕ → NetworkData 1)
    (lamn mun : ℕ → Fin 1 → ℝ) (lam mu clam cmu : Fin 1 → ℝ)
    (P : Matrix (Fin 1) (Fin 1) ℝ) (L : LimitData 1)
    (hH : PathwiseHypRows χ net lamn mun lam mu clam cmu P L) :
    ∀ j k, Tendsto (fun n : ℕ => (net n).up j k / (n : ℝ)) atTop (𝓝 (L.up j k)) ∧
      Tendsto (fun n : ℕ => (net n).down j k / Real.sqrt n) atTop (𝓝 (L.down j k)) := by
  intro j k
  have h := (continuous_apply k).continuousAt.tendsto.comp
    ((continuous_apply j).continuousAt.tendsto.comp hH.2.2.1.2.2.2.2)
  exact ⟨continuous_fst.continuousAt.tendsto.comp h, continuous_snd.continuousAt.tendsto.comp h⟩

private theorem scaledIdle_reflects (χ : Fin 1 → Fin 1 → ℕ → Bool) (N : NetworkData 1)
    (hN : N.IsValid χ) (Z : ℝ → Fin 1 → ℤ) (B : ℝ → Fin 1 → ℝ) (hsol : IsQueueSolution χ N Z B)
    (lam mu : Fin 1 → ℝ) (P : Matrix (Fin 1) (Fin 1) ℝ)
    (n : ℕ) (hn : 0 < n) (hp : P 0 0 < 1) (hmu : 0 < mu 0) (t : ℝ) (ht : 0 ≤ t) :
    ((1-P 0 0)*mu 0) * (idleTime N B (n*t) 0 / Real.sqrt n) =
      runningDeficit (fun s => freeProcess χ N lam mu P B (n*s) 0 / Real.sqrt n) t := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.2 hn
  have hns := Real.sqrt_pos.2 hn'
  have hmon : Monotone (fun s : ℝ => (n:ℝ)*s) := fun _ _ h => mul_le_mul_of_nonneg_left h hn'.le
  have H := queue_idleTime_properties χ N hN Z B hsol 0
  apply continuous_regulator_eq_runningDeficit _ _ (fun s => (Z (n*s) 0 : ℝ) / Real.sqrt n)
    _ (mul_pos (sub_pos.2 hp) hmu) _ _ _ _ _ t ht
  · intro s hs
    have hs' : 0 ≤ (n:ℝ)*s := mul_nonneg hn'.le hs
    refine ⟨?_, div_nonneg (Int.cast_nonneg (hsol _ hs' 0).1) hns.le⟩
    rw [queue_fin_one_balance χ N Z B hsol lam mu P _ hs', add_div, mul_div_assoc]
  · change idleTime N B ((n:ℝ) * 0) 0 / Real.sqrt n = 0
    rw [mul_zero]
    have h0 : idleTime N B 0 0 = 0 := H.1
    rw [h0,zero_div]
  · intro a ha b hb hab
    exact div_le_div_of_nonneg_right (H.2.1 (mul_nonneg hn'.le ha) (mul_nonneg hn'.le hb)
      (hmon hab)) hns.le
  · exact (H.2.2.1.comp (continuous_const.mul continuous_id).continuousOn
      (fun s hs => mul_nonneg hn'.le hs)).div_const _
  · intro a b ha hab hpos
    have hflat := H.2.2.2 ((n:ℝ)*a) ((n:ℝ)*b) (mul_nonneg hn'.le ha) (hmon hab)
    have hh (r : ℝ) (hr : r ∈ Set.Ioc ((n:ℝ)*a) ((n:ℝ)*b)) : 0 < Z r 0 := by
      have hmem : r / n ∈ Set.Ioc a b := by
        refine ⟨(lt_div_iff₀ hn').2 (by simpa [mul_comm] using hr.1),
          (div_le_iff₀ hn').2 (by simpa [mul_comm] using hr.2)⟩
      have h := hpos _ hmem
      rw [mul_div_cancel₀ _ hn'.ne'] at h
      exact Int.cast_pos.1 ((div_pos_iff_of_pos_right hns).1 h)
    exact congrArg (fun v : ℝ => v / Real.sqrt n) (hflat hh)

private theorem downTime_zero {J : ℕ} (I : Interruptions J) (j : Fin J) : I.downTime j 0 = 0 := by
  have h : volume (Set.Icc (0:ℝ) 0 ∩ {s | I.IsDown j s}) ≤ volume (Set.Icc (0:ℝ) 0) :=
    measure_mono Set.inter_subset_left
  rw [Real.volume_Icc, sub_self, ENNReal.ofReal_zero] at h
  change (volume (Set.Icc (0:ℝ) 0 ∩ {s | I.IsDown j s})).toReal = 0
  rw [nonpos_iff_eq_zero.1 h,ENNReal.toReal_zero]

/-- The rescaled idle time converges uniformly on compact time intervals in the
single-station pathwise argument. -/
theorem single_station_idle_uoc (χ : ℕ → Fin 1 → Fin 1 → ℕ → Bool) (net : ℕ → NetworkData 1)
    (lamn mun : ℕ → Fin 1 → ℝ) (lam mu clam cmu : Fin 1 → ℝ)
    (P : Matrix (Fin 1) (Fin 1) ℝ) (L : LimitData 1)
    (Z : ℕ → ℝ → Fin 1 → ℤ) (B : ℕ → ℝ → Fin 1 → ℝ)
    (Zh Yh : ℝ → Fin 1 → ℝ)
    (hH : PathwiseHypRows χ net lamn mun lam mu clam cmu P L)
    (hsol : ∀ n, IsQueueSolution (χ n) (net n) (Z n) (B n))
    (hdef : ∀ t, 0 ≤ t → ((1-P 0 0)*mu 0)*Yh t 0 =
      runningDeficit (fun s => XHat L mu clam cmu P s 0) t) :
    UocTendsto (fun n t => idleTime (net n) (B n) (n*t) 0 / Real.sqrt n)
      (fun t => Yh t 0) ∧ ContinuousOn (fun t => Yh t 0) (Set.Ici 0) := by
  let g := regularFreeLimit L mu clam cmu P
  let gn := regularFreeRow χ net lamn mun P B
  let c := (1-P 0 0)*mu 0
  let cn (n : ℕ) := (1-P 0 0)*mun n 0
  let d (t : ℝ) := c * downHat L.up L.down t 0
  let dn (n : ℕ) (t : ℝ) := max 0 (cn n) * downScaled (net n).toInterruptions n t 0
  let y (t : ℝ) := Yh t 0
  let yn (n : ℕ) (t : ℝ) := idleTime (net n) (B n) (n*t) 0 / Real.sqrt n
  have hmupos := hH.2.1.2.2.2.1 0
  have hp1 := transient_fin_one_lt_one P hH.2.1.2.2.2.2.2
  have hc : 0 < c := mul_pos (sub_pos.2 hp1) hmupos
  have hmu := (single_station_rate_limits lamn mun lam mu clam cmu P hH.2.1).1
  have hcn : Tendsto cn atTop (𝓝 c) := hmu.const_mul _
  have he : ∀ᶠ n in atTop, 0 < n ∧ 0 < mun n 0 :=
    (eventually_gt_atTop 0).and (hmu.eventually_const_lt hmupos)
  have hg := regular_free_uoc χ net lamn mun lam mu clam cmu P L Z B hH hsol
  have hgn0 : ∀ᶠ n in atTop, 0 ≤ gn n 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hb := queue_fin_one_balance (χ n) (net n) (Z n) (B n) (hsol n) (lamn n) (mun n) P 0 le_rfl
    have hi := (queue_idleTime_properties (χ n) (net n) (hH.1 n) (Z n) (B n) (hsol n) 0).1
    change idleTime (net n) (B n) 0 0 = 0 at hi
    rw [hi,mul_zero,add_zero] at hb
    have heq := scaled_free_eq_regular_add_down χ net lamn mun P B n hn 0
    rw [mul_zero] at heq
    change freeProcess (χ n) (net n) (lamn n) (mun n) P (B n) 0 0 / Real.sqrt n =
      gn n 0 + cn n * downScaled (net n).toInterruptions n 0 0 at heq
    simp only [downScaled,mul_zero,downTime_zero,zero_div,add_zero] at heq
    rw [← heq, ← hb]
    exact div_nonneg (Int.cast_nonneg (hsol n 0 le_rfl 0).1) (Real.sqrt_nonneg _)
  have hgt0 : Tendsto (fun n => gn n 0) atTop (𝓝 (g 0)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hg.1 0 ε hε] with n hn
    simpa [Real.dist_eq,Real.norm_eq_abs] using hn 0 (by simp)
  have hg0 : 0 ≤ g 0 := ge_of_tendsto hgt0 hgn0
  have hdur := scaledDurations_limits χ net lamn mun lam mu clam cmu P L hH
  have hvalid : ∀ n, (net n).toInterruptions.IsValid := fun n => (hH.1 n).1
  have hup (k : ℕ) : 0 ≤ L.up 0 k :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hdur 0 k).1
      (fun n => div_nonneg ((hvalid n).1 0 k).1 (Nat.cast_nonneg n))
  have hdown (k : ℕ) : 0 ≤ L.down 0 k :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hdur 0 k).2
      (fun n => div_nonneg ((hvalid n).1 0 k).2 (Real.sqrt_nonneg _))
  have hsum := hH.2.2.2.2.2.2.1 0
  have hdM := (downHat_mono_right L.up L.down 0 hup hdown hsum).1
  have hd : Monotone d := fun _ _ h => mul_le_mul_of_nonneg_left (hdM h) hc.le
  have hd0 : 0 ≤ d 0 := mul_nonneg hc.le (Finset.sum_nonneg fun k _ => hdown k)
  have hdn : ∀ n, Monotone (dn n) := fun n _ _ h =>
    mul_le_mul_of_nonneg_left ((downScaled_monotone_continuous (net n).toInterruptions 0 n).1 h)
      (le_max_left _ _)
  have hdn0 : ∀ n, 0 ≤ dn n 0 := by
    intro n
    simp [dn,downScaled,downTime_zero]
  let D := (Set.range fun m : ℕ => ∑ k ∈ Finset.range (m+1), L.up 0 k)ᶜ
  have hD : Dense D := Set.Countable.dense_compl ℝ (Set.countable_range _)
  have hdd (s : ℝ) (hs : s ∈ D) (hs0 : 0 < s) : Tendsto (fun n => dn n s) atTop (𝓝 (d s)) := by
    have hstep := downScaled_at_nonjump (fun n => (net n).toInterruptions) L.up L.down hvalid hdur
      0 hsum s hs0 (fun m hm => hs ⟨m,hm.symm⟩)
    have hzero : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 (0:ℝ)) := tendsto_const_nhds
    simpa [dn,d,max_eq_right hc.le] using (hzero.max hcn).mul hstep
  have hre (t : ℝ) (ht : 0 ≤ t) : c * y t = runningDeficit (fun s => g s+d s) t := by
    simpa [XHat_eq_regular_add_down,c,y,g,d] using hdef t ht
  have hy : ContinuousOn y (Set.Ici 0) := by
    have hcont := (deficit_continuousOn g d hg.2 hd).div_const c
    refine hcont.congr ?_
    intro t ht
    change y t = runningDeficit (fun s => g s+d s) t / c
    rw [← hre t ht]
    exact (mul_div_cancel_left₀ _ hc.ne').symm
  have hyn : ∀ n, MonotoneOn (yn n) (Set.Ici 0) := by
    intro n a ha b hb hab
    have hn := (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    exact div_le_div_of_nonneg_right ((queue_idleTime_properties (χ n) (net n) (hH.1 n) (Z n) (B n)
      (hsol n) 0).2.1 (mul_nonneg hn ha) (mul_nonneg hn hb) (mul_le_mul_of_nonneg_left hab hn))
      (Real.sqrt_nonneg _)
  refine ⟨monotone_uoc_of_pointwise yn y hyn hy ?_,hy⟩
  intro t ht
  have hh := deficit_tendsto_at gn dn g d hg.2 hg0 hd hd0 hg.1 hdn hdn0 D hD hdd t ht
  rw [← hre t ht] at hh
  have hratio := hh.div hcn hc.ne'
  rw [mul_div_cancel_left₀ _ hc.ne'] at hratio
  apply hratio.congr'
  filter_upwards [he] with n hn
  have hcnpos : 0 < cn n := mul_pos (sub_pos.2 hp1) hn.2
  have hfun : (fun s => gn n s+dn n s) =
      (fun s => freeProcess (χ n) (net n) (lamn n) (mun n) P (B n) (n*s) 0 / Real.sqrt n) := by
    funext s
    simpa [dn,max_eq_right hcnpos.le,cn,gn] using
      (scaled_free_eq_regular_add_down χ net lamn mun P B n hn.1 s).symm
  change runningDeficit (fun s => gn n s+dn n s) t / cn n = yn n t
  rw [hfun, ← scaledIdle_reflects (χ n) (net n) (hH.1 n) (Z n) (B n) (hsol n)
    (lamn n) (mun n) P n hn.1 hp1 hn.2 t ht]
  exact mul_div_cancel_left₀ _ hcnpos.ne'

end ChenWhitt93.JumpDiffusion


open Filter Topology MeasureTheory Matrix

namespace ChenWhitt93.JumpDiffusion

abbrev LimCode := C(ℝ,ℝ) × C(ℝ,ℝ) × C(ℝ,ℝ) × ℝ × (ℕ → ℝ × ℝ)

namespace LimCode

def data (p : LimCode) : LimitData 1 where
  A t _ := p.1 t
  S t _ := p.2.1 t
  R t _ _ := p.2.2.1 t
  Z0 _ := p.2.2.2.1
  up _ k := (p.2.2.2.2 k).1
  down _ k := (p.2.2.2.2 k).2

def Good (p : LimCode) : Prop :=
  (∀ k, 0 ≤ p.data.up 0 k ∧ 0 ≤ p.data.down 0 k) ∧
  ∀ M : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → (M:ℝ) ≤ ∑ l ∈ Finset.range k, p.data.up 0 l

theorem measurable_up (k : ℕ) : Measurable (fun p : LimCode => p.data.up 0 k) :=
  measurable_fst.comp ((measurable_pi_apply k).comp (by fun_prop))

theorem measurable_down (k : ℕ) : Measurable (fun p : LimCode => p.data.down 0 k) :=
  measurable_snd.comp ((measurable_pi_apply k).comp (by fun_prop))

theorem measurable_sumUp (k : ℕ) : Measurable (fun p : LimCode => ∑ l ∈ Finset.range k, p.data.up 0 l) :=
  Finset.measurable_fun_sum _ (fun l _ => measurable_up l)

theorem measurable_good : MeasurableSet {p : LimCode | p.Good} := by
  apply measurableSet_setOf.2
  refine (Measurable.forall fun k => ?_).and (Measurable.forall fun M => Measurable.exists fun K =>
    Measurable.forall fun k => ?_)
  · exact measurableSet_setOf.1 ((measurableSet_le measurable_const (measurable_up k)).inter
      (measurableSet_le measurable_const (measurable_down k)))
  · by_cases hk : K ≤ k
    · simpa [hk] using (measurableSet_setOf.1 (measurableSet_le measurable_const (measurable_sumUp k)))
    · simp [hk]

theorem sumUp_diverges {p : LimCode} (h : p.Good) :
    Tendsto (fun k => ∑ l ∈ Finset.range k, p.data.up 0 l) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  obtain ⟨M,hM⟩ := exists_nat_ge b
  obtain ⟨K,hK⟩ := h.2 M
  filter_upwards [eventually_ge_atTop K] with k hk
  exact hM.trans (hK k hk)

theorem regular_of_good {p : LimCode} (h : p.Good) : LimitRegular p.data := by
  refine ⟨continuousOn_pi.2 (fun _ => p.1.continuous.continuousOn),
    continuousOn_pi.2 (fun _ => p.2.1.continuous.continuousOn),
    continuousOn_pi.2 (fun _ => continuousOn_pi.2 (fun _ => p.2.2.1.continuous.continuousOn)),
    fun j => ?_, fun i j hij => (hij (Subsingleton.elim _ _)).elim⟩
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  exact sumUp_diverges h

theorem measurable_countHat (t : ℝ) : Measurable (fun p : LimCode => countHat p.data.up 0 t) := by
  classical
  apply measurable_to_countable'
  intro k
  let S (p : LimCode) := {m : ℕ | ∑ l ∈ Finset.range m, p.data.up 0 l ≤ t}
  have hM (m : ℕ) : Measurable (fun p : LimCode => m ∈ S p) :=
    measurableSet_setOf.1 (measurableSet_le (measurable_sumUp m) measurable_const)
  have hb (m : ℕ) : Measurable (fun p : LimCode => ∀ l ∈ S p, l ≤ m) := by
    apply Measurable.forall
    intro l
    by_cases hl : l ≤ m
    · simp [hl]
    · simpa [hl] using (hM l).not
  have hbdd : Measurable (fun p : LimCode => BddAbove (S p)) :=
    Measurable.exists hb
  have hne : Measurable (fun p : LimCode => (S p).Nonempty) :=
    Measurable.exists hM
  have he (p : LimCode) :
      countHat p.data.up 0 t = k ↔ (k ∈ S p ∧ ∀ l ∈ S p, l ≤ k) ∨
        ((¬ BddAbove (S p) ∨ ¬ (S p).Nonempty) ∧ k = 0) := by
    change sSup (S p) = k ↔ _
    by_cases hbd : BddAbove (S p)
    · by_cases hn : (S p).Nonempty
      · simp only [hbd,hn,not_true_eq_false,or_self,false_and,or_false]
        constructor
        · rintro rfl
          exact ⟨Nat.sSup_mem hn hbd,fun _ hl => le_csSup hbd hl⟩
        · rintro ⟨hk,hu⟩
          exact le_antisymm (csSup_le hn hu) (le_csSup hbd hk)
      · have hempty : S p = ∅ := Set.not_nonempty_iff_eq_empty.1 hn
        simp [hempty,eq_comm]
    · rw [Nat.sSup_of_not_bddAbove hbd]
      constructor
      · intro hk
        exact Or.inr ⟨Or.inl hbd,hk.symm⟩
      · rintro (⟨_,hk⟩ | ⟨_,rfl⟩)
        · exact (hbd ⟨k,hk⟩).elim
        · rfl
  change MeasurableSet {p : LimCode | countHat p.data.up 0 t = k}
  simpa only [he] using measurableSet_setOf.2
    (((hM k).and (hb k)).or ((hbdd.not.or hne.not).and measurable_const))

theorem measurable_downHat (t : ℝ) :
    Measurable (fun p : LimCode => downHat p.data.up p.data.down t 0) := by
  have h (m : ℕ) : Measurable (fun p : LimCode => ∑ k ∈ Finset.range m, p.data.down 0 k) :=
    Finset.measurable_fun_sum _ (fun k _ => measurable_down k)
  have hm : Measurable (fun r : LimCode × ℕ => ∑ k ∈ Finset.range r.2, r.1.data.down 0 k) :=
    measurable_from_prod_countable_left h
  exact hm.comp (measurable_id.prodMk (measurable_countHat t))

theorem measurable_xHat (mu clam cmu : Fin 1 → ℝ) (P : Matrix (Fin 1) (Fin 1) ℝ) (t : ℝ) :
    Measurable (fun p : LimCode => XHat p.data mu clam cmu P t 0) := by
  simp only [XHat_eq_regular_add_down,regularFreeLimit,xiHat,Fin.sum_univ_one,data]
  have hA := (continuous_eval_const t).measurable.comp (measurable_fst : Measurable (fun p : LimCode => p.1))
  have hS := (continuous_eval_const t).measurable.comp
    (show Measurable (fun p : LimCode => p.2.1) by fun_prop)
  have hR := (continuous_eval_const (mu 0*t)).measurable.comp
    (show Measurable (fun p : LimCode => p.2.2.1) by fun_prop)
  have hD := measurable_downHat t
  have h0 : Measurable (fun p : LimCode => p.2.2.2.1) := by fun_prop
  exact ((h0.add ((hA.add (hR.add (hS.const_mul _))).sub hS)).add measurable_const).add
    (hD.const_mul _)

noncomputable def deficit (p : LimCode) (mu clam cmu : Fin 1 → ℝ) (P : Matrix (Fin 1) (Fin 1) ℝ)
    (t : ℝ) : ℝ :=
  max (max 0 (-XHat p.data mu clam cmu P t 0))
    (⨆ q : ℚ, if (q:ℝ) ∈ Set.Icc 0 t then max 0 (-XHat p.data mu clam cmu P q 0) else 0)

theorem measurable_deficit (mu clam cmu : Fin 1 → ℝ) (P : Matrix (Fin 1) (Fin 1) ℝ) (t : ℝ) :
    Measurable (fun p : LimCode => p.deficit mu clam cmu P t) := by
  unfold deficit
  refine (measurable_const.max (measurable_xHat mu clam cmu P t).neg).max (Measurable.iSup fun q => ?_)
  by_cases h : (q:ℝ) ∈ Set.Icc 0 t
  · simpa [h] using measurable_const.max (measurable_xHat mu clam cmu P q).neg
  · simp [h]

theorem deficit_eq {p : LimCode} (hp : p.Good) (mu clam cmu : Fin 1 → ℝ)
    (P : Matrix (Fin 1) (Fin 1) ℝ) (hmu : 0 < mu 0) (t : ℝ) (ht : 0 ≤ t) :
    p.deficit mu clam cmu P t = runningDeficit (fun s => XHat p.data mu clam cmu P s 0) t := by
  let x (s : ℝ) := XHat p.data mu clam cmu P s 0
  let d (s : ℝ) := downHat p.data.up p.data.down s 0
  let g := regularFreeLimit p.data mu clam cmu P
  let c := (1-P 0 0)*mu 0
  have hde := downHat_mono_right p.data.up p.data.down 0 (fun k => (hp.1 k).1)
    (fun k => (hp.1 k).2) (sumUp_diverges hp)
  have hgc : Continuous g := by
    have hA := p.1.continuous
    have hS := p.2.1.continuous
    have hR := p.2.2.1.continuous
    unfold g regularFreeLimit xiHat
    simp only [Fin.sum_univ_one,data]
    change Continuous (fun s : ℝ => p.2.2.2.1 +
      (p.1 s + (p.2.2.1 (mu 0*s)+P 0 0*p.2.1 s)-p.2.1 s) +
      (clam 0-(1-P 0 0)*cmu 0)*s)
    fun_prop
  have he (s : ℝ) : x s = g s+c*d s := XHat_eq_regular_add_down p.data mu clam cmu P s
  have hxr (s : ℝ) (hs : 0 ≤ s) : ContinuousWithinAt x (Set.Ici s) s := by
    rw [show x = (fun r => g r+c*d r) from funext he]
    exact hgc.continuousWithinAt.add ((hde.2 s hs).const_mul _)
  let U : Set ℝ := insert 0 ((fun s => -x s) '' Set.Icc 0 t)
  have hne : U.Nonempty := ⟨0,Set.mem_insert _ _⟩
  obtain ⟨M,hM⟩ := (isCompact_Icc.image hgc).bddBelow
  have hbd : BddAbove U := by
    use max 0 (-M + |c| * max |d 0| |d t|)
    rintro a (ha | ⟨s,hs,rfl⟩)
    · subst a
      exact le_max_left _ _
    · have hgs := hM (Set.mem_image_of_mem _ hs)
      have hd₀ := hde.1 hs.1
      have hdₜ := hde.1 hs.2
      have hda : |d s| ≤ max |d 0| |d t| := abs_le.2
        ⟨by linarith [neg_abs_le (d 0),le_max_left |d 0| |d t|],
          hdₜ.trans ((le_abs_self _).trans (le_max_right _ _))⟩
      change -x s ≤ _
      rw [he]
      apply le_max_of_le_right
      have hcap := mul_le_mul_of_nonneg_left hda (abs_nonneg c)
      rw [← abs_mul] at hcap
      linarith [neg_le_abs (c*d s)]
  let F (q : ℚ) := if (q:ℝ) ∈ Set.Icc 0 t then max 0 (-x q) else 0
  have h0 : 0 ≤ sSup U := le_csSup hbd (Set.mem_insert _ _)
  have hb (s : ℝ) (hs : s ∈ Set.Icc 0 t) : -x s ≤ sSup U :=
    le_csSup hbd (Set.mem_insert_of_mem _ ⟨s,hs,rfl⟩)
  have hF (q : ℚ) : F q ≤ sSup U := by
    by_cases hq : (q:ℝ) ∈ Set.Icc 0 t
    · simpa only [F, if_pos hq] using max_le h0 (hb q hq)
    · simpa only [F, if_neg hq] using h0
  have hFb : BddAbove (Set.range F) := by
    refine ⟨sSup U,?_⟩
    rintro _ ⟨q,rfl⟩
    exact hF q
  change max (max 0 (-x t)) (⨆ q, F q) = sSup U
  refine le_antisymm (max_le (max_le h0 (hb t ⟨ht,le_rfl⟩)) (ciSup_le hF)) (csSup_le hne ?_)
  intro a ha
  rcases (Set.mem_insert_iff.1 ha) with rfl | ⟨s,hs,rfl⟩
  · exact (le_max_left _ _).trans (le_max_left _ _)
  rcases hs.2.eq_or_lt with rfl | hst
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · apply le_max_of_le_right
    by_contra! hlt
    have hEv : {r : ℝ | (⨆ q, F q) < -x r} ∈ 𝓝[≥] s :=
      (hxr s hs.1).neg.tendsto.eventually_const_lt hlt
    obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhdsWithin_iff.1 hEv
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min hst (lt_add_of_pos_right s hδ))
    have hqT : (q:ℝ) ∈ Set.Icc 0 t := ⟨hs.1.trans hq.le,(hq'.trans_le (min_le_left _ _)).le⟩
    have hdist : (q:ℝ) ∈ Metric.ball s δ := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.2 hq)]
      linarith [hq'.trans_le (min_le_right t (s+δ))]
    have hgq := hδ' ⟨hdist,hq.le⟩
    have hval := le_ciSup hFb q
    rw [show F q = max 0 (-x q) from if_pos hqT] at hval
    exact (not_lt_of_ge ((le_max_right _ _).trans hval)) hgq

noncomputable def Y (p : LimCode) (mu clam cmu : Fin 1 → ℝ) (P : Matrix (Fin 1) (Fin 1) ℝ)
    (t : ℝ) : Fin 1 → ℝ := fun _ => p.deficit mu clam cmu P t / ((1-P 0 0)*mu 0)

noncomputable def Z (p : LimCode) (mu clam cmu : Fin 1 → ℝ) (P : Matrix (Fin 1) (Fin 1) ℝ)
    (t : ℝ) : Fin 1 → ℝ := XHat p.data mu clam cmu P t +
      (1-P.transpose) *ᵥ (mu * p.Y mu clam cmu P t)

end LimCode

end ChenWhitt93.JumpDiffusion


open Filter Topology MeasureTheory Matrix

namespace ChenWhitt93.JumpDiffusion
namespace LimCode

theorem pack {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) (L : Ω → LimitData 1)
    (hLm : Measurable (fun ω => (L ω).toPrim))
    (hreg : ∀ᵐ ω ∂Pr, LimitRegular (L ω))
    (hdur : ∀ᵐ ω ∂Pr, ∀ k, 0 ≤ (L ω).up 0 k ∧ 0 ≤ (L ω).down 0 k) :
    ∃ out : Ω → LimCode, Measurable out ∧
      ∀ᵐ ω ∂Pr, (out ω).Good ∧ (out ω).data.toPrim = (L ω).toPrim := by
  have hAm (t : ℝ) (ht : 0 ≤ t) : Measurable (fun ω => (L ω).A t 0) := by
    simpa [LimitData.toPrim,not_lt.2 ht,Function.comp_def] using
      ((measurable_pi_apply 0).comp ((measurable_pi_apply t).comp hLm.snd.fst))
  have hSm (t : ℝ) (ht : 0 ≤ t) : Measurable (fun ω => (L ω).S t 0) := by
    simpa [LimitData.toPrim,not_lt.2 ht,Function.comp_def] using
      ((measurable_pi_apply 0).comp ((measurable_pi_apply t).comp hLm.snd.snd.fst))
  have hRm (t : ℝ) (ht : 0 ≤ t) : Measurable (fun ω => (L ω).R t 0 0) := by
    simpa [LimitData.toPrim,not_lt.2 ht,Function.comp_def] using
      ((measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp ((measurable_pi_apply t).comp hLm.snd.snd.snd.fst)))
  obtain ⟨A,hAM,hA⟩ := package_continuous_path Pr (fun ω t => (L ω).A t 0) hAm (hreg.mono fun ω hw =>
    continuousOn_pi.1 hw.1 0)
  obtain ⟨S,hSM,hS⟩ := package_continuous_path Pr (fun ω t => (L ω).S t 0) hSm (hreg.mono fun ω hw =>
    continuousOn_pi.1 hw.2.1 0)
  obtain ⟨R,hRM,hR⟩ := package_continuous_path Pr (fun ω t => (L ω).R t 0 0) hRm (hreg.mono fun ω hw =>
    continuousOn_pi.1 (continuousOn_pi.1 hw.2.2.1 0) 0)
  let out (ω : Ω) : LimCode := (A ω,S ω,R ω,(L ω).Z0 0,fun k => ((L ω).up 0 k,(L ω).down 0 k))
  have h0 : Measurable (fun ω => (L ω).Z0 0) := (measurable_pi_apply 0).comp hLm.fst
  have hD : Measurable (fun ω k => ((L ω).up 0 k,(L ω).down 0 k)) :=
    (measurable_pi_apply 0).comp hLm.snd.snd.snd.snd
  refine ⟨out,hAM.prodMk (hSM.prodMk (hRM.prodMk (h0.prodMk hD))),?_⟩
  filter_upwards [hreg,hdur,hA,hS,hR] with ω hw hd ha hs hr
  refine ⟨⟨hd,?_⟩,?_⟩
  · intro M
    exact eventually_atTop.1 (tendsto_atTop.1 (hw.2.2.2.1 0) M)
  · apply Prod.ext
    · funext j
      rw [show j = 0 from Subsingleton.elim _ _]
      rfl
    · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · funext t j
        rw [show j = 0 from Subsingleton.elim _ _]
        by_cases ht : t < 0
        · simp [LimitData.toPrim,ht]
        · simpa [LimitData.toPrim,out,data,ht,max_eq_right (le_of_not_gt ht)] using ha t
      · funext t j
        rw [show j = 0 from Subsingleton.elim _ _]
        by_cases ht : t < 0
        · simp [LimitData.toPrim,ht]
        · simpa [LimitData.toPrim,out,data,ht,max_eq_right (le_of_not_gt ht)] using hs t
      · funext t i j
        rw [show i = 0 from Subsingleton.elim _ _,show j = 0 from Subsingleton.elim _ _]
        by_cases ht : t < 0
        · simp [LimitData.toPrim,ht]
        · simpa [LimitData.toPrim,out,data,ht,max_eq_right (le_of_not_gt ht)] using hr t
      · funext j k
        rw [show j = 0 from Subsingleton.elim _ _]
        rfl

theorem toPrim_up_down_congr {L L' : LimitData 1} (he : L.toPrim = L'.toPrim) :
    L.up = L'.up ∧ L.down = L'.down := by
  have hd := congrArg (fun p : PrimTuple 1 => p.2.2.2.2) he
  exact ⟨funext fun j => funext fun k => congrArg Prod.fst (congr_fun (congr_fun hd j) k),
    funext fun j => funext fun k => congrArg Prod.snd (congr_fun (congr_fun hd j) k)⟩

theorem toPrim_xHat_congr {L L' : LimitData 1} (he : L.toPrim = L'.toPrim)
    (mu clam cmu : Fin 1 → ℝ) (P : Matrix (Fin 1) (Fin 1) ℝ)
    (hmu : 0 < mu 0) (t : ℝ) (ht : 0 ≤ t) :
    XHat L mu clam cmu P t = XHat L' mu clam cmu P t := by
  have h0 : L.Z0 = L'.Z0 := congrArg Prod.fst he
  have hA : L.A t = L'.A t := by
    simpa [LimitData.toPrim,not_lt.2 ht] using congrArg (fun p : PrimTuple 1 => p.2.1 t) he
  have hS : L.S t = L'.S t := by
    simpa [LimitData.toPrim,not_lt.2 ht] using congrArg (fun p : PrimTuple 1 => p.2.2.1 t) he
  have hR : L.R (mu 0*t) = L'.R (mu 0*t) := by
    simpa [LimitData.toPrim,not_lt.2 (mul_nonneg hmu.le ht)] using
      congrArg (fun p : PrimTuple 1 => p.2.2.2.1 (mu 0*t)) he
  obtain ⟨hu,hd⟩ := toPrim_up_down_congr he
  funext j
  rw [show j = 0 from Subsingleton.elim _ _]
  simp [XHat_eq_regular_add_down,regularFreeLimit,xiHat,Fin.sum_univ_one,h0,hA,hS,hR,hu,hd]

theorem joint_agrees {p : LimCode} {L : LimitData 1} (hp : p.Good)
    (he : p.data.toPrim = L.toPrim) (mu clam cmu : Fin 1 → ℝ)
    (P : Matrix (Fin 1) (Fin 1) ℝ) (hmu : 0 < mu 0) (hp1 : P 0 0 < 1)
    (Zh Yh : ℝ → Fin 1 → ℝ)
    (hrefl : IsReflection P.transpose (XHat L mu clam cmu P) (fun t => mu * Yh t) Zh) :
    jointLimit p.data (p.Z mu clam cmu P) (p.Y mu clam cmu P) = jointLimit L Zh Yh := by
  have hc := mul_pos (sub_pos.2 hp1) hmu
  have hx (t : ℝ) (ht : 0 ≤ t) := toPrim_xHat_congr he mu clam cmu P hmu t ht
  have hy (t : ℝ) (ht : 0 ≤ t) : p.Y mu clam cmu P t = Yh t := by
    funext j
    rw [show j = 0 from Subsingleton.elim _ _]
    have hsup : runningDeficit (fun s => XHat p.data mu clam cmu P s 0) t =
        runningDeficit (fun s => XHat L mu clam cmu P s 0) t := by
      unfold runningDeficit
      congr 2
      apply Set.image_congr
      intro s hs
      change -XHat p.data mu clam cmu P s 0 = -XHat L mu clam cmu P s 0
      rw [hx s hs.1]
    have h := reflection_fin_one_regulator P _ _ Zh hp1 hrefl t ht
    change (1-P 0 0)*(mu 0*Yh t 0) = _ at h
    rw [← mul_assoc] at h
    change p.deficit mu clam cmu P t / ((1-P 0 0)*mu 0) = Yh t 0
    rw [deficit_eq hp mu clam cmu P hmu t ht,hsup,← h,mul_div_cancel_left₀ _ hc.ne']
  have hz (t : ℝ) (ht : 0 ≤ t) : p.Z mu clam cmu P t = Zh t := by
    rw [Z,hx t ht,hy t ht,(hrefl.1 t ht).1]
  obtain ⟨hu,hd⟩ := toPrim_up_down_congr he
  funext t
  by_cases ht : t < 0
  · simp [jointLimit,ht]
  · simp [jointLimit,ht,hu,hd,hy t (le_of_not_gt ht),hz t (le_of_not_gt ht)]

theorem measurable_joint (mu clam cmu : Fin 1 → ℝ) (P : Matrix (Fin 1) (Fin 1) ℝ) :
    Measurable (fun p : LimCode => jointLimit p.data (p.Z mu clam cmu P) (p.Y mu clam cmu P)) := by
  refine measurable_pi_lambda _ (fun t => measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j => ?_)))
  rw [show j = 0 from Subsingleton.elim _ _]
  by_cases ht : t < 0
  · simp [jointLimit,ht]
  · have hy : Measurable (fun p : LimCode => p.Y mu clam cmu P t 0) :=
      (measurable_deficit mu clam cmu P t).div_const _
    have hz : Measurable (fun p : LimCode => p.Z mu clam cmu P t 0) := by
      simp only [Z,Pi.add_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_one,Pi.mul_apply,Matrix.sub_apply,
        Matrix.one_apply_eq,Matrix.transpose_apply]
      exact (measurable_xHat mu clam cmu P t).add ((hy.const_mul _).const_mul _)
    have hd := measurable_downHat t
    fin_cases i
    · simpa [jointLimit,ht] using hz
    · simpa [jointLimit,ht,Pi.neg_apply,Pi.sub_apply] using (show Measurable (fun p : LimCode => -downHat p.data.up p.data.down t 0-p.Y mu clam cmu P t 0) from hd.neg.sub hy)
    · simpa [jointLimit,ht] using hy
    · simpa [jointLimit,ht] using hd

end LimCode
end ChenWhitt93.JumpDiffusion


open Filter Topology MeasureTheory Matrix

namespace ChenWhitt93.JumpDiffusion

abbrev RationalPrim :=
  (Fin 1 → ℝ) × (ℚ → Fin 1 → ℝ) × (ℚ → Fin 1 → ℝ) × (ℚ → Fin 1 → Fin 1 → ℝ) ×
    (Fin 1 → ℕ → ℝ × ℝ)

def rationalPrim (p : PrimTuple 1) : RationalPrim :=
  (p.1,fun q => p.2.1 q,fun q => p.2.2.1 q,fun q => p.2.2.2.1 q,p.2.2.2.2)

theorem measurable_rationalPrim : Measurable rationalPrim := by
  unfold rationalPrim
  exact measurable_fst.prodMk ((measurable_pi_lambda _ fun (q : ℚ) =>
    (measurable_pi_apply (q:ℝ)).comp measurable_snd.fst).prodMk
    ((measurable_pi_lambda _ fun (q : ℚ) => (measurable_pi_apply (q:ℝ)).comp measurable_snd.snd.fst).prodMk
      ((measurable_pi_lambda _ fun (q : ℚ) => (measurable_pi_apply (q:ℝ)).comp measurable_snd.snd.snd.fst).prodMk
        measurable_snd.snd.snd.snd)))

def RightRegular (p : PrimTuple 1) : Prop :=
  (∀ t ≥ 0, ContinuousWithinAt p.2.1 (Set.Ici t) t) ∧
  (∀ t ≥ 0, ContinuousWithinAt p.2.2.1 (Set.Ici t) t) ∧
  ∀ t ≥ 0, ContinuousWithinAt p.2.2.2.1 (Set.Ici t) t

theorem LimitRegular.rightRegular {L : LimitData 1} (h : LimitRegular L) :
    RightRegular L.toPrim := by
  have he (t : ℝ) (ht : 0 ≤ t) : Set.Ici t ⊆ Set.Ici (0:ℝ) := fun s hs =>
    Set.mem_Ici.2 (ht.trans (Set.mem_Ici.1 hs))
  refine ⟨?_,?_,?_⟩
  · intro t ht
    apply ((h.1 t ht).mono (he t ht)).congr
    · intro s hs
      simp [LimitData.toPrim,not_lt.2 (Set.mem_Ici.1 (he t ht hs))]
    · simp [LimitData.toPrim,not_lt.2 ht]
  · intro t ht
    apply ((h.2.1 t ht).mono (he t ht)).congr
    · intro s hs
      simp [LimitData.toPrim,not_lt.2 (Set.mem_Ici.1 (he t ht hs))]
    · simp [LimitData.toPrim,not_lt.2 ht]
  · intro t ht
    apply ((h.2.2.1 t ht).mono (he t ht)).congr
    · intro s hs
      simp [LimitData.toPrim,not_lt.2 (Set.mem_Ici.1 (he t ht hs))]
    · simp [LimitData.toPrim,not_lt.2 ht]

theorem scaledPrimitives_rightRegular (χ : Fin 1 → Fin 1 → ℕ → Bool) (N : NetworkData 1)
    (lam mu : Fin 1 → ℝ) (P : Matrix (Fin 1) (Fin 1) ℝ) (n : ℕ) (hv : N.IsValid χ) :
    RightRegular (scaledPrimitives χ N lam mu P n) := by
  let τ (s : ℝ) := (n:ℝ)*s
  have hc : Continuous τ := continuous_const.mul continuous_id
  have hm : Monotone τ := fun _ _ h => mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
  have hτ (t : ℝ) (ht : 0 ≤ t) : 0 ≤ τ t := mul_nonneg (Nat.cast_nonneg _) ht
  have hmap (t : ℝ) : Set.MapsTo τ (Set.Ici t) (Set.Ici (τ t)) :=
    fun _ hs => Set.mem_Ici.2 (hm (Set.mem_Ici.1 hs))
  have hcenter (f : ℝ → ℝ) (a : ℝ) (t : ℝ)
      (h : ContinuousWithinAt f (Set.Ici (τ t)) (τ t)) :
      ContinuousWithinAt (fun s => (f (τ s)-a*(n:ℝ)*s)/Real.sqrt n) (Set.Ici t) t :=
    ((h.comp hc.continuousWithinAt (hmap t)).sub
      (continuous_const.mul continuous_id).continuousWithinAt).div_const _
  refine ⟨?_,?_,?_⟩
  · intro t ht
    refine continuousWithinAt_pi.2 (fun j => ?_)
    apply (hcenter (fun r => (N.A r j:ℝ)) (lam j) t (hv.2.2.1 j _ (hτ t ht)).1).congr
    · intro s hs
      simp [scaledPrimitives,τ,not_lt.2 (ht.trans (Set.mem_Ici.1 hs))]
    · simp [scaledPrimitives,τ,not_lt.2 ht]
  · intro t ht
    refine continuousWithinAt_pi.2 (fun j => ?_)
    apply (hcenter (fun r => (N.S r j:ℝ)) (mu j) t (hv.2.2.1 j _ (hτ t ht)).2).congr
    · intro s hs
      simp [scaledPrimitives,τ,not_lt.2 (ht.trans (Set.mem_Ici.1 hs))]
    · simp [scaledPrimitives,τ,not_lt.2 ht]
  · intro t ht
    refine continuousWithinAt_pi.2 (fun i => continuousWithinAt_pi.2 (fun j => ?_))
    have hr : ∀ᶠ r in 𝓝[≥] (τ t), ⌊r⌋₊ = ⌊τ t⌋₊ := by
      filter_upwards [Ico_mem_nhdsGE (Nat.lt_floor_add_one (τ t))] with r h
      exact (Nat.floor_eq_iff ((hτ t ht).trans h.1)).2 ⟨(Nat.floor_le (hτ t ht)).trans h.1,h.2⟩
    have hroute : ContinuousWithinAt (fun r => (routingCount χ i j ⌊r⌋₊:ℝ)) (Set.Ici (τ t)) (τ t) :=
      continuousWithinAt_const.congr_of_eventuallyEq
        (hr.mono (fun r hr => congrArg (fun k => (routingCount χ i j k:ℝ)) hr)) rfl
    apply (hcenter _ (P i j) t hroute).congr
    · intro s hs
      simp [scaledPrimitives,τ,not_lt.2 (ht.trans (Set.mem_Ici.1 hs))]
    · simp [scaledPrimitives,τ,not_lt.2 ht]

private theorem uoc_of_rational_agreement {E : Type*} [NormedAddCommGroup E]
    (x u : ℕ → ℝ → E) (y v : ℝ → E)
    (h : UocTendsto u v)
    (hx : ∀ n t, 0 ≤ t → ContinuousWithinAt (x n) (Set.Ici t) t)
    (hy : ∀ t, 0 ≤ t → ContinuousWithinAt y (Set.Ici t) t)
    (he : ∀ᶠ n in atTop, ∀ q : ℚ, x n q = u n q)
    (hl : ∀ q : ℚ, y q = v q) : UocTendsto x y := by
  intro T ε hε
  filter_upwards [h (T+1) (ε/2) (by positivity),he] with n hn hent
  intro t ht
  have hc := ((hx n t ht.1).sub (hy t ht.1)).norm
  have hb : ‖x n t-y t‖ ≤ ε/2 := by
    by_contra! hh
    have hE : {s : ℝ | ε/2 < ‖x n s-y s‖} ∈ 𝓝[≥] t :=
      hc.tendsto.eventually_const_lt hh
    obtain ⟨δ,hδ,hnear⟩ := Metric.mem_nhdsWithin_iff.1 hE
    have hlt : t < min (T+1) (t+δ) := lt_min (ht.2.trans_lt (lt_add_one _)) (lt_add_of_pos_right _ hδ)
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hlt
    have hdist : (q:ℝ) ∈ Metric.ball t δ := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.2 hq)]
      linarith [hq'.trans_le (min_le_right (T+1) (t+δ))]
    have hQ : (q:ℝ) ∈ Set.Icc 0 (T+1) := ⟨ht.1.trans hq.le,(hq'.trans_le (min_le_left _ _)).le⟩
    have ha := hnear ⟨hdist,hq.le⟩
    change ε/2 < ‖x n q-y q‖ at ha
    rw [hent q,hl q] at ha
    exact (not_lt_of_ge (hn q hQ).le) ha
  exact hb.trans_lt (by linarith)

theorem primConv_of_rational_agreement (w u : ℕ → PrimTuple 1) (w' u' : PrimTuple 1)
    (hw : ∀ n, RightRegular (w n)) (hw' : RightRegular w') (h : PrimConv u u')
    (he : ∀ᶠ n in atTop, rationalPrim (w n) = rationalPrim (u n))
    (hl : rationalPrim w' = rationalPrim u') : PrimConv w w' := by
  have h0 : w'.1 = u'.1 := congrArg (fun p : RationalPrim => p.1) hl
  have hd : w'.2.2.2.2 = u'.2.2.2.2 := congrArg (fun p : RationalPrim => p.2.2.2.2) hl
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [h0]
    exact h.1.congr' (he.mono fun n hn => (congrArg (fun p : RationalPrim => p.1) hn).symm)
  · exact uoc_of_rational_agreement _ _ _ _ h.2.1 (fun n => (hw n).1) hw'.1
      (he.mono fun n hn q => congrArg (fun p : RationalPrim => p.2.1 q) hn)
      (fun q => congrArg (fun p : RationalPrim => p.2.1 q) hl)
  · exact uoc_of_rational_agreement _ _ _ _ h.2.2.1 (fun n => (hw n).2.1) hw'.2.1
      (he.mono fun n hn q => congrArg (fun p : RationalPrim => p.2.2.1 q) hn)
      (fun q => congrArg (fun p : RationalPrim => p.2.2.1 q) hl)
  · exact uoc_of_rational_agreement _ _ _ _ h.2.2.2.1 (fun n => (hw n).2.2) hw'.2.2
      (he.mono fun n hn q => congrArg (fun p : RationalPrim => p.2.2.2.1 q) hn)
      (fun q => congrArg (fun p : RationalPrim => p.2.2.2.1 q) hl)
  · rw [hd]
    exact h.2.2.2.2.congr' (he.mono fun n hn => (congrArg (fun p : RationalPrim => p.2.2.2.2) hn).symm)

end ChenWhitt93.JumpDiffusion


open Filter Topology MeasureTheory Matrix

namespace ChenWhitt93.JumpDiffusion

theorem PreCode.measurable_primitives (lam mu : Fin 1 → ℝ) (P : Matrix (Fin 1) (Fin 1) ℝ) (n : ℕ) :
    Measurable (fun p : PreCode => scaledPrimitives p.chi p.net lam mu P n) := by
  have hA (t : ℝ) := PreCode.measurable_evalA.comp (measurable_id.prodMk (measurable_const (a := t)))
  have hS (t : ℝ) := PreCode.measurable_evalS.comp (measurable_id.prodMk (measurable_const (a := t)))
  have h0 : Measurable (fun p : PreCode => p.2.2.2.2.1) := by fun_prop
  refine (measurable_pi_lambda _ (fun j => ?_)).prodMk
    ((measurable_pi_lambda _ (fun t => measurable_pi_lambda _ (fun j => ?_))).prodMk
    ((measurable_pi_lambda _ (fun t => measurable_pi_lambda _ (fun j => ?_))).prodMk
    ((measurable_pi_lambda _ (fun t => measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j => ?_)))).prodMk
    (measurable_pi_lambda _ (fun j => measurable_pi_lambda _ (fun k => ?_))))))
  · rw [show j = 0 from Subsingleton.elim _ _]
    exact ((Measurable.of_discrete : Measurable ((↑) : ℕ → ℝ)).comp h0).div_const _
  · rw [show j = 0 from Subsingleton.elim _ _]
    by_cases ht : t < 0
    · simp [scaledPrimitives,ht]
    · simpa [scaledPrimitives,ht,Function.comp_def] using
        (((Measurable.of_discrete : Measurable ((↑) : ℕ → ℝ)).comp (hA (n*t))).sub_const
          (lam 0*(n:ℝ)*t)).div_const (Real.sqrt n)
  · rw [show j = 0 from Subsingleton.elim _ _]
    by_cases ht : t < 0
    · simp [scaledPrimitives,ht]
    · simpa [scaledPrimitives,ht,Function.comp_def] using
        (((Measurable.of_discrete : Measurable ((↑) : ℕ → ℝ)).comp (hS (n*t))).sub_const
          (mu 0*(n:ℝ)*t)).div_const (Real.sqrt n)
  · rw [show i = 0 from Subsingleton.elim _ _,show j = 0 from Subsingleton.elim _ _]
    by_cases ht : t < 0
    · simp [scaledPrimitives,ht]
    · simpa [scaledPrimitives,ht,Function.comp_def] using
        (((Measurable.of_discrete : Measurable ((↑) : ℕ → ℝ)).comp (PreCode.measurable_routing ⌊(n:ℝ)*t⌋₊)).sub_const
          (P 0 0*(n:ℝ)*t)).div_const (Real.sqrt n)
  · rw [show j = 0 from Subsingleton.elim _ _]
    exact ((PreCode.measurable_up k).div_const _).prodMk ((PreCode.measurable_down k).div_const _)

theorem PreCode.measurable_joint (n : ℕ) :
    Measurable (fun p : PreCode => jointScaled p.net p.Z p.B n) := by
  refine measurable_pi_lambda _ (fun t => measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j => ?_)))
  rw [show j = 0 from Subsingleton.elim _ _]
  by_cases ht : t < 0
  · simp [jointScaled,ht]
  · have hz : Measurable (fun p : PreCode => (p.Z (n*t) 0 : ℝ) / Real.sqrt n) :=
      ((Measurable.of_discrete : Measurable ((↑) : ℤ → ℝ)).comp
        (PreCode.measurable_evalZ.comp (measurable_id.prodMk (measurable_const (a := (n:ℝ)*t))))).div_const _
    have hb : Measurable (fun p : PreCode => p.B (n*t) 0) :=
      PreCode.measurable_evalB.comp (measurable_id.prodMk (measurable_const (a := (n:ℝ)*t)))
    have hd := PreCode.measurable_downTime ((n:ℝ)*t)
    have hi : Measurable (fun p : PreCode => ((n:ℝ)*t-p.net.downTime 0 (n*t)-p.B (n*t) 0)/Real.sqrt n) :=
      ((hd.const_sub _).sub hb).div_const _
    fin_cases i
    · simpa [jointScaled,ht] using hz
    · simpa [jointScaled,ht] using (hb.sub_const ((n:ℝ)*t)).div_const (Real.sqrt n)
    · simpa [jointScaled,ht,idleTime,Interruptions.upTime] using hi
    · simpa [jointScaled,ht,downScaled] using hd.div_const (Real.sqrt n)

theorem LimCode.measurable_prim : Measurable (fun p : LimCode => p.data.toPrim) := by
  have hm (t : ℝ) := (continuous_eval_const t : Continuous fun f : C(ℝ,ℝ) => f t).measurable
  have hA : Measurable (fun p : LimCode => p.1) := by fun_prop
  have hS : Measurable (fun p : LimCode => p.2.1) := by fun_prop
  have hR : Measurable (fun p : LimCode => p.2.2.1) := by fun_prop
  have h0 : Measurable (fun p : LimCode => p.2.2.2.1) := by fun_prop
  have hD : Measurable (fun p : LimCode => p.2.2.2.2) := by fun_prop
  refine (measurable_pi_lambda _ (fun _ => h0)).prodMk
    ((measurable_pi_lambda _ (fun t => measurable_pi_lambda _ (fun j => ?_))).prodMk
    ((measurable_pi_lambda _ (fun t => measurable_pi_lambda _ (fun j => ?_))).prodMk
    ((measurable_pi_lambda _ (fun t => measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j => ?_)))).prodMk
    (measurable_pi_lambda _ (fun _ => hD)))))
  · by_cases ht : t < 0
    · simp [LimitData.toPrim,ht]
    · simpa [LimitData.toPrim,ht,LimCode.data,Function.comp_def] using (hm t).comp hA
  · by_cases ht : t < 0
    · simp [LimitData.toPrim,ht]
    · simpa [LimitData.toPrim,ht,LimCode.data,Function.comp_def] using (hm t).comp hS
  · by_cases ht : t < 0
    · simp [LimitData.toPrim,ht]
    · simpa [LimitData.toPrim,ht,LimCode.data,Function.comp_def] using (hm t).comp hR

end ChenWhitt93.JumpDiffusion


open Filter Topology

namespace ChenWhitt93.JumpDiffusion

private theorem left_add {a t : ℝ} (f g : ℝ → ℝ) (hf : Monotone f) (hg : Monotone g) :
    leftLimFrom a (fun s => f s + g s) t = leftLimFrom a f t + leftLimFrom a g t := by
  by_cases h : t = a
  · simp [leftLimFrom,h]
  · simp only [leftLimFrom,if_neg h]
    exact leftLim_eq_of_tendsto ((hf.tendsto_leftLim t).add (hg.tendsto_leftLim t))

theorem tendsto_leftLim_sub_monotone (f g : ℝ → ℝ) (hf : Monotone f) (hg : Monotone g)
    (t : ℝ) :
    Tendsto (fun s => f s - g s) (𝓝[<] t) (𝓝 (Function.leftLim (fun s => f s-g s) t)) := by
  have h := (hf.tendsto_leftLim t).sub (hg.tendsto_leftLim t)
  rw [leftLim_eq_of_tendsto h]
  exact h

private theorem left_sub {a t : ℝ} (f g : ℝ → ℝ) (hf : Monotone f) (hg : Monotone g) :
    leftLimFrom a (fun s => f s - g s) t = leftLimFrom a f t - leftLimFrom a g t := by
  by_cases h : t = a
  · simp [leftLimFrom,h]
  · simp only [leftLimFrom,if_neg h]
    exact leftLim_eq_of_tendsto ((hf.tendsto_leftLim t).sub (hg.tendsto_leftLim t))

private def mix (a b θ : ℝ) := a + θ * (b-a)

private theorem mix_lower {a b θ : ℝ} (hab : a ≤ b) (hθ : θ ∈ Set.Icc 0 1) :
    a ≤ mix a b θ := le_add_of_nonneg_right (mul_nonneg hθ.1 (sub_nonneg.2 hab))

private theorem mix_upper {a b θ : ℝ} (hab : a ≤ b) (hθ : θ ∈ Set.Icc 0 1) :
    mix a b θ ≤ b := by
  dsimp [mix]
  linarith [mul_le_of_le_one_left (sub_nonneg.2 hab) hθ.2]

private theorem mix_add (a b c d θ : ℝ) :
    mix (a+c) (b+d) θ = mix a b θ + mix c d θ := by unfold mix; ring

private theorem mix_sub (a b c d θ : ℝ) :
    mix (a-c) (b-d) θ = mix a b θ - mix c d θ := by unfold mix; ring

private theorem left_le {a t : ℝ} {f : ℝ → ℝ} (h : Monotone f) :
    leftLimFrom a f t ≤ f t := by
  by_cases he : t = a
  · simp [leftLimFrom,he]
  · simpa [leftLimFrom,he] using h.leftLim_le (x := t) le_rfl

private theorem le_left {a s t : ℝ} {f : ℝ → ℝ} (h : Monotone f) (hst : s < t) :
    f s ≤ leftLimFrom a f t := by
  by_cases he : t = a
  · simpa [leftLimFrom,he] using h hst.le
  · simpa [leftLimFrom,he] using h.le_leftLim hst

private theorem represent_mix {l u z : ℝ} (hl : l ≤ z) (hu : z ≤ u) :
    ∃ θ ∈ Set.Icc (0:ℝ) 1, z = mix l u θ := by
  rcases (hl.trans hu).eq_or_lt with h | h
  · exact ⟨0, by simp, by dsimp [mix]; linarith⟩
  · have hpos := sub_pos.2 h
    refine ⟨(z-l)/(u-l), ⟨div_nonneg (sub_nonneg.2 hl) hpos.le,
      (div_le_iff₀ hpos).2 (by linarith)⟩, ?_⟩
    dsimp [mix]
    rw [div_mul_cancel₀ _ hpos.ne']
    ring

private theorem networkGraph_mem {a b t w : ℝ} {f g : ℝ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (ht : t ∈ Set.Icc a b) (θ : ℝ) (hθ : θ ∈ Set.Icc 0 1)
    (hw : w = mix (leftLimFrom a f t-leftLimFrom a g t) (f t-g t) θ) :
    (t,w) ∈ completedGraph a b (fun t => f t-g t) := by
  refine ⟨ht,1-θ,⟨sub_nonneg.2 hθ.2, by linarith [hθ.1]⟩,?_⟩
  change w = (1-θ)*leftLimFrom a (fun t => f t-g t) t + (1-(1-θ))*(f t-g t)
  rw [left_sub f g hf hg,hw]
  unfold mix
  ring

/-- A single completed-graph traversal of two scalar nondecreasing paths, subtracted at
every graph point. The common clock is their sum, so simultaneous jumps are interpolated
with the same coefficient. -/
theorem difference_graph_has_paramRep (f g : ℝ → ℝ) (hf : Monotone f) (hg : Monotone g)
    {a b : ℝ} (hab : a < b)
    (hfr : ∀ t ∈ Set.Icc a b, ContinuousWithinAt f (Set.Ici t) t)
    (hgr : ∀ t ∈ Set.Icc a b, ContinuousWithinAt g (Set.Ici t) t) :
    ∃ r u, IsParamRep a b (fun t => f t-g t) r u := by
  classical
  let m (t : ℝ) := f t+g t
  have hm : Monotone m := hf.add hg
  obtain ⟨r,w,hw,_,_⟩ := monotone_graph_has_paramRep hm hab (fun t ht => (hfr t ht).add (hgr t ht))
  have hwmem (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : (r s,w s) ∈ completedGraph a b m := by
    rw [← hw.2.2.1]
    exact ⟨s,hs,rfl⟩
  have hcoef (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :=
    represent_mix ((completedGraph_mono_iff hm).1 (hwmem s hs)).2.1
      ((completedGraph_mono_iff hm).1 (hwmem s hs)).2.2
  let c (s : ℝ) := if hs : s ∈ Set.Icc (0:ℝ) 1 then (hcoef s hs).choose else 0
  have hc (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      c s ∈ Set.Icc 0 1 ∧ w s = mix (leftLimFrom a m (r s)) (m (r s)) (c s) := by
    simpa only [c,dif_pos hs] using (hcoef s hs).choose_spec
  let F (s : ℝ) := mix (leftLimFrom a f (r s)) (f (r s)) (c s)
  let G (s : ℝ) := mix (leftLimFrom a g (r s)) (g (r s)) (c s)
  have hsum (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : w s = F s + G s := by
    rw [(hc s hs).2, left_add f g hf hg]
    exact mix_add _ _ _ _ _
  have hmono (s t : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
      (hst : s ≤ t) : F s ≤ F t ∧ G s ≤ G t := by
    rcases hw.2.2.2 s hs t ht hst with hlt | ⟨hr,hd⟩
    · exact ⟨(mix_upper (left_le hf) (hc s hs).1).trans
        ((le_left hf hlt).trans (mix_lower (left_le hf) (hc t ht).1)),
        (mix_upper (left_le hg) (hc s hs).1).trans
        ((le_left hg hlt).trans (mix_lower (left_le hg) (hc t ht).1))⟩
    · change r s = r t at hr
      change ‖w s-leftLimFrom a m (r s)‖ ≤ ‖w t-leftLimFrom a m (r t)‖ at hd
      rw [Real.norm_of_nonneg (sub_nonneg.2 ((completedGraph_mono_iff hm).1 (hwmem s hs)).2.1),
        Real.norm_of_nonneg (sub_nonneg.2 ((completedGraph_mono_iff hm).1 (hwmem t ht)).2.1),
        hr] at hd
      have hwst : w s ≤ w t := by linarith
      have he := sub_nonneg.2 (left_le (a := a) (t := r t) hf)
      have hd' := sub_nonneg.2 (left_le (a := a) (t := r t) hg)
      dsimp [F,G]
      rw [hr]
      by_cases h : c s ≤ c t
      · exact ⟨add_le_add_right (mul_le_mul_of_nonneg_right h he) _,
          add_le_add_right (mul_le_mul_of_nonneg_right h hd') _⟩
      · have h' := le_of_not_ge h
        have hF : F t ≤ F s := by
          dsimp [F,mix]
          rw [hr]
          exact add_le_add_right (mul_le_mul_of_nonneg_right h' he) _
        have hG : G t ≤ G s := by
          dsimp [G,mix]
          rw [hr]
          exact add_le_add_right (mul_le_mul_of_nonneg_right h' hd') _
        rw [hsum s hs, hsum t ht] at hwst
        constructor <;> (change _ ≤ _; dsimp [F,G] at hF hG hwst; rw [hr] at hF hG hwst; linarith)
  have hdist (s t : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      dist (F s-G s) (F t-G t) ≤ dist (w s) (w t) := by
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm (F s-G s), dist_comm (w s)]
      exact this t s ht hs (le_of_not_ge hst)
    obtain ⟨hF,hG⟩ := hmono s t hs ht hst
    have he : F s + G s - (F t + G t) ≤ 0 := by linarith
    rw [hsum s hs,hsum t ht,Real.dist_eq,Real.dist_eq,abs_of_nonpos he,abs_le]
    constructor <;> linarith
  have hcont : ContinuousOn (fun s => F s-G s) (Set.Icc 0 1) := by
    intro s hs
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ,hδ,hδw⟩ := Metric.continuousWithinAt_iff.1 (hw.2.1 s hs) ε hε
    exact ⟨δ,hδ,fun t ht hst => (hdist t s ht hs).trans_lt (hδw ht hst)⟩
  refine ⟨r,fun s => F s-G s,hw.1,hcont,Set.Subset.antisymm ?_ ?_,?_⟩
  · rintro _ ⟨s,hs,rfl⟩
    exact networkGraph_mem hf hg (hwmem s hs).1 (c s) (hc s hs).1 (mix_sub _ _ _ _ _).symm
  · rintro ⟨t,z⟩ ⟨ht,θ,hθ,hz⟩
    let τ := 1-θ
    have hτ : τ ∈ Set.Icc 0 1 := ⟨sub_nonneg.2 hθ.2, by dsimp [τ]; linarith [hθ.1]⟩
    let v := mix (leftLimFrom a m t) (m t) τ
    have hv : (t,v) ∈ completedGraph a b m :=
      (completedGraph_mono_iff hm).2 ⟨ht,mix_lower (left_le hm) hτ,mix_upper (left_le hm) hτ⟩
    rw [← hw.2.2.1] at hv
    obtain ⟨s,hs,h⟩ := hv
    have hr : r s = t := congrArg Prod.fst h
    have hws : w s = v := congrArg Prod.snd h
    have he := (hc s hs).2
    rw [hr,hws,left_add f g hf hg] at he
    change z = θ * leftLimFrom a (fun t => f t-g t) t + (1-θ)*(f t-g t) at hz
    rw [left_sub f g hf hg] at hz
    refine ⟨s,hs,Prod.ext hr ?_⟩
    change F s-G s = z
    dsimp [F,G]
    rw [hr,hz]
    by_cases hne : leftLimFrom a m t = m t
    · have hf' := left_le (a := a) (t := t) hf
      have hg' := left_le (a := a) (t := t) hg
      rw [left_add f g hf hg] at hne
      change _ = f t+g t at hne
      have hf0 : leftLimFrom a f t = f t := by linarith
      have hg0 : leftLimFrom a g t = g t := by linarith
      rw [hf0,hg0]
      unfold mix
      ring
    · have hpos := sub_pos.2 (lt_of_le_of_ne (left_le hm) hne)
      have he' : mix (leftLimFrom a m t) (m t) τ =
          mix (leftLimFrom a m t) (m t) (c s) := by
        change mix (leftLimFrom a m t) (m t) τ = _
        conv_rhs => rw [left_add f g hf hg]
        exact he
      have hcoeff : τ = c s := by
        unfold mix at he'
        exact (mul_left_inj' hpos.ne').1 (add_left_cancel he')
      rw [← hcoeff]
      unfold mix τ
      ring
  · intro s hs t ht hst
    rcases hw.2.2.2 s hs t ht hst with hlt | ⟨hr,_⟩
    · exact Or.inl hlt
    · right
      refine ⟨hr,?_⟩
      change r s = r t at hr
      change ‖F s-G s - leftLimFrom a (fun t => f t-g t) (r s)‖ ≤
        ‖F t-G t - leftLimFrom a (fun t => f t-g t) (r t)‖
      rw [hr,left_sub f g hf hg]
      have hnorm (p : ℝ) (hp : r p = r t) :
          ‖F p-G p-(leftLimFrom a f (r t)-leftLimFrom a g (r t))‖ =
            ‖c p‖*‖(f (r t)-leftLimFrom a f (r t))-(g (r t)-leftLimFrom a g (r t))‖ := by
        change ‖mix (leftLimFrom a f (r p)) (f (r p)) (c p) -
          mix (leftLimFrom a g (r p)) (g (r p)) (c p) - _‖ = _
        rw [hp]
        have he : mix (leftLimFrom a f (r t)) (f (r t)) (c p) -
            mix (leftLimFrom a g (r t)) (g (r t)) (c p) -
            (leftLimFrom a f (r t)-leftLimFrom a g (r t)) =
            c p * ((f (r t)-leftLimFrom a f (r t))-(g (r t)-leftLimFrom a g (r t))) := by
          unfold mix
          ring
        rw [he,norm_mul]
      rw [hnorm s hr,hnorm t rfl,Real.norm_of_nonneg (hc s hs).1.1,
        Real.norm_of_nonneg (hc t ht).1.1]
      rcases (left_le (a := a) (t := r t) hm).eq_or_lt with h | h
      · rw [left_add f g hf hg] at h
        change _ = f (r t)+g (r t) at h
        have he : (f (r t)-leftLimFrom a f (r t))-(g (r t)-leftLimFrom a g (r t)) = 0 := by
          linarith [left_le (a := a) (t := r t) hf,left_le (a := a) (t := r t) hg]
        simp [he]
      · have hwle : w s ≤ w t := by
          rw [hsum s hs,hsum t ht]
          exact add_le_add (hmono s t hs ht hst).1 (hmono s t hs ht hst).2
        rw [(hc s hs).2, (hc t ht).2,hr] at hwle
        have hle : c s ≤ c t := (mul_le_mul_iff_left₀ (sub_pos.2 h)).1
          (le_of_add_le_add_left hwle)
        exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

end ChenWhitt93.JumpDiffusion


open Filter Topology

namespace ChenWhitt93.JumpDiffusion

section Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem leftLimFrom_affine {a t : ℝ} (ha : 0 < a) (ht : a ≤ t)
    (g : ℝ → E) (d : ℝ → ℝ) (v : E) (hg : ContinuousOn g (Set.Ici 0))
    (hd : Tendsto d (𝓝[<] t) (𝓝 (Function.leftLim d t))) :
    leftLimFrom a (fun s => g s + d s • v) t = g t + leftLimFrom a d t • v := by
  by_cases h : t = a
  · simp [leftLimFrom,h]
  · simp only [leftLimFrom,if_neg h]
    have ht0 := ha.trans_le ht
    have hgt : ContinuousAt g t := (hg t ht0.le).continuousAt (Ici_mem_nhds ht0)
    apply leftLim_eq_of_tendsto
    exact (hgt.tendsto.mono_left nhdsWithin_le_nhds).add
      (hd.smul_const v)

private theorem affineMix (g v : E) (a b θ : ℝ) :
    g + (θ*a+(1-θ)*b) • v =
      θ • (g + a • v) + (1-θ) • (g + b • v) := by
  module

/-- A common graph representation for a monotone jump driver and continuous vector offsets.
The same time coordinate is used for all of the coordinates of the vector path. -/
theorem affine_paramRep_of_leftLimits {a b : ℝ} (ha : 0 < a) (g : ℝ → E) (d : ℝ → ℝ) (v : E)
    (hg : ContinuousOn g (Set.Ici 0))
    (hd : ∀ t > 0, Tendsto d (𝓝[<] t) (𝓝 (Function.leftLim d t)))
    (r u : ℝ → ℝ) (hr : IsParamRep a b d r u) :
    IsParamRep a b (fun t => g t + d t • v) r (fun s => g (r s) + u s • v) := by
  have hIn (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : (r s,u s) ∈ completedGraph a b d := by
    rw [← hr.2.2.1]
    exact ⟨s,hs,rfl⟩
  refine ⟨hr.1, (hg.comp hr.1 (fun s hs => ha.le.trans (hIn s hs).1.1)).add
    (hr.2.1.smul continuousOn_const), ?_, ?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨s,hs,rfl⟩
      obtain ⟨hT,θ,hθ,hu⟩ := hIn s hs
      refine ⟨hT,θ,hθ,?_⟩
      change g (r s) + u s • v =
        θ • (leftLimFrom a (fun t => g t + d t • v) (r s)) +
        (1-θ) • (g (r s) + d (r s) • v)
      rw [leftLimFrom_affine ha hT.1 g d v hg (hd _ (ha.trans_le hT.1))]
      change u s = θ * leftLimFrom a d (r s) + (1-θ)*d (r s) at hu
      rw [hu,affineMix]
    · rintro ⟨t,z⟩ ⟨hT,θ,hθ,hz⟩
      let w := θ * leftLimFrom a d t + (1-θ)*d t
      have hmem : (t,w) ∈ completedGraph a b d := ⟨hT,θ,hθ,rfl⟩
      rw [← hr.2.2.1] at hmem
      obtain ⟨s,hs,he⟩ := hmem
      have hst := congrArg Prod.fst he
      have hsw := congrArg Prod.snd he
      change r s = t at hst
      change u s = w at hsw
      refine ⟨s,hs,Prod.ext hst ?_⟩
      change g (r s) + u s • v = z
      change z = θ • leftLimFrom a (fun s => g s + d s • v) t +
        (1-θ) • (g t + d t • v) at hz
      rw [hst,hsw,hz]
      change g t + w • v = θ • leftLimFrom a (fun s => g s + d s • v) t +
        (1-θ) • (g t + d t • v)
      rw [leftLimFrom_affine ha hT.1 g d v hg (hd _ (ha.trans_le hT.1))]
      exact affineMix (g t) v (leftLimFrom a d t) (d t) θ 
  · intro s₁ hs₁ s₂ hs₂ hs
    have h₁ := hIn s₁ hs₁
    have h₂ := hIn s₂ hs₂
    rcases hr.2.2.2 s₁ hs₁ s₂ hs₂ hs with hlt | ⟨he,hord⟩
    · exact Or.inl hlt
    · right
      refine ⟨he,?_⟩
      change ‖g (r s₁) + u s₁ • v - leftLimFrom a (fun t => g t + d t • v) (r s₁)‖ ≤
        ‖g (r s₂) + u s₂ • v - leftLimFrom a (fun t => g t + d t • v) (r s₂)‖
      rw [leftLimFrom_affine ha h₁.1.1 g d v hg (hd _ (ha.trans_le h₁.1.1)),
        leftLimFrom_affine ha h₂.1.1 g d v hg (hd _ (ha.trans_le h₂.1.1))]
      have hnorm (t z : ℝ) : ‖g t + z • v - (g t + leftLimFrom a d t • v)‖ =
          ‖z - leftLimFrom a d t‖ * ‖v‖ := by
        rw [show g t + z • v - (g t + leftLimFrom a d t • v) =
          (z - leftLimFrom a d t) • v by module, norm_smul]
      rw [hnorm,hnorm]
      exact mul_le_mul_of_nonneg_right hord (norm_nonneg _)

theorem affine_paramRep {a b : ℝ} (ha : 0 < a) (g : ℝ → E) (d : ℝ → ℝ) (v : E)
    (hg : ContinuousOn g (Set.Ici 0)) (hd : Monotone d)
    (r u : ℝ → ℝ) (hr : IsParamRep a b d r u) :
    IsParamRep a b (fun t => g t + d t • v) r (fun s => g (r s) + u s • v) :=
  affine_paramRep_of_leftLimits ha g d v hg (fun t _ => hd.tendsto_leftLim t) r u hr

/-- Uniform errors from a continuous comparison path also bound the errors at every point
of a completed graph. -/
theorem graph_close_to_continuous {a b δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ)
    (x F : ℝ → E) (hcad : IsCadlagPos x) (hF : ContinuousOn F (Set.Ici 0))
    (hclose : ∀ t ∈ Set.Icc a b, ‖x t - F t‖ ≤ δ)
    {t : ℝ} {z : E} (hmem : (t,z) ∈ completedGraph a b x) : ‖z-F t‖ ≤ δ := by
  obtain ⟨ht,θ,hθ,he⟩ := hmem
  have hleft : ‖leftLimFrom a x t - F t‖ ≤ δ := by
    by_cases h : t = a
    · subst t
      simpa [leftLimFrom] using hclose a ht
    · simp only [leftLimFrom,if_neg h]
      have hta := lt_of_le_of_ne ht.1 (Ne.symm h)
      have ht0 := ha.trans hta
      have hFt := (hF t ht0.le).continuousAt (Ici_mem_nhds ht0)
      have hlim := ((tendsto_leftLim_of_tendsto (hcad t ht0).2).sub
        (hFt.tendsto.mono_left nhdsWithin_le_nhds)).norm
      apply le_of_tendsto hlim
      filter_upwards [Ioo_mem_nhdsLT hta] with s hs
      exact hclose s ⟨hs.1.le,hs.2.le.trans ht.2⟩
  have hright := hclose t ht
  change z = θ • leftLimFrom a x t + (1-θ) • x t at he
  rw [he,show θ • leftLimFrom a x t + (1-θ) • x t - F t =
    θ • (leftLimFrom a x t-F t) + (1-θ) • (x t-F t) by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hθ.1,abs_of_nonneg (sub_nonneg.2 hθ.2)]
  calc
    _ ≤ θ * δ + (1-θ)*δ := add_le_add
      (mul_le_mul_of_nonneg_left hleft hθ.1)
      (mul_le_mul_of_nonneg_left hright (sub_nonneg.2 hθ.2))
    _ = δ := by ring

private theorem param_time_mem {a b : ℝ} {x : ℝ → E} {r : ℝ → ℝ} {u : ℝ → E}
    (hr : IsParamRep a b x r u) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    (r s,u s) ∈ completedGraph a b x := by
  rw [← hr.2.2.1]
  exact ⟨s,hs,rfl⟩

private theorem param_time_mono {a b : ℝ} {x : ℝ → E} {r : ℝ → ℝ} {u : ℝ → E}
    (hr : IsParamRep a b x r u) : MonotoneOn r (Set.Icc 0 1) :=
  fun s hs t ht hst => (hr.2.2.2 s hs t ht hst).elim le_of_lt (fun h => h.1.le)

private theorem param_time_surj {a b : ℝ} {x : ℝ → E} {r : ℝ → ℝ} {u : ℝ → E}
    (hr : IsParamRep a b x r u) : Set.SurjOn r (Set.Icc 0 1) (Set.Icc a b) := by
  intro t ht
  have hx : (t,x t) ∈ completedGraph a b x := by
    refine ⟨ht,0,by simp,?_⟩
    change x t = (0:ℝ) • leftLimFrom a x t + (1-0) • x t
    simp
  rw [← hr.2.2.1] at hx
  obtain ⟨s,hs,he⟩ := hx
  exact ⟨s,hs,congrArg Prod.fst he⟩

private theorem paramRep_reparam {a b : ℝ} {x : ℝ → E} {r : ℝ → ℝ} {u : ℝ → E}
    (hr : IsParamRep a b x r u) (k : ℝ → ℝ)
    (hc : ContinuousOn k (Set.Icc 0 1)) (hm : MonotoneOn k (Set.Icc 0 1))
    (honto : Set.MapsTo k (Set.Icc 0 1) (Set.Icc 0 1) ∧ Set.SurjOn k (Set.Icc 0 1) (Set.Icc 0 1)) :
    IsParamRep a b x (r ∘ k) (u ∘ k) := by
  refine ⟨hr.1.comp hc honto.1, hr.2.1.comp hc honto.1, ?_,?_⟩
  · have hImage : k '' Set.Icc (0:ℝ) 1 = Set.Icc 0 1 := Set.Subset.antisymm honto.1.image_subset honto.2
    change ((fun t => (r t,u t)) ∘ k) '' Set.Icc (0:ℝ) 1 = _
    calc
      _ = (fun t => (r t,u t)) '' (k '' Set.Icc (0:ℝ) 1) := (Set.image_image ..).symm
      _ = completedGraph a b x := by rw [hImage, hr.2.2.1]
  · exact fun s hs t ht h => hr.2.2.2 _ (honto.1 hs) _ (honto.1 ht) (hm hs ht h)

private theorem graph_continuous_space_eq {a b : ℝ} {d : ℝ → ℝ} (hc : Continuous d)
    {t z : ℝ} (h : (t,z) ∈ completedGraph a b d) : z = d t := by
  have he : leftLimFrom a d t = d t := by
    by_cases ht : t = a
    · simp [leftLimFrom,ht]
    · rw [leftLimFrom,if_neg ht]
      exact hc.continuousAt.continuousWithinAt.leftLim_eq
  obtain ⟨_,θ,_,hθ⟩ := h
  change z = θ * leftLimFrom a d t + (1-θ)*d t at hθ
  rw [he] at hθ
  linarith

private theorem preparam_to_clock {a b : ℝ} {x : ℝ → E}
    (d : ℝ → ℝ) (hab : a < b) (hd : Monotone d) (hdc : Continuous d)
    {r : ℝ → ℝ} {u : ℝ → E} (hrep : IsParamRep a b x r u)
    {rd ud : ℝ → ℝ} (hdr : IsParamRep a b d rd ud)
    (hnormal : ∀ s ∈ Set.Icc (0:ℝ) 1,
      rd s + ud s = (a + d a) + ((b + d b) - (a + d a)) * s) :
    ∃ k : ℝ → ℝ, ContinuousOn k (Set.Icc 0 1) ∧ MonotoneOn k (Set.Icc 0 1) ∧
      (Set.MapsTo k (Set.Icc 0 1) (Set.Icc 0 1) ∧ Set.SurjOn k (Set.Icc 0 1) (Set.Icc 0 1)) ∧
      ∀ s ∈ Set.Icc (0:ℝ) 1, rd (k s) = r s ∧ ud (k s) = d (r s) := by
  let lo := a+d a
  let Δ := (b+d b)-lo
  have hΔ : 0 < Δ := sub_pos.2 (add_lt_add_of_lt_of_le hab (hd hab.le))
  let clock (t : ℝ) := (t+d t-lo)/Δ
  let k := clock ∘ r
  have hmono : Monotone clock := fun s t h => div_le_div_of_nonneg_right
    (sub_le_sub_right (add_le_add h (hd h)) _) hΔ.le
  have hclock (t : ℝ) (ht : t ∈ Set.Icc a b) : clock t ∈ Set.Icc (0:ℝ) 1 := by
    have h₁ : lo ≤ t+d t := add_le_add ht.1 (hd ht.1)
    have h₂ : t+d t ≤ b+d b := add_le_add ht.2 (hd ht.2)
    refine ⟨div_nonneg (sub_nonneg.2 h₁) hΔ.le,(div_le_iff₀ hΔ).2 ?_⟩
    simpa [Δ] using sub_le_sub_right h₂ lo
  have hm : Set.MapsTo k (Set.Icc 0 1) (Set.Icc 0 1) :=
    fun _ hs => hclock _ (param_time_mem hrep hs).1
  have hclockD (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : clock (rd s) = s := by
    have h := hnormal s hs
    rw [graph_continuous_space_eq hdc (param_time_mem hdr hs)] at h
    unfold clock
    change rd s + d (rd s) = lo + Δ*s at h
    rw [h]
    field_simp
    ring
  refine ⟨k, (((continuous_id.add hdc).sub continuous_const).div_const _).continuousOn.comp
      hrep.1 (Set.mapsTo_univ _ _),fun _ hs _ ht h => hmono (param_time_mono hrep hs ht h),
      ⟨hm,?_⟩,?_⟩
  · intro s hs
    obtain ⟨u,hu,he⟩ := param_time_surj hrep (param_time_mem hdr hs).1
    refine ⟨u,hu,?_⟩
    change clock (r u) = s
    rw [he,hclockD s hs]
  · intro s hs
    have h₁ : (rd (k s),ud (k s)) ∈ completedGraph a b d :=
      param_time_mem hdr (hm hs)
    have h₂ : (r s,d (r s)) ∈ completedGraph a b d :=
      (completedGraph_mono_iff hd).2 ⟨(param_time_mem hrep hs).1, by
        by_cases h : r s = a
        · simp [leftLimFrom,h]
        · simpa [leftLimFrom,h] using hd.leftLim_le (x := r s) le_rfl,
        le_rfl⟩
    have he := hnormal (k s) (hm hs)
    change rd (k s)+ud (k s) = lo+Δ*clock (r s) at he
    have hnorm : lo+Δ*clock (r s) = r s+d (r s) := by
      dsimp [clock]
      rw [mul_div_cancel₀ _ hΔ.ne']
      ring
    rw [hnorm] at he
    have hle := graph_coordinates_le_of_sum_le hd h₁ h₂ he.le
    have hge := graph_coordinates_le_of_sum_le hd h₂ h₁ he.ge
    exact ⟨le_antisymm hle.1 hge.1,le_antisymm hle.2 hge.2⟩

/-- Transfer strong M₁ convergence from a scalar nondecreasing driver to a vector path
which, up to uniform errors, is a fixed affine function of that driver and time. -/
theorem affine_M1TendstoOn_of_uoc_error {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (xs : ℕ → ℝ → E) (g : ℝ → E) (v : E) (ds : ℕ → ℝ → ℝ) (d : ℝ → ℝ)
    (hg : ContinuousOn g (Set.Ici 0))
    (hdm : Monotone d) (hdsm : ∀ n, Monotone (ds n)) (hdsc : ∀ n, Continuous (ds n))
    (hcad : ∀ n, IsCadlagPos (xs n))
    (hrep : ∀ n, ∃ r u, IsParamRep a b (xs n) r u)
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ t ∈ Set.Icc a b, ‖xs n t - (g t + ds n t • v)‖ < ε)
    (hdriver : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∃ (r' : ℝ → ℝ) (u' : ℝ → ℝ) (r : ℝ → ℝ) (u : ℝ → ℝ),
        IsParamRep a b (ds n) r' u' ∧ IsParamRep a b d r u ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖u' s - u s‖ < ε ∧ |r' s - r s| < ε) ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1,
          r' s + u' s = (a + ds n a) + ((b + ds n b) - (a + ds n a)) * s) :
    M1TendstoOn a b xs (fun t => g t+d t • v) := by
  intro ε hε
  have hε3 : 0 < ε/3 := by positivity
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous (hg.mono
    (show Set.Icc a b ⊆ Set.Ici 0 from fun _ ht => ha.le.trans ht.1))
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ,hδ,hu⟩ := hu (ε/3) hε3
  let κ := min δ (min ε ((ε/3)/(‖v‖+1)))
  have hκ : 0 < κ := lt_min hδ (lt_min hε (by positivity))
  have hκδ : κ ≤ δ := min_le_left _ _
  have hκε : κ ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hκv : κ ≤ (ε/3)/(‖v‖+1) := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [hdriver κ hκ, hclose (ε/3) hε3] with n hD hnclose
  obtain ⟨rdn,udn,rd,ud,hrn,hr,happrox,hnormal⟩ := hD
  obtain ⟨rx,ux,hx⟩ := hrep n
  obtain ⟨k,hkc,hkm,hk,hkEq⟩ := preparam_to_clock (ds n) hab (hdsm n) (hdsc n) hx hrn hnormal
  let r := rd ∘ k
  let u := (fun s => g (rd s)+ud s • v) ∘ k
  have hL : IsParamRep a b (fun t => g t+d t • v) r u :=
    paramRep_reparam (affine_paramRep ha g d v hg hdm rd ud hr) k hkc hkm hk
  refine ⟨rx,ux,r,u,hx,hL,?_⟩
  intro s hs
  have hkS := hk.1 hs
  obtain ⟨hkr,hku⟩ := hkEq s hs
  have h₁ := (param_time_mem hx hs).1
  have h₂ := (param_time_mem hr hkS).1
  have hdclose : ‖ds n (rx s)-ud (k s)‖ < κ := by
    rw [← hku]
    exact (happrox _ hkS).1
  have htclose : |rx s-r s| < κ := by
    change |rx s-rd (k s)| < κ
    rw [← hkr]
    exact (happrox _ hkS).2
  have hgt : ‖g (rx s)-g (r s)‖ < ε/3 := by
    rw [← dist_eq_norm]
    exact hu _ h₁ _ h₂ (by rw [Real.dist_eq]; exact htclose.trans_le hκδ)
  have hv : ‖(ds n (rx s)-ud (k s)) • v‖ < ε/3 := by
    rw [norm_smul]
    have hkcap : ‖ds n (rx s)-ud (k s)‖ < (ε/3)/(‖v‖+1) := hdclose.trans_le hκv
    have hden : 0 < ‖v‖+1 := by positivity
    have hv' := (lt_div_iff₀ hden).1 hkcap
    exact (mul_le_mul_of_nonneg_left (show ‖v‖ ≤ ‖v‖+1 by linarith) (norm_nonneg _)).trans_lt hv'
  let f (t : ℝ) := g t + ds n t • v
  have hf : ContinuousOn f (Set.Ici 0) := hg.add ((hdsc n).continuousOn.smul continuousOn_const)
  have hX := graph_close_to_continuous ha hε3.le (xs n) f (hcad n) hf
    (fun t ht => (hnclose t ht).le) (param_time_mem hx hs)
  refine ⟨?_, htclose.trans_le hκε⟩
  have he : ux s-u s = (ux s-f (rx s)) +
      ((g (rx s)-g (r s))+(ds n (rx s)-ud (k s)) • v) := by
    dsimp [f,r,u,Function.comp_def]
    module
  rw [he]
  refine (norm_add_le _ _).trans_lt ((add_le_add_right (norm_add_le _ _) _).trans_lt ?_)
  linarith

end Affine
end ChenWhitt93.JumpDiffusion


open Filter Topology MeasureTheory Matrix

namespace ChenWhitt93.JumpDiffusion

theorem pos_eventuallyEq {E : Type*} {f g : ℝ → E} (he : Set.EqOn f g (Set.Ioi 0))
    {t : ℝ} (ht : 0 < t) : f =ᶠ[𝓝 t] g := by
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact he hs

theorem leftLimFrom_congr_pos {E : Type*} [NormedAddCommGroup E]
    {f g : ℝ → E} (hg : IsCadlagPos g) (he : Set.EqOn f g (Set.Ioi 0))
    {a t : ℝ} (ht : 0 < t) :
    leftLimFrom a f t = leftLimFrom a g t := by
  by_cases h : t = a
  · subst t
    simpa [leftLimFrom] using he ht
  · simp only [leftLimFrom,if_neg h]
    have hgl := tendsto_leftLim_of_tendsto (hg t ht).2
    exact leftLim_eq_of_tendsto (hgl.congr' ((pos_eventuallyEq he ht).filter_mono nhdsWithin_le_nhds).symm)

theorem cadlagPos_congr_pos {E : Type*} [NormedAddCommGroup E] {f g : ℝ → E}
    (hg : IsCadlagPos g) (he : Set.EqOn f g (Set.Ioi 0)) : IsCadlagPos f := by
  intro t ht
  obtain ⟨hr,l,hl⟩ := hg t ht
  have hnear := pos_eventuallyEq he ht
  exact ⟨hr.congr_of_eventuallyEq (hnear.filter_mono nhdsWithin_le_nhds) (he ht),
    l,hl.congr' (hnear.filter_mono nhdsWithin_le_nhds).symm⟩

theorem paramRep_congr_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hg : IsCadlagPos g) (he : Set.EqOn f g (Set.Ioi 0))
    {a b : ℝ} (ha : 0 < a) {r : ℝ → ℝ} {u : ℝ → E} (hr : IsParamRep a b g r u) :
    IsParamRep a b f r u := by
  have hgraph : completedGraph a b f = completedGraph a b g := by
    ext ⟨t,z⟩
    constructor <;> intro ⟨ht,θ,hθ,h⟩ <;> refine ⟨ht,θ,hθ,?_⟩
    · rwa [leftLimFrom_congr_pos hg he (ha.trans_le ht.1),he (ha.trans_le ht.1)] at h
    · rwa [leftLimFrom_congr_pos hg he (ha.trans_le ht.1),he (ha.trans_le ht.1)]
  refine ⟨hr.1,hr.2.1,hr.2.2.1.trans hgraph.symm,?_⟩
  intro s hs t ht hst
  have hmem (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : (r s,u s) ∈ completedGraph a b g := by
    rw [← hr.2.2.1]
    exact ⟨s,hs,rfl⟩
  simpa only [graphLE, leftLimFrom_congr_pos hg he (ha.trans_le (hmem s hs).1.1),
    leftLimFrom_congr_pos hg he (ha.trans_le (hmem t ht).1.1)] using hr.2.2.2 s hs t ht hst

theorem cadlagPos_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (d : ℝ → ℝ) (v : E) (hg : ContinuousOn g (Set.Ici 0)) (hd : IsCadlagPos d) :
    IsCadlagPos (fun t => g t+d t • v) := by
  intro t ht
  have hgt := (hg t ht.le).continuousAt (Ici_mem_nhds ht)
  obtain ⟨hr,l,hl⟩ := hd t ht
  exact ⟨hgt.continuousWithinAt.add (hr.smul continuousWithinAt_const),g t+l • v,
    (hgt.tendsto.mono_left nhdsWithin_le_nhds).add (hl.smul_const v)⟩

private theorem routingCount_mono {J : ℕ} (χ : Fin J → Fin J → ℕ → Bool) (k j : Fin J) :
    Monotone (routingCount χ k j) := by
  intro m n hmn
  apply Finset.card_le_card
  intro x hx
  have hh := Finset.mem_filter.1 hx
  exact Finset.mem_filter.2 ⟨Finset.Icc_subset_Icc_right hmn hh.1,hh.2⟩

private theorem nat_eq_of_cast_dist_lt_one {a b : ℕ} (h : dist (a:ℝ) b < 1) : a = b := by
  rw [Real.dist_eq] at h
  have H := abs_lt.1 h
  have hab : ¬ a < b := by
    intro hlt
    have hh : (a:ℝ)+1 ≤ b := by exact_mod_cast (Nat.succ_le_of_lt hlt)
    linarith [H.1]
  have hba : ¬ b < a := by
    intro hlt
    have hh : (b:ℝ)+1 ≤ a := by exact_mod_cast (Nat.succ_le_of_lt hlt)
    linarith [H.2]
  exact le_antisymm (le_of_not_gt hba) (le_of_not_gt hab)

private theorem rightContinuous_nat_transform (s : ℝ → ℕ) (F : ℕ → ℝ) (t : ℝ)
    (hs : ContinuousWithinAt (fun x => (s x:ℝ)) (Set.Ici t) t) :
    ContinuousWithinAt (fun x => F (s x)) (Set.Ici t) t := by
  apply continuousWithinAt_const.congr_of_eventuallyEq (f := fun _ => F (s t))
  · filter_upwards [Metric.tendsto_nhds.1 hs.tendsto 1 zero_lt_one] with x hx
    exact congrArg F (nat_eq_of_cast_dist_lt_one hx)
  · rfl

theorem jointScaled_path {χ : Fin 1 → Fin 1 → ℕ → Bool} {N : NetworkData 1}
    {Z : ℝ → Fin 1 → ℤ} {B : ℝ → Fin 1 → ℝ} (hN : N.IsValid χ)
    (hsol : IsQueueSolution χ N Z B) (n : ℕ) :
    IsCadlagPos (jointScaled N Z B n) ∧
    ∀ a b : ℝ, 0 < a → a < b → ∃ r u, IsParamRep a b (jointScaled N Z B n) r u := by
  let htime (t : ℝ) := (n:ℝ) * max 0 t
  have htime0 (t : ℝ) : 0 ≤ htime t := mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)
  have htimec : Continuous htime := continuous_const.mul (continuous_const.max continuous_id)
  have htimem : Monotone htime := fun _ _ h => mul_le_mul_of_nonneg_left
    (max_le_max_left _ h) (Nat.cast_nonneg _)
  let btime (t : ℝ) := B (htime t) 0
  have hb0 (t : ℝ) : 0 ≤ btime t := by
    change 0 ≤ B (htime t) 0
    rw [(hsol _ (htime0 t) 0).2.2]
    exact ENNReal.toReal_nonneg
  have hb := queue_busyTime_continuous χ N Z B hsol 0
  have hbc : Continuous btime := continuousOn_univ.1
    (hb.2.comp htimec.continuousOn (fun t _ => htime0 t))
  have hbm : Monotone btime := fun s t h => hb.1 (htime0 s) (htime0 t) (htimem h)
  let arrivals (t : ℝ) := (N.A (htime t) 0 : ℝ)
  let services (t : ℝ) := N.S (btime t) 0
  have ham : Monotone arrivals := fun s t h => Nat.cast_le.2
    ((hN.2.1 0).1 (htime0 s) (htime0 t) (htimem h))
  have hsm : Monotone services := fun s t h => (hN.2.1 0).2 (hb0 s) (hb0 t) (hbm h)
  have har (t : ℝ) : ContinuousWithinAt arrivals (Set.Ici t) t :=
    ((hN.2.2.1 0 _ (htime0 t)).1.comp htimec.continuousWithinAt (fun _ hx => htimem hx))
  have hsr (t : ℝ) : ContinuousWithinAt (fun s => (services s:ℝ)) (Set.Ici t) t :=
    ((hN.2.2.1 0 _ (hb0 t)).2.comp hbc.continuousWithinAt (fun _ hx => hbm hx))
  let f (t : ℝ) := (arrivals t+(routingCount χ 0 0 (services t):ℝ)) / Real.sqrt n
  let g (t : ℝ) := (services t:ℝ) / Real.sqrt n
  have hfm : Monotone f := fun _ _ h => div_le_div_of_nonneg_right
    (add_le_add (ham h) (Nat.cast_le.2 (routingCount_mono χ 0 0 (hsm h)))) (Real.sqrt_nonneg _)
  have hgm : Monotone g := fun _ _ h => div_le_div_of_nonneg_right
    (Nat.cast_le.2 (hsm h)) (Real.sqrt_nonneg _)
  have hfr (t : ℝ) : ContinuousWithinAt f (Set.Ici t) t :=
    ((har t).add (rightContinuous_nat_transform services (fun k => (routingCount χ 0 0 k:ℝ)) t (hsr t))).div_const _
  have hgr (t : ℝ) : ContinuousWithinAt g (Set.Ici t) t := (hsr t).div_const _
  let G (t : ℝ) : Fin 4 → Fin 1 → ℝ :=
    ![fun _ => (N.Z0 0:ℝ)/Real.sqrt n,
      fun _ => (btime t-htime t)/Real.sqrt n,
      fun _ => idleTime N B (htime t) 0 / Real.sqrt n,
      fun _ => downScaled N.toInterruptions n t 0]
  let v : Fin 4 → Fin 1 → ℝ := ![1,0,0,0]
  have hic := (queue_idleTime_properties χ N hN Z B hsol 0).2.2.1
  have hdc := (downScaled_monotone_continuous N.toInterruptions 0 n).2
  have hGc : ContinuousOn G (Set.Ici 0) := by
    apply continuousOn_pi.2
    intro i
    apply continuousOn_pi.2
    intro j
    fin_cases i
    · exact continuousOn_const
    · exact ((hbc.sub htimec).div_const _).continuousOn
    · exact (hic.comp htimec.continuousOn (fun t _ => htime0 t)).div_const _
    · exact hdc.continuousOn
  let x (t : ℝ) := G t + (f t-g t) • v
  have hxe : Set.EqOn (jointScaled N Z B n) x (Set.Ioi 0) := by
    intro t ht
    have ht' : 0 < t := ht
    have he : htime t = (n:ℝ)*t := by simp [htime,max_eq_right ht'.le]
    have hz := (hsol _ (htime0 t) 0).2.1
    dsimp [btime,arrivals,services] at *
    have hbz : (Z (htime t) 0 : ℝ) =
        (N.Z0 0:ℝ) + (N.A (htime t) 0:ℝ) +
        (routingCount χ 0 0 (N.S (B (htime t) 0) 0):ℝ) - (N.S (B (htime t) 0) 0:ℝ) := by
      rw [hz]
      push_cast
      simp
    ext i j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rw [jointScaled,if_neg ht'.not_gt,← he]
    fin_cases i <;> simp [x,G,f,g,v,arrivals,services,btime,smul_eq_mul,hbz] <;> ring
  have hscalar : IsCadlagPos (fun t => f t-g t) := fun t _ =>
    ⟨(hfr t).sub (hgr t),_,tendsto_leftLim_sub_monotone f g hfm hgm t⟩
  have hxc : IsCadlagPos x := cadlagPos_affine G (fun t => f t-g t) v hGc hscalar
  refine ⟨cadlagPos_congr_pos hxc hxe,?_⟩
  intro a b ha hab
  obtain ⟨r,u,hu⟩ := difference_graph_has_paramRep f g hfm hgm hab (fun t _ => hfr t) (fun t _ => hgr t)
  have H := affine_paramRep_of_leftLimits ha G (fun t => f t-g t) v hGc
    (fun t _ => tendsto_leftLim_sub_monotone f g hfm hgm t) r u hu
  exact ⟨_,_,paramRep_congr_pos hxc hxe ha H⟩

end ChenWhitt93.JumpDiffusion


open Filter Topology MeasureTheory Matrix

namespace ChenWhitt93.JumpDiffusion

theorem single_station_pathwise_rows (χ : ℕ → Fin 1 → Fin 1 → ℕ → Bool)
    (net : ℕ → NetworkData 1) (lamn mun : ℕ → Fin 1 → ℝ)
    (lam mu clam cmu : Fin 1 → ℝ) (P : Matrix (Fin 1) (Fin 1) ℝ)
    (L : LimitData 1) (Z : ℕ → ℝ → Fin 1 → ℤ) (B : ℕ → ℝ → Fin 1 → ℝ)
    (Zh Yh : ℝ → Fin 1 → ℝ)
    (hH : PathwiseHypRows χ net lamn mun lam mu clam cmu P L)
    (hsol : ∀ n, IsQueueSolution (χ n) (net n) (Z n) (B n))
    (hdef : ∀ t, 0 ≤ t → ((1-P 0 0)*mu 0)*Yh t 0 =
      runningDeficit (fun s => XHat L mu clam cmu P s 0) t)
    (hbal : ∀ t, 0 ≤ t → Zh t = XHat L mu clam cmu P t +
      (1-P.transpose) *ᵥ (mu * Yh t)) :
    M1Tendsto (fun n => jointScaled (net n) (Z n) (B n) n) (jointLimit L Zh Yh) := by
  let c := (1-P 0 0)*mu 0
  let cn (n : ℕ) := (1-P 0 0)*mun n 0
  let g := regularFreeLimit L mu clam cmu P
  let gn := regularFreeRow χ net lamn mun P B
  let d (t : ℝ) := downHat L.up L.down t 0
  let dn (n : ℕ) (t : ℝ) := downScaled (net n).toInterruptions n t 0
  let y (t : ℝ) := Yh t 0
  let yn (n : ℕ) (t : ℝ) := idleTime (net n) (B n) (n*t) 0 / Real.sqrt n
  let G (t : ℝ) : Fin 4 → Fin 1 → ℝ :=
    ![fun _ => g t+c*y t,fun _ => -y t,fun _ => y t,0]
  let v : Fin 4 → Fin 1 → ℝ := ![fun _ => c,-1,0,1]
  let x (t : ℝ) := G t+d t • v
  let xs (n : ℕ) := jointScaled (net n) (Z n) (B n) n
  have hcn : Tendsto cn atTop (𝓝 c) :=
    (single_station_rate_limits lamn mun lam mu clam cmu P hH.2.1).1.const_mul _
  have hg := regular_free_uoc χ net lamn mun lam mu clam cmu P L Z B hH hsol
  have hy := single_station_idle_uoc χ net lamn mun lam mu clam cmu P L Z B Zh Yh hH hsol hdef
  have hdur := scaledDurations_limits χ net lamn mun lam mu clam cmu P L hH
  have hI : ∀ n, (net n).toInterruptions.IsValid := fun n => (hH.1 n).1
  have hup (k : ℕ) : 0 ≤ L.up 0 k :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hdur 0 k).1
      (fun n => div_nonneg ((hI n).1 0 k).1 (Nat.cast_nonneg n))
  have hdown (k : ℕ) : 0 ≤ L.down 0 k :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hdur 0 k).2
      (fun n => div_nonneg ((hI n).1 0 k).2 (Real.sqrt_nonneg _))
  have hsum := hH.2.2.2.2.2.2.1 0
  have hd := downHat_mono_right L.up L.down 0 hup hdown hsum
  have hdn (n : ℕ) := downScaled_monotone_continuous (net n).toInterruptions 0 n
  let D := (Set.range fun m : ℕ => ∑ k ∈ Finset.range (m+1), L.up 0 k)ᶜ
  have hD : Dense D := Set.Countable.dense_compl ℝ (Set.countable_range _)
  have hdd (s : ℝ) (hs : s ∈ D) (hs0 : 0 < s) : Tendsto (fun n => dn n s) atTop (𝓝 (d s)) :=
    downScaled_at_nonjump (fun n => (net n).toInterruptions) L.up L.down hI hdur
      0 hsum s hs0 (fun m hm => hs ⟨m,hm.symm⟩)
  have hG : ContinuousOn G (Set.Ici 0) := by
    apply continuousOn_pi.2
    intro i
    apply continuousOn_pi.2
    intro j
    fin_cases i
    · exact hg.2.add (hy.2.const_mul _)
    · exact hy.2.neg
    · exact hy.2
    · exact continuousOn_const
  have hx : IsCadlagPos x := cadlagPos_affine G d v hG (fun t ht =>
    ⟨hd.2 t ht.le, _, hd.1.tendsto_leftLim t⟩)
  have hL : Set.EqOn (jointLimit L Zh Yh) x (Set.Ioi 0) := by
    intro t ht
    have ht' : 0 < t := ht
    have hz := congr_fun (hbal t ht'.le) 0
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct,Fin.sum_univ_one,Pi.mul_apply,
      Matrix.sub_apply, Matrix.one_apply_eq, Matrix.transpose_apply] at hz
    rw [XHat_eq_regular_add_down] at hz
    ext i j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rw [jointLimit,if_neg ht'.not_gt]
    fin_cases i <;> simp [x,G,v,c,d,g,y,smul_eq_mul,hz] <;> ring
  have hxs (n : ℕ) := jointScaled_path (hH.1 n) (hsol n) n
  refine ⟨fun n => (hxs n).1, cadlagPos_congr_pos hx hL,?_⟩
  intro a b ha hab hca hcb
  have hdAt (t : ℝ) (ht : 0 < t) (hct : ContinuousAt (jointLimit L Zh Yh) t) :
      ContinuousAt d t := by
    have hE : (fun s => jointLimit L Zh Yh s 3 0) =ᶠ[𝓝 t] d := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      have hs' : 0 < s := hs
      simp [jointLimit,if_neg hs'.not_gt,d]
    apply (continuousAt_congr hE).1
    exact (continuous_apply 0).continuousAt.comp
      ((continuous_apply 3).continuousAt.comp hct)
  have hda := hdAt a ha hca
  have hdb := hdAt b (ha.trans hab) hcb
  have hdriver := monotone_matchedParamReps_of_dense hab dn d (fun n => (hdn n).1) hd.1
    (fun n t _ => (hdn n).2.continuousWithinAt)
    (fun t ht => hd.2 t (ha.le.trans ht.1))
    (monotone_convergence_at_continuity (fun n => (hdn n).1) D hD hdd ha hda)
    (monotone_convergence_at_continuity (fun n => (hdn n).1) D hD hdd (ha.trans hab) hdb)
    D hD (fun t ht htab => hdd t ht (ha.trans htab.1))
  have hunif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ t ∈ Set.Icc a b, ‖xs n t-(G t+dn n t • v)‖ < ε := by
    intro ε hε
    obtain ⟨s,hs,hsD⟩ := hD.inter_open_nonempty _ isOpen_Ioi (Set.nonempty_Ioi (a := b))
    have hspos : 0 < s := (ha.trans hab).trans hs
    let K := |d s|+|y b|+2
    have hK : 0 < K := by dsimp [K]; positivity
    let δ := ε/(4*(|c|+1))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδe : δ ≤ ε/4 := by
      dsimp [δ]
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [abs_nonneg c]
    have hδc : |c| * δ ≤ ε/4 := by
      dsimp [δ]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [abs_nonneg c]
    have Hdn := Metric.tendsto_nhds.1 (hdd s hsD hspos) 1 zero_lt_one
    have Hcn := Metric.tendsto_nhds.1 hcn (ε/(4*K)) (by positivity)
    filter_upwards [hg.1 b δ hδ,hy.1 b δ hδ,hy.1 b 1 zero_lt_one,Hdn,Hcn,
      eventually_gt_atTop (0:ℕ)] with n hgn hyn hyn1 hdns hcnn hn
    intro t ht
    have ht0 : 0 ≤ t := ha.le.trans ht.1
    have htb : t ∈ Set.Icc 0 b := ⟨ht0,ht.2⟩
    have hyb : b ∈ Set.Icc (0:ℝ) b := ⟨ha.le.trans hab.le,le_rfl⟩
    have hdn0 : 0 ≤ dn n t := div_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)
    have hyn0 : 0 ≤ yn n t := by
      have Hi := queue_idleTime_properties (χ n) (net n) (hH.1 n) (Z n) (B n) (hsol n) 0
      have ht' := mul_nonneg (Nat.cast_nonneg n) ht0
      have hm := Hi.2.1 (Set.self_mem_Ici (a := (0:ℝ))) ht' ht'
      change idleTime (net n) (B n) 0 0 ≤ idleTime (net n) (B n) (n*t) 0 at hm
      have hzero : idleTime (net n) (B n) 0 0 = 0 := Hi.1
      rw [hzero] at hm
      exact div_nonneg hm (Real.sqrt_nonneg _)
    have hyM : yn n t ≤ yn n b := by
      have H := (queue_idleTime_properties (χ n) (net n) (hH.1 n) (Z n) (B n) (hsol n) 0).2.1
      exact div_le_div_of_nonneg_right
        (H (mul_nonneg (Nat.cast_nonneg n) ht0) (mul_nonneg (Nat.cast_nonneg n) hyb.1)
          (mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg _))) (Real.sqrt_nonneg _)
    have hdM : dn n t ≤ dn n s := (hdn n).1 (ht.2.trans hs.le)
    rw [Real.dist_eq] at hdns hcnn
    have hxy1 := hyn1 b hyb
    rw [Real.norm_eq_abs] at hxy1
    have hbound : |dn n t+yn n t| ≤ K := by
      rw [abs_of_nonneg (add_nonneg hdn0 hyn0)]
      dsimp [K]
      linarith [(abs_lt.1 hxy1).2,(abs_lt.1 hdns).2,le_abs_self (d s),le_abs_self (y b)]
    have hcoeff : |(cn n-c)*(dn n t+yn n t)| < ε/4 := by
      rw [abs_mul]
      have hmul := (lt_div_iff₀ (show 0 < 4*K by positivity)).1 hcnn
      have hump := mul_le_mul_of_nonneg_left hbound (abs_nonneg (cn n-c))
      linarith
    have herror : |gn n t-g t + c*(yn n t-y t)+(cn n-c)*(dn n t+yn n t)| < ε := by
      have hgt := hgn t htb
      have hyt := hyn t htb
      rw [Real.norm_eq_abs] at hgt hyt
      have hc' : |c*(yn n t-y t)| ≤ ε/4 := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hyt.le (abs_nonneg c)).trans hδc
      have htriangle := (abs_add_le
        (gn n t-g t+c*(yn n t-y t)) ((cn n-c)*(dn n t+yn n t))).trans
        (add_le_add_left (abs_add_le _ _) _)
      linarith
    have hez := queue_fin_one_balance (χ n) (net n) (Z n) (B n) (hsol n) (lamn n) (mun n) P
      ((n:ℝ)*t) (mul_nonneg (Nat.cast_nonneg _) ht0)
    have hzx : (Z n ((n:ℝ)*t) 0:ℝ)/Real.sqrt n = gn n t+cn n*(dn n t+yn n t) := by
      rw [hez,add_div,mul_div_assoc,scaled_free_eq_regular_add_down χ net lamn mun P B n hn t]
      change gn n t+cn n*dn n t+cn n*yn n t = _
      ring
    have hbx : (B n ((n:ℝ)*t) 0-(n:ℝ)*t)/Real.sqrt n = -dn n t-yn n t := by
      unfold dn yn downScaled idleTime Interruptions.upTime
      rw [← neg_div,← sub_div]
      ring
    refine (pi_norm_lt_iff (x := xs n t-(G t+dn n t • v)) hε).2 (fun i => ?_)
    refine (pi_norm_lt_iff (x := (xs n t-(G t+dn n t • v)) i) hε).2 (fun j => ?_)
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    dsimp [xs]
    rw [jointScaled,if_neg (not_lt.2 ht0)]
    have hyt := hyn t htb
    rw [Real.norm_eq_abs] at hyt
    fin_cases i
    · change |(Z n ((n:ℝ)*t) 0:ℝ)/Real.sqrt n-(g t+c*y t+dn n t * c)| < ε
      rw [hzx]
      convert herror using 2 <;> ring
    · change |(B n ((n:ℝ)*t) 0-(n:ℝ)*t)/Real.sqrt n-(-y t+dn n t * -1)| < ε
      rw [hbx,show -dn n t-yn n t-(-y t+dn n t * -1) = -(yn n t-y t) by ring,abs_neg]
      linarith
    · change |yn n t-(y t+dn n t*0)| < ε
      simp only [mul_zero,add_zero]
      linarith
    · change |dn n t-(0+dn n t*1)| < ε
      simpa using hε
  have hm := affine_M1TendstoOn_of_uoc_error ha hab xs G v dn d hG hd.1
    (fun n => (hdn n).1) (fun n => (hdn n).2) (fun n => (hxs n).1)
    (fun n => (hxs n).2 a b ha hab) hunif hdriver
  intro ε hε
  filter_upwards [hm ε hε] with n hn
  obtain ⟨rₙ,uₙ,r,u,hrn,hr,hu⟩ := hn
  exact ⟨rₙ,uₙ,r,u,hrn,paramRep_congr_pos hx hL ha hr,hu⟩

/-- The pathwise core of Chen and Whitt's Theorem 4.1 for one station. -/
theorem theorem_4_1_pathwise_J1 (χ : Fin 1 → Fin 1 → ℕ → Bool) (net : ℕ → NetworkData 1)
    (lamn mun : ℕ → Fin 1 → ℝ) (lam mu clam cmu : Fin 1 → ℝ) (P : Matrix (Fin 1) (Fin 1) ℝ)
    (L : LimitData 1) (Z : ℕ → ℝ → Fin 1 → ℤ) (B : ℕ → ℝ → Fin 1 → ℝ)
    (Zh Yh : ℝ → Fin 1 → ℝ)
    (hH : PathwiseHyp χ net lamn mun lam mu clam cmu P L)
    (hsol : ∀ n, IsQueueSolution χ (net n) (Z n) (B n))
    (hrefl : IsReflection P.transpose (XHat L mu clam cmu P) (fun t => mu * Yh t) Zh) :
    M1Tendsto (fun n => jointScaled (net n) (Z n) (B n) n) (jointLimit L Zh Yh) :=
  single_station_pathwise_rows (fun _ => χ) net lamn mun lam mu clam cmu P L Z B Zh Yh hH hsol
    (fun t ht => by
      have hp := transient_fin_one_lt_one P hH.2.1.2.2.2.2.2
      simpa only [Pi.mul_apply,mul_assoc] using reflection_fin_one_regulator P _ _ Zh hp hrefl t ht)
    (fun t ht => (hrefl.1 t ht).1)

end ChenWhitt93.JumpDiffusion


open Filter Topology MeasureTheory Matrix

namespace ChenWhitt93.JumpDiffusion

private def NonnegativeDurations (p : PrimTuple 1) : Prop :=
  ∀ k : ℕ, 0 ≤ (p.2.2.2.2 0 k).1 ∧ 0 ≤ (p.2.2.2.2 0 k).2

private theorem measurable_nonnegativeDurations : MeasurableSet {p | NonnegativeDurations p} := by
  apply measurableSet_setOf.2
  apply Measurable.forall
  intro k
  have hf : Measurable (fun p : PrimTuple 1 => p.2.2.2.2 0 k) :=
    (measurable_pi_apply k).comp ((measurable_pi_apply 0).comp measurable_snd.snd.snd.snd)
  exact measurableSet_setOf.1 ((measurableSet_le measurable_const hf.fst).inter
    (measurableSet_le measurable_const hf.snd))

private theorem primConv_nonnegativeDurations (w : ℕ → PrimTuple 1) (w' : PrimTuple 1)
    (h : PrimConv w w') (hn : ∀ᶠ n in atTop, NonnegativeDurations (w n)) :
    NonnegativeDurations w' := by
  intro k
  have ht := (continuous_apply k).continuousAt.tendsto.comp
    ((continuous_apply 0).continuousAt.tendsto.comp h.2.2.2.2)
  exact ⟨ge_of_tendsto (continuous_fst.continuousAt.tendsto.comp ht) (hn.mono fun _ hn => (hn k).1),
    ge_of_tendsto (continuous_snd.continuousAt.tendsto.comp ht) (hn.mono fun _ hn => (hn k).2)⟩

set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 3000000 in
theorem theorem_4_1_J1 {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (Pr : Measure Ω) [IsProbabilityMeasure Pr] (Pr' : Measure Ω') [IsProbabilityMeasure Pr']
    (χ : Ω → Fin 1 → Fin 1 → ℕ → Bool) (net : ℕ → Ω → NetworkData 1)
    (Z : ℕ → Ω → ℝ → Fin 1 → ℤ) (B : ℕ → Ω → ℝ → Fin 1 → ℝ)
    (lamn mun : ℕ → Fin 1 → ℝ) (lam mu clam cmu : Fin 1 → ℝ) (P : Matrix (Fin 1) (Fin 1) ℝ)
    (L : Ω' → LimitData 1) (Zh Yh : Ω' → ℝ → Fin 1 → ℝ)
    (hrand : IsRandomNetwork χ net)
    (hvalid : ∀ n, ∀ᵐ ω ∂Pr, (net n ω).IsValid (χ ω))
    (hsol : ∀ n, ∀ᵐ ω ∂Pr, IsQueueSolution (χ ω) (net n ω) (Z n ω) (B n ω))
    (hZBmeas : ∀ n t, 0 ≤ t → ∀ j, Measurable (fun ω => Z n ω t j) ∧ Measurable (fun ω => B n ω t j))
    (hpar : ParamHyp lamn mun lam mu clam cmu P)
    (hLmeas : Measurable (fun ω' => (L ω').toPrim))
    (hjoint : CouplingConverges PrimConv Pr
      (fun n ω => scaledPrimitives (χ ω) (net n ω) (lamn n) (mun n) P n) Pr'
      (fun ω' => (L ω').toPrim))
    (hreg : ∀ᵐ ω' ∂Pr', LimitRegular (L ω'))
    (_hZYmeas : ∀ t, 0 ≤ t → ∀ j, Measurable (fun ω' => Zh ω' t j) ∧ Measurable (fun ω' => Yh ω' t j))
    (hrefl : ∀ᵐ ω' ∂Pr',
      IsReflection P.transpose (XHat (L ω') mu clam cmu P) (fun t => mu * Yh ω' t) (Zh ω')) :
    CouplingConverges M1Tendsto Pr (fun n ω => jointScaled (net n ω) (Z n ω) (B n ω) n) Pr'
      (fun ω' => jointLimit (L ω') (Zh ω') (Yh ω')) := by
  classical
  obtain ⟨pre,hpre,haePre⟩ := PreCode.pack Pr χ net Z B hrand hvalid hsol
    (fun n t ht j => (hZBmeas n t ht j).2)
  let α (n : ℕ) (p : PreCode) := scaledPrimitives p.chi p.net (lamn n) (mun n) P n
  have hα (n : ℕ) : Measurable (α n) := PreCode.measurable_primitives _ _ _ _
  let raw (n : ℕ) (ω : Ω) := scaledPrimitives (χ ω) (net n ω) (lamn n) (mun n) P n
  have hrawEq (n : ℕ) : (fun ω => α n (pre n ω)) =ᵐ[Pr] raw n :=
    (haePre n).mono fun _ h => h.2.primitives _ _ _ _
  obtain ⟨Ω₀,mΩ₀,Q,V,V',hQ,hVm,hV'm,hLaw,hLim,hconv⟩ := hjoint
  obtain ⟨N,hN⟩ := eventually_atTop.1 hLaw
  have hLaw' (n : ℕ) (hn : N ≤ n) : Q.map (V n) = Pr.map (fun ω => α n (pre n ω)) :=
    (hN n hn).trans (Measure.map_congr (hrawEq n)).symm
  have hD (n : ℕ) (hn : N ≤ n) : ∀ᵐ w ∂Q, NonnegativeDurations (V n w) := by
    have ha : ∀ᵐ ω ∂Pr, NonnegativeDurations (α n (pre n ω)) := (haePre n).mono (by
      intro ω hp k
      exact ⟨div_nonneg (hp.1.1 k).1 (Nat.cast_nonneg n),div_nonneg (hp.1.1 k).2 (Real.sqrt_nonneg _)⟩)
    have hm' : Measurable (fun ω => α n (pre n ω)) := (hα n).comp (hpre n)
    have hm := (ae_map_iff hm'.aemeasurable measurable_nonnegativeDurations).2 ha
    rw [← hLaw' n hn] at hm
    exact (ae_map_iff (hVm n).aemeasurable measurable_nonnegativeDurations).1 hm
  have hDall : ∀ᵐ w ∂Q, ∀ n, N ≤ n → NonnegativeDurations (V n w) := by
    rw [ae_all_iff]
    intro n
    by_cases hn : N ≤ n
    · simpa [hn] using hD n hn
    · simp [hn]
  have hDlim : ∀ᵐ ω ∂Pr', ∀ k, 0 ≤ (L ω).up 0 k ∧ 0 ≤ (L ω).down 0 k := by
    have hh : ∀ᵐ w ∂Q, NonnegativeDurations (V' w) := by
      filter_upwards [hconv,hDall] with w hw hd
      exact primConv_nonnegativeDurations (fun n => V n w) (V' w) hw
        ((eventually_ge_atTop N).mono hd)
    have hm := (ae_map_iff hV'm.aemeasurable measurable_nonnegativeDurations).2 hh
    rw [hLim] at hm
    exact (ae_map_iff hLmeas.aemeasurable measurable_nonnegativeDurations).1 hm
  obtain ⟨lim,hlim,haeLim⟩ := LimCode.pack Pr' L hLmeas hreg hDlim
  have hlimEq : (fun ω => (lim ω).data.toPrim) =ᵐ[Pr'] (fun ω => (L ω).toPrim) :=
    haeLim.mono fun _ h => h.2
  obtain ⟨ω₀,hω₀⟩ := (haePre 0).exists
  let p₀ := pre 0 ω₀
  let l₀ : LimCode := (0,0,0,0,fun _ => (0,0))
  let G := PreCode × LimCode
  letI : StandardBorelSpace G := inferInstanceAs (StandardBorelSpace (PreCode × LimCode))
  let Xpre (n : ℕ) (ω : Ω) : RationalPrim × G :=
    (rationalPrim (α n (pre n ω)),pre n ω,l₀)
  let Xlim (ω : Ω') : RationalPrim × G :=
    (rationalPrim (lim ω).data.toPrim,p₀,lim ω)
  have hXpre (n : ℕ) : Measurable (Xpre n) :=
    (measurable_rationalPrim.comp ((hα n).comp (hpre n))).prodMk ((hpre n).prodMk measurable_const)
  have hXlim : Measurable Xlim :=
    (measurable_rationalPrim.comp (LimCode.measurable_prim.comp hlim)).prodMk (measurable_const.prodMk hlim)
  let ρ : ℕ → Measure (RationalPrim × G)
    | 0 => Pr'.map Xlim
    | n+1 => Pr.map (Xpre n)
  have hρ (n : ℕ) : IsFiniteMeasure (ρ n) := by
    cases n <;> apply Measure.isFiniteMeasure_map
  let U : ℕ → Ω₀ → RationalPrim
    | 0 => fun w => rationalPrim (V' w)
    | n+1 => fun w => rationalPrim (V n w)
  have hU (n : ℕ) : Measurable (U n) := by
    cases n with
    | zero => exact measurable_rationalPrim.comp hV'm
    | succ n => exact measurable_rationalPrim.comp (hVm n)
  have hpLaw (n : ℕ) (hn : N ≤ n) : (ρ (n+1)).fst = Q.map (U (n+1)) := by
    change (Pr.map (Xpre n)).map Prod.fst = Q.map (fun w => rationalPrim (V n w))
    rw [Measure.map_map measurable_fst (hXpre n)]
    change Pr.map (fun ω => rationalPrim (α n (pre n ω))) = _
    have hh : Measurable (fun ω => α n (pre n ω)) := (hα n).comp (hpre n)
    calc
      _ = (Pr.map (fun ω => α n (pre n ω))).map rationalPrim :=
        (Measure.map_map measurable_rationalPrim hh).symm
      _ = (Q.map (V n)).map rationalPrim := by rw [hLaw' n hn]
      _ = _ := Measure.map_map measurable_rationalPrim (hVm n)
  have hlLaw : (ρ 0).fst = Q.map (U 0) := by
    change (Pr'.map Xlim).map Prod.fst = Q.map (fun w => rationalPrim (V' w))
    rw [Measure.map_map measurable_fst hXlim]
    change Pr'.map (fun ω => rationalPrim (lim ω).data.toPrim) = _
    have hh : Measurable (fun ω => (lim ω).data.toPrim) := LimCode.measurable_prim.comp hlim
    calc
      _ = (Pr'.map (fun ω => (lim ω).data.toPrim)).map rationalPrim :=
        (Measure.map_map measurable_rationalPrim hh).symm
      _ = (Q.map V').map rationalPrim := by rw [Measure.map_congr hlimEq,← hLim]
      _ = _ := Measure.map_map measurable_rationalPrim hV'm
  obtain ⟨Q₁,W,hQ₁,hW,hQfst,hglue⟩ := couple_with_countable_code RationalPrim G Ω₀ mΩ₀ Q hQ U hU ρ hρ
  let Ω₁ := Ω₀ × (ℕ → unitInterval)
  let C (n : ℕ) (w : Ω₁) : RationalPrim × G := (U n w.1,W n w)
  have hC (n : ℕ) : Measurable (C n) := ((hU n).comp measurable_fst).prodMk (hW n)
  have hPreLaw (n : ℕ) (hn : N ≤ n) : Q₁.map (C (n+1)) = Pr.map (Xpre n) :=
    hglue (n+1) (hpLaw n hn)
  have hLimLaw : Q₁.map (C 0) = Pr'.map Xlim := hglue 0 hlLaw
  let PreGood (n : ℕ) (r : RationalPrim × G) : Prop :=
    r.2.1.Good ∧ rationalPrim (α n r.2.1) = r.1
  let LimGood (r : RationalPrim × G) : Prop :=
    r.2.2.Good ∧ rationalPrim r.2.2.data.toPrim = r.1
  have hLm : MeasurableSet {r | LimGood r} :=
    (measurable_snd.snd LimCode.measurable_good).inter
      (measurableSet_eq_fun
        (measurable_rationalPrim.comp (LimCode.measurable_prim.comp measurable_snd.snd))
        measurable_fst)
  have hPm (n : ℕ) : MeasurableSet {r | PreGood n r} :=
    (measurable_snd.fst PreCode.measurable_good).inter
      (measurableSet_eq_fun
        (measurable_rationalPrim.comp ((hα n).comp measurable_snd.fst)) measurable_fst)
  have hGlim : ∀ᵐ w ∂Q₁, LimGood (C 0 w) := by
    have hh : ∀ᵐ ω ∂Pr', LimGood (Xlim ω) := haeLim.mono (fun _ h => ⟨h.1,rfl⟩)
    have hh' := (ae_map_iff hXlim.aemeasurable hLm).2 hh
    rw [← hLimLaw] at hh'
    exact (ae_map_iff (hC 0).aemeasurable hLm).1 hh'
  have hGpre (n : ℕ) (hn : N ≤ n) : ∀ᵐ w ∂Q₁, PreGood n (C (n+1) w) := by
    have hh : ∀ᵐ ω ∂Pr, PreGood n (Xpre n ω) := (haePre n).mono (fun _ h => ⟨h.1,rfl⟩)
    have hh' := (ae_map_iff (hXpre n).aemeasurable (hPm n)).2 hh
    rw [← hPreLaw n hn] at hh'
    exact (ae_map_iff (hC (n+1)).aemeasurable (hPm n)).1 hh'
  have hGpreAll : ∀ᵐ w ∂Q₁, ∀ n, N ≤ n → PreGood n (C (n+1) w) := by
    rw [ae_all_iff]
    intro n
    by_cases hn : N ≤ n
    · simpa [hn] using hGpre n hn
    · simp [hn]
  have hConv₁ : ∀ᵐ w ∂Q₁, PrimConv (fun n => V n w.1) (V' w.1) := by
    rw [← hQfst] at hconv
    exact ae_of_ae_map (by fun_prop) hconv
  let pre₁ (n : ℕ) (w : Ω₁) : PreCode := if N ≤ n then (W (n+1) w).1 else p₀
  let lim₁ (w : Ω₁) : LimCode := (W 0 w).2
  have hmPre (n : ℕ) : Measurable (pre₁ n) := by
    by_cases hn : N ≤ n
    · simpa [pre₁,hn] using (hW (n+1)).fst
    · simp [pre₁,hn]
  have hmlim : Measurable lim₁ := (hW 0).snd
  let Y (n : ℕ) (w : Ω₁) := jointScaled (pre₁ n w).net (pre₁ n w).Z (pre₁ n w).B n
  let Y' (w : Ω₁) := jointLimit (lim₁ w).data ((lim₁ w).Z mu clam cmu P) ((lim₁ w).Y mu clam cmu P)
  have hμ := hpar.2.2.2.1 0
  have hp := transient_fin_one_lt_one P hpar.2.2.2.2.2
  have hc := mul_pos (sub_pos.2 hp) hμ
  refine ⟨Ω₁,inferInstance,Q₁,Y,Y',hQ₁,fun n => (PreCode.measurable_joint n).comp (hmPre n),
    (LimCode.measurable_joint mu clam cmu P).comp hmlim, ?_,?_,?_⟩
  · filter_upwards [eventually_ge_atTop N] with n hn
    let F (r : RationalPrim × G) := jointScaled r.2.1.net r.2.1.Z r.2.1.B n
    have hm : Measurable F := (PreCode.measurable_joint n).comp measurable_snd.fst
    have hh := congrArg (fun m : Measure (RationalPrim × G) => m.map F) (hPreLaw n hn)
    simp only [Measure.map_map hm (hC (n+1)),Measure.map_map hm (hXpre n)] at hh
    calc
      Q₁.map (Y n) = Q₁.map (F ∘ C (n+1)) := by simp [Y,pre₁,hn,F,C,Function.comp_def]
      _ = Pr.map (F ∘ Xpre n) := hh
      _ = _ := Measure.map_congr ((haePre n).mono (fun _ h => h.2.joint n))
  · let F (r : RationalPrim × G) := jointLimit r.2.2.data (r.2.2.Z mu clam cmu P)
      (r.2.2.Y mu clam cmu P)
    have hm : Measurable F := (LimCode.measurable_joint mu clam cmu P).comp measurable_snd.snd
    have hh := congrArg (fun m : Measure (RationalPrim × G) => m.map F) hLimLaw
    simp only [Measure.map_map hm (hC 0),Measure.map_map hm hXlim] at hh
    calc
      Q₁.map Y' = Q₁.map (F ∘ C 0) := rfl
      _ = Pr'.map (F ∘ Xlim) := hh
      _ = _ := by
        apply Measure.map_congr
        filter_upwards [haeLim,hrefl] with ω h hr
        exact LimCode.joint_agrees h.1 h.2 mu clam cmu P hμ hp _ _ hr
  · filter_upwards [hConv₁,hGlim,hGpreAll] with w hw hl hg
    have hPg (n : ℕ) : (pre₁ n w).Good := by
      by_cases hn : N ≤ n
      · simpa [pre₁,hn,C,PreGood] using (hg n hn).1
      · simpa [pre₁,hn,p₀] using hω₀.1
    have hLg : (lim₁ w).Good := hl.1
    have hLg' := LimCode.regular_of_good hLg
    have hprim : PrimConv (fun n => α n (pre₁ n w)) (lim₁ w).data.toPrim := by
      apply primConv_of_rational_agreement _ (fun n => V n w.1) _ (V' w.1)
        (fun n => scaledPrimitives_rightRegular _ _ _ _ _ _ (PreCode.valid_of_good (hPg n))) hLg'.rightRegular hw
      · filter_upwards [eventually_ge_atTop N] with n hn
        simpa [pre₁,hn,PreGood,C,U] using (hg n hn).2
      · exact hl.2
    have hH : PathwiseHypRows (fun n => (pre₁ n w).chi) (fun n => (pre₁ n w).net)
        lamn mun lam mu clam cmu P (lim₁ w).data :=
      ⟨fun n => PreCode.valid_of_good (hPg n),hpar,hprim,hLg'⟩
    exact single_station_pathwise_rows _ _ lamn mun lam mu clam cmu P _ _ _ _ _ hH
      (fun n => PreCode.solution_of_good (hPg n)) (fun t ht => by
        change ((1-P 0 0)*mu 0)*((lim₁ w).deficit mu clam cmu P t / ((1-P 0 0)*mu 0)) = _
        rw [mul_div_cancel₀ _ hc.ne',LimCode.deficit_eq hLg mu clam cmu P hμ t ht])
      (fun _ _ => rfl)

end ChenWhitt93.JumpDiffusion

open ChenWhitt93.JumpDiffusion


open Filter Topology MeasureTheory Matrix

/-- Theorem 4.1 (p. 350), the case of a single station (`J = 1`): if (4.11) and the assumptions of Section 4(A) hold, then
`(Ẑⁿ, B̂ⁿ, Ŷⁿ, D̂ⁿ) ⇒ (Ẑ, B̂, Ŷ, D̂)` in `D((0, ∞), ℝ⁴, M₁)`, where `Ẑ = φ(X̂)`,
`Ŷ = diag(μ⁻¹)ψ(X̂)` for the reflection map `(ψ, φ)` with `Q = Pᵗ`, `X̂` is (4.14)–(4.16),
`B̂ = −D̂ − Ŷ` (4.17) and `D̂` is (4.9). Weak convergence is written in coupling form, for the
hypotheses (4.1)–(4.5) (jointly) and for the conclusion. -/
theorem solution {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (Pr : Measure Ω) [IsProbabilityMeasure Pr] (Pr' : Measure Ω') [IsProbabilityMeasure Pr']
    (χ : Ω → Fin 1 → Fin 1 → ℕ → Bool) (net : ℕ → Ω → NetworkData 1)
    (Z : ℕ → Ω → ℝ → Fin 1 → ℤ) (B : ℕ → Ω → ℝ → Fin 1 → ℝ)
    (lamn mun : ℕ → Fin 1 → ℝ) (lam mu clam cmu : Fin 1 → ℝ) (P : Matrix (Fin 1) (Fin 1) ℝ)
    (L : Ω' → LimitData 1) (Zh Yh : Ω' → ℝ → Fin 1 → ℝ)
    -- Section 3: each network's primitive data are random and satisfy the model's assumptions,
    -- and `(Zⁿ, Bⁿ)` solves (3.2)–(3.3)
    (hrand : IsRandomNetwork χ net)
    (hvalid : ∀ n, ∀ᵐ ω ∂Pr, (net n ω).IsValid (χ ω))
    (hsol : ∀ n, ∀ᵐ ω ∂Pr, IsQueueSolution (χ ω) (net n ω) (Z n ω) (B n ω))
    (hZBmeas : ∀ n t, 0 ≤ t → ∀ j, Measurable (fun ω => Z n ω t j) ∧ Measurable (fun ω => B n ω t j))
    -- Section 4(A): (4.6)–(4.8)
    (hpar : ParamHyp lamn mun lam mu clam cmu P)
    -- Section 4(A): (4.1)–(4.5) jointly, with limits of the stated regularity, and (4.11)
    (hLmeas : Measurable (fun ω' => (L ω').toPrim))
    (hjoint : CouplingConverges PrimConv Pr
      (fun n ω => scaledPrimitives (χ ω) (net n ω) (lamn n) (mun n) P n) Pr'
      (fun ω' => (L ω').toPrim))
    (hreg : ∀ᵐ ω' ∂Pr', LimitRegular (L ω'))
    -- the limit: `(diag(μ)Ŷ, Ẑ) = (ψ(X̂), φ(X̂))`
    (hZYmeas : ∀ t, 0 ≤ t → ∀ j, Measurable (fun ω' => Zh ω' t j) ∧ Measurable (fun ω' => Yh ω' t j))
    (hrefl : ∀ᵐ ω' ∂Pr',
      IsReflection P.transpose (XHat (L ω') mu clam cmu P) (fun t => mu * Yh ω' t) (Zh ω')) :
    CouplingConverges M1Tendsto Pr (fun n ω => jointScaled (net n ω) (Z n ω) (B n ω) n) Pr'
      (fun ω' => jointLimit (L ω') (Zh ω') (Yh ω')) := by
  exact theorem_4_1_J1 Pr Pr' χ net Z B lamn mun lam mu clam cmu P L Zh Yh hrand hvalid hsol hZBmeas hpar hLmeas hjoint hreg hZYmeas hrefl

