-- Prove2me | solution 1 for EthierKurtz.diffusion_stopped_modulus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:43:15.762405+00:00
-- url     : https://prove2.me/submissions/6374a9b0-bec8-4fc8-b6ee-c0812e97d72b

import Theorems.hex_f0.hex_b9.Thm_EthierKurtz_localized_martingale_modulus
import Theorems.hex_29.hex_4e.Thm_EthierKurtz_path_integral_measurable
import Theorems.hex_93.hex_21.Thm_EthierKurtz_diffusionExit_isStoppingTime
import Definitions.hex_8a.hex_3e.Def_EthierKurtz_diffusionDiscrepancy
import Definitions.hex_3a.hex_84.Def_EthierKurtz_diffusionMatrixOperator

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K1aux

section gen
variable {E : Type*} [NormedAddCommGroup E]

lemma cadlag_bdd {y : ℝ≥0 → E}
    (hr : ∀ t, ContinuousWithinAt y (Set.Ici t) t)
    (hl : ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto y (𝓝[<] t) (𝓝 a)) (T : ℝ≥0) :
    BddAbove ((fun u => ‖y u‖) '' Set.Iic T) := by
  have hloc : ∀ t : ℝ≥0, ∃ U ∈ 𝓝 t, ∃ C : ℝ, ∀ u ∈ U, ‖y u‖ ≤ C := by
    intro t
    have hR : ∀ᶠ u in 𝓝[Set.Ici t] t, ‖y u‖ < ‖y t‖ + 1 :=
      (continuous_norm.continuousAt.comp_continuousWithinAt (hr t)).eventually
        (Iio_mem_nhds (by simp))
    obtain ⟨a, ha⟩ : ∃ a : E, ∀ᶠ u in 𝓝[<] t, ‖y u‖ < ‖a‖ + 1 := by
      rcases eq_zero_or_pos t with h0 | h0
      · refine ⟨0, Filter.mem_of_superset self_mem_nhdsWithin (fun u hu => ?_)⟩
        rw [h0] at hu; simp at hu
      · obtain ⟨a, ha⟩ := hl t h0
        exact ⟨a, (ha.norm).eventually (Iio_mem_nhds (lt_add_one _))⟩
    refine ⟨{u | ‖y u‖ < max (‖y t‖ + 1) (‖a‖ + 1)}, ?_, max (‖y t‖ + 1) (‖a‖ + 1),
      fun u hu => le_of_lt hu⟩
    have hR' : {u | ‖y u‖ < max (‖y t‖ + 1) (‖a‖ + 1)} ∈ 𝓝[Set.Ici t] t :=
      Filter.mem_of_superset hR (fun u (hu : ‖y u‖ < _) =>
        show ‖y u‖ < _ from lt_of_lt_of_le hu (le_max_left _ _))
    have hL' : {u | ‖y u‖ < max (‖y t‖ + 1) (‖a‖ + 1)} ∈ 𝓝[<] t :=
      Filter.mem_of_superset ha (fun u (hu : ‖y u‖ < _) =>
        show ‖y u‖ < _ from lt_of_lt_of_le hu (le_max_right _ _))
    rw [← nhdsLT_sup_nhdsGE]
    exact Filter.mem_sup.2 ⟨hL', hR'⟩
  choose U hU C hC using hloc
  obtain ⟨F, -, hF⟩ := (show IsCompact (Set.Iic T) by
    rw [← Set.Icc_bot]; exact isCompact_Icc).elim_nhds_subcover U (fun t _ => hU t)
  refine ⟨∑ t ∈ F, |C t|, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨t, htF, hut⟩ := Set.mem_iUnion₂.1 (hF hu)
  calc ‖y u‖ ≤ C t := hC t u hut
    _ ≤ |C t| := le_abs_self _
    _ ≤ ∑ t ∈ F, |C t| := Finset.single_le_sum (fun i _ => abs_nonneg (C i)) htF

variable [MeasurableSpace E] [BorelSpace E]

lemma measurable_of_rightCont {y : ℝ≥0 → E} (hy : ∀ u, ContinuousWithinAt y (Set.Ici u) u) :
    Measurable y := by
  set g : ℕ → ℝ≥0 → ℝ≥0 := fun m u => (⌈(u : ℝ) * 2 ^ m⌉₊ : ℝ≥0) / 2 ^ m with hg
  have hgm : ∀ m, Measurable (fun u => y (g m u)) := by
    intro m
    have h1 : Measurable (fun u : ℝ≥0 => ⌈(u : ℝ) * 2 ^ m⌉₊) :=
      (measurable_coe_nnreal_real.mul_const _).nat_ceil
    exact (measurable_from_nat (f := fun j : ℕ => y ((j : ℝ≥0) / 2 ^ m))).comp h1
  refine measurable_of_tendsto_metrizable hgm (tendsto_pi_nhds.2 fun u => ?_)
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
  have hconv : Tendsto (fun m => g m u) atTop (𝓝[Set.Ici u] u) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hge⟩
    rw [← NNReal.tendsto_coe]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun m => NNReal.coe_le_coe.2 (hge m)) hle
    have : Tendsto (fun m : ℕ => (u : ℝ) + 1 / 2 ^ m) atTop (𝓝 (u + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
    simpa using this
  exact (hy u).tendsto.comp hconv

/-- a continuous function along a càdlàg path is interval integrable -/
lemma intervalIntegrable_path [ProperSpace E] {y : ℝ≥0 → E} (hr : ∀ t, ContinuousWithinAt y (Set.Ici t) t)
    (hl : ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto y (𝓝[<] t) (𝓝 a)) {g : E → ℝ} (hg : Continuous g)
    (a b : ℝ) : IntervalIntegrable (fun v : ℝ => g (y v.toNNReal)) volume a b := by
  obtain ⟨R, hR⟩ := cadlag_bdd hr hl (max a b).toNNReal
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    hg.continuousOn
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne ?_ ?_
  · exact (hg.measurable.comp ((measurable_of_rightCont hr).comp
      measurable_real_toNNReal)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun v hv => ?_)
    refine hC _ (mem_closedBall_zero_iff.2 (hR ⟨v.toNNReal, ?_, rfl⟩))
    simp only [Set.mem_Iic]
    refine Real.toNNReal_le_toNNReal ?_
    exact hv.2.trans (max_le (le_max_left _ _) (le_max_right _ _))

end gen


section incr
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]

lemma integral_incr {y : ℝ≥0 → E} (hr : ∀ t, ContinuousWithinAt y (Set.Ici t) t)
    (hl : ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto y (𝓝[<] t) (𝓝 a)) {g : E → ℝ} (hg : Continuous g)
    (u u' : ℝ≥0) :
    (∫ v in (0 : ℝ)..u', g (y v.toNNReal)) - ∫ v in (0 : ℝ)..u, g (y v.toNNReal) =
      ∫ v in (u : ℝ)..u', g (y v.toNNReal) :=
  intervalIntegral.integral_interval_sub_left (intervalIntegrable_path hr hl hg _ _)
    (intervalIntegrable_path hr hl hg _ _)

lemma ae_lt_of_le (u' : ℝ) : ∀ᵐ x : ℝ, x ≠ u' := by
  have : ({u'}ᶜ : Set ℝ) ∈ ae volume := compl_mem_ae_iff.2 (measure_singleton u')
  exact Filter.mem_of_superset this fun x hx => hx

lemma integral_incr_le {y : ℝ≥0 → E} (hr : ∀ t, ContinuousWithinAt y (Set.Ici t) t)
    (hl : ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto y (𝓝[<] t) (𝓝 a)) {g : E → ℝ} (hg : Continuous g)
    {r C : ℝ} (hC : ∀ x : E, ‖x‖ < r → |g x| ≤ C) {θ : WithTop ℝ≥0}
    (hyθ : ∀ v : ℝ≥0, (v : WithTop ℝ≥0) < θ → ‖y v‖ < r) {u u' : ℝ≥0} (huu' : u ≤ u')
    (hu' : (u' : WithTop ℝ≥0) ≤ θ) :
    |(∫ v in (0 : ℝ)..u', g (y v.toNNReal)) - ∫ v in (0 : ℝ)..u, g (y v.toNNReal)| ≤
      C * ((u' : ℝ) - u) := by
  rw [integral_incr hr hl hg]
  have huu'' : (u : ℝ) ≤ u' := huu'
  have := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := (u : ℝ)) (b := (u' : ℝ))
    (C := C) (f := fun v : ℝ => g (y v.toNNReal)) (by
      filter_upwards [ae_lt_of_le (u' : ℝ)] with x hx hxI
      rw [Set.uIoc_of_le huu''] at hxI
      have hxu' : x < u' := lt_of_le_of_ne hxI.2 hx
      have hx0 : 0 ≤ x := le_trans u.2 hxI.1.le
      have : (x.toNNReal : WithTop ℝ≥0) < θ := by
        refine lt_of_lt_of_le (WithTop.coe_lt_coe.2 ?_) hu'
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hx0]; exact hxu'
      rw [Real.norm_eq_abs]
      exact hC _ (hyθ _ this))
  rwa [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (u' : ℝ) - u)] at this

lemma integral_incr_nonneg {y : ℝ≥0 → E} (hr : ∀ t, ContinuousWithinAt y (Set.Ici t) t)
    (hl : ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto y (𝓝[<] t) (𝓝 a)) {g : E → ℝ} (hg : Continuous g)
    {r : ℝ} (hg0 : ∀ x : E, ‖x‖ < r → 0 ≤ g x) {θ : WithTop ℝ≥0}
    (hyθ : ∀ v : ℝ≥0, (v : WithTop ℝ≥0) < θ → ‖y v‖ < r) {u u' : ℝ≥0} (huu' : u ≤ u')
    (hu' : (u' : WithTop ℝ≥0) ≤ θ) :
    0 ≤ (∫ v in (0 : ℝ)..u', g (y v.toNNReal)) - ∫ v in (0 : ℝ)..u, g (y v.toNNReal) := by
  rw [integral_incr hr hl hg]
  have huu'' : (u : ℝ) ≤ u' := huu'
  refine intervalIntegral.integral_nonneg_of_ae_restrict huu'' ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 ?_
  filter_upwards [ae_lt_of_le (u' : ℝ)] with x hx hxI
  have hxu' : x < u' := lt_of_le_of_ne hxI.2 hx
  have hx0 : 0 ≤ x := le_trans u.2 hxI.1
  have : (x.toNNReal : WithTop ℝ≥0) < θ := by
    refine lt_of_lt_of_le (WithTop.coe_lt_coe.2 ?_) hu'
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hx0]; exact hxu'
  exact hg0 _ (hyθ _ this)

end incr


section helpers
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

lemma coe_mtime (s : ℝ≥0) (tau : WithTop ℝ≥0) :
    (((min (s : WithTop ℝ≥0) tau).untopA : ℝ≥0) : WithTop ℝ≥0) = min (s : WithTop ℝ≥0) tau := by
  cases tau with
  | top => rw [min_top_right]; rfl
  | coe x => rw [← WithTop.coe_min]; rfl

lemma mtime_le (s : ℝ≥0) (tau : WithTop ℝ≥0) : (min (s : WithTop ℝ≥0) tau).untopA ≤ s := by
  have := coe_mtime s tau ▸ (min_le_left (s : WithTop ℝ≥0) tau)
  exact_mod_cast this

lemma mtime_le_tau (s : ℝ≥0) (tau : WithTop ℝ≥0) :
    (((min (s : WithTop ℝ≥0) tau).untopA : ℝ≥0) : WithTop ℝ≥0) ≤ tau := by
  rw [coe_mtime]; exact min_le_right _ _

lemma abs_mtime_sub (s t : ℝ≥0) (tau : WithTop ℝ≥0) :
    |((min (s : WithTop ℝ≥0) tau).untopA : ℝ) - ((min (t : WithTop ℝ≥0) tau).untopA : ℝ)| ≤
      |(s : ℝ) - t| := by
  cases tau with
  | top =>
    simp only [min_top_right]
    exact le_rfl
  | coe x =>
    rw [← WithTop.coe_min, ← WithTop.coe_min]
    show |((min s x : ℝ≥0) : ℝ) - ((min t x : ℝ≥0) : ℝ)| ≤ |(s : ℝ) - t|
    push_cast
    exact abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp)

lemma norm_lt_of_lt_exit (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (r : ℝ) (ω : Ω)
    (w : ℝ≥0) (hw : (w : WithTop ℝ≥0) < diffusionExit Y r ω) : ‖Y w ω‖ < r := by
  by_contra h
  push Not at h
  have : diffusionExit Y r ω ≤ w := sInf_le ⟨w, rfl, Or.inl h⟩
  exact absurd hw (not_lt.2 this)

lemma comp_jump_le (P : Measure Ω) (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hY : HasCadlagPaths Y) (i : Fin d) (p : ℕ) (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0) :
    expectedStoppedMaxJump P (fun t w => Y t w i) p T τ ≤ expectedStoppedMaxJump P Y p T τ := by
  refine lintegral_mono fun w => iSup_mono fun t => ENNReal.ofReal_le_ofReal ?_
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ p
  obtain ⟨a, ha⟩ := (hY w).2 t.val t.2.1
  have : (𝓝[<] t.val).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, t.2.1⟩
  have h1 : Function.leftLim (fun s => Y s w) t.val = a := leftLim_eq_of_tendsto ha
  have h2 : Function.leftLim (fun s => Y s w i) t.val = a i :=
    leftLim_eq_of_tendsto (((PiLp.continuous_apply 2 _ i).tendsto a).comp ha)
  rw [h1, h2]
  exact PiLp.norm_apply_le (Y t.val w - a) i

end helpers

theorem k1
    {Ω : ℕ → Type*} [mΩ : ∀ n, MeasurableSpace (Ω n)] {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Continuous a) (hb : Continuous b) (hapos : ∀ x, (a x).PosSemidef)
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X B : ∀ n, ℝ≥0 → Ω n → EuclideanSpace ℝ (Fin d))
    (A : ∀ n, ℝ≥0 → Ω n → Matrix (Fin d) (Fin d) ℝ)
    (hXmeas : ∀ n t, Measurable (X n t)) (hBmeas : ∀ n t, Measurable (B n t))
    (hAmeas : ∀ n t i j, Measurable (fun w => A n t w i j))
    (hXpath : ∀ n, HasCadlagPaths (X n)) (hBpath : ∀ n, HasCadlagPaths (B n))
    (hApath : ∀ n i j, HasCadlagPaths (fun t w => A n t w i j))
    (hAsym : ∀ n t w i j, A n t w i j = A n t w j i)
    (hAinc : ∀ n w s t, s < t → (A n t w - A n s w).PosSemidef)
    (ℱ : ∀ n, Filtration ℝ≥0 (mΩ n))
    (hℱ : ∀ n t, ℱ n t = ⨆ s : {s : ℝ≥0 // s ≤ t},
      (MeasurableSpace.comap (X n s.val) inferInstance ⊔
        MeasurableSpace.comap (B n s.val) inferInstance ⊔
        ⨆ i : Fin d, ⨆ j : Fin d,
          MeasurableSpace.comap (fun w => A n s.val w i j) inferInstance))
    (hM : ∀ n i, IsSourceLocalMartingale (P n) (ℱ n)
      (fun t w => X n t w i - B n t w i))
    (hMM : ∀ n i j, IsSourceLocalMartingale (P n) (ℱ n)
      (fun t w => (X n t w i - B n t w i) * (X n t w j - B n t w j) - A n t w i j))
    (hXjump : ∀ r : ℝ, 0 < r → ∀ T : ℝ≥0, 0 < T →
      Tendsto (fun n => expectedStoppedMaxJump (P n) (X n) 2 T (diffusionExit (X n) r))
        atTop (𝓝 0))
    (hBjump : ∀ r : ℝ, 0 < r → ∀ T : ℝ≥0, 0 < T →
      Tendsto (fun n => expectedStoppedMaxJump (P n) (B n) 2 T (diffusionExit (X n) r))
        atTop (𝓝 0))
    (hAjump : ∀ r : ℝ, 0 < r → ∀ T : ℝ≥0, 0 < T → ∀ i j,
      Tendsto (fun n => expectedStoppedMaxJump (P n) (fun t w => A n t w i j) 1 T
        (diffusionExit (X n) r)) atTop (𝓝 0))
    (hBconv : ∀ r : ℝ, 0 < r → ∀ T : ℝ≥0, 0 < T → ∀ i, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P n {w | ENNReal.ofReal ε ≤ diffusionDiscrepancy (X n)
        (fun t w => B n t w i) (fun x => b x i) T (diffusionExit (X n) r) w}) atTop (𝓝 0))
    (hAconv : ∀ r : ℝ, 0 < r → ∀ T : ℝ≥0, 0 < T → ∀ i j, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P n {w | ENNReal.ofReal ε ≤ diffusionDiscrepancy (X n)
        (fun t w => A n t w i j) (fun x => a x i j) T (diffusionExit (X n) r) w}) atTop (𝓝 0))
    (r : ℝ) (hr : 0 < r) (T : ℝ≥0) (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      P n {w | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ δ ∧
        ε ≤ ‖stoppedProcess (X n) (diffusionExit (X n) r) s w -
          stoppedProcess (X n) (diffusionExit (X n) r) t w‖} ≤ ENNReal.ofReal η  := by
  classical
  set τ : ∀ n, Ω n → WithTop ℝ≥0 := fun n => diffusionExit (X n) r with hτdef
  -- trivial cases
  rcases (zero_le : (0 : ℝ≥0) ≤ T).eq_or_lt with hT0 | hTpos
  · refine ⟨1, one_pos, Eventually.of_forall fun n => ?_⟩
    have : {w | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ 1 ∧
        ε ≤ ‖stoppedProcess (X n) (diffusionExit (X n) r) s w -
          stoppedProcess (X n) (diffusionExit (X n) r) t w‖} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro s t hs ht _
      rw [← hT0] at hs ht
      have hs0 : s = 0 := le_antisymm hs zero_le
      have ht0 : t = 0 := le_antisymm ht zero_le
      rw [hs0, ht0, sub_self, norm_zero]; exact not_le.2 hε
    rw [this, measure_empty]; exact zero_le
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · subst hd0
    refine ⟨1, one_pos, Eventually.of_forall fun n => ?_⟩
    have : {w | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ 1 ∧
        ε ≤ ‖stoppedProcess (X n) (diffusionExit (X n) r) s w -
          stoppedProcess (X n) (diffusionExit (X n) r) t w‖} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro s t _ _ _
      rw [Subsingleton.elim (stoppedProcess (X n) (diffusionExit (X n) r) s w -
          stoppedProcess (X n) (diffusionExit (X n) r) t w) 0, norm_zero]
      exact not_le.2 hε
    rw [this, measure_empty]; exact zero_le
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hdpos
  -- a uniform bound for the coefficients on the ball
  obtain ⟨C0, hC0⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r).exists_bound_of_continuousOn
    (f := fun x => ∑ i, |b x i| + ∑ i, |a x i i|) (by
      refine (Continuous.add ?_ ?_).continuousOn
      · exact continuous_finset_sum _ fun i _ =>
          ((PiLp.continuous_apply 2 _ i).comp hb).abs
      · exact continuous_finset_sum _ fun i _ =>
          (((continuous_apply i).comp ((continuous_apply i).comp ha))).abs)
  set C : ℝ := |C0| + 1 with hCdef
  have hCpos : 0 < C := by positivity
  have hball : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ < r → ∀ i,
      |b x i| ≤ C ∧ |a x i i| ≤ C := by
    intro x hx i
    have h1 := hC0 x (mem_closedBall_zero_iff.2 hx.le)
    rw [Real.norm_eq_abs] at h1
    have h2 : |b x i| ≤ ∑ i, |b x i| :=
      Finset.single_le_sum (f := fun i => |b x i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have h3 : |a x i i| ≤ ∑ i, |a x i i| :=
      Finset.single_le_sum (f := fun i => |a x i i|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)
    have h4 : 0 ≤ ∑ i, |b x i| := Finset.sum_nonneg fun j _ => abs_nonneg _
    have h5 : 0 ≤ ∑ i, |a x i i| := Finset.sum_nonneg fun j _ => abs_nonneg _
    have h6 := le_abs_self (∑ i, |b x i| + ∑ i, |a x i i|)
    constructor <;> linarith [le_abs_self C0]
  -- constants
  set ε' : ℝ := ε / (10 * d) with hε'def
  have hε' : 0 < ε' := by positivity
  set η' : ℝ := η / (20 * d) with hη'def
  have hη' : 0 < η' := by positivity
  set K : ℕ := ⌈(C * (T + 2) + 1) / (ε' ^ 2 * η')⌉₊ + 1 with hKdef
  have hK : 0 < K := Nat.succ_pos _
  have hKR : (C * (T + 2) + 1) / (ε' ^ 2 * η') ≤ K := by
    have := Nat.le_ceil ((C * (T + 2) + 1) / (ε' ^ 2 * η'))
    have h2 : (⌈(C * (T + 2) + 1) / (ε' ^ 2 * η')⌉₊ : ℝ) ≤ K := by
      rw [hKdef]; push_cast; linarith
    linarith
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  set β : ℝ := η' * ε' ^ 2 / (3 * K) with hβdef
  have hβ : 0 < β := by positivity
  set γ : ℝ := min (β / 2) (1 / 4) with hγdef
  have hγ : 0 < γ := lt_min (by linarith) (by norm_num)
  set δ : ℝ := min (β / (2 * C)) (ε / (4 * d * C)) with hδdef
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  -- adaptedness and paths
  have hXad : ∀ n t, Measurable[ℱ n t] (X n t) := by
    intro n t
    rw [measurable_iff_comap_le, hℱ n t]
    exact le_iSup_of_le (⟨t, le_rfl⟩ : {s : ℝ≥0 // s ≤ t}) (le_sup_left.trans le_sup_left)
  have hBad : ∀ n t, Measurable[ℱ n t] (B n t) := by
    intro n t
    rw [measurable_iff_comap_le, hℱ n t]
    exact le_iSup_of_le (⟨t, le_rfl⟩ : {s : ℝ≥0 // s ≤ t}) (le_sup_right.trans le_sup_left)
  have hAad : ∀ n t i j, Measurable[ℱ n t] (fun w => A n t w i j) := by
    intro n t i j
    rw [measurable_iff_comap_le, hℱ n t]
    exact le_iSup_of_le (⟨t, le_rfl⟩ : {s : ℝ≥0 // s ≤ t})
      (le_sup_of_le_right (le_iSup_of_le i (le_iSup_of_le j le_rfl)))
  have hτST : ∀ n, IsStoppingTime (ℱ n) (τ n) := fun n =>
    diffusionExit_isStoppingTime (ℱ n) (X n) (hXad n) (hXpath n) r
  have hproj : ∀ i : Fin d, Continuous (fun x : EuclideanSpace ℝ (Fin d) => x i) :=
    fun i => PiLp.continuous_apply 2 _ i
  have hcomp : ∀ n (Y : ℝ≥0 → Ω n → EuclideanSpace ℝ (Fin d)), HasCadlagPaths Y →
      ∀ i, HasCadlagPaths (fun t w => Y t w i) := by
    intro n Y hY i w
    refine ⟨fun t => (hproj i).continuousAt.comp_continuousWithinAt ((hY w).1 t),
      fun t ht => ?_⟩
    obtain ⟨c', hc'⟩ := (hY w).2 t ht
    exact ⟨c' i, ((hproj i).tendsto c').comp hc'⟩
  have hXball : ∀ n w (v : ℝ≥0), (v : WithTop ℝ≥0) < τ n w → ‖X n v w‖ < r :=
    fun n w v hv => norm_lt_of_lt_exit (X n) r w v hv
  -- the integrated coefficient processes
  set Ia : ∀ n, Fin d → ℝ≥0 → Ω n → ℝ :=
    fun n i t w => ∫ v in (0 : ℝ)..(t : ℝ), a (X n v.toNNReal w) i i with hIadef
  set Ib : ∀ n, Fin d → ℝ≥0 → Ω n → ℝ :=
    fun n i t w => ∫ v in (0 : ℝ)..(t : ℝ), b (X n v.toNNReal w) i with hIbdef
  have hga : ∀ i, Continuous (fun x : EuclideanSpace ℝ (Fin d) => a x i i) :=
    fun i => (continuous_apply i).comp ((continuous_apply i).comp ha)
  have hgb : ∀ i, Continuous (fun x : EuclideanSpace ℝ (Fin d) => b x i) :=
    fun i => (hproj i).comp hb
  have hIa_meas : ∀ n i t, Measurable[ℱ n t] (Ia n i t) := by
    intro n i t
    obtain ⟨F, hFm, hFeq⟩ := path_integral_measurable (fun x => a x i i) (hga i) 0 t
    have hpath : Measurable[ℱ n t] (fun w => fun v : ℝ≥0 => X n (min v t) w) :=
      @measurable_pi_lambda (Ω n) ℝ≥0 (fun _ => EuclideanSpace ℝ (Fin d)) (ℱ n t) _
        (fun w v => X n (min v t) w)
        (fun v => (hXad n (min v t)).mono ((ℱ n).mono (min_le_right _ _)) le_rfl)
    have e : Ia n i t = fun w => F (fun v : ℝ≥0 => X n (min v t) w) := by
      funext w
      have hrc : ∀ u, ContinuousWithinAt (fun v : ℝ≥0 => X n (min v t) w) (Set.Ici u) u :=
        fun u => ContinuousWithinAt.comp (f := fun s => min s t) (g := fun u => X n u w)
          ((hXpath n w).1 (min u t))
          ((Continuous.min continuous_id continuous_const :
            Continuous fun v' : ℝ≥0 => min v' t).continuousWithinAt)
          (fun v' (hv' : u ≤ v') => (min_le_min_right t hv' : min u t ≤ min v' t))
      have hbdd : ∀ T' : ℝ≥0, BddAbove ((fun u => ‖X n (min u t) w‖) '' Set.Iic T') := by
        intro T'
        obtain ⟨R, hR⟩ := cadlag_bdd ((hXpath n w).1) ((hXpath n w).2) t
        refine ⟨R, ?_⟩
        rintro _ ⟨u, -, rfl⟩
        exact hR ⟨min u t, Set.mem_Iic.2 (min_le_right _ _), rfl⟩
      rw [hFeq _ hrc hbdd]
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le (NNReal.coe_nonneg t)] at hv
      rw [min_eq_left]
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hv.1]; exact hv.2
    rw [e]; exact hFm.comp hpath
  have hIa_cont : ∀ n i w, Continuous (fun t : ℝ≥0 => Ia n i t w) := fun n i w =>
    (intervalIntegral.continuous_primitive (fun a' b' => intervalIntegrable_path
      ((hXpath n w).1) ((hXpath n w).2) (hga i) a' b') 0).comp NNReal.continuous_coe
  have hIa_inc : ∀ n i w (s t : ℝ≥0), s ≤ t → (t : WithTop ℝ≥0) ≤ τ n w →
      0 ≤ Ia n i t w - Ia n i s w ∧ Ia n i t w - Ia n i s w ≤ C * ((t : ℝ) - s) := by
    intro n i w s t hst ht
    refine ⟨integral_incr_nonneg ((hXpath n w).1) ((hXpath n w).2) (hga i)
      (fun x _ => (hapos x).diag_nonneg) (hXball n w) hst ht, ?_⟩
    exact (le_abs_self _).trans (integral_incr_le ((hXpath n w).1) ((hXpath n w).2) (hga i)
      (fun x hx => (hball x hx i).2) (hXball n w) hst ht)
  have hIb_lip : ∀ n i w (s t : ℝ≥0), s ≤ t → (t : WithTop ℝ≥0) ≤ τ n w →
      |Ib n i t w - Ib n i s w| ≤ C * ((t : ℝ) - s) := fun n i w s t hst ht =>
    integral_incr_le ((hXpath n w).1) ((hXpath n w).2) (hgb i)
      (fun x hx => (hball x hx i).1) (hXball n w) hst ht
  -- eventual smallness
  have hsmall : ∀ {f : ℕ → ℝ≥0∞} {x : ℝ}, Tendsto f atTop (𝓝 0) → 0 < x →
      ∀ᶠ n in atTop, f n ≤ ENNReal.ofReal x := fun hf hx =>
    (hf.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hx))).mono fun n h => h.le
  have ev : ∀ᶠ n in atTop, ∀ i : Fin d,
      expectedStoppedMaxJump (P n) (fun t w => A n t w i i) 1 T (τ n) ≤
        ENNReal.ofReal (min β (1 / 2)) ∧
      expectedStoppedMaxJump (P n) (X n) 2 T (τ n) ≤ ENNReal.ofReal (η' * ε' ^ 2 / 8) ∧
      expectedStoppedMaxJump (P n) (B n) 2 T (τ n) ≤ ENNReal.ofReal (η' * ε' ^ 2 / 8) ∧
      P n {w | ENNReal.ofReal (γ / 2) ≤ diffusionDiscrepancy (X n)
        (fun t w => A n t w i i) (fun x => a x i i) T (τ n) w} ≤ ENNReal.ofReal η' ∧
      P n {w | ENNReal.ofReal (ε / (8 * d)) ≤ diffusionDiscrepancy (X n)
        (fun t w => B n t w i) (fun x => b x i) T (τ n) w} ≤ ENNReal.ofReal (5 * η') := by
    refine eventually_all.2 fun i => ?_
    exact (hsmall (hAjump r hr T hTpos i i) (lt_min hβ (by norm_num))).and
      ((hsmall (hXjump r hr T hTpos) (by positivity)).and
      ((hsmall (hBjump r hr T hTpos) (by positivity)).and
      ((hsmall (hAconv r hr T hTpos i i (γ / 2) (by linarith)) hη').and
      (hsmall (hBconv r hr T hTpos i (ε / (8 * d)) (by positivity)) (by linarith)))))
  filter_upwards [ev] with n hn
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hη.le, ← measureReal_def]
  set EM : Fin d → Set (Ω n) := fun i => {w | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ δ ∧
      5 * ε' ≤ |stoppedProcess (fun t w => X n t w i - B n t w i) (τ n) s w -
        stoppedProcess (fun t w => X n t w i - B n t w i) (τ n) t w|} with hEMdef
  set EB : Fin d → Set (Ω n) := fun i => {w | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ δ ∧
      ε / (2 * d) ≤ |stoppedProcess (fun t w => B n t w i) (τ n) s w -
        stoppedProcess (fun t w => B n t w i) (τ n) t w|} with hEBdef
  have h5 : 5 * ε' = ε / (2 * d) := by rw [hε'def]; field_simp; ring
  have hsub : {w | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ δ ∧
      ε ≤ ‖stoppedProcess (X n) (diffusionExit (X n) r) s w -
        stoppedProcess (X n) (diffusionExit (X n) r) t w‖} ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin d)), (EM i ∪ EB i) := by
    rintro w ⟨s, t, hs, ht, hd, hge⟩
    set v := stoppedProcess (X n) (diffusionExit (X n) r) s w -
      stoppedProcess (X n) (diffusionExit (X n) r) t w with hv
    obtain ⟨i, hi⟩ : ∃ i, ε / d ≤ |v i| := by
      by_contra hcon
      push Not at hcon
      have hsq : ‖v‖ ^ 2 < ε ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i, ‖v i‖ ^ 2 < ∑ i : Fin d, (ε / d) ^ 2 :=
              Finset.sum_lt_sum_of_nonempty ⟨⟨0, hdpos⟩, Finset.mem_univ _⟩ fun i _ => by
                rw [Real.norm_eq_abs]
                exact pow_lt_pow_left₀ (hcon i) (abs_nonneg _) two_ne_zero
          _ = ε ^ 2 / d := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp
          _ ≤ ε ^ 2 := div_le_self (sq_nonneg _) hd1
      nlinarith [norm_nonneg v]
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
    refine ⟨i, ?_⟩
    have hvi : v i = (stoppedProcess (fun t w => X n t w i - B n t w i) (τ n) s w -
        stoppedProcess (fun t w => X n t w i - B n t w i) (τ n) t w) +
        (stoppedProcess (fun t w => B n t w i) (τ n) s w -
        stoppedProcess (fun t w => B n t w i) (τ n) t w) := by
      simp only [hv, stoppedProcess, PiLp.sub_apply, τ]; ring
    by_cases hMc : ε / (2 * d) ≤ |stoppedProcess (fun t w => X n t w i - B n t w i) (τ n) s w -
        stoppedProcess (fun t w => X n t w i - B n t w i) (τ n) t w|
    · left; exact ⟨s, t, hs, ht, hd, by rw [h5]; exact hMc⟩
    · right
      refine ⟨s, t, hs, ht, hd, ?_⟩
      push Not at hMc
      have h1 : ε / d ≤ |stoppedProcess (fun t w => X n t w i - B n t w i) (τ n) s w -
          stoppedProcess (fun t w => X n t w i - B n t w i) (τ n) t w| +
          |stoppedProcess (fun t w => B n t w i) (τ n) s w -
          stoppedProcess (fun t w => B n t w i) (τ n) t w| := hi.trans (hvi ▸ abs_add_le _ _)
      have h2 : ε / d = ε / (2 * d) + ε / (2 * d) := by field_simp; ring
      linarith
  -- the martingale parts
  have hEM : ∀ i, (P n).real (EM i) ≤ 4 * η' := by
    intro i
    obtain ⟨hJA, hJX, hJB, hDA, -⟩ := hn i
    have hJXi := (comp_jump_le (P n) (X n) (hXpath n) i 2 T (τ n)).trans hJX
    have hJBi := (comp_jump_le (P n) (B n) (hBpath n) i 2 T (τ n)).trans hJB
    have hMMi : IsSourceLocalMartingale (P n) (ℱ n)
        (fun t w => (X n t w i - B n t w i) ^ 2 - A n t w i i) := by
      have e : (fun t w => (X n t w i - B n t w i) ^ 2 - A n t w i i) =
          (fun t w => (X n t w i - B n t w i) * (X n t w i - B n t w i) - A n t w i i) := by
        funext t w; ring
      rw [e]; exact hMM n i i
    have hL := localized_martingale_modulus (P n) (ℱ n) (fun t w => X n t w i)
      (fun t w => B n t w i) (fun t w => A n t w i i) (Ia n i)
      (fun t => (hproj i).measurable.comp (hXad n t))
      (fun t => (hproj i).measurable.comp (hBad n t)) (fun t => hAad n t i i) (hIa_meas n i)
      (hcomp n (X n) (hXpath n) i) (hcomp n (B n) (hBpath n) i) (hApath n i i) (hIa_cont n i)
      (hM n i) hMMi (τ n) (hτST n) T C hCpos.le (fun w => by simp [Ia]) (hIa_inc n i)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hJXi)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hJBi)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hJA) γ hγ δ hδ K hK ε' hε'
    have hRA : (P n).real {w | ∃ t : ℝ≥0, t ≤ T ∧ (t : WithTop ℝ≥0) ≤ τ n w ∧
        γ / 2 ≤ |A n t w i i - Ia n i t w|} ≤ η' := by
      have hsub' : {w | ∃ t : ℝ≥0, t ≤ T ∧ (t : WithTop ℝ≥0) ≤ τ n w ∧
          γ / 2 ≤ |A n t w i i - Ia n i t w|} ⊆ {w | ENNReal.ofReal (γ / 2) ≤
          diffusionDiscrepancy (X n) (fun t w => A n t w i i) (fun x => a x i i) T (τ n) w} := by
        rintro w ⟨t, htT, htτ, h⟩
        exact le_iSup_of_le (f := fun t : {t : ℝ≥0 // t ≤ T ∧ (t : WithTop ℝ≥0) ≤ τ n w} =>
            ENNReal.ofReal |A n t.val w i i - Ia n i t.val w|) ⟨t, htT, htτ⟩
          (ENNReal.ofReal_le_ofReal h)
      calc _ ≤ _ := measureReal_mono hsub' (measure_ne_top _ _)
        _ ≤ η' := by rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal hη'.le hDA
    have t1 := ENNReal.toReal_le_of_le_ofReal (by positivity) hJXi
    have t2 := ENNReal.toReal_le_of_le_ofReal (by positivity) hJBi
    have t3 := ENNReal.toReal_le_of_le_ofReal (le_min hβ.le (by norm_num)) hJA
    have hm1 : min β (1 / 2) ≤ β := min_le_left _ _
    have hm2 : min β (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have hγ1 : γ ≤ β / 2 := min_le_left _ _
    have hγ2 : γ ≤ 1 / 4 := min_le_right _ _
    have hCδ : 2 * C * δ ≤ β := by
      have h1 : δ ≤ β / (2 * C) := min_le_left _ _
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * C)
      rwa [mul_div_cancel₀ _ (by positivity : (2 * C : ℝ) ≠ 0)] at h2
    set J1 := (expectedStoppedMaxJump (P n) (fun t w => A n t w i i) 1 T (τ n)).toReal
    set J2X := (expectedStoppedMaxJump (P n) (fun t w => X n t w i) 2 T (τ n)).toReal
    set J2B := (expectedStoppedMaxJump (P n) (fun t w => B n t w i) 2 T (τ n)).toReal
    have hJ1 : 0 ≤ J1 := ENNReal.toReal_nonneg
    have term_jump : 4 / ε' ^ 2 * (J2X + J2B) ≤ η' := by
      calc 4 / ε' ^ 2 * (J2X + J2B) ≤ 4 / ε' ^ 2 * (η' * ε' ^ 2 / 8 + η' * ε' ^ 2 / 8) := by
            gcongr
        _ = η' := by field_simp; ring
    have term1 : (C * (T + 2) + (2 * γ + J1)) / (K * ε' ^ 2) ≤ η' := by
      rw [div_le_iff₀ (by positivity)]
      have := (div_le_iff₀ (by positivity : 0 < ε' ^ 2 * η')).1 hKR
      nlinarith
    have term2 : K * (2 * C * δ + (2 * γ + J1)) / ε' ^ 2 ≤ η' := by
      rw [div_le_iff₀ (by positivity)]
      have h3 : 2 * C * δ + (2 * γ + J1) ≤ 3 * β := by linarith
      calc (K : ℝ) * (2 * C * δ + (2 * γ + J1)) ≤ K * (3 * β) := by gcongr
        _ = η' * ε' ^ 2 := by rw [hβdef]; field_simp
    have hEMeq : EM i = {w | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ δ ∧
        5 * ε' ≤ |stoppedProcess (fun t w => X n t w i - B n t w i) (τ n) s w -
          stoppedProcess (fun t w => X n t w i - B n t w i) (τ n) t w|} := rfl
    rw [hEMeq]
    linarith
  -- the drift parts
  have hEB : ∀ i, (P n).real (EB i) ≤ 5 * η' := by
    intro i
    obtain ⟨-, -, -, -, hDB⟩ := hn i
    have hsub' : EB i ⊆ {w | ENNReal.ofReal (ε / (8 * d)) ≤ diffusionDiscrepancy (X n)
        (fun t w => B n t w i) (fun x => b x i) T (τ n) w} := by
      rintro w ⟨s, t, hs, ht, hd, hge⟩
      by_contra hlt
      simp only [Set.mem_ofPred_eq, not_le] at hlt
      set u := (min (s : WithTop ℝ≥0) (τ n w)).untopA with hu_def
      set u' := (min (t : WithTop ℝ≥0) (τ n w)).untopA with hu'_def
      have hbnd : ∀ x : ℝ≥0, x ≤ T → (x : WithTop ℝ≥0) ≤ τ n w →
          |B n x w i - Ib n i x w| < ε / (8 * d) := by
        intro x hxT hxτ
        have : ENNReal.ofReal |B n x w i - Ib n i x w| < ENNReal.ofReal (ε / (8 * d)) :=
          lt_of_le_of_lt (le_iSup_of_le (⟨x, hxT, hxτ⟩ :
            {t : ℝ≥0 // t ≤ T ∧ (t : WithTop ℝ≥0) ≤ τ n w}) le_rfl) hlt
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 this
      have hu := hbnd u ((mtime_le s _).trans hs) (mtime_le_tau s _)
      have hu' := hbnd u' ((mtime_le t _).trans ht) (mtime_le_tau t _)
      have hdist : |(u : ℝ) - u'| ≤ δ :=
        (abs_mtime_sub s t _).trans (by rw [← NNReal.dist_eq]; exact hd)
      have hlip : |Ib n i u w - Ib n i u' w| ≤ C * δ := by
        rcases le_total u u' with h | h
        · rw [abs_sub_comm]
          refine (hIb_lip n i w u u' h (mtime_le_tau t _)).trans ?_
          gcongr
          rw [abs_sub_comm] at hdist; exact (le_abs_self _).trans hdist
        · refine (hIb_lip n i w u' u h (mtime_le_tau s _)).trans ?_
          gcongr
          exact (le_abs_self _).trans hdist
      have hCδ' : C * δ ≤ ε / (4 * d) := by
        have := mul_le_mul_of_nonneg_left (min_le_right _ _ : δ ≤ ε / (4 * d * C)) hCpos.le
        calc C * δ ≤ C * (ε / (4 * d * C)) := this
          _ = ε / (4 * d) := by field_simp
      have hge' : ε / (2 * d) ≤ |B n u w i - B n u' w i| := hge
      have htri : |B n u w i - B n u' w i| ≤ |B n u w i - Ib n i u w| +
          |Ib n i u w - Ib n i u' w| + |B n u' w i - Ib n i u' w| := by
        calc |B n u w i - B n u' w i| = |((B n u w i - Ib n i u w) +
              (Ib n i u w - Ib n i u' w)) - (B n u' w i - Ib n i u' w)| := by ring_nf
          _ ≤ |(B n u w i - Ib n i u w) + (Ib n i u w - Ib n i u' w)| +
              |B n u' w i - Ib n i u' w| := abs_sub _ _
          _ ≤ _ := by gcongr; exact abs_add_le _ _
      have hsplit : ε / (2 * d) = ε / (8 * d) + ε / (4 * d) + ε / (8 * d) := by
        field_simp; ring
      linarith
    calc (P n).real (EB i) ≤ _ := measureReal_mono hsub' (measure_ne_top _ _)
      _ ≤ 5 * η' := by
        rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hDB
  calc _ ≤ (P n).real (⋃ i ∈ (Finset.univ : Finset (Fin d)), (EM i ∪ EB i)) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ i, (P n).real (EM i ∪ EB i) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i : Fin d, (4 * η' + 5 * η') := Finset.sum_le_sum fun i _ =>
        (measureReal_union_le _ _).trans (add_le_add (hEM i) (hEB i))
    _ = d * (9 * η') := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ η := by
        rw [hη'def]
        have : (d : ℝ) * (9 * (η / (20 * d))) = 9 / 20 * η := by field_simp; try ring
        rw [this]; linarith

end EthierKurtz.K1aux

open EthierKurtz in
theorem solution
    {Ω : ℕ → Type*} [mΩ : ∀ n, MeasurableSpace (Ω n)] {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Continuous a) (hb : Continuous b) (hapos : ∀ x, (a x).PosSemidef)
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X B : ∀ n, ℝ≥0 → Ω n → EuclideanSpace ℝ (Fin d))
    (A : ∀ n, ℝ≥0 → Ω n → Matrix (Fin d) (Fin d) ℝ)
    (hXmeas : ∀ n t, Measurable (X n t)) (hBmeas : ∀ n t, Measurable (B n t))
    (hAmeas : ∀ n t i j, Measurable (fun w => A n t w i j))
    (hXpath : ∀ n, HasCadlagPaths (X n)) (hBpath : ∀ n, HasCadlagPaths (B n))
    (hApath : ∀ n i j, HasCadlagPaths (fun t w => A n t w i j))
    (hAsym : ∀ n t w i j, A n t w i j = A n t w j i)
    (hAinc : ∀ n w s t, s < t → (A n t w - A n s w).PosSemidef)
    (ℱ : ∀ n, Filtration ℝ≥0 (mΩ n))
    (hℱ : ∀ n t, ℱ n t = ⨆ s : {s : ℝ≥0 // s ≤ t},
      (MeasurableSpace.comap (X n s.val) inferInstance ⊔
        MeasurableSpace.comap (B n s.val) inferInstance ⊔
        ⨆ i : Fin d, ⨆ j : Fin d,
          MeasurableSpace.comap (fun w => A n s.val w i j) inferInstance))
    (hM : ∀ n i, IsSourceLocalMartingale (P n) (ℱ n)
      (fun t w => X n t w i - B n t w i))
    (hMM : ∀ n i j, IsSourceLocalMartingale (P n) (ℱ n)
      (fun t w => (X n t w i - B n t w i) * (X n t w j - B n t w j) - A n t w i j))
    (hXjump : ∀ r : ℝ, 0 < r → ∀ T : ℝ≥0, 0 < T →
      Tendsto (fun n => expectedStoppedMaxJump (P n) (X n) 2 T (diffusionExit (X n) r))
        atTop (𝓝 0))
    (hBjump : ∀ r : ℝ, 0 < r → ∀ T : ℝ≥0, 0 < T →
      Tendsto (fun n => expectedStoppedMaxJump (P n) (B n) 2 T (diffusionExit (X n) r))
        atTop (𝓝 0))
    (hAjump : ∀ r : ℝ, 0 < r → ∀ T : ℝ≥0, 0 < T → ∀ i j,
      Tendsto (fun n => expectedStoppedMaxJump (P n) (fun t w => A n t w i j) 1 T
        (diffusionExit (X n) r)) atTop (𝓝 0))
    (hBconv : ∀ r : ℝ, 0 < r → ∀ T : ℝ≥0, 0 < T → ∀ i, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P n {w | ENNReal.ofReal ε ≤ diffusionDiscrepancy (X n)
        (fun t w => B n t w i) (fun x => b x i) T (diffusionExit (X n) r) w}) atTop (𝓝 0))
    (hAconv : ∀ r : ℝ, 0 < r → ∀ T : ℝ≥0, 0 < T → ∀ i j, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P n {w | ENNReal.ofReal ε ≤ diffusionDiscrepancy (X n)
        (fun t w => A n t w i j) (fun x => a x i j) T (diffusionExit (X n) r) w}) atTop (𝓝 0))
    (r : ℝ) (hr : 0 < r) (T : ℝ≥0) (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      P n {w | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ δ ∧
        ε ≤ ‖stoppedProcess (X n) (diffusionExit (X n) r) s w -
          stoppedProcess (X n) (diffusionExit (X n) r) t w‖} ≤ ENNReal.ofReal η := by
  exact EthierKurtz.K1aux.k1 a b ha hb hapos P X B A hXmeas hBmeas hAmeas hXpath hBpath hApath hAsym hAinc ℱ hℱ hM hMM hXjump hBjump hAjump hBconv hAconv r hr T ε η hε hη
