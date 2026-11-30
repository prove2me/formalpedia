-- Prove2me | solution 1 for EthierKurtz.K2aux.key_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:03:54.584236+00:00
-- url     : https://prove2.me/submissions/fb58c278-9b2b-4cef-b96b-1ce67745a76a

import Theorems.hex_db.hex_1f.Thm_EthierKurtz_rightCont_martingale_stopped
import Theorems.hex_93.hex_21.Thm_EthierKurtz_diffusionExit_isStoppingTime
import Theorems.hex_29.hex_4e.Thm_EthierKurtz_path_integral_measurable
import Theorems.hex_63.hex_b7.Thm_EthierKurtz_diffusion_stopped_modulus
import Definitions.hex_34.hex_f7.Def_EthierKurtz_HasCadlagPaths
import Definitions.hex_67.hex_f1.Def_EthierKurtz_IsSourceLocalMartingale
import Definitions.hex_46.hex_83.Def_EthierKurtz_expectedStoppedMaxJump
import Definitions.hex_31.hex_ed.Def_EthierKurtz_diffusionExit
import Definitions.hex_8a.hex_3e.Def_EthierKurtz_diffusionDiscrepancy
import Definitions.hex_3a.hex_84.Def_EthierKurtz_diffusionMatrixOperator
import Definitions.hex_3e.hex_bb.Def_EthierKurtz_K2grid
import Theorems.hex_94.hex_b4.Thm_EthierKurtz_K2aux_int_bound_jump
import Theorems.hex_0f.hex_a8.Thm_EthierKurtz_K2aux_int_split
import Theorems.hex_f7.hex_63.Thm_EthierKurtz_K2aux_integral_proc_meas
import Theorems.hex_40.hex_d3.Thm_EthierKurtz_K2aux_intervalIntegrable_path
import Theorems.hex_98.hex_f6.Thm_EthierKurtz_K2aux_mart_qv
import Theorems.hex_dc.hex_09.Thm_EthierKurtz_K2aux_mart_zero
import Theorems.hex_25.hex_40.Thm_EthierKurtz_K2aux_pathwise_main
import Theorems.hex_8c.hex_1e.Thm_EthierKurtz_K2aux_phi_props
import Theorems.hex_37.hex_ff.Thm_EthierKurtz_K2aux_stopped_adapted

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

lemma stopped_of_ge {β : Type*} (X : ℝ≥0 → Ω → β) (τ : Ω → WithTop ℝ≥0) (ω : Ω) (t θ : ℝ≥0)
    (hθ : τ ω = θ) (h : θ ≤ t) : stoppedProcess X τ t ω = X θ ω := by
  simp only [stoppedProcess, hθ, min_eq_right (WithTop.coe_le_coe.2 h)]; rfl

lemma norm_lt_of_lt_exit {d : ℕ} (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (r : ℝ) (ω : Ω)
    (w : ℝ≥0) (hw : (w : WithTop ℝ≥0) < diffusionExit Y r ω) : ‖Y w ω‖ < r := by
  by_contra h
  push Not at h
  have : diffusionExit Y r ω ≤ w := sInf_le ⟨w, rfl, Or.inl h⟩
  exact absurd hw (not_lt.2 this)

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

end gen

section incr
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]

lemma ae_lt_of_le (u' : ℝ) : ∀ᵐ x : ℝ, x ≠ u' := by
  have : ({u'}ᶜ : Set ℝ) ∈ ae volume := compl_mem_ae_iff.2 (measure_singleton u')
  exact Filter.mem_of_superset this fun x hx => hx

end incr

section extra
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

lemma gp_zero (s t : ℝ≥0) (N : ℕ) : gp s t N 0 = s := by simp [gp]

lemma gp_N (s t : ℝ≥0) (hst : s ≤ t) (N : ℕ) (hN : 0 < N) : gp s t N N = t := by
  rw [gp, mul_div_cancel₀ _ (by exact_mod_cast hN.ne')]
  exact add_tsub_cancel_of_le hst

lemma gp_mono (s t : ℝ≥0) (N : ℕ) {k l : ℕ} (h : k ≤ l) : gp s t N k ≤ gp s t N l := by
  unfold gp; gcongr

lemma gp_succ_sub (s t : ℝ≥0) (N k : ℕ) :
    ((gp s t N (k + 1) : ℝ) - gp s t N k) = ((t - s : ℝ≥0) : ℝ) / N := by
  simp only [gp, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div]
  push_cast; ring

end extra

section k2h
variable {d : ℕ}

lemma fderiv_single_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [fderiv_clm_apply (hd x) (differentiableAt_const _)]
  simp

section mart
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ}

end mart

end k2h

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section path
variable {d : ℕ}

lemma stp_of_le {β : Type*} (x : ℝ≥0 → β) (θ : WithTop ℝ≥0) (u : ℝ≥0)
    (h : (u : WithTop ℝ≥0) ≤ θ) : stp x θ u = x u := by
  simp only [stp, min_eq_left h]; rfl

lemma stp_of_ge {β : Type*} (x : ℝ≥0 → β) (θ : WithTop ℝ≥0) (u c : ℝ≥0) (hc : θ = c)
    (h : c ≤ u) : stp x θ u = x c := by
  simp only [stp, hc, min_eq_right (WithTop.coe_le_coe.2 h)]; rfl

lemma abs_pd_le (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    |pd f i z| ≤ ‖fderiv ℝ f z‖ := by
  unfold pd
  rw [← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [EuclideanSpace.norm_single, norm_one, mul_one]

lemma abs_pd2_sub_le (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f) (i j : Fin d)
    (z z' : EuclideanSpace ℝ (Fin d)) :
    |pd2 f i j z - pd2 f i j z'| ≤ ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) z'‖ := by
  unfold pd2
  rw [fderiv_single_apply f hf, fderiv_single_apply f hf, ← ContinuousLinearMap.sub_apply,
    ← ContinuousLinearMap.sub_apply, ← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [EuclideanSpace.norm_single, norm_one, mul_one]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [EuclideanSpace.norm_single, norm_one, mul_one]

lemma abs_pd2_le (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f) (i j : Fin d)
    (z : EuclideanSpace ℝ (Fin d)) :
    |pd2 f i j z| ≤ ‖fderiv ℝ (fderiv ℝ f) z‖ := by
  have := abs_pd2_sub_le f hf i j z 0
  have h0 : pd2 f i j z = (pd2 f i j z - pd2 f i j 0) + pd2 f i j 0 := by ring
  unfold pd2 at *
  rw [fderiv_single_apply f hf, ← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [EuclideanSpace.norm_single, norm_one, mul_one]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [EuclideanSpace.norm_single, norm_one, mul_one]

lemma continuous_pd (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f) (i : Fin d) :
    Continuous (pd f i) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

lemma continuous_pd2 (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f) (i j : Fin d) :
    Continuous (pd2 f i j) := by
  have e : pd2 f i j = fun z =>
      fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    funext z; exact fderiv_single_apply f hf z i j
  rw [e]
  have h2 : Continuous (fun z => fderiv ℝ (fderiv ℝ f) z) :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  exact (h2.clm_apply continuous_const).clm_apply continuous_const

/-- measurability of the "before θ" set in ℝ -/
lemma measurableSet_before (θ : WithTop ℝ≥0) :
    MeasurableSet {v : ℝ | (v.toNNReal : WithTop ℝ≥0) < θ} := by
  cases θ with
  | top => simp only [WithTop.coe_lt_top, Set.setOf_true, MeasurableSet.univ]
  | coe c =>
    have : {v : ℝ | (v.toNNReal : WithTop ℝ≥0) < (c : WithTop ℝ≥0)} =
        Real.toNNReal ⁻¹' Set.Iio c := by
      ext v; simp only [Set.mem_setOf_eq, WithTop.coe_lt_coe, Set.mem_preimage, Set.mem_Iio]
    rw [this]; exact measurable_real_toNNReal measurableSet_Iio

lemma stp_integral_eq (g : ℝ → ℝ) (hg : ∀ a b : ℝ, IntervalIntegrable g volume a b)
    (θ : WithTop ℝ≥0) (u : ℝ≥0) :
    stp (fun u : ℝ≥0 => ∫ v in (0 : ℝ)..(u : ℝ), g v) θ u =
      ∫ v in (0 : ℝ)..(u : ℝ), {v : ℝ | (v.toNNReal : WithTop ℝ≥0) < θ}.indicator g v := by
  cases θ with
  | top =>
    simp only [stp, min_top_right, WithTop.coe_lt_top, Set.setOf_true, Set.indicator_univ]
    rfl
  | coe c =>
    have hind : ∀ a b : ℝ, IntervalIntegrable
        ({v : ℝ | (v.toNNReal : WithTop ℝ≥0) < (c : WithTop ℝ≥0)}.indicator g) volume a b := by
      intro a b
      have h := hg a b
      rw [intervalIntegrable_iff] at h ⊢
      exact h.indicator (measurableSet_before _)
    rcases le_total u c with huc | hcu
    · rw [stp_of_le _ _ _ (WithTop.coe_le_coe.2 huc)]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_lt_of_le (c : ℝ)] with v hv hvI
      rw [Set.uIoc_of_le (NNReal.coe_nonneg u)] at hvI
      have hv0 : 0 ≤ v := hvI.1.le
      have : (v.toNNReal : WithTop ℝ≥0) < (c : WithTop ℝ≥0) := by
        rw [WithTop.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ hv0]
        exact lt_of_le_of_ne (hvI.2.trans (by exact_mod_cast huc)) hv
      rw [Set.indicator_of_mem (show v ∈ {v : ℝ | (v.toNNReal : WithTop ℝ≥0) < c} from this)]
    · rw [stp_of_ge _ _ _ c rfl hcu]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hind 0 c) (hind c u)]
      have h2 : ∫ v in (c : ℝ)..(u : ℝ),
          {v : ℝ | (v.toNNReal : WithTop ℝ≥0) < (c : WithTop ℝ≥0)}.indicator g v = 0 := by
        refine intervalIntegral.integral_zero_ae ?_
        refine Eventually.of_forall fun v hvI => ?_
        rw [Set.uIoc_of_le (show (c : ℝ) ≤ u from hcu)] at hvI
        have hv0 : 0 ≤ v := le_trans c.2 hvI.1.le
        refine Set.indicator_of_notMem ?_ _
        simp only [Set.mem_setOf_eq, WithTop.coe_lt_coe, not_lt]
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hv0]; exact hvI.1.le
      rw [h2, add_zero]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_lt_of_le (c : ℝ)] with v hv hvI
      rw [Set.uIoc_of_le (NNReal.coe_nonneg c)] at hvI
      have hv0 : 0 ≤ v := hvI.1.le
      have : (v.toNNReal : WithTop ℝ≥0) < (c : WithTop ℝ≥0) := by
        rw [WithTop.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ hv0]
        exact lt_of_le_of_ne hvI.2 hv
      rw [Set.indicator_of_mem (show v ∈ {v : ℝ | (v.toNNReal : WithTop ℝ≥0) < c} from this)]

end path

section riem
variable {d : ℕ}

end riem

section incr2
variable {d : ℕ}

end incr2

section pmain
variable {d : ℕ}

lemma abs_dIB_le (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hb : Continuous b)
    (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (hxr : ∀ t, ContinuousWithinAt x (Set.Ici t) t)
    (hxl : ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto x (𝓝[<] t) (𝓝 a)) (θ : WithTop ℝ≥0) (r : ℝ)
    (hxθ : ∀ v : ℝ≥0, (v : WithTop ℝ≥0) < θ → ‖x v‖ < r) (Cb : ℝ) (hCbp : 0 ≤ Cb)
    (hCb : ∀ z, ‖z‖ ≤ r → ‖b z‖ ≤ Cb) (s t : ℝ≥0) (N k : ℕ) (i : Fin d) :
    |dIB b x θ s t N k i| ≤ Cb * (((t - s : ℝ≥0) : ℝ) / N) := by
  have hg : ∀ a' b' : ℝ, IntervalIntegrable (fun v : ℝ => b (x v.toNNReal) i) volume a' b' :=
    fun a' b' => intervalIntegrable_path hxr hxl ((PiLp.continuous_apply 2 _ i).comp hb) a' b'
  set S : Set ℝ := {v : ℝ | (v.toNNReal : WithTop ℝ≥0) < θ}
  have hgS : ∀ a' b', IntervalIntegrable (S.indicator (fun v : ℝ => b (x v.toNNReal) i))
      volume a' b' := by
    intro a' b'; have h := hg a' b'; rw [intervalIntegrable_iff] at h ⊢
    exact h.indicator (measurableSet_before θ)
  unfold dIB
  rw [stp_integral_eq _ hg, stp_integral_eq _ hg,
    intervalIntegral.integral_interval_sub_left (hgS _ _) (hgS _ _)]
  have hle : (gp s t N k : ℝ) ≤ gp s t N (k + 1) := by
    exact_mod_cast gp_mono s t N (Nat.le_succ k)
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (gp s t N k : ℝ))
    (b := (gp s t N (k + 1) : ℝ)) (C := Cb)
    (f := S.indicator (fun v : ℝ => b (x v.toNNReal) i)) (fun v _ => by
      by_cases hv : v ∈ S
      · rw [Set.indicator_of_mem hv, Real.norm_eq_abs]
        exact (show |b (x v.toNNReal) i| ≤ ‖b (x v.toNNReal)‖ by
          rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ i).trans
          (hCb _ (hxθ _ hv).le)
      · rw [Set.indicator_of_notMem hv, norm_zero]; exact hCbp)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hle), gp_succ_sub] at this
  exact this

end pmain

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section martz
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

end martz

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section k2e
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

/-- at a finite exit time, the exit condition is attained -/
lemma exit_attained (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (hY : HasCadlagPaths Y) (r : ℝ)
    (w : Ω) (c : ℝ≥0) (hc : diffusionExit Y r w = c) :
    r ≤ ‖Y c w‖ ∨ (0 < c ∧ r ≤ ‖Function.leftLim (fun v => Y v w) c‖) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  set r' := (‖Y c w‖ + r) / 2 with hr'
  have hr'r : r' < r := by rw [hr']; linarith
  have hlt' : ‖Y c w‖ < r' := by rw [hr']; linarith
  have hev : ∀ᶠ u in 𝓝[Set.Ici c] c, ‖Y u w‖ < r' :=
    (continuous_norm.continuousAt.comp_continuousWithinAt ((hY w).1 c)).eventually
      (Iio_mem_nhds hlt')
  obtain ⟨u', hu', hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
  have hlt : diffusionExit Y r w < (u' : WithTop ℝ≥0) := by
    rw [hc]; exact WithTop.coe_lt_coe.2 hu'
  obtain ⟨x, hx, hxu⟩ := sInf_lt_iff.1 hlt
  obtain ⟨v, rfl, hv⟩ := hx
  have hcv : c ≤ v := by
    have : diffusionExit Y r w ≤ (v : WithTop ℝ≥0) := sInf_le ⟨v, rfl, hv⟩
    rw [hc] at this; exact_mod_cast this
  have hvu : v < u' := by exact_mod_cast hxu
  rcases hcv.eq_or_lt with heq | hgt
  · subst heq
    rcases hv with hv | ⟨hv0, hv⟩
    · linarith
    · linarith [h2 hv0]
  · rcases hv with hv | ⟨hv0, hv⟩
    · have := hsub ⟨hcv, hvu⟩
      simp only [Set.mem_setOf_eq] at this
      linarith
    · obtain ⟨L, hL⟩ := (hY w).2 v hv0
      have : (𝓝[<] v).NeBot := nhdsLT_neBot_of_exists_lt ⟨c, hgt⟩
      rw [leftLim_eq_of_tendsto hL] at hv
      have hle : ‖L‖ ≤ r' := by
        refine le_of_tendsto hL.norm ?_
        filter_upwards [Ioo_mem_nhdsLT hgt] with u hu
        exact (hsub ⟨hu.1.le, hu.2.trans hvu⟩).le
      linarith

lemma leftLim_norm_le {E : Type*} [NormedAddCommGroup E] (y : ℝ≥0 → E) (u : ℝ≥0) (hu : 0 < u)
    (hy : ∃ L, Tendsto y (𝓝[<] u) (𝓝 L)) (S : ℝ) (h : ∀ v < u, ‖y v‖ ≤ S) :
    ‖Function.leftLim y u‖ ≤ S := by
  obtain ⟨L, hL⟩ := hy
  haveI : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu⟩
  rw [leftLim_eq_of_tendsto hL]
  refine le_of_tendsto hL.norm ?_
  filter_upwards [self_mem_nhdsWithin] with v hv using h v hv

lemma jump_sup_ne_top {E : Type*} [NormedAddCommGroup E] (Y : ℝ≥0 → Ω → E)
    (hY : HasCadlagPaths Y) (p : ℕ) (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (w : Ω) :
    (⨆ t : {t : ℝ≥0 // 0 < t ∧ t ≤ T ∧ (t : WithTop ℝ≥0) ≤ τ w},
      ENNReal.ofReal (‖Y t.val w - Function.leftLim (fun s => Y s w) t.val‖ ^ p)) ≠ ∞ := by
  obtain ⟨R, hR⟩ := cadlag_bdd ((hY w).1) ((hY w).2) T
  have hb : ∀ u ≤ T, ‖Y u w‖ ≤ R := fun u hu => hR ⟨u, Set.mem_Iic.2 hu, rfl⟩
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := (2 * R) ^ p)) (iSup_le fun t => ?_)
  obtain ⟨t, ht0, htT, -⟩ := t
  apply ENNReal.ofReal_le_ofReal
  have h1 := hb t htT
  have h2 : ‖Function.leftLim (fun s => Y s w) t‖ ≤ R :=
    leftLim_norm_le _ t ht0 ((hY w).2 t ht0) R fun v hv => hb v (hv.le.trans htT)
  have h3 : ‖Y t w - Function.leftLim (fun s => Y s w) t‖ ≤ 2 * R :=
    (norm_sub_le _ _).trans (by linarith)
  exact pow_le_pow_left₀ (norm_nonneg _) h3 p

lemma jump_le_sup {E : Type*} [NormedAddCommGroup E] (Y : ℝ≥0 → Ω → E) (hY : HasCadlagPaths Y)
    (p : ℕ) (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (w : Ω) (v : ℝ≥0) (hv0 : 0 < v) (hvT : v ≤ T)
    (hvτ : (v : WithTop ℝ≥0) ≤ τ w) :
    ‖Y v w - Function.leftLim (fun s => Y s w) v‖ ^ p ≤
      (⨆ t : {t : ℝ≥0 // 0 < t ∧ t ≤ T ∧ (t : WithTop ℝ≥0) ≤ τ w},
        ENNReal.ofReal (‖Y t.val w - Function.leftLim (fun s => Y s w) t.val‖ ^ p)).toReal := by
  rw [← ENNReal.ofReal_le_iff_le_toReal (jump_sup_ne_top Y hY p T τ w)]
  exact le_iSup (fun t : {t : ℝ≥0 // 0 < t ∧ t ≤ T ∧ (t : WithTop ℝ≥0) ≤ τ w} =>
    ENNReal.ofReal (‖Y t.val w - Function.leftLim (fun s => Y s w) t.val‖ ^ p)) ⟨v, hv0, hvT, hvτ⟩

lemma abs_dI_le (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg : Continuous g)
    (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (hxr : ∀ t, ContinuousWithinAt x (Set.Ici t) t)
    (hxl : ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto x (𝓝[<] t) (𝓝 a)) (θ : WithTop ℝ≥0) (r : ℝ)
    (hxθ : ∀ v : ℝ≥0, (v : WithTop ℝ≥0) < θ → ‖x v‖ < r) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ z, ‖z‖ ≤ r → |g z| ≤ C) (u u' : ℝ≥0) (huu : u ≤ u') :
    |stp (fun u : ℝ≥0 => ∫ v in (0 : ℝ)..(u : ℝ), g (x v.toNNReal)) θ u' -
      stp (fun u : ℝ≥0 => ∫ v in (0 : ℝ)..(u : ℝ), g (x v.toNNReal)) θ u| ≤
      C * ((u' : ℝ) - u) := by
  have hg' : ∀ a' b' : ℝ, IntervalIntegrable (fun v : ℝ => g (x v.toNNReal)) volume a' b' :=
    fun a' b' => intervalIntegrable_path hxr hxl hg a' b'
  set S : Set ℝ := {v : ℝ | (v.toNNReal : WithTop ℝ≥0) < θ}
  have hgS : ∀ a' b', IntervalIntegrable (S.indicator (fun v : ℝ => g (x v.toNNReal)))
      volume a' b' := by
    intro a' b'; have h := hg' a' b'; rw [intervalIntegrable_iff] at h ⊢
    exact h.indicator (measurableSet_before θ)
  rw [stp_integral_eq _ hg', stp_integral_eq _ hg',
    intervalIntegral.integral_interval_sub_left (hgS _ _) (hgS _ _)]
  have hle : (u : ℝ) ≤ u' := by exact_mod_cast huu
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (u : ℝ))
    (b := (u' : ℝ)) (C := C)
    (f := S.indicator (fun v : ℝ => g (x v.toNNReal))) (fun v _ => by
      by_cases hv : v ∈ S
      · rw [Set.indicator_of_mem hv, Real.norm_eq_abs]
        exact hC _ (hxθ _ hv).le
      · rw [Set.indicator_of_notMem hv, norm_zero]; exact hC0)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hle)] at this
  exact this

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

lemma real_aux1 {ι D x J : ℝ} (hι : 0 < ι) (hx0 : 0 ≤ x) (hxJ : x ^ 2 ≤ J)
    (hD : |D| ≤ ι + x) : |D| ≤ 2 * ι + J / ι ∧ D ^ 2 ≤ 2 * ι ^ 2 + 2 * J := by
  have h1 : x * ι ≤ ι ^ 2 + J := by nlinarith [sq_nonneg (x - ι)]
  have h2 : x - ι ≤ J / ι := by rw [le_div_iff₀ hι]; nlinarith
  refine ⟨by linarith, ?_⟩
  have h3 : D ^ 2 ≤ (ι + x) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hD 2
  nlinarith [sq_nonneg (ι - x)]

lemma yz_eq {β : Type*} (X : ℝ≥0 → Ω → β) (τ θ : Ω → WithTop ℝ≥0) (w : Ω) (t : ℝ≥0)
    (hθτ : θ w ≤ τ w) (h : ¬ θ w < min (τ w) t) (u : ℝ≥0) (hu : u ≤ t) :
    stoppedProcess X τ u w = stoppedProcess X θ u w := by
  have : min (u : WithTop ℝ≥0) (τ w) = min (u : WithTop ℝ≥0) (θ w) := by
    push Not at h
    apply le_antisymm
    · refine le_min (min_le_left _ _) ?_
      calc min (u : WithTop ℝ≥0) (τ w) ≤ min (t : WithTop ℝ≥0) (τ w) :=
            min_le_min_right _ (by exact_mod_cast hu)
        _ = min (τ w) t := min_comm _ _
        _ ≤ θ w := h
    · exact min_le_min_left _ hθτ
  simp only [stoppedProcess, this]

lemma martK_eq (f : EuclideanSpace ℝ (Fin d) → ℝ) (X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (A : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (θ : Ω → WithTop ℝ≥0) (w : Ω) (s t : ℝ≥0)
    (N k : ℕ) :
    martK f (fun u => X u w) (fun u => B u w) (fun u => A u w) (θ w) s t N k =
      ∑ i, pd f i (stoppedProcess X θ (gp s t N k) w) *
        (stoppedProcess (fun t w => X t w i - B t w i) θ (gp s t N (k + 1)) w -
          stoppedProcess (fun t w => X t w i - B t w i) θ (gp s t N k) w) +
      (1 / 2) * ∑ i, ∑ j, pd2 f i j (stoppedProcess X θ (gp s t N k) w) *
        ((stoppedProcess (fun t w => X t w i - B t w i) θ (gp s t N (k + 1)) w -
            stoppedProcess (fun t w => X t w i - B t w i) θ (gp s t N k) w) *
          (stoppedProcess (fun t w => X t w j - B t w j) θ (gp s t N (k + 1)) w -
            stoppedProcess (fun t w => X t w j - B t w j) θ (gp s t N k) w) -
          (stoppedProcess (fun t w => A t w i j) θ (gp s t N (k + 1)) w -
            stoppedProcess (fun t w => A t w i j) θ (gp s t N k) w)) := by
  have e : ∀ i, dZ (fun u => X u w) (θ w) s t N k i - dB (fun u => B u w) (θ w) s t N k i =
      stoppedProcess (fun t w => X t w i - B t w i) θ (gp s t N (k + 1)) w -
        stoppedProcess (fun t w => X t w i - B t w i) θ (gp s t N k) w := by
    intro i; simp only [dZ, dB, stp, stoppedProcess, PiLp.sub_apply]; ring
  simp only [martK, e]; rfl

lemma abs_int_le_indicator (P : Measure Ω) [IsFiniteMeasure P] {g : Ω → ℝ} (hg : Integrable g P) (S : Set Ω)
    (hS : MeasurableSet S) (c : ℝ) (hle : ∀ w, |g w| ≤ S.indicator (fun _ => c) w) :
    |∫ w, g w ∂P| ≤ c * P.real S := by
  calc |∫ w, g w ∂P| ≤ ∫ w, |g w| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ w, S.indicator (fun _ => c) w ∂P := by
        refine integral_mono hg.abs ?_ hle
        exact (integrable_const c).indicator hS
    _ = c * P.real S := by rw [integral_indicator_const _ hS, smul_eq_mul, mul_comm]

end k2e

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section k2f
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

lemma real_aux2 {D1 D2 ι J : ℝ} (h1 : |D1| ≤ 2 * ι + J / ι) (h2 : D1 ^ 2 ≤ 2 * ι ^ 2 + 2 * J)
    (h3 : |D2| ≤ 2 * ι + J / ι) (h4 : D2 ^ 2 ≤ 2 * ι ^ 2 + 2 * J) :
    |D1 - D2| ≤ 2 * (2 * ι + J / ι) ∧ (D1 - D2) ^ 2 ≤ 8 * ι ^ 2 + 8 * J := by
  refine ⟨(abs_sub _ _).trans (by linarith), ?_⟩
  nlinarith [sq_nonneg (D1 + D2)]

lemma sum_mul_aux (p m : Fin d → ℝ) (q n : Fin d → Fin d → ℝ) (h : ℝ) :
    ∑ i, h * p i * m i + 1 / 2 * ∑ i, ∑ j, h * q i j * n i j =
      (∑ i, p i * m i + 1 / 2 * ∑ i, ∑ j, q i j * n i j) * h := by
  rw [add_mul, Finset.sum_mul, mul_assoc, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · congr 1
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring

end k2f

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section k2s
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

end k2s

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section gen
variable {d : ℕ}

end gen

end EthierKurtz.K2aux

open EthierKurtz EthierKurtz.K2aux
set_option maxHeartbeats 10000000 in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ha : Continuous a)
    (hb : Continuous b) (P : Measure Ω) [IsProbabilityMeasure P]
    (X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (A : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ℱ : Filtration ℝ≥0 mΩ)
    (hXad : ∀ t, Measurable[ℱ t] (X t)) (hBad : ∀ t, Measurable[ℱ t] (B t))
    (hAad : ∀ t i j, Measurable[ℱ t] (fun w => A t w i j))
    (hXpath : HasCadlagPaths X) (hBpath : HasCadlagPaths B)
    (hApath : ∀ i j, HasCadlagPaths (fun t w => A t w i j))
    (r : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f)
    (ρ : ℝ) (hρr : ρ < r) (hvan : ∀ z, ρ < ‖z‖ → diffusionMatrixOperator a b f z = 0)
    (C0 C1 C2 Cb Ca G : ℝ) (hC0 : ∀ z, |f z| ≤ C0) (hC1 : ∀ z, ‖fderiv ℝ f z‖ ≤ C1)
    (hC2 : ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C2)
    (hCb : ∀ z, ‖z‖ ≤ r → ‖b z‖ ≤ Cb) (hCa : ∀ z, ‖z‖ ≤ r → ∀ i j, |a z i j| ≤ Ca)
    (hG : ∀ z, |diffusionMatrixOperator a b f z| ≤ G)
    (ε ω1 ω2 : ℝ) (hε : 0 < ε)
    (hω1 : ∀ z z', dist z z' ≤ ε → ‖fderiv ℝ f z - fderiv ℝ f z'‖ ≤ ω1)
    (hω2 : ∀ z z', dist z z' ≤ 2 * ε →
      ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) z'‖ ≤ ω2)
    (hCbp : 0 ≤ Cb) (hCap : 0 ≤ Ca) (hω1p : 0 ≤ ω1)
    (s t : ℝ≥0) (hst : s ≤ t) (N : ℕ) (hN : 0 < N) (ι : ℝ) (hι : 0 < ι)
    (H : Ω → ℝ) (hH : StronglyMeasurable[ℱ s] H) (CH : ℝ) (hCH : ∀ w, |H w| ≤ CH)
    (hJX : expectedStoppedMaxJump P X 2 t (diffusionExit X r) ≠ ∞)
    (hJB : expectedStoppedMaxJump P B 2 t (diffusionExit X r) ≠ ∞)
    (hJA : ∀ i j, expectedStoppedMaxJump P (fun t w => A t w i j) 1 t (diffusionExit X r) ≠ ∞)
    (θ : Ω → WithTop ℝ≥0) (hθ : IsStoppingTime ℱ θ)
    (hθτ : ∀ w, θ w ≤ diffusionExit X r w) (hθt : ∀ w, θ w ≤ t)
    (F : Set Ω) (hF : MeasurableSet[ℱ 0] F) (hθF : ∀ w, w ∉ F → θ w = 0)
    (hDB : ∀ w ∈ F, ∀ i (v : ℝ≥0), (v : WithTop ℝ≥0) ≤ θ w →
      |B v w i - ∫ u in (0 : ℝ)..(v : ℝ), b (X u.toNNReal w) i| ≤
        ι + (if 0 < v then ‖B v w - Function.leftLim (fun u => B u w) v‖ else 0))
    (hDA : ∀ w ∈ F, ∀ i j (v : ℝ≥0), (v : WithTop ℝ≥0) ≤ θ w →
      |A v w i j - ∫ u in (0 : ℝ)..(v : ℝ), a (X u.toNNReal w) i j| ≤
        ι + (if 0 < v then ‖A v w i j - Function.leftLim (fun u => A u w i j) v‖ else 0))
    (hgrid : ∀ w, ∀ k < N, ∀ v : ℝ≥0, gp s t N k ≤ v → v < gp s t N (k + 1) →
      (v : WithTop ℝ≥0) < θ w → ‖X v w - X (gp s t N k) w‖ ≤ ε)
    (hMθ : ∀ i, Martingale (stoppedProcess (fun t w => X t w i - B t w i) θ) ℱ P)
    (hMMθ : ∀ i j, Martingale (stoppedProcess (fun t w => (X t w i - B t w i) *
      (X t w j - B t w j) - A t w i j) θ) ℱ P)
    (PB : ℝ) (hPB : P.real {w | θ w < min (diffusionExit X r w) t} ≤ PB) :
    |∫ w, (f (stoppedProcess X (diffusionExit X r) t w) -
        f (stoppedProcess X (diffusionExit X r) s w) -
        ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f
          (stoppedProcess X (diffusionExit X r) u.toNNReal w)) * H w ∂P| ≤
      CH * (k2base d C1 C2 Cb Ca G ω1 ω2 ε r ρ ((t : ℝ) - s) N ι
        (expectedStoppedMaxJump P X 2 t (diffusionExit X r)).toReal
        (expectedStoppedMaxJump P B 2 t (diffusionExit X r)).toReal
        (∑ i, ∑ j, (expectedStoppedMaxJump P (fun t w => A t w i j) 1 t
          (diffusionExit X r)).toReal) +
        (((t : ℝ) - s) * G + 2 * (2 * C0 + ((t : ℝ) - s) * G)) * PB) := by
  classical
  set τ : Ω → WithTop ℝ≥0 := diffusionExit X r with hτdef
  have hτST : IsStoppingTime ℱ τ := diffusionExit_isStoppingTime ℱ X hXad hXpath r
  set T : ℝ := (t : ℝ) - s with hTdef
  have hT0 : 0 ≤ T := sub_nonneg.2 (by exact_mod_cast hst)
  have hTc : (((t - s : ℝ≥0)) : ℝ) = T := by rw [hTdef, NNReal.coe_sub hst]
  have hne : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := measure_univ (μ := P)
    rw [Set.univ_eq_empty_iff.2 h, measure_empty] at h1
    exact zero_ne_one h1
  have hCH0 : 0 ≤ CH := (abs_nonneg _).trans (hCH (Classical.arbitrary Ω))
  have hC0p : 0 ≤ C0 := (abs_nonneg _).trans (hC0 0)
  have hC1p : 0 ≤ C1 := (norm_nonneg (fderiv ℝ f 0)).trans (hC1 0)
  have hC2p : 0 ≤ C2 := (norm_nonneg (fderiv ℝ (fderiv ℝ f) 0)).trans (hC2 0)
  have hGp : 0 ≤ G := (abs_nonneg _).trans (hG 0)
  have hω2p : 0 ≤ ω2 := (norm_nonneg (fderiv ℝ (fderiv ℝ f) 0 - fderiv ℝ (fderiv ℝ f) 0)).trans
    (hω2 0 0 (by rw [dist_self]; linarith))
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hrρ : 0 < (r - ρ) ^ 2 := by have : 0 < r - ρ := by linarith
                                   positivity
  have hproj : ∀ i : Fin d, Continuous (fun x : EuclideanSpace ℝ (Fin d) => x i) :=
    fun i => PiLp.continuous_apply 2 _ i
  have hgb : ∀ i, Continuous (fun x : EuclideanSpace ℝ (Fin d) => b x i) :=
    fun i => (hproj i).comp hb
  have hga : ∀ i j, Continuous (fun x : EuclideanSpace ℝ (Fin d) => a x i j) :=
    fun i j => (continuous_apply j).comp ((continuous_apply i).comp ha)
  have hF' : MeasurableSet F := ℱ.le 0 _ hF
  have hxθ : ∀ w (v : ℝ≥0), (v : WithTop ℝ≥0) < θ w → ‖X v w‖ < r := fun w v hv =>
    norm_lt_of_lt_exit X r w v (lt_of_lt_of_le hv (hθτ w))
  have hmt0 : ∀ w, w ∉ F → ∀ u : ℝ≥0, (min (u : WithTop ℝ≥0) (θ w)).untopA = 0 := by
    intro w hw u
    have h2 := mtime_le_tau u (θ w)
    rw [hθF w hw] at h2 ⊢
    exact nonpos_iff_eq_zero.1 (by exact_mod_cast h2)
  have hmtt : ∀ w (u : ℝ≥0), ((min (u : WithTop ℝ≥0) (θ w)).untopA : WithTop ℝ≥0) ≤ t :=
    fun w u => (mtime_le_tau u (θ w)).trans (hθt w)
  have hmtτ : ∀ w (u : ℝ≥0), ((min (u : WithTop ℝ≥0) (θ w)).untopA : WithTop ℝ≥0) ≤ τ w :=
    fun w u => (mtime_le_tau u (θ w)).trans (hθτ w)
  -- jump functionals
  set JXs : Ω → ℝ≥0∞ := fun w => ⨆ t' : {t' : ℝ≥0 // 0 < t' ∧ t' ≤ t ∧
      (t' : WithTop ℝ≥0) ≤ τ w},
      ENNReal.ofReal (‖X t'.val w - Function.leftLim (fun s => X s w) t'.val‖ ^ 2) with hJXs
  set JBs : Ω → ℝ≥0∞ := fun w => ⨆ t' : {t' : ℝ≥0 // 0 < t' ∧ t' ≤ t ∧
      (t' : WithTop ℝ≥0) ≤ τ w},
      ENNReal.ofReal (‖B t'.val w - Function.leftLim (fun s => B s w) t'.val‖ ^ 2) with hJBs
  set JAs : Fin d → Fin d → Ω → ℝ≥0∞ := fun i j w => ⨆ t' : {t' : ℝ≥0 // 0 < t' ∧ t' ≤ t ∧
      (t' : WithTop ℝ≥0) ≤ τ w},
      ENNReal.ofReal (‖A t'.val w i j - Function.leftLim (fun s => A s w i j) t'.val‖ ^ 1)
    with hJAs
  have hJXe : expectedStoppedMaxJump P X 2 t τ = ∫⁻ w, JXs w ∂P := rfl
  have hJBe : expectedStoppedMaxJump P B 2 t τ = ∫⁻ w, JBs w ∂P := rfl
  have hJAe : ∀ i j, expectedStoppedMaxJump P (fun t w => A t w i j) 1 t τ =
      ∫⁻ w, JAs i j w ∂P := fun i j => rfl
  have hJX' : ∫⁻ w, JXs w ∂P ≠ ∞ := hJX
  have hJB' : ∫⁻ w, JBs w ∂P ≠ ∞ := hJB
  have hJA' : ∀ i j, ∫⁻ w, JAs i j w ∂P ≠ ∞ := hJA
  have hJXb : ∀ w (v : ℝ≥0), 0 < v → v ≤ t → (v : WithTop ℝ≥0) ≤ τ w →
      ‖X v w - Function.leftLim (fun s => X s w) v‖ ^ 2 ≤ (JXs w).toReal :=
    fun w v h0 h1 h2 => jump_le_sup X hXpath 2 t τ w v h0 h1 h2
  have hJBb : ∀ w (v : ℝ≥0), 0 < v → v ≤ t → (v : WithTop ℝ≥0) ≤ τ w →
      ‖B v w - Function.leftLim (fun s => B s w) v‖ ^ 2 ≤ (JBs w).toReal :=
    fun w v h0 h1 h2 => jump_le_sup B hBpath 2 t τ w v h0 h1 h2
  have hJAb : ∀ i j w (v : ℝ≥0), 0 < v → v ≤ t → (v : WithTop ℝ≥0) ≤ τ w →
      ‖A v w i j - Function.leftLim (fun s => A s w i j) v‖ ^ 1 ≤ (JAs i j w).toReal :=
    fun i j w v h0 h1 h2 => jump_le_sup (fun t w => A t w i j) (hApath i j) 1 t τ w v h0 h1 h2
  -- discrepancy bounds
  have hDBb : ∀ w ∈ F, ∀ i (v : ℝ≥0), (v : WithTop ℝ≥0) ≤ θ w →
      |B v w i - ∫ u in (0 : ℝ)..(v : ℝ), b (X u.toNNReal w) i| ≤ 2 * ι + (JBs w).toReal / ι ∧
      (B v w i - ∫ u in (0 : ℝ)..(v : ℝ), b (X u.toNNReal w) i) ^ 2 ≤
        2 * ι ^ 2 + 2 * (JBs w).toReal := by
    intro w hw i v hv
    refine real_aux1 hι (x := if 0 < v then ‖B v w - Function.leftLim (fun u => B u w) v‖
      else 0) ?_ ?_ (hDB w hw i v hv)
    · split_ifs
      · exact norm_nonneg _
      · exact le_rfl
    · split_ifs with h0
      · exact hJBb w v h0 (by exact_mod_cast (hv.trans (hθt w))) (hv.trans (hθτ w))
      · rw [sq, zero_mul]; exact ENNReal.toReal_nonneg
  have hDAb : ∀ w ∈ F, ∀ i j (v : ℝ≥0), (v : WithTop ℝ≥0) ≤ θ w →
      |A v w i j - ∫ u in (0 : ℝ)..(v : ℝ), a (X u.toNNReal w) i j| ≤
        ι + (JAs i j w).toReal := by
    intro w hw i j v hv
    refine (hDA w hw i j v hv).trans (add_le_add le_rfl ?_)
    split_ifs with h0
    · have := hJAb i j w v h0 (by exact_mod_cast (hv.trans (hθt w))) (hv.trans (hθτ w))
      rwa [pow_one] at this
    · exact ENNReal.toReal_nonneg
  have hstp0 : ∀ w (g : ℝ≥0 → ℝ), stp g (θ w) 0 = g 0 := by
    intro w g; unfold stp; rw [nonpos_iff_eq_zero.1 (mtime_le 0 (θ w))]
  have hIAv : ∀ w i j (v : ℝ≥0), (v : WithTop ℝ≥0) ≤ θ w →
      |∫ u in (0 : ℝ)..(v : ℝ), a (X u.toNNReal w) i j| ≤ Ca * t := by
    intro w i j v hv
    have h := abs_dI_le (fun z => a z i j) (hga i j) (fun u => X u w) ((hXpath w).1)
      ((hXpath w).2) (θ w) r (hxθ w) Ca hCap (fun z hz => hCa z hz i j) 0 v (by positivity)
    rw [stp_of_le _ _ _ hv, hstp0] at h
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, sub_zero] at h
    have hvt : (v : ℝ) ≤ t := by exact_mod_cast (hv.trans (hθt w))
    exact h.trans (mul_le_mul_of_nonneg_left hvt hCap)
  -- measurability of stopped quantities
  have hZad : ∀ u, Measurable[ℱ u] (stoppedProcess X θ u) :=
    stopped_adapted hXad (fun ω u => (hXpath ω).1 u) hθ
  have hZm : ∀ u, Measurable (stoppedProcess X θ u) := fun u => (hZad u).mono (ℱ.le u) le_rfl
  have hBθm : ∀ u, Measurable (stoppedProcess B θ u) := fun u =>
    (stopped_adapted hBad (fun ω u => (hBpath ω).1 u) hθ u).mono (ℱ.le u) le_rfl
  have hAθm : ∀ i j u, Measurable (stoppedProcess (fun t w => A t w i j) θ u) := fun i j u =>
    (stopped_adapted (fun t => hAad t i j) (fun ω u => (hApath i j ω).1 u) hθ u).mono
      (ℱ.le u) le_rfl
  set IB : Fin d → ℝ≥0 → Ω → ℝ := fun i u w => ∫ v in (0 : ℝ)..(u : ℝ), b (X v.toNNReal w) i
    with hIBdef
  set IA : Fin d → Fin d → ℝ≥0 → Ω → ℝ :=
    fun i j u w => ∫ v in (0 : ℝ)..(u : ℝ), a (X v.toNNReal w) i j with hIAdef
  have hIBm : ∀ i u, Measurable[ℱ u] (IB i u) := fun i u =>
    integral_proc_meas ℱ X hXad hXpath _ (hgb i) u
  have hIAm : ∀ i j u, Measurable[ℱ u] (IA i j u) := fun i j u =>
    integral_proc_meas ℱ X hXad hXpath _ (hga i j) u
  have hIBc : ∀ i w, Continuous (fun u : ℝ≥0 => IB i u w) := fun i w =>
    (intervalIntegral.continuous_primitive (fun a' b' => intervalIntegrable_path
      ((hXpath w).1) ((hXpath w).2) (hgb i) a' b') 0).comp NNReal.continuous_coe
  have hIAc : ∀ i j w, Continuous (fun u : ℝ≥0 => IA i j u w) := fun i j w =>
    (intervalIntegral.continuous_primitive (fun a' b' => intervalIntegrable_path
      ((hXpath w).1) ((hXpath w).2) (hga i j) a' b') 0).comp NNReal.continuous_coe
  have hIBθm : ∀ i u, Measurable (stoppedProcess (IB i) θ u) := fun i u =>
    (stopped_adapted (hIBm i) (fun ω u => (hIBc i ω).continuousWithinAt) hθ u).mono
      (ℱ.le u) le_rfl
  have hIAθm : ∀ i j u, Measurable (stoppedProcess (IA i j) θ u) := fun i j u =>
    (stopped_adapted (hIAm i j) (fun ω u => (hIAc i j ω).continuousWithinAt) hθ u).mono
      (ℱ.le u) le_rfl
  have hdBm : ∀ k i, Measurable (fun w => dB (fun u => B u w) (θ w) s t N k i) := fun k i =>
    ((hproj i).measurable.comp (hBθm _)).sub ((hproj i).measurable.comp (hBθm _))
  have hdIBm : ∀ k i, Measurable (fun w => dIB b (fun u => X u w) (θ w) s t N k i) :=
    fun k i => (hIBθm i _).sub (hIBθm i _)
  have hdAm : ∀ k i j, Measurable (fun w => dA (fun u => A u w) (θ w) s t N k i j) :=
    fun k i j => (hAθm i j _).sub (hAθm i j _)
  have hdIAm : ∀ k i j, Measurable (fun w => dIA a (fun u => X u w) (θ w) s t N k i j) :=
    fun k i j => (hIAθm i j _).sub (hIAθm i j _)
  have hdZm : ∀ k, Measurable (fun w => dZ (fun u => X u w) (θ w) s t N k) := fun k =>
    (hZm _).sub (hZm _)
  -- per-step bounds
  have hdBe : ∀ w k i, dB (fun u => B u w) (θ w) s t N k i -
      dIB b (fun u => X u w) (θ w) s t N k i =
      (B (min ((gp s t N (k + 1) : ℝ≥0) : WithTop ℝ≥0) (θ w)).untopA w i -
        ∫ v in (0 : ℝ)..(((min ((gp s t N (k + 1) : ℝ≥0) : WithTop ℝ≥0) (θ w)).untopA : ℝ≥0) : ℝ),
          b (X v.toNNReal w) i) -
      (B (min ((gp s t N k : ℝ≥0) : WithTop ℝ≥0) (θ w)).untopA w i -
        ∫ v in (0 : ℝ)..(((min ((gp s t N k : ℝ≥0) : WithTop ℝ≥0) (θ w)).untopA : ℝ≥0) : ℝ),
          b (X v.toNNReal w) i) := by
    intro w k i; simp only [dB, dIB, stp]; ring
  have hdAe : ∀ w k i j, dA (fun u => A u w) (θ w) s t N k i j -
      dIA a (fun u => X u w) (θ w) s t N k i j =
      (A (min ((gp s t N (k + 1) : ℝ≥0) : WithTop ℝ≥0) (θ w)).untopA w i j -
        ∫ v in (0 : ℝ)..(((min ((gp s t N (k + 1) : ℝ≥0) : WithTop ℝ≥0) (θ w)).untopA : ℝ≥0) : ℝ),
          a (X v.toNNReal w) i j) -
      (A (min ((gp s t N k : ℝ≥0) : WithTop ℝ≥0) (θ w)).untopA w i j -
        ∫ v in (0 : ℝ)..(((min ((gp s t N k : ℝ≥0) : WithTop ℝ≥0) (θ w)).untopA : ℝ≥0) : ℝ),
          a (X v.toNNReal w) i j) := by
    intro w k i j; simp only [dA, dIA, stp]; ring
  have hkB : ∀ w k i, |dB (fun u => B u w) (θ w) s t N k i -
      dIB b (fun u => X u w) (θ w) s t N k i| ≤ 2 * (2 * ι + (JBs w).toReal / ι) ∧
      (dB (fun u => B u w) (θ w) s t N k i - dIB b (fun u => X u w) (θ w) s t N k i) ^ 2 ≤
        8 * ι ^ 2 + 8 * (JBs w).toReal := by
    intro w k i
    rw [hdBe]
    by_cases hw : w ∈ F
    · obtain ⟨h1, h2⟩ := hDBb w hw i _ (mtime_le_tau (gp s t N (k + 1)) (θ w))
      obtain ⟨h3, h4⟩ := hDBb w hw i _ (mtime_le_tau (gp s t N k) (θ w))
      exact real_aux2 h1 h2 h3 h4
    · rw [hmt0 w hw (gp s t N (k + 1)), hmt0 w hw (gp s t N k), sub_self, abs_zero]
      exact ⟨by positivity, by nlinarith [ENNReal.toReal_nonneg (a := JBs w), sq_nonneg ι]⟩
  have hkIB : ∀ w k i, |dIB b (fun u => X u w) (θ w) s t N k i| ≤ Cb * (T / N) := by
    intro w k i
    have := abs_dIB_le b hb (fun u => X u w) ((hXpath w).1) ((hXpath w).2) (θ w) r (hxθ w) Cb
      hCbp hCb s t N k i
    rwa [hTc] at this
  have hkA : ∀ w k i j, |dA (fun u => A u w) (θ w) s t N k i j -
      dIA a (fun u => X u w) (θ w) s t N k i j| ≤ 2 * ι + 2 * (JAs i j w).toReal := by
    intro w k i j
    rw [hdAe]
    by_cases hw : w ∈ F
    · have h1 := hDAb w hw i j _ (mtime_le_tau (gp s t N (k + 1)) (θ w))
      have h3 := hDAb w hw i j _ (mtime_le_tau (gp s t N k) (θ w))
      exact (abs_sub _ _).trans (by linarith)
    · rw [hmt0 w hw (gp s t N (k + 1)), hmt0 w hw (gp s t N k), sub_self, abs_zero]
      positivity
  have hB1 : ∀ w k i, |dB (fun u => B u w) (θ w) s t N k i| ≤
      2 * (2 * ι + (JBs w).toReal / ι) + Cb * (T / N) := by
    intro w k i
    have e : dB (fun u => B u w) (θ w) s t N k i = (dB (fun u => B u w) (θ w) s t N k i -
        dIB b (fun u => X u w) (θ w) s t N k i) + dIB b (fun u => X u w) (θ w) s t N k i := by
      ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add (hkB w k i).1 (hkIB w k i))
  have hB2 : ∀ w k i, dB (fun u => B u w) (θ w) s t N k i ^ 2 ≤
      16 * ι ^ 2 + 16 * (JBs w).toReal + 2 * (Cb * (T / N)) ^ 2 := by
    intro w k i
    have e : dB (fun u => B u w) (θ w) s t N k i = (dB (fun u => B u w) (θ w) s t N k i -
        dIB b (fun u => X u w) (θ w) s t N k i) + dIB b (fun u => X u w) (θ w) s t N k i := by
      ring
    have h1 := (hkB w k i).2
    have h2 : dIB b (fun u => X u w) (θ w) s t N k i ^ 2 ≤ (Cb * (T / N)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hkIB w k i) 2
    rw [e]
    nlinarith [sq_nonneg (dB (fun u => B u w) (θ w) s t N k i -
        dIB b (fun u => X u w) (θ w) s t N k i - dIB b (fun u => X u w) (θ w) s t N k i)]
  -- the functionals
  set ΦZ : Ω → ℝ := fun w => f (stoppedProcess X θ t w) - f (stoppedProcess X θ s w) -
      ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (stoppedProcess X θ u.toNNReal w)
    with hΦZ
  set Mf : Ω → ℝ := fun w => ∑ k ∈ Finset.range N,
      martK f (fun u => X u w) (fun u => B u w) (fun u => A u w) (θ w) s t N k with hMf
  set c7 : ℝ := N * (8 * C2 + (1 / 2) * C2 * d) with hc7
  set S3 : Ω → ℝ := fun w => ∑ k ∈ Finset.range N,
      ω2 * ‖dZ (fun u => X u w) (θ w) s t N k‖ ^ 2 with hS3
  set S4 : Ω → ℝ := fun w => ∑ k ∈ Finset.range N, C1 * ∑ i,
      |dB (fun u => B u w) (θ w) s t N k i - dIB b (fun u => X u w) (θ w) s t N k i| with hS4
  set S5 : Ω → ℝ := fun w => ∑ k ∈ Finset.range N, (1 / 2) * C2 * ∑ i, ∑ j,
      |dA (fun u => A u w) (θ w) s t N k i j - dIA a (fun u => X u w) (θ w) s t N k i j|
    with hS5
  set S6 : Ω → ℝ := fun w => ∑ k ∈ Finset.range N, (1 / 2) * C2 *
      (2 * d * ε * betaK (fun u => B u w) (θ w) s t N k +
        (d + 1) * betaK (fun u => B u w) (θ w) s t N k ^ 2) with hS6
  set E2 : Set Ω := {w | θ w < t} ∩ {w | ‖stoppedProcess X θ t w‖ ≤ ρ} with hE2
  set K1 : ℝ := T * (d * ω1 * Cb + (d : ℝ) ^ 2 * Ca * ω2) with hK1
  set Tm : Ω → ℝ := fun w => K1 + T * G * E2.indicator (fun _ => (1 : ℝ)) w +
      (S3 w + S4 w + S5 w + S6 w) with hTm
  have hpw : ∀ w, |ΦZ w - Mf w| ≤ Tm w + c7 * (JXs w).toReal := by
    intro w
    have hJ0 : 0 ≤ (JXs w).toReal := ENNReal.toReal_nonneg
    have hJ : ∀ v : ℝ≥0, 0 < v → v ≤ t → (v : WithTop ℝ≥0) ≤ θ w →
        ‖X v w - Function.leftLim (fun u => X u w) v‖ ^ 2 ≤ (JXs w).toReal :=
      fun v h0 h1 h2 => hJXb w v h0 h1 (h2.trans (hθτ w))
    have h := pathwise_main a b ha hb f hf (fun u => X u w) (fun u => B u w) (fun u => A u w)
      ((hXpath w).1) ((hXpath w).2) (θ w) r (hxθ w) s t hst N hN ε hε (hgrid w) _ hJ0 hJ
      C1 C2 Cb Ca ω1 ω2 G ρ hC1 hC2 hCb hCa hω1 hω2 hCbp hCap hω1p hG hvan
    beta_reduce at h
    have hind : (if θ w < (t : WithTop ℝ≥0) ∧ ‖X (θ w).untopA w‖ ≤ ρ then (1 : ℝ) else 0) =
        E2.indicator (fun _ => (1 : ℝ)) w := by
      by_cases h1 : θ w < (t : WithTop ℝ≥0)
      · have hZ : stoppedProcess X θ t w = X (θ w).untopA w := by
          simp only [stoppedProcess, min_eq_right h1.le]
        by_cases h2 : ‖X (θ w).untopA w‖ ≤ ρ
        · rw [if_pos ⟨h1, h2⟩, Set.indicator_of_mem]
          exact ⟨h1, by rw [Set.mem_setOf_eq, hZ]; exact h2⟩
        · rw [if_neg (fun h => h2 h.2), Set.indicator_of_notMem]
          rintro ⟨-, h3⟩; rw [Set.mem_setOf_eq, hZ] at h3; exact h2 h3
      · rw [if_neg (fun h => h1 h.1), Set.indicator_of_notMem]
        rintro ⟨h3, -⟩; exact h1 h3
    refine h.trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hind]
  -- nonnegativity and measurability
  have hJBr : ∀ w, 0 ≤ (JBs w).toReal := fun w => ENNReal.toReal_nonneg
  have hS3_0 : ∀ w, 0 ≤ S3 w := fun w => Finset.sum_nonneg fun k _ => by positivity
  have hS4_0 : ∀ w, 0 ≤ S4 w := fun w => Finset.sum_nonneg fun k _ => by positivity
  have hS5_0 : ∀ w, 0 ≤ S5 w := fun w => Finset.sum_nonneg fun k _ => by positivity
  have hβ0 : ∀ w k, 0 ≤ betaK (fun u => B u w) (θ w) s t N k := fun w k =>
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hS6_0 : ∀ w, 0 ≤ S6 w := fun w => Finset.sum_nonneg fun k _ => by
    have := hβ0 w k
    positivity
  have hind0 : ∀ w, 0 ≤ E2.indicator (fun _ => (1 : ℝ)) w :=
    fun w => Set.indicator_nonneg (fun _ _ => zero_le_one) w
  have hK10 : 0 ≤ K1 := by positivity
  have hTm0 : ∀ w, 0 ≤ Tm w := fun w => add_nonneg (add_nonneg hK10
    (mul_nonneg (mul_nonneg hT0 hGp) (hind0 w)))
    (add_nonneg (add_nonneg (add_nonneg (hS3_0 w) (hS4_0 w)) (hS5_0 w)) (hS6_0 w))
  have hθlt : MeasurableSet {w | θ w < (t : WithTop ℝ≥0)} :=
    hθ.measurableSpace_le _ (hθ.measurableSet_lt' t)
  have hE2m : MeasurableSet E2 :=
    hθlt.inter (measurableSet_le (hZm t).norm measurable_const)
  have hβm : ∀ k, Measurable (fun w => betaK (fun u => B u w) (θ w) s t N k) := fun k =>
    Finset.measurable_sum _ fun i _ => continuous_abs.measurable.comp (hdBm k i)
  have hS3m : Measurable S3 := Finset.measurable_sum _ fun k _ =>
    ((hdZm k).norm.pow_const 2).const_mul ω2
  have hS4m : Measurable S4 := Finset.measurable_sum _ fun k _ =>
    (Finset.measurable_sum _ fun i _ =>
      continuous_abs.measurable.comp ((hdBm k i).sub (hdIBm k i))).const_mul C1
  have hS5m : Measurable S5 := Finset.measurable_sum _ fun k _ =>
    (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      continuous_abs.measurable.comp ((hdAm k i j).sub (hdIAm k i j))).const_mul _
  have hS6m : Measurable S6 := Finset.measurable_sum _ fun k _ =>
    ((((hβm k).const_mul _)).add (((hβm k).pow_const 2).const_mul _)).const_mul _
  have hT2m : Measurable (fun w => E2.indicator (fun _ => (1 : ℝ)) w) :=
    measurable_const.indicator hE2m
  have hTmm : Measurable Tm :=
    ((measurable_const.add (hT2m.const_mul _))).add (((hS3m.add hS4m).add hS5m).add hS6m)
  -- S4
  have hS4b := int_bound_jump P hS4m.aestronglyMeasurable JBs hJB'
    (C1 * d * (2 * N * (2 * ι))) (C1 * d * (2 * N / ι)) (by positivity) (by positivity)
    (fun w => by
      rw [abs_of_nonneg (hS4_0 w)]
      calc S4 w ≤ ∑ k ∈ Finset.range N, C1 * ∑ i : Fin d, 2 * (2 * ι + (JBs w).toReal / ι) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ => (hkB w k i).1) hC1p
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            ring)
  -- S6
  have hS6b := int_bound_jump P hS6m.aestronglyMeasurable JBs hJB'
    ((1 / 2) * C2 * (2 * d * ε * (d * Cb * T + 2 * N * d * (2 * ι)) +
      (d + 1) * ((d : ℝ) ^ 2 * (16 * N * ι ^ 2 + 2 * Cb ^ 2 * T ^ 2 / N))))
    ((1 / 2) * C2 * (2 * d * ε * (2 * N * d / ι) + (d + 1) * ((d : ℝ) ^ 2 * (16 * N))))
    (by positivity) (by positivity)
    (fun w => by
      rw [abs_of_nonneg (hS6_0 w)]
      have hb1 : ∀ k, betaK (fun u => B u w) (θ w) s t N k ≤
          d * (2 * (2 * ι + (JBs w).toReal / ι) + Cb * (T / N)) := by
        intro k
        calc betaK (fun u => B u w) (θ w) s t N k ≤
              ∑ i : Fin d, (2 * (2 * ι + (JBs w).toReal / ι) + Cb * (T / N)) :=
              Finset.sum_le_sum fun i _ => hB1 w k i
          _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
      have hb2 : ∀ k, betaK (fun u => B u w) (θ w) s t N k ^ 2 ≤
          d * (d * (16 * ι ^ 2 + 16 * (JBs w).toReal + 2 * (Cb * (T / N)) ^ 2)) := by
        intro k
        have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
          (f := fun i => |dB (fun u => B u w) (θ w) s t N k i|)
        simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at h1
        calc betaK (fun u => B u w) (θ w) s t N k ^ 2 ≤
              d * ∑ i : Fin d, dB (fun u => B u w) (θ w) s t N k i ^ 2 := h1
          _ ≤ d * ∑ i : Fin d, (16 * ι ^ 2 + 16 * (JBs w).toReal + 2 * (Cb * (T / N)) ^ 2) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hB2 w k i)
                (Nat.cast_nonneg d)
          _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
      have hterm : ∀ k ∈ Finset.range N, (1 / 2) * C2 *
          (2 * d * ε * betaK (fun u => B u w) (θ w) s t N k +
            (d + 1) * betaK (fun u => B u w) (θ w) s t N k ^ 2) ≤ (1 / 2) * C2 *
            (2 * d * ε * (d * (2 * (2 * ι + (JBs w).toReal / ι) + Cb * (T / N))) +
              (d + 1) * (d * (d * (16 * ι ^ 2 + 16 * (JBs w).toReal +
                2 * (Cb * (T / N)) ^ 2)))) := by
        intro k _
        have h1 := hb1 k
        have h2 := hb2 k
        have hc : 0 ≤ (1 / 2 : ℝ) * C2 := mul_nonneg (by norm_num) hC2p
        have hd : 0 ≤ 2 * (d : ℝ) * ε := mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg d)) hε.le
        have hd1 : 0 ≤ (d : ℝ) + 1 := add_nonneg (Nat.cast_nonneg d) zero_le_one
        exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 hd)
          (mul_le_mul_of_nonneg_left h2 hd1)) hc
      refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
      ring)
  -- martingale setup
  set Mh : Fin d → ℝ≥0 → Ω → ℝ := fun i => stoppedProcess (fun t w => X t w i - B t w i) θ
    with hMh
  set Ah : Fin d → Fin d → ℝ≥0 → Ω → ℝ := fun i j => stoppedProcess (fun t w => A t w i j) θ
    with hAh
  have hMF : ∀ i u w, w ∉ F → Mh i u w = Mh i 0 w := by
    intro i u w hw
    show X (min (u : WithTop ℝ≥0) (θ w)).untopA w i - B (min (u : WithTop ℝ≥0) (θ w)).untopA w i =
      X (min ((0 : ℝ≥0) : WithTop ℝ≥0) (θ w)).untopA w i -
        B (min ((0 : ℝ≥0) : WithTop ℝ≥0) (θ w)).untopA w i
    rw [hmt0 w hw u, hmt0 w hw 0]
  have hAF : ∀ i j u w, w ∉ F → Ah i j u w = Ah i j 0 w := by
    intro i j u w hw
    show A (min (u : WithTop ℝ≥0) (θ w)).untopA w i j =
      A (min ((0 : ℝ≥0) : WithTop ℝ≥0) (θ w)).untopA w i j
    rw [hmt0 w hw u, hmt0 w hw 0]
  have hYm : ∀ i j, Martingale (fun u w => Mh i u w * Mh j u w - Ah i j u w) ℱ P :=
    fun i j => hMMθ i j
  have hAv : ∀ w ∈ F, ∀ i j (v : ℝ≥0), (v : WithTop ℝ≥0) ≤ θ w →
      |A v w i j| ≤ Ca * t + ι + 1 * (JAs i j w).toReal := by
    intro w hw i j v hv
    have h1 := hDAb w hw i j v hv
    have h2 := hIAv w i j v hv
    have h3 := abs_sub_abs_le_abs_sub (A v w i j)
      (∫ u in (0 : ℝ)..(v : ℝ), a (X u.toNNReal w) i j)
    linarith
  have hc0A : 0 ≤ Ca * (t : ℝ) + ι := add_nonneg (mul_nonneg hCap (NNReal.coe_nonneg t)) hι.le
  have hAint : ∀ i j u, Integrable (F.indicator (Ah i j u)) P := by
    intro i j u
    refine (int_bound_jump P (((hAθm i j u).indicator hF').aestronglyMeasurable) (JAs i j)
      (hJA' i j) (Ca * t + ι) 1 hc0A zero_le_one (fun w => ?_)).1
    by_cases hw : w ∈ F
    · rw [Set.indicator_of_mem hw]
      exact hAv w hw i j _ (mtime_le_tau u (θ w))
    · rw [Set.indicator_of_notMem hw, abs_zero]
      exact add_nonneg hc0A (mul_nonneg zero_le_one ENNReal.toReal_nonneg)
  have hqv : ∀ i k, Integrable (fun w => (Mh i (gp s t N (k + 1)) w - Mh i (gp s t N k) w) ^ 2) P ∧
      ∫ w, (Mh i (gp s t N (k + 1)) w - Mh i (gp s t N k) w) ^ 2 ∂P =
        ∫ w, (Ah i i (gp s t N (k + 1)) w - Ah i i (gp s t N k) w) ∂P ∧
      Integrable (fun w => Ah i i (gp s t N (k + 1)) w - Ah i i (gp s t N k) w) P := fun i k =>
    mart_qv P ℱ Mh Ah F hF hMF hAF hMθ hYm hAint i (gp_mono s t N (Nat.le_succ k))
  -- S3
  set S3a : Ω → ℝ := fun w => ∑ k ∈ Finset.range N, ω2 * ∑ i,
      2 * (Mh i (gp s t N (k + 1)) w - Mh i (gp s t N k) w) ^ 2 with hS3a
  set S3b : Ω → ℝ := fun w => ∑ k ∈ Finset.range N, ω2 * ∑ i,
      2 * dB (fun u => B u w) (θ w) s t N k i ^ 2 with hS3b
  have hS3le : ∀ w, S3 w ≤ S3a w + S3b w := by
    intro w
    have hdZi : ∀ k i, dZ (fun u => X u w) (θ w) s t N k i =
        (Mh i (gp s t N (k + 1)) w - Mh i (gp s t N k) w) + dB (fun u => B u w) (θ w) s t N k i := by
      intro k i; simp only [dZ, dB, stp, Mh, stoppedProcess, PiLp.sub_apply]; ring
    have hnorm : ∀ k, ‖dZ (fun u => X u w) (θ w) s t N k‖ ^ 2 =
        ∑ i, (dZ (fun u => X u w) (θ w) s t N k i) ^ 2 := by
      intro k; rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
    have hterm : ∀ k ∈ Finset.range N, ω2 * ‖dZ (fun u => X u w) (θ w) s t N k‖ ^ 2 ≤
        ω2 * ∑ i, 2 * (Mh i (gp s t N (k + 1)) w - Mh i (gp s t N k) w) ^ 2 +
          ω2 * ∑ i, 2 * dB (fun u => B u w) (θ w) s t N k i ^ 2 := by
      intro k _
      rw [← mul_add, ← Finset.sum_add_distrib, hnorm]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hω2p
      rw [hdZi]
      nlinarith [sq_nonneg ((Mh i (gp s t N (k + 1)) w - Mh i (gp s t N k) w) -
        dB (fun u => B u w) (θ w) s t N k i)]
    exact (Finset.sum_le_sum hterm).trans (le_of_eq Finset.sum_add_distrib)
  have hS3aI : Integrable S3a P := integrable_finset_sum _ fun k _ =>
    (integrable_finset_sum _ fun i _ => ((hqv i k).1.const_mul 2)).const_mul ω2
  have hTel : ∀ i, ∑ k ∈ Finset.range N,
      ∫ w, (Ah i i (gp s t N (k + 1)) w - Ah i i (gp s t N k) w) ∂P =
        ∫ w, (Ah i i t w - Ah i i s w) ∂P := by
    intro i
    rw [← integral_finset_sum _ fun k _ => (hqv i k).2.2]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    rw [Finset.sum_range_sub (fun k => Ah i i (gp s t N k) w), gp_zero, gp_N s t hst N hN]
  have hAtpt : ∀ i w, |Ah i i t w - Ah i i s w| ≤ Ca * T + 2 * ι + 2 * (JAs i i w).toReal := by
    intro i w
    by_cases hw : w ∈ F
    · have h := abs_dI_le (fun z => a z i i) (hga i i) (fun u => X u w) ((hXpath w).1)
        ((hXpath w).2) (θ w) r (hxθ w) Ca hCap (fun z hz => hCa z hz i i) s t hst
      simp only [stp] at h
      rw [← hTdef] at h
      have h1 := hDAb w hw i i _ (mtime_le_tau t (θ w))
      have h3 := hDAb w hw i i _ (mtime_le_tau s (θ w))
      show |A (min (t : WithTop ℝ≥0) (θ w)).untopA w i i -
        A (min (s : WithTop ℝ≥0) (θ w)).untopA w i i| ≤ _
      rw [abs_le] at h h1 h3 ⊢
      constructor <;> linarith [h.1, h.2, h1.1, h1.2, h3.1, h3.2]
    · show |A (min (t : WithTop ℝ≥0) (θ w)).untopA w i i -
        A (min (s : WithTop ℝ≥0) (θ w)).untopA w i i| ≤ _
      rw [hmt0 w hw t, hmt0 w hw s, sub_self, abs_zero]
      exact add_nonneg (add_nonneg (mul_nonneg hCap hT0) (by linarith))
        (mul_nonneg zero_le_two ENNReal.toReal_nonneg)
  have hAtb : ∀ i, ∫ w, (Ah i i t w - Ah i i s w) ∂P ≤
      Ca * T + 2 * ι + 2 * (∫⁻ w, JAs i i w ∂P).toReal := by
    intro i
    have hb := int_bound_jump P (((hAθm i i t).sub (hAθm i i s)).aestronglyMeasurable)
      (JAs i i) (hJA' i i) (Ca * T + 2 * ι) 2 (add_nonneg (mul_nonneg hCap hT0) (by linarith))
      zero_le_two (hAtpt i)
    exact (integral_mono hb.1 hb.1.abs (fun w => le_abs_self _)).trans hb.2
  have hS3ab : ∫ w, S3a w ∂P ≤
      ω2 * (2 * (d * Ca * T + 2 * d * ι + 2 * ∑ i, (∫⁻ w, JAs i i w ∂P).toReal)) := by
    have e1 : ∫ w, S3a w ∂P = ∑ k ∈ Finset.range N, ω2 * ∑ i,
        2 * ∫ w, (Ah i i (gp s t N (k + 1)) w - Ah i i (gp s t N k) w) ∂P := by
      rw [integral_finset_sum _ fun k _ =>
        (integrable_finset_sum _ fun i _ => ((hqv i k).1.const_mul 2)).const_mul ω2]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul, integral_finset_sum _ fun i _ => (hqv i k).1.const_mul 2]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, (hqv i k).2.1]
    have e2 : ∑ k ∈ Finset.range N, ω2 * ∑ i,
        2 * ∫ w, (Ah i i (gp s t N (k + 1)) w - Ah i i (gp s t N k) w) ∂P =
        ω2 * (2 * ∑ i, ∑ k ∈ Finset.range N,
          ∫ w, (Ah i i (gp s t N (k + 1)) w - Ah i i (gp s t N k) w) ∂P) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    rw [e1, e2]
    simp only [hTel]
    calc ω2 * (2 * ∑ i, ∫ w, (Ah i i t w - Ah i i s w) ∂P) ≤
          ω2 * (2 * ∑ i : Fin d, (Ca * T + 2 * ι + 2 * (∫⁻ w, JAs i i w ∂P).toReal)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ => hAtb i) zero_le_two) hω2p
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          ring
  have hS3bm : Measurable S3b := Finset.measurable_sum _ fun k _ =>
    (Finset.measurable_sum _ fun i _ => ((hdBm k i).pow_const 2).const_mul 2).const_mul ω2
  have hS3b0 : ∀ w, 0 ≤ S3b w := fun w => Finset.sum_nonneg fun k _ =>
    mul_nonneg hω2p (Finset.sum_nonneg fun i _ => mul_nonneg zero_le_two (sq_nonneg _))
  have hS3bb := int_bound_jump P hS3bm.aestronglyMeasurable JBs hJB'
    (ω2 * (2 * d * (16 * N * ι ^ 2 + 2 * Cb ^ 2 * T ^ 2 / N))) (ω2 * (2 * d * (16 * N)))
    (by positivity) (by positivity) (fun w => by
      rw [abs_of_nonneg (hS3b0 w)]
      refine (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hB2 w k i) zero_le_two)
          hω2p).trans (le_of_eq ?_)
      simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
      ring)
  have hS3I : Integrable S3 P := Integrable.mono' (hS3aI.add hS3bb.1) hS3m.aestronglyMeasurable
    (Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hS3_0 w)]; exact hS3le w)
  have hS3int : ∫ w, S3 w ∂P ≤ ω2 * (2 * (d * Ca * T + 2 * d * ι + 2 * ∑ i,
      (∫⁻ w, JAs i i w ∂P).toReal)) +
      ω2 * (2 * d * (16 * N * (ι ^ 2 + (∫⁻ w, JBs w ∂P).toReal) + 2 * Cb ^ 2 * T ^ 2 / N)) := by
    calc ∫ w, S3 w ∂P ≤ ∫ w, (S3a w + S3b w) ∂P := integral_mono hS3I (hS3aI.add hS3bb.1) hS3le
      _ = ∫ w, S3a w ∂P + ∫ w, S3b w ∂P := integral_add hS3aI hS3bb.1
      _ ≤ _ := add_le_add hS3ab (((integral_mono hS3bb.1 hS3bb.1.abs
          (fun w => le_abs_self _)).trans hS3bb.2).trans (le_of_eq (by ring)))
  -- S5
  have hS5eq : ∀ w, S5 w = (1 / 2) * C2 * ∑ i, ∑ j, ∑ k ∈ Finset.range N,
      |dA (fun u => A u w) (θ w) s t N k i j - dIA a (fun u => X u w) (θ w) s t N k i j| := by
    intro w
    show ∑ k ∈ Finset.range N, (1 / 2) * C2 * ∑ i, ∑ j,
      |dA (fun u => A u w) (θ w) s t N k i j - dIA a (fun u => X u w) (θ w) s t N k i j| = _
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hgA : ∀ i j, Integrable (fun w => ∑ k ∈ Finset.range N,
      |dA (fun u => A u w) (θ w) s t N k i j - dIA a (fun u => X u w) (θ w) s t N k i j|) P ∧
      ∫ w, abs (∑ k ∈ Finset.range N,
        |dA (fun u => A u w) (θ w) s t N k i j - dIA a (fun u => X u w) (θ w) s t N k i j|) ∂P ≤
        2 * N * ι + 2 * N * (∫⁻ w, JAs i j w ∂P).toReal := fun i j =>
    int_bound_jump P (Finset.measurable_sum _ fun k _ =>
      continuous_abs.measurable.comp ((hdAm k i j).sub (hdIAm k i j))).aestronglyMeasurable
      (JAs i j) (hJA' i j) (2 * N * ι) (2 * N) (by positivity) (by positivity) (fun w => by
        rw [abs_of_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg _)]
        refine (Finset.sum_le_sum fun k _ => hkA w k i j).trans (le_of_eq ?_)
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)
  have hS5I : Integrable S5 P := by
    have : Integrable (fun w => (1 / 2) * C2 * ∑ i, ∑ j, ∑ k ∈ Finset.range N,
        |dA (fun u => A u w) (θ w) s t N k i j - dIA a (fun u => X u w) (θ w) s t N k i j|) P :=
      (integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => (hgA i j).1).const_mul _
    exact this.congr (Eventually.of_forall fun w => (hS5eq w).symm)
  have hS5int : ∫ w, S5 w ∂P ≤ (1 / 2) * C2 * (2 * N * ((d : ℝ) ^ 2 * ι +
      ∑ i, ∑ j, (∫⁻ w, JAs i j w ∂P).toReal)) := by
    rw [integral_congr_ae (Eventually.of_forall hS5eq), integral_const_mul,
      integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => (hgA i j).1]
    have hin : ∀ i, ∫ w, ∑ j, ∑ k ∈ Finset.range N,
        |dA (fun u => A u w) (θ w) s t N k i j - dIA a (fun u => X u w) (θ w) s t N k i j| ∂P =
        ∑ j, ∫ w, ∑ k ∈ Finset.range N,
        |dA (fun u => A u w) (θ w) s t N k i j - dIA a (fun u => X u w) (θ w) s t N k i j| ∂P :=
      fun i => integral_finset_sum _ fun j _ => (hgA i j).1
    simp only [hin]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      ((integral_mono (hgA i j).1 (hgA i j).1.abs fun w => le_abs_self _).trans
        (hgA i j).2)).trans (le_of_eq ?_)) (mul_nonneg (by norm_num) hC2p)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  -- S4, S6 integrals
  have hS4I := hS4b.1
  have hS6I := hS6b.1
  have hS4int : ∫ w, S4 w ∂P ≤ C1 * d * (2 * N * (2 * ι + (∫⁻ w, JBs w ∂P).toReal / ι)) :=
    ((integral_mono hS4I hS4I.abs (fun w => le_abs_self _)).trans hS4b.2).trans
      (le_of_eq (by ring))
  have hS6int : ∫ w, S6 w ∂P ≤ (1 / 2) * C2 * (2 * d * ε * (d * Cb * T + 2 * N * d *
      (2 * ι + (∫⁻ w, JBs w ∂P).toReal / ι)) + (d + 1) * ((d : ℝ) ^ 2 *
        (16 * N * (ι ^ 2 + (∫⁻ w, JBs w ∂P).toReal) + 2 * Cb ^ 2 * T ^ 2 / N))) :=
    ((integral_mono hS6I hS6I.abs (fun w => le_abs_self _)).trans hS6b.2).trans
      (le_of_eq (by ring))
  -- T2 and Tm
  have hT2I : Integrable (fun w => E2.indicator (fun _ => (1 : ℝ)) w) P :=
    (integrable_const (1 : ℝ)).indicator hE2m
  have hT2int : ∫ w, E2.indicator (fun _ => (1 : ℝ)) w ∂P = P.real E2 := by
    rw [integral_indicator_const _ hE2m, smul_eq_mul, mul_one]
  have hTmI : Integrable Tm P := ((integrable_const K1).add (hT2I.const_mul (T * G))).add
    (((hS3I.add hS4I).add hS5I).add hS6I)
  have hTmint : ∫ w, Tm w ∂P = K1 + T * G * P.real E2 +
      (∫ w, S3 w ∂P + ∫ w, S4 w ∂P + ∫ w, S5 w ∂P + ∫ w, S6 w ∂P) := by
    have e1 : ∫ w, Tm w ∂P = ∫ w, (K1 + T * G * E2.indicator (fun _ => (1 : ℝ)) w) ∂P +
        ∫ w, (S3 w + S4 w + S5 w + S6 w) ∂P :=
      integral_add ((integrable_const K1).add (hT2I.const_mul (T * G)))
        (((hS3I.add hS4I).add hS5I).add hS6I)
    have e2 : ∫ w, (K1 + T * G * E2.indicator (fun _ => (1 : ℝ)) w) ∂P =
        ∫ w, K1 ∂P + ∫ w, T * G * E2.indicator (fun _ => (1 : ℝ)) w ∂P :=
      integral_add (integrable_const K1) (hT2I.const_mul (T * G))
    have e3 : ∫ w, (S3 w + S4 w + S5 w + S6 w) ∂P =
        ∫ w, (S3 w + S4 w + S5 w) ∂P + ∫ w, S6 w ∂P :=
      integral_add ((hS3I.add hS4I).add hS5I) hS6I
    have e4 : ∫ w, (S3 w + S4 w + S5 w) ∂P = ∫ w, (S3 w + S4 w) ∂P + ∫ w, S5 w ∂P :=
      integral_add (hS3I.add hS4I) hS5I
    have e5 : ∫ w, (S3 w + S4 w) ∂P = ∫ w, S3 w ∂P + ∫ w, S4 w ∂P := integral_add hS3I hS4I
    rw [e1, e2, e3, e4, e5, integral_const, integral_const_mul, hT2int]
    simp
  -- E2 bound
  have hle1m : MeasurableSet {w | min (τ w) (t : WithTop ℝ≥0) ≤ θ w} :=
    (hτST.min_const t).measurableSpace_le _
      ((hτST.min_const t).measurableSet_le_stopping_time hθ)
  have hBadeq : {w | θ w < min (τ w) (t : WithTop ℝ≥0)} =
      {w | min (τ w) (t : WithTop ℝ≥0) ≤ θ w}ᶜ := by
    ext w; simp [not_le]
  have hBadm : MeasurableSet {w | θ w < min (τ w) (t : WithTop ℝ≥0)} := by
    rw [hBadeq]; exact hle1m.compl
  set E2a : Set Ω := E2 ∩ {w | min (τ w) (t : WithTop ℝ≥0) ≤ θ w} with hE2a
  have hE2am : MeasurableSet E2a := hE2m.inter hle1m
  have hE2sub : E2 ⊆ {w | θ w < min (τ w) (t : WithTop ℝ≥0)} ∪ E2a := by
    intro w hw
    by_cases h : θ w < min (τ w) (t : WithTop ℝ≥0)
    · exact Or.inl h
    · exact Or.inr ⟨hw, not_lt.1 h⟩
  have hE2ab : (r - ρ) ^ 2 * P.real E2a ≤ (∫⁻ w, JXs w ∂P).toReal := by
    have hind : ∀ w, E2a.indicator (fun _ => ENNReal.ofReal ((r - ρ) ^ 2)) w ≤ JXs w := by
      intro w
      by_cases hw : w ∈ E2a
      · rw [Set.indicator_of_mem hw]
        obtain ⟨⟨h1, h2⟩, h3⟩ := hw
        simp only [Set.mem_setOf_eq] at h1 h2 h3
        have hτt : τ w < t := by
          rcases min_lt_iff.1 (lt_of_le_of_lt h3 h1) with h | h
          · exact h
          · exact absurd h (lt_irrefl _)
        have hτθ : τ w ≤ θ w := by
          have := h3; rwa [min_eq_left hτt.le] at this
        have heq : θ w = τ w := le_antisymm (hθτ w) hτθ
        obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1
          (ne_top_of_le_ne_top WithTop.coe_ne_top (hθt w))
        have hτc : τ w = c := by rw [← heq, hc]
        have hct : c < t := by
          have : (c : WithTop ℝ≥0) < t := by rw [hc]; exact h1
          exact_mod_cast this
        have hZc : stoppedProcess X θ t w = X c w := stopped_of_ge X θ w t c hc.symm hct.le
        rw [hZc] at h2
        rcases exit_attained X hXpath r w c hτc with h4 | ⟨h0, h4⟩
        · exact absurd (h4.trans h2) (not_le.2 hρr)
        · have hj : r - ρ ≤ ‖X c w - Function.leftLim (fun s => X s w) c‖ := by
            have := norm_sub_norm_le (Function.leftLim (fun s => X s w) c) (X c w)
            rw [norm_sub_rev] at this
            linarith
          have hsq : (r - ρ) ^ 2 ≤ ‖X c w - Function.leftLim (fun s => X s w) c‖ ^ 2 :=
            pow_le_pow_left₀ (by linarith) hj 2
          exact (ENNReal.ofReal_le_ofReal hsq).trans (le_iSup (fun t' : {t' : ℝ≥0 // 0 < t' ∧
            t' ≤ t ∧ (t' : WithTop ℝ≥0) ≤ τ w} => ENNReal.ofReal
              (‖X t'.val w - Function.leftLim (fun s => X s w) t'.val‖ ^ 2))
            ⟨c, h0, hct.le, by rw [hτc]⟩)
      · rw [Set.indicator_of_notMem hw]; exact zero_le
    have h1 := lintegral_mono (μ := P) hind
    rw [lintegral_indicator_const hE2am] at h1
    have h2 := ENNReal.toReal_mono hJX' h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hrρ.le] at h2
  have hE2b : P.real E2 ≤ PB + (∫⁻ w, JXs w ∂P).toReal / (r - ρ) ^ 2 := by
    refine (measureReal_mono hE2sub).trans ((measureReal_union_le _ _).trans
      (add_le_add hPB ?_))
    rw [le_div_iff₀ hrρ]; linarith
  -- martingale part
  have hgk : ∀ k, s ≤ gp s t N k := fun k => by
    have := gp_mono s t N (Nat.zero_le k); rwa [gp_zero] at this
  have hpdm : ∀ k i, StronglyMeasurable[ℱ (gp s t N k)]
      (fun w => pd f i (stoppedProcess X θ (gp s t N k) w)) := fun k i =>
    ((continuous_pd f hf i).measurable.comp (hZad _)).stronglyMeasurable
  have hpd2m : ∀ k i j, StronglyMeasurable[ℱ (gp s t N k)]
      (fun w => pd2 f i j (stoppedProcess X θ (gp s t N k) w)) := fun k i j =>
    ((continuous_pd2 f hf i j).measurable.comp (hZad _)).stronglyMeasurable
  have hpdb : ∀ k i w, |pd f i (stoppedProcess X θ (gp s t N k) w)| ≤ max C1 C2 := fun k i w =>
    (abs_pd_le f i _).trans ((hC1 _).trans (le_max_left _ _))
  have hpd2b : ∀ k i j w, |pd2 f i j (stoppedProcess X θ (gp s t N k) w)| ≤ max C1 C2 :=
    fun k i j w => (abs_pd2_le f hf i j _).trans ((hC2 _).trans (le_max_right _ _))
  obtain ⟨hMfI', -⟩ := mart_zero P ℱ Mh Ah F hF hMF hAF hMθ hYm hAint s t N
    (fun k i w => pd f i (stoppedProcess X θ (gp s t N k) w))
    (fun k i j w => pd2 f i j (stoppedProcess X θ (gp s t N k) w)) hpdm (max C1 C2) hpdb
    hpd2m hpd2b
  have hMfI : Integrable Mf P := hMfI'.congr (Eventually.of_forall fun w =>
    (Finset.sum_congr rfl fun k _ => (martK_eq f X B A θ w s t N k).symm))
  have hHm : Measurable H := (hH.mono (ℱ.le s)).measurable
  obtain ⟨hMHI', hMH0'⟩ := mart_zero P ℱ Mh Ah F hF hMF hAF hMθ hYm hAint s t N
    (fun k i w => H w * pd f i (stoppedProcess X θ (gp s t N k) w))
    (fun k i j w => H w * pd2 f i j (stoppedProcess X θ (gp s t N k) w))
    (fun k i => (hH.mono (ℱ.mono (hgk k))).mul (hpdm k i)) (CH * max C1 C2)
    (fun k i w => by rw [abs_mul]; exact mul_le_mul (hCH w) (hpdb k i w) (abs_nonneg _) hCH0)
    (fun k i j => (hH.mono (ℱ.mono (hgk k))).mul (hpd2m k i j))
    (fun k i j w => by rw [abs_mul]; exact mul_le_mul (hCH w) (hpd2b k i j w) (abs_nonneg _) hCH0)
  have hMHe : ∀ w, (∑ k ∈ Finset.range N, (∑ i, H w * pd f i (stoppedProcess X θ (gp s t N k) w) *
      (Mh i (gp s t N (k + 1)) w - Mh i (gp s t N k) w) +
      (1 / 2) * ∑ i, ∑ j, H w * pd2 f i j (stoppedProcess X θ (gp s t N k) w) *
        ((Mh i (gp s t N (k + 1)) w - Mh i (gp s t N k) w) *
          (Mh j (gp s t N (k + 1)) w - Mh j (gp s t N k) w) -
          (Ah i j (gp s t N (k + 1)) w - Ah i j (gp s t N k) w)))) = Mf w * H w := by
    intro w
    rw [hMf, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [martK_eq]
    exact sum_mul_aux _ _ _ _ _
  have hMHI : Integrable (fun w => Mf w * H w) P :=
    hMHI'.congr (Eventually.of_forall hMHe)
  have hMH0 : ∫ w, Mf w * H w ∂P = 0 := by
    rw [← hMH0']; exact integral_congr_ae (Eventually.of_forall fun w => (hMHe w).symm)
  -- assembly
  set ΦY : Ω → ℝ := fun w => f (stoppedProcess X τ t w) - f (stoppedProcess X τ s w) -
      ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (stoppedProcess X τ u.toNNReal w)
    with hΦY
  obtain ⟨hΦZm, hΦZb⟩ := phi_props a b ha hb f hf ℱ X hXad hXpath θ hθ s t hst C0 G hC0 hG
  obtain ⟨hΦYm, hΦYb⟩ := phi_props a b ha hb f hf ℱ X hXad hXpath τ hτST s t hst C0 G hC0 hG
  have hΦZb' : ∀ w, |ΦZ w| ≤ 2 * C0 + T * G := hΦZb
  have hΦYb' : ∀ w, |ΦY w| ≤ 2 * C0 + T * G := hΦYb
  have hΦ0 : 0 ≤ 2 * C0 + T * G := add_nonneg (mul_nonneg zero_le_two hC0p) (mul_nonneg hT0 hGp)
  have hΦZI : Integrable ΦZ P := Integrable.of_bound hΦZm.aestronglyMeasurable (2 * C0 + T * G)
    (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hΦZb' w)
  have hΦYH : Integrable (fun w => ΦY w * H w) P :=
    Integrable.of_bound (hΦYm.mul hHm).aestronglyMeasurable ((2 * C0 + T * G) * CH)
      (Eventually.of_forall fun w => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul (hΦYb' w) (hCH w) (abs_nonneg _) hΦ0)
  have hΦZH : Integrable (fun w => ΦZ w * H w) P :=
    Integrable.of_bound (hΦZm.mul hHm).aestronglyMeasurable ((2 * C0 + T * G) * CH)
      (Eventually.of_forall fun w => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul (hΦZb' w) (hCH w) (abs_nonneg _) hΦ0)
  have hA1 : Integrable (fun w => (ΦY w - ΦZ w) * H w) P :=
    (hΦYH.sub hΦZH).congr (Eventually.of_forall fun w =>
      (by simp only [Pi.sub_apply]; ring))
  have hA2 : Integrable (fun w => (ΦZ w - Mf w) * H w) P :=
    (hΦZH.sub hMHI).congr (Eventually.of_forall fun w =>
      (by simp only [Pi.sub_apply]; ring))
  have hsplit : ∫ w, ΦY w * H w ∂P = ∫ w, (ΦY w - ΦZ w) * H w ∂P +
      ∫ w, (ΦZ w - Mf w) * H w ∂P + ∫ w, Mf w * H w ∂P := by
    have e1 : ∫ w, ((ΦY w - ΦZ w) * H w + (ΦZ w - Mf w) * H w) ∂P =
        ∫ w, (ΦY w - ΦZ w) * H w ∂P + ∫ w, (ΦZ w - Mf w) * H w ∂P := integral_add hA1 hA2
    have e2 : ∫ w, (((ΦY w - ΦZ w) * H w + (ΦZ w - Mf w) * H w) + Mf w * H w) ∂P =
        ∫ w, ((ΦY w - ΦZ w) * H w + (ΦZ w - Mf w) * H w) ∂P + ∫ w, Mf w * H w ∂P :=
      integral_add (hA1.add hA2) hMHI
    rw [← e1, ← e2]
    exact integral_congr_ae (Eventually.of_forall fun w =>
      (by ring : ΦY w * H w = ((ΦY w - ΦZ w) * H w + (ΦZ w - Mf w) * H w) + Mf w * H w))
  have hYZpt : ∀ w, |(ΦY w - ΦZ w) * H w| ≤ {w | θ w < min (τ w) (t : WithTop ℝ≥0)}.indicator
      (fun _ => CH * (2 * (2 * C0 + T * G))) w := by
    intro w
    by_cases hw : w ∈ {w | θ w < min (τ w) (t : WithTop ℝ≥0)}
    · rw [Set.indicator_of_mem hw, abs_mul]
      have h1 := hΦYb' w
      have h2 := hΦZb' w
      have h3 : |ΦY w - ΦZ w| ≤ 2 * (2 * C0 + T * G) := (abs_sub _ _).trans (by linarith)
      calc |ΦY w - ΦZ w| * |H w| ≤ 2 * (2 * C0 + T * G) * CH :=
            mul_le_mul h3 (hCH w) (abs_nonneg _) (by linarith)
        _ = _ := by ring
    · rw [Set.indicator_of_notMem hw]
      have e := fun u (hu : u ≤ t) => yz_eq X τ θ w t (hθτ w) hw u hu
      have hEq : ΦY w = ΦZ w := by
        show f (stoppedProcess X τ t w) - f (stoppedProcess X τ s w) -
            ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f
              (stoppedProcess X τ u.toNNReal w) =
          f (stoppedProcess X θ t w) - f (stoppedProcess X θ s w) -
            ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f
              (stoppedProcess X θ u.toNNReal w)
        rw [e t le_rfl, e s hst]
        congr 1
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le (by exact_mod_cast hst : (s : ℝ) ≤ t)] at hu
        show diffusionMatrixOperator a b f (stoppedProcess X τ u.toNNReal w) =
          diffusionMatrixOperator a b f (stoppedProcess X θ u.toNNReal w)
        rw [e u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)]
      rw [hEq, sub_self, zero_mul, abs_zero]
  have hB1 : |∫ w, (ΦY w - ΦZ w) * H w ∂P| ≤ CH * (2 * (2 * C0 + T * G)) * PB :=
    (abs_int_le_indicator P hA1 _ hBadm _ hYZpt).trans
      (mul_le_mul_of_nonneg_left hPB (mul_nonneg hCH0 (mul_nonneg zero_le_two hΦ0)))
  have hB2 : |∫ w, (ΦZ w - Mf w) * H w ∂P| ≤ CH * ∫ w, |ΦZ w - Mf w| ∂P := by
    calc _ ≤ ∫ w, |(ΦZ w - Mf w) * H w| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ w, CH * |ΦZ w - Mf w| ∂P := integral_mono hA2.abs
          ((hΦZI.sub hMfI).abs.const_mul CH) (fun w => by
            rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hCH w) (abs_nonneg _))
      _ = _ := integral_const_mul _ _
  have hc70 : 0 ≤ c7 := by positivity
  have hB3 : ∫ w, |ΦZ w - Mf w| ∂P ≤ ∫ w, Tm w ∂P + c7 * (∫⁻ w, JXs w ∂P).toReal :=
    int_split P (g := fun w => ΦZ w - Mf w) (hΦZI.sub hMfI) hTmI hTmm hTm0 JXs hJX' c7 hc70 hpw
  have hjAii : ∑ i, (∫⁻ w, JAs i i w ∂P).toReal ≤ ∑ i, ∑ j, (∫⁻ w, JAs i j w ∂P).toReal :=
    Finset.sum_le_sum fun i _ => Finset.single_le_sum (f := fun j => (∫⁻ w, JAs i j w ∂P).toReal)
      (fun j _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
  have hjAii' := mul_le_mul_of_nonneg_left hjAii hω2p
  have hT2 : T * G * P.real E2 ≤ T * G * PB + T * G * ((∫⁻ w, JXs w ∂P).toReal / (r - ρ) ^ 2) := by
    have := mul_le_mul_of_nonneg_left hE2b (mul_nonneg hT0 hGp); linarith
  have hinner : 2 * (2 * C0 + T * G) * PB + (∫ w, Tm w ∂P + c7 * (∫⁻ w, JXs w ∂P).toReal) ≤
      k2base d C1 C2 Cb Ca G ω1 ω2 ε r ρ T N ι (∫⁻ w, JXs w ∂P).toReal (∫⁻ w, JBs w ∂P).toReal
        (∑ i, ∑ j, (∫⁻ w, JAs i j w ∂P).toReal) + (T * G + 2 * (2 * C0 + T * G)) * PB := by
    rw [hTmint, hK1, hc7]; unfold k2base
    linarith [hS3int, hS4int, hS5int, hS6int, hT2, hjAii']
  have h4 : CH * ∫ w, |ΦZ w - Mf w| ∂P ≤ CH * (∫ w, Tm w ∂P + c7 * (∫⁻ w, JXs w ∂P).toReal) :=
    mul_le_mul_of_nonneg_left hB3 hCH0
  have h5 := mul_le_mul_of_nonneg_left hinner hCH0
  show |∫ w, ΦY w * H w ∂P| ≤ _
  rw [hJXe, hJBe]
  simp only [hJAe]
  rw [hsplit, hMH0, add_zero]
  calc _ ≤ |∫ w, (ΦY w - ΦZ w) * H w ∂P| + |∫ w, (ΦZ w - Mf w) * H w ∂P| := abs_add_le _ _
    _ ≤ _ := by nlinarith [hB1, hB2, h4, h5]

