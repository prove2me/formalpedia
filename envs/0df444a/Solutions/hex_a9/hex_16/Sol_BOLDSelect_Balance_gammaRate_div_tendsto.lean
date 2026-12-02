-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_div_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:52:57.317857+00:00
-- url     : https://prove2.me/submissions/28d615d8-49f7-46bb-9f6b-b651e2e4e492

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_af.hex_02.Thm_BOLDSelect_Balance_root_spec
import Theorems.hex_e9.hex_d6.Thm_BOLDSelect_Balance_rateI_toReal_convexOn
import Theorems.hex_9d.hex_e8.Thm_BOLDSelect_Balance_rateI_differentiableAt_of_mem_effDom
import Theorems.hex_ca.hex_d5.Thm_BOLDSelect_Balance_rateD_self_eq_zero
import Theorems.hex_9f.hex_55.Thm_BOLDSelect_Balance_rateI_self_eq_zero
import Theorems.hex_bc.hex_66.Thm_BOLDSelect_Balance_rateI_nonneg

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

/-- The real-valued rate `I_w(v; μ_w)`. -/
noncomputable def uR {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (μ : Fin M → ℝ) (w : Fin M) (v : ℝ) :
    ℝ := (rateI Fam w v (μ w)).toReal

/-- The objective in (4): `γ_{x*} I_{x*}(v) + γ_w I_w(v)`. -/
noncomputable def uF {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (μ : Fin M → ℝ) (xstar : Fin M)
    (γ : Fin M → ℝ) (w : Fin M) (v : ℝ) : ℝ :=
  γ xstar * uR Fam μ xstar v + γ w * uR Fam μ w v

/-- The pairwise rate (4) as a real infimum. -/
noncomputable def uG {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (μ : Fin M → ℝ) (xstar : Fin M)
    (γ : Fin M → ℝ) (w : Fin M) : ℝ :=
  sInf (uF Fam μ xstar γ w '' Icc (μ w) (μ xstar))

lemma u9_rateE_eq {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (u θ : ℝ)
    (hP : IsProbabilityMeasure (Fam x θ)) (h : rateI Fam x u θ ≠ ⊤) :
    rateE Fam x u θ = ENNReal.ofReal (rateI Fam x u θ).toReal := by
  have hb : rateI Fam x u θ ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (rateI_nonneg Fam x u θ hP))
  unfold rateE
  conv_lhs => rw [← EReal.coe_toReal h hb]
  rfl

/-- Basic facts on the pair `(xstar, w)` on `[μ_w, μ_{x*}]`. -/
lemma u9_basic {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x)) (w : Fin M) (hw : w ≠ xstar) :
    (∀ v ∈ Icc (μ w) (μ xstar), rateI Fam xstar v (μ xstar) ≠ ⊤ ∧ rateI Fam w v (μ w) ≠ ⊤) ∧
    ContinuousOn (uR Fam μ xstar) (Icc (μ w) (μ xstar)) ∧
    ContinuousOn (uR Fam μ w) (Icc (μ w) (μ xstar)) ∧
    (∀ v ∈ Icc (μ w) (μ xstar), HasDerivAt (uR Fam μ xstar) (rateD Fam xstar v (μ xstar)) v ∧
      HasDerivAt (uR Fam μ w) (rateD Fam w v (μ w)) v) ∧
    ConvexOn ℝ (Icc (μ w) (μ xstar)) (uR Fam μ xstar) ∧
    ConvexOn ℝ (Icc (μ w) (μ xstar)) (uR Fam μ w) ∧
    (∀ v, 0 ≤ uR Fam μ xstar v ∧ 0 ≤ uR Fam μ w v) ∧
    rateD Fam xstar (μ w) (μ xstar) < 0 ∧ 0 < rateD Fam w (μ xstar) (μ w) ∧
    rateD Fam w (μ w) (μ w) = 0 ∧ rateD Fam xstar (μ xstar) (μ xstar) = 0 ∧
    (∀ v ∈ Icc (μ w) (μ xstar), v ≠ μ xstar → rateD Fam xstar v (μ xstar) ≠ 0) ∧
    (∀ v ∈ Icc (μ w) (μ xstar), v ≠ μ w → 0 < uR Fam μ w v) := by
  have hμΘ : ∀ x, μ x ∈ Θ x := fun x => (hΘ.1 x).2.2.1 ⟨(hH x).2.1.le, (hH x).2.2.le⟩
  have hμH : ∀ x, μ x ∈ Icc (a x) (b x) := fun x => ⟨(hH x).2.1.le, (hH x).2.2.le⟩
  have hlt := hxstar w hw
  have hd1 : ∀ v ∈ Icc (μ w) (μ xstar), (v, μ xstar) ∈ effDom Fam xstar :=
    fun v hv => hΘ.2.2 xstar w _ (hμΘ xstar) _ (hμΘ w) _ (by rw [Set.uIcc_of_ge hlt.le]; exact hv)
  have hd2 : ∀ v ∈ Icc (μ w) (μ xstar), (v, μ w) ∈ effDom Fam w :=
    fun v hv => hΘ.2.2 w xstar _ (hμΘ w) _ (hμΘ xstar) _ (by rw [Set.uIcc_of_le hlt.le]; exact hv)
  have hfin : ∀ v ∈ Icc (μ w) (μ xstar), rateI Fam xstar v (μ xstar) ≠ ⊤ ∧
      rateI Fam w v (μ w) ≠ ⊤ := fun v hv => ⟨interior_subset (hd1 v hv), interior_subset (hd2 v hv)⟩
  have hder : ∀ v ∈ Icc (μ w) (μ xstar),
      HasDerivAt (uR Fam μ xstar) (rateD Fam xstar v (μ xstar)) v ∧
      HasDerivAt (uR Fam μ w) (rateD Fam w v (μ w)) v := fun v hv =>
    ⟨(rateI_differentiableAt_of_mem_effDom Fam xstar v (μ xstar) (hFam _ _) (hd1 v hv)).hasDerivAt,
      (rateI_differentiableAt_of_mem_effDom Fam w v (μ w) (hFam _ _) (hd2 v hv)).hasDerivAt⟩
  have hc1 : ConvexOn ℝ (Icc (μ w) (μ xstar)) (uR Fam μ xstar) :=
    rateI_toReal_convexOn Fam xstar (μ xstar) (hFam _ _) _ (convex_Icc _ _) fun v hv => (hfin v hv).1
  have hc2 : ConvexOn ℝ (Icc (μ w) (μ xstar)) (uR Fam μ w) :=
    rateI_toReal_convexOn Fam w (μ w) (hFam _ _) _ (convex_Icc _ _) fun v hv => (hfin v hv).2
  have hnn : ∀ v, 0 ≤ uR Fam μ xstar v ∧ 0 ≤ uR Fam μ w v := fun v =>
    ⟨EReal.toReal_nonneg (rateI_nonneg Fam _ _ _ (hFam _ _)),
      EReal.toReal_nonneg (rateI_nonneg Fam _ _ _ (hFam _ _))⟩
  have hz1 : uR Fam μ xstar (μ xstar) = 0 := by
    unfold uR
    rw [rateI_self_eq_zero Fam xstar _ (hFam _ _) (hΘ.2.1 _ _ (hμΘ xstar)).1
      (hΘ.2.1 _ _ (hμΘ xstar)).2]; rfl
  have hz2 : uR Fam μ w (μ w) = 0 := by
    unfold uR
    rw [rateI_self_eq_zero Fam w _ (hFam _ _) (hΘ.2.1 _ _ (hμΘ w)).1 (hΘ.2.1 _ _ (hμΘ w)).2]; rfl
  have hD0w : rateD Fam w (μ w) (μ w) = 0 :=
    rateD_self_eq_zero Fam w _ (hFam _ _) (hΘ.2.1 _ _ (hμΘ w)).1 (hΘ.2.1 _ _ (hμΘ w)).2
  have hD0s : rateD Fam xstar (μ xstar) (μ xstar) = 0 :=
    rateD_self_eq_zero Fam xstar _ (hFam _ _) (hΘ.2.1 _ _ (hμΘ xstar)).1 (hΘ.2.1 _ _ (hμΘ xstar)).2
  have hDne : ∀ v ∈ Icc (μ w) (μ xstar), v ≠ μ xstar → rateD Fam xstar v (μ xstar) ≠ 0 := by
    intro v hv hne h0
    have hd : 0 < |v - μ xstar| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨c, hc, hcl⟩ := hA1 xstar (|v - μ xstar| / 2) (by linarith)
    have := (hcl (μ xstar) (hμH xstar) v (by linarith)).2 (hd1 v hv)
    rw [h0, abs_zero] at this
    linarith
  have hRpos : ∀ v ∈ Icc (μ w) (μ xstar), v ≠ μ w → 0 < uR Fam μ w v := by
    intro v hv hne
    have hd : 0 < |v - μ w| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨c, hc, hcl⟩ := hA1 w (|v - μ w| / 2) (by linarith)
    have h1 := (hcl (μ w) (hμH w) v (by linarith)).1
    have hb : rateI Fam w v (μ w) ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (rateI_nonneg Fam w _ _ (hFam _ _)))
    rw [← EReal.coe_toReal (hfin v hv).2 hb] at h1
    have := EReal.coe_le_coe_iff.1 h1
    show 0 < (rateI Fam w v (μ w)).toReal
    linarith
  have hDneW : rateD Fam w (μ xstar) (μ w) ≠ 0 := by
    intro h0
    have hd : 0 < |μ xstar - μ w| := abs_pos.2 (sub_ne_zero.2 hlt.ne')
    obtain ⟨c, hc, hcl⟩ := hA1 w (|μ xstar - μ w| / 2) (by linarith)
    have := (hcl (μ w) (hμH w) (μ xstar) (by linarith)).2 (hd2 _ ⟨hlt.le, le_rfl⟩)
    rw [h0, abs_zero] at this
    linarith
  have hmemL : μ w ∈ Icc (μ w) (μ xstar) := ⟨le_rfl, hlt.le⟩
  have hmemR : μ xstar ∈ Icc (μ w) (μ xstar) := ⟨hlt.le, le_rfl⟩
  have hneg : rateD Fam xstar (μ w) (μ xstar) < 0 := by
    have := hc1.le_slope_of_hasDerivAt hmemL hmemR hlt (hder _ hmemL).1
    rw [slope_def_field, hz1] at this
    have hs : (0 - uR Fam μ xstar (μ w)) / (μ xstar - μ w) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [(hnn (μ w)).1]) (by linarith)
    exact lt_of_le_of_ne (this.trans hs) (hDne _ hmemL hlt.ne)
  have hpos : 0 < rateD Fam w (μ xstar) (μ w) := by
    have := hc2.slope_le_of_hasDerivAt hmemL hmemR hlt (hder _ hmemR).2
    rw [slope_def_field, hz2] at this
    have hs : 0 ≤ (uR Fam μ w (μ xstar) - 0) / (μ xstar - μ w) :=
      div_nonneg (by linarith [(hnn (μ xstar)).2]) (by linarith)
    exact lt_of_le_of_ne (hs.trans this) (Ne.symm hDneW)
  refine ⟨hfin, ?_, ?_, hder, hc1, hc2, hnn, hneg, hpos, hD0w, hD0s, hDne, hRpos⟩
  · exact fun v hv => (hder v hv).1.continuousAt.continuousWithinAt
  · exact fun v hv => (hder v hv).2.continuousAt.continuousWithinAt

lemma u9_exists_min {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x)) (w : Fin M) (hw : w ≠ xstar) (γ : Fin M → ℝ) :
    ∃ v0 ∈ Icc (μ w) (μ xstar), IsMinOn (uF Fam μ xstar γ w) (Icc (μ w) (μ xstar)) v0 := by
  obtain ⟨-, hc1, hc2, -⟩ := u9_basic Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH w hw
  have hlt := hxstar w hw
  exact isCompact_Icc.exists_isMinOn ⟨μ w, le_rfl, hlt.le⟩
    ((continuousOn_const.mul hc1).add (continuousOn_const.mul hc2))

lemma u9_G_eq {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x)) (w : Fin M) (hw : w ≠ xstar) (γ : Fin M → ℝ) (v0 : ℝ) (hv0 : v0 ∈ Icc (μ w) (μ xstar))
    (hmin : IsMinOn (uF Fam μ xstar γ w) (Icc (μ w) (μ xstar)) v0) :
    uG Fam μ xstar γ w = uF Fam μ xstar γ w v0 := by
  unfold uG
  exact IsLeast.csInf_eq ⟨mem_image_of_mem _ hv0, by
    rintro _ ⟨v, hv, rfl⟩; exact hmin hv⟩

lemma u9_G_le {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x)) (w : Fin M) (hw : w ≠ xstar) (γ : Fin M → ℝ) (v : ℝ) (hv : v ∈ Icc (μ w) (μ xstar)) :
    uG Fam μ xstar γ w ≤ uF Fam μ xstar γ w v := by
  obtain ⟨v0, hv0, hmin⟩ := u9_exists_min Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH w hw γ
  rw [u9_G_eq Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH w hw γ v0 hv0 hmin]
  exact hmin hv

/-- A minimiser for positive weights is interior and satisfies the first-order condition. -/
lemma u9_min_interior {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x)) (w : Fin M) (hw : w ≠ xstar) (γ : Fin M → ℝ) (h1 : 0 < γ xstar) (h2 : 0 < γ w)
    (v : ℝ) (hv : v ∈ Icc (μ w) (μ xstar))
    (hmin : IsMinOn (uF Fam μ xstar γ w) (Icc (μ w) (μ xstar)) v) :
    v ∈ Ioo (μ w) (μ xstar) ∧
      γ xstar * rateD Fam xstar v (μ xstar) + γ w * rateD Fam w v (μ w) = 0 := by
  obtain ⟨-, -, -, hder, -, -, -, hneg, hpos, hD0w, hD0s, -, -⟩ := u9_basic Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH w hw
  have hlt := hxstar w hw
  have hF : ∀ v ∈ Icc (μ w) (μ xstar), HasDerivAt (uF Fam μ xstar γ w)
      (γ xstar * rateD Fam xstar v (μ xstar) + γ w * rateD Fam w v (μ w)) v := fun v hv =>
    ((hder v hv).1.const_mul (γ xstar)).add ((hder v hv).2.const_mul (γ w))
  have hint : v ∈ Ioo (μ w) (μ xstar) := by
    refine ⟨lt_of_le_of_ne hv.1 fun he => ?_, lt_of_le_of_ne hv.2 fun he => ?_⟩
    · -- the left endpoint is not a minimiser: negative derivative
      subst he
      have hd := hF _ hv
      rw [hD0w, mul_zero, add_zero] at hd
      have ht := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
        (nhdsWithin_mono (μ w) (s := Ioi (μ w)) fun y hy => ne_of_gt (mem_Ioi.1 hy))
      have hge : 0 ≤ γ xstar * rateD Fam xstar (μ w) (μ xstar) := by
        refine ge_of_tendsto ht ?_
        filter_upwards [Ioo_mem_nhdsGT hlt] with y hy
        rw [slope_def_field]
        exact div_nonneg (sub_nonneg.2 (hmin ⟨hy.1.le, hy.2.le⟩)) (by linarith [hy.1])
      nlinarith
    · subst he
      have hd := hF _ hv
      rw [hD0s, mul_zero, zero_add] at hd
      have ht := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
        (nhdsWithin_mono (μ xstar) (s := Iio (μ xstar)) fun y hy => ne_of_lt (mem_Iio.1 hy))
      have hle : γ w * rateD Fam w (μ xstar) (μ w) ≤ 0 := by
        refine le_of_tendsto ht ?_
        filter_upwards [Ioo_mem_nhdsLT hlt] with y hy
        rw [slope_def_field]
        exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hmin ⟨hy.1.le, hy.2.le⟩))
          (by linarith [hy.2])
      nlinarith
  refine ⟨hint, ?_⟩
  have hloc : IsLocalMin (uF Fam μ xstar γ w) v :=
    hmin.isLocalMin (Icc_mem_nhds hint.1 hint.2)
  exact hloc.hasDerivAt_eq_zero (hF v hv)

lemma u9_G_nonneg {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x)) (w : Fin M) (hw : w ≠ xstar) (γ : Fin M → ℝ)
    (h1 : 0 ≤ γ xstar) (h2 : 0 ≤ γ w) : 0 ≤ uG Fam μ xstar γ w := by
  obtain ⟨v0, hv0, hmin⟩ := u9_exists_min Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH w hw γ
  rw [u9_G_eq Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH w hw γ v0 hv0 hmin]
  obtain ⟨-, -, -, -, -, -, hnn, -⟩ := u9_basic Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH w hw
  unfold uF
  exact add_nonneg (mul_nonneg h1 (hnn v0).1) (mul_nonneg h2 (hnn v0).2)

lemma u9_inf_eq {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x)) (w : Fin M) (hw : w ≠ xstar) (γ : Fin M → ℝ)
    (h1 : 0 ≤ γ xstar) (h2 : 0 ≤ γ w) :
    (⨅ v ∈ Icc (μ w) (μ xstar), ENNReal.ofReal (γ xstar) * rateE Fam xstar v (μ xstar) +
      ENNReal.ofReal (γ w) * rateE Fam w v (μ w)) = ENNReal.ofReal (uG Fam μ xstar γ w) := by
  obtain ⟨hfin, -, -, -, -, -, hnn, -⟩ := u9_basic Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH w hw
  have hval : ∀ v ∈ Icc (μ w) (μ xstar),
      ENNReal.ofReal (γ xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (γ w) * rateE Fam w v (μ w) = ENNReal.ofReal (uF Fam μ xstar γ w v) := by
    intro v hv
    rw [u9_rateE_eq Fam xstar v _ (hFam _ _) (hfin v hv).1,
      u9_rateE_eq Fam w v _ (hFam _ _) (hfin v hv).2,
      ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h2,
      ← ENNReal.ofReal_add (mul_nonneg h1 (EReal.toReal_nonneg (rateI_nonneg Fam _ _ _ (hFam _ _))))
        (mul_nonneg h2 (EReal.toReal_nonneg (rateI_nonneg Fam _ _ _ (hFam _ _))))]
    rfl
  obtain ⟨v0, hv0, hmin⟩ := u9_exists_min Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH w hw γ
  apply le_antisymm
  · rw [u9_G_eq Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH w hw γ v0 hv0 hmin, ← hval v0 hv0]
    exact iInf₂_le _ hv0
  · refine le_iInf₂ fun v hv => ?_
    rw [hval v hv]
    exact ENNReal.ofReal_le_ofReal (u9_G_le Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH w hw γ v hv)

/-- The value of the `[0,∞]`-valued objective on the segment. -/
lemma u12_val {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x)) (w : Fin M) (hw : w ≠ xstar) (γ : Fin M → ℝ)
    (h1 : 0 ≤ γ xstar) (h2 : 0 ≤ γ w) (v : ℝ) (hv : v ∈ Icc (μ w) (μ xstar)) :
    ENNReal.ofReal (γ xstar) * rateE Fam xstar v (μ xstar) +
      ENNReal.ofReal (γ w) * rateE Fam w v (μ w) = ENNReal.ofReal (uF Fam μ xstar γ w v) := by
  obtain ⟨hfin, -⟩ := u9_basic Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH w hw
  rw [u9_rateE_eq Fam xstar v _ (hFam _ _) (hfin v hv).1,
    u9_rateE_eq Fam w v _ (hFam _ _) (hfin v hv).2,
    ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h2,
    ← ENNReal.ofReal_add (mul_nonneg h1 (EReal.toReal_nonneg (rateI_nonneg Fam _ _ _ (hFam _ _))))
      (mul_nonneg h2 (EReal.toReal_nonneg (rateI_nonneg Fam _ _ _ (hFam _ _))))]
  rfl

lemma r1_R_contAt {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (u θ : ℝ)
    (hP : IsProbabilityMeasure (Fam x θ)) (hfin : rateI Fam x u θ ≠ ⊤)
    (hc : ContinuousAt (fun p : ℝ × ℝ => rateI Fam x p.1 p.2) (u, θ)) :
    ContinuousAt (fun p : ℝ × ℝ => (rateI Fam x p.1 p.2).toReal) (u, θ) := by
  have hb : rateI Fam x u θ ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (rateI_nonneg Fam x u θ hP))
  have hmem : ({⊥, ⊤}ᶜ : Set EReal) ∈ 𝓝 (rateI Fam x u θ) :=
    (Set.toFinite _).isClosed.isOpen_compl.mem_nhds (by simp [hb, hfin])
  have h1 : ContinuousAt EReal.toReal ((fun p : ℝ × ℝ => rateI Fam x p.1 p.2) (u, θ)) :=
    EReal.continuousOn_toReal.continuousAt hmem
  exact ContinuousAt.comp (f := fun p : ℝ × ℝ => rateI Fam x p.1 p.2) (x := (u, θ)) h1 hc

lemma o7_R_nonneg' {M : ℕ} {Fam : Fin M → ℝ → Measure ℝ} {x : Fin M} {θ : ℝ}
    (hP : IsProbabilityMeasure (Fam x θ)) (u : ℝ) : 0 ≤ (rateI Fam x u θ).toReal :=
  EReal.toReal_nonneg (rateI_nonneg Fam x u θ hP)

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (hS : ∀ z, ∀ q ∈ Θ z, ∀ u v, (u, q) ∈ effDom Fam z → (v, q) ∈ effDom Fam z → u < v →
      rateD Fam z u q < rateD Fam z v q)
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (α : Fin M → ℝ) (hα : ∀ x, 0 < α x)
    (hN : ∀ x, Tendsto (fun n => (N n x : ℝ) / n) atTop (𝓝 (α x)))
    (hθ : ∀ x, Tendsto (fun n => θ n x) atTop (𝓝 (μ x))) (x : Fin M) (hx : x ≠ xstar) :
    Tendsto (fun n => gammaRate Fam (N n) (θ n) xstar x / n) atTop
      (𝓝 (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (α x) * rateE Fam x v (μ x))) := by
  set R : Fin M → ℝ → ℝ → ℝ := fun z v t => (rateI Fam z v t).toReal with hR
  have hμΘ : ∀ z, μ z ∈ Θ z := fun z => (hΘ.1 z).2.2.1 ⟨(hH z).2.1.le, (hH z).2.2.le⟩
  have hμH : ∀ z, μ z ∈ Icc (a z) (b z) := fun z => ⟨(hH z).2.1.le, (hH z).2.2.le⟩
  have hfinE : ∀ z (p : ℝ × ℝ), p ∈ effDom Fam z → rateI Fam z p.1 p.2 ≠ ⊤ :=
    fun z p hp => interior_subset hp
  have hlt := hxstar x hx
  have hd1 : ∀ v ∈ Icc (μ x) (μ xstar), (v, μ xstar) ∈ effDom Fam xstar :=
    fun v hv => hΘ.2.2 xstar x _ (hμΘ xstar) _ (hμΘ x) _ (by rw [Set.uIcc_of_ge hlt.le]; exact hv)
  have hd2 : ∀ v ∈ Icc (μ x) (μ xstar), (v, μ x) ∈ effDom Fam x :=
    fun v hv => hΘ.2.2 x xstar _ (hμΘ x) _ (hμΘ xstar) _ (by rw [Set.uIcc_of_le hlt.le]; exact hv)
  have hθΘ : ∀ᶠ n in atTop, ∀ z, θ n z ∈ Θ z := by
    rw [eventually_all]; intro z
    exact (hθ z) (((hΘ.1 z).1).mem_nhds (hμΘ z))
  set u : ℕ → ℝ := fun n => root Fam (N n) (θ n) xstar x with hu
  have hspec : ∀ᶠ n in atTop, u n ∈ uIcc (θ n xstar) (θ n x) ∧
      (N n xstar : ℝ) * rateD Fam xstar (u n) (θ n xstar) +
        (N n x : ℝ) * rateD Fam x (u n) (θ n x) = 0 := by
    filter_upwards [hθΘ] with n hn
    exact root_spec Fam (N n) (θ n) xstar x (hFam _ _) (hΘ.2.1 _ _ (hn xstar)).1
      (hΘ.2.1 _ _ (hn xstar)).2 (hFam _ _) (hΘ.2.1 _ _ (hn x)).1 (hΘ.2.1 _ _ (hn x)).2
      (fun v hv => hΘ.2.2 xstar x _ (hn xstar) _ (hn x) v hv)
      (fun v hv => hΘ.2.2 x xstar _ (hn x) _ (hn xstar) v (by rw [Set.uIcc_comm]; exact hv))
  -- the minimiser at the limit allocation
  obtain ⟨V, hV, hmin⟩ := u9_exists_min Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH x hx α
  obtain ⟨hVint, hfoc⟩ := u9_min_interior Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH x hx α (hα _) (hα _) V hV hmin
  -- strict monotonicity of the limiting first-order function
  have hφ : ∀ p q, p ∈ Icc (μ x) (μ xstar) → q ∈ Icc (μ x) (μ xstar) → p < q →
      α xstar * rateD Fam xstar p (μ xstar) + α x * rateD Fam x p (μ x) <
        α xstar * rateD Fam xstar q (μ xstar) + α x * rateD Fam x q (μ x) := by
    intro p q hp hq hpq
    have e1 := hS xstar (μ xstar) (hμΘ xstar) p q (hd1 p hp) (hd1 q hq) hpq
    have e2 := hS x (μ x) (hμΘ x) p q (hd2 p hp) (hd2 q hq) hpq
    have := mul_lt_mul_of_pos_left e1 (hα xstar)
    have := mul_lt_mul_of_pos_left e2 (hα x)
    linarith
  -- the roots converge to `V`
  have hNpos : ∀ z, ∀ᶠ n in atTop, (0 : ℝ) < N n z := by
    intro z
    filter_upwards [(hN z).eventually (lt_mem_nhds (hα z)), eventually_ge_atTop 1] with n h1 h2
    have hn : (0 : ℝ) < n := by exact_mod_cast h2
    have := (lt_div_iff₀ hn).1 h1
    linarith
  have hroot : Tendsto u atTop (𝓝 V) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set e := min ε (min (V - μ x) (μ xstar - V)) / 2 with he
    have hm : 0 < min ε (min (V - μ x) (μ xstar - V)) :=
      lt_min hε (lt_min (by linarith [hVint.1]) (by linarith [hVint.2]))
    have he0 : 0 < e := by rw [he]; linarith
    have he1 : e < ε := by
      have := min_le_left ε (min (V - μ x) (μ xstar - V)); rw [he]; linarith
    have he2 : e < V - μ x := by
      have := (min_le_right ε (min (V - μ x) (μ xstar - V))).trans (min_le_left _ _); rw [he]; linarith
    have he3 : e < μ xstar - V := by
      have := (min_le_right ε (min (V - μ x) (μ xstar - V))).trans (min_le_right _ _); rw [he]; linarith
    have hlo : V - e ∈ Icc (μ x) (μ xstar) := ⟨by linarith, by linarith⟩
    have hhi : V + e ∈ Icc (μ x) (μ xstar) := ⟨by linarith, by linarith⟩
    have hneg := hφ _ _ hlo hV (by linarith)
    have hpos := hφ _ _ hV hhi (by linarith)
    rw [hfoc] at hneg hpos
    -- convergence of the scaled first-order function at `V ∓ e`
    have hχ : ∀ v ∈ Icc (μ x) (μ xstar), Tendsto (fun n =>
        ((N n xstar : ℝ) * rateD Fam xstar v (θ n xstar) +
          (N n x : ℝ) * rateD Fam x v (θ n x)) / n) atTop
        (𝓝 (α xstar * rateD Fam xstar v (μ xstar) + α x * rateD Fam x v (μ x))) := by
      intro v hv
      have hc1 : ContinuousAt (fun p : ℝ × ℝ => rateD Fam xstar p.1 p.2) (v, μ xstar) :=
        ((hA2 xstar).1 (μ xstar) (hμH xstar) v (hd1 v hv)).2
      have hc2 : ContinuousAt (fun p : ℝ × ℝ => rateD Fam x p.1 p.2) (v, μ x) :=
        ((hA2 x).1 (μ x) (hμH x) v (hd2 v hv)).2
      have t1 : Tendsto (fun n => rateD Fam xstar v (θ n xstar)) atTop
          (𝓝 (rateD Fam xstar v (μ xstar))) :=
        Tendsto.comp (f := fun n => (v, θ n xstar)) (g := fun p : ℝ × ℝ => rateD Fam xstar p.1 p.2)
          hc1.tendsto (tendsto_const_nhds.prodMk_nhds (hθ xstar))
      have t2 : Tendsto (fun n => rateD Fam x v (θ n x)) atTop (𝓝 (rateD Fam x v (μ x))) :=
        Tendsto.comp (f := fun n => (v, θ n x)) (g := fun p : ℝ × ℝ => rateD Fam x p.1 p.2)
          hc2.tendsto (tendsto_const_nhds.prodMk_nhds (hθ x))
      refine (((hN xstar).mul t1).add ((hN x).mul t2)).congr' ?_
      filter_upwards with n
      ring
    have hord1 : ∀ᶠ n in atTop, θ n x < V - e :=
      (hθ x).eventually (gt_mem_nhds (by linarith))
    have hord2 : ∀ᶠ n in atTop, V + e < θ n xstar :=
      (hθ xstar).eventually (lt_mem_nhds (by linarith))
    obtain ⟨n0, hn0⟩ := eventually_atTop.1 ((hχ _ hlo).eventually (gt_mem_nhds hneg) |>.and
      ((hχ _ hhi).eventually (lt_mem_nhds hpos)) |>.and hspec |>.and hθΘ |>.and hord1 |>.and
      hord2 |>.and (hNpos xstar) |>.and (hNpos x) |>.and (eventually_ge_atTop 1))
    refine ⟨n0, fun n hn => ?_⟩
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩, g9⟩ := hn0 n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast g9
    have k1 : (N n xstar : ℝ) * rateD Fam xstar (V - e) (θ n xstar) +
        (N n x : ℝ) * rateD Fam x (V - e) (θ n x) < 0 := by
      have := (div_lt_iff₀ hnR).1 g1; linarith
    have k2 : 0 < (N n xstar : ℝ) * rateD Fam xstar (V + e) (θ n xstar) +
        (N n x : ℝ) * rateD Fam x (V + e) (θ n x) := by
      have := (lt_div_iff₀ hnR).1 g2; linarith
    -- strict monotonicity along the segment between the current means
    have hseg : ∀ v, θ n x ≤ v → v ≤ θ n xstar →
        (v, θ n xstar) ∈ effDom Fam xstar ∧ (v, θ n x) ∈ effDom Fam x := by
      intro v h1 h2
      have hm1 : v ∈ uIcc (θ n xstar) (θ n x) := Set.mem_uIcc.2 (Or.inr ⟨h1, h2⟩)
      have hm2 : v ∈ uIcc (θ n x) (θ n xstar) := Set.mem_uIcc.2 (Or.inl ⟨h1, h2⟩)
      exact ⟨hΘ.2.2 xstar x _ (g4 xstar) _ (g4 x) v hm1, hΘ.2.2 x xstar _ (g4 x) _ (g4 xstar) v hm2⟩
    have hmono : ∀ p q, θ n x ≤ p → q ≤ θ n xstar → p < q →
        (N n xstar : ℝ) * rateD Fam xstar p (θ n xstar) + (N n x : ℝ) * rateD Fam x p (θ n x) <
          (N n xstar : ℝ) * rateD Fam xstar q (θ n xstar) + (N n x : ℝ) * rateD Fam x q (θ n x) := by
      intro p q h1 h2 hpq
      have sp := hseg p h1 (by linarith)
      have sq := hseg q (by linarith) h2
      have e1 := hS xstar _ (g4 xstar) p q sp.1 sq.1 hpq
      have e2 := hS x _ (g4 x) p q sp.2 sq.2 hpq
      have := mul_lt_mul_of_pos_left e1 g7
      have := mul_lt_mul_of_pos_left e2 g8
      linarith
    have hum := g3.1
    have hθo : θ n x < θ n xstar := by linarith
    rcases Set.mem_uIcc.1 hum with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · exact absurd (lt_of_le_of_lt c1 (lt_of_le_of_lt c2 hθo)) (lt_irrefl _)
    rw [Real.dist_eq, abs_lt]
    constructor
    · by_contra hcon
      push_neg at hcon
      rcases eq_or_lt_of_le (show u n ≤ V - e by linarith) with h | h
      · rw [h] at g3; linarith [g3.2]
      · have := hmono (u n) (V - e) c1 (by linarith) h; linarith [g3.2]
    · by_contra hcon
      push_neg at hcon
      rcases eq_or_lt_of_le (show V + e ≤ u n by linarith) with h | h
      · rw [← h] at g3; linarith [g3.2]
      · have := hmono (V + e) (u n) (by linarith) c2 h; linarith [g3.2]
  -- convergence of the real rates
  have tR1 : Tendsto (fun n => R xstar (u n) (θ n xstar)) atTop (𝓝 (R xstar V (μ xstar))) := by
    have hc := r1_R_contAt Fam xstar V (μ xstar) (hFam _ _) (hfinE _ _ (hd1 V hV))
      ((hA2 xstar).1 (μ xstar) (hμH xstar) V (hd1 V hV)).1
    exact Tendsto.comp (f := fun n => (u n, θ n xstar))
      (g := fun p : ℝ × ℝ => (rateI Fam xstar p.1 p.2).toReal) hc.tendsto
      (hroot.prodMk_nhds (hθ xstar))
  have tR2 : Tendsto (fun n => R x (u n) (θ n x)) atTop (𝓝 (R x V (μ x))) := by
    have hc := r1_R_contAt Fam x V (μ x) (hFam _ _) (hfinE _ _ (hd2 V hV))
      ((hA2 x).1 (μ x) (hμH x) V (hd2 V hV)).1
    exact Tendsto.comp (f := fun n => (u n, θ n x))
      (g := fun p : ℝ × ℝ => (rateI Fam x p.1 p.2).toReal) hc.tendsto
      (hroot.prodMk_nhds (hθ x))
  have hlimR := ((hN xstar).mul tR1).add ((hN x).mul tR2)
  have hval : ENNReal.ofReal (α xstar * R xstar V (μ xstar) + α x * R x V (μ x)) =
      ⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (α x) * rateE Fam x v (μ x) := by
    rw [u9_inf_eq Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH x hx α (hα _).le (hα _).le, u9_G_eq Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH x hx α V hV hmin]
    rfl
  rw [← hval]
  refine (ENNReal.continuous_ofReal.tendsto _ |>.comp hlimR).congr' ?_
  filter_upwards [hspec, hθΘ, eventually_ge_atTop 1] with n h1 h2 h3
  have hnR : (0 : ℝ) < n := by exact_mod_cast h3
  have f1 : rateI Fam xstar (u n) (θ n xstar) ≠ ⊤ :=
    hfinE _ _ (hΘ.2.2 xstar x _ (h2 xstar) _ (h2 x) _ h1.1)
  have f2 : rateI Fam x (u n) (θ n x) ≠ ⊤ :=
    hfinE _ _ (hΘ.2.2 x xstar _ (h2 x) _ (h2 xstar) _ (by rw [Set.uIcc_comm]; exact h1.1))
  have hR1 := o7_R_nonneg' (hFam xstar (θ n xstar)) (u n)
  have hR2 := o7_R_nonneg' (hFam x (θ n x)) (u n)
  show ENNReal.ofReal ((N n xstar : ℝ) / n * R xstar (u n) (θ n xstar) +
      (N n x : ℝ) / n * R x (u n) (θ n x)) = gammaRate Fam (N n) (θ n) xstar x / n
  unfold gammaRate
  rw [u9_rateE_eq Fam xstar _ _ (hFam _ _) f1, u9_rateE_eq Fam x _ _ (hFam _ _) f2,
    ← ENNReal.ofReal_natCast (N n xstar), ← ENNReal.ofReal_natCast (N n x),
    ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hR1) (mul_nonneg (Nat.cast_nonneg _) hR2),
    ← ENNReal.ofReal_div_of_pos hnR]
  congr 1
  simp only [hR, hu]
  field_simp


