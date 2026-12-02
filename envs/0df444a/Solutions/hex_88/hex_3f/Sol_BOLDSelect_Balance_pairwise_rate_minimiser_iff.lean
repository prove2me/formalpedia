-- Prove2me | solution 1 for BOLDSelect.Balance.pairwise_rate_minimiser_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:33:07.847648+00:00
-- url     : https://prove2.me/submissions/9e7ce490-555e-40d3-85ea-62e1dcddfdde

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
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

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (x : Fin M) (hx : x ≠ xstar) (α : Fin M → ℝ) (h1 : 0 < α xstar) (h2 : 0 < α x)
    (v : ℝ) (hv : v ∈ Icc (μ x) (μ xstar)) :
    (⨅ u ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar u (μ xstar) +
        ENNReal.ofReal (α x) * rateE Fam x u (μ x)) =
      ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (α x) * rateE Fam x v (μ x) ↔
    α xstar * rateD Fam xstar v (μ xstar) + α x * rateD Fam x v (μ x) = 0 := by
  obtain ⟨-, -, -, hder, hc1, hc2, hnn, -⟩ := u9_basic Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH x hx
  rw [u9_inf_eq Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH x hx α h1.le h2.le, u12_val Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH x hx α h1.le h2.le v hv]
  have hFnn : 0 ≤ uF Fam μ xstar α x v := by
    unfold uF
    exact add_nonneg (mul_nonneg h1.le (hnn v).1) (mul_nonneg h2.le (hnn v).2)
  rw [ENNReal.ofReal_eq_ofReal_iff (u9_G_nonneg Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH x hx α h1.le h2.le) hFnn]
  constructor
  · intro heq
    have hmin : IsMinOn (uF Fam μ xstar α x) (Icc (μ x) (μ xstar)) v := fun u hu => by
      show uF Fam μ xstar α x v ≤ uF Fam μ xstar α x u
      rw [← heq]; exact u9_G_le Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH x hx α u hu
    exact (u9_min_interior Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH x hx α h1 h2 v hv hmin).2
  · intro h9
    have hF : ∀ u ∈ Icc (μ x) (μ xstar), HasDerivAt (uF Fam μ xstar α x)
        (α xstar * rateD Fam xstar u (μ xstar) + α x * rateD Fam x u (μ x)) u := fun u hu =>
      ((hder u hu).1.const_mul (α xstar)).add ((hder u hu).2.const_mul (α x))
    have hcF : ConvexOn ℝ (Icc (μ x) (μ xstar)) (uF Fam μ xstar α x) :=
      (hc1.smul h1.le).add (hc2.smul h2.le)
    have hmin : IsMinOn (uF Fam μ xstar α x) (Icc (μ x) (μ xstar)) v := by
      intro u hu
      show uF Fam μ xstar α x v ≤ uF Fam μ xstar α x u
      rcases lt_trichotomy v u with hvu | hvu | hvu
      · have := hcF.le_slope_of_hasDerivAt hv hu hvu (hF v hv)
        rw [h9, slope_def_field] at this
        have hd : 0 < u - v := by linarith
        have := (le_div_iff₀ hd).1 this
        linarith
      · rw [hvu]
      · have := hcF.slope_le_of_hasDerivAt hu hv hvu (hF v hv)
        rw [h9, slope_def_field] at this
        have hd : 0 < v - u := by linarith
        have := (div_le_iff₀ hd).1 this
        linarith
    exact u9_G_eq Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH x hx α v hv hmin


