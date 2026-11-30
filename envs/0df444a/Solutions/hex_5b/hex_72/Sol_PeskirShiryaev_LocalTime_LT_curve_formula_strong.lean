-- Prove2me | solution 1 for PeskirShiryaev.LocalTime.LT.curve_formula_strong
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:58:38.429481+00:00
-- url     : https://prove2.me/submissions/d31056bd-e6c2-4e9c-ace5-31edc0f74d21

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic
import Theorems.hex_f1.hex_1b.Thm_PeskirShiryaev_LocalTime_LT_intClock_value
import Theorems.hex_9c.hex_5d.Thm_PeskirShiryaev_LocalTime_LT_clockIntegral_intClock
import Theorems.hex_01.hex_f6.Thm_PeskirShiryaev_LocalTime_LT_clockIntegral_clockAdd
import Theorems.hex_70.hex_91.Thm_PeskirShiryaev_LocalTime_LT_clockIntegral_clockScale
import Theorems.hex_ae.hex_55.Thm_PeskirShiryaev_LocalTime_LT_clockIntegral_congr_clock
import Theorems.hex_19.hex_b4.Thm_PeskirShiryaev_LocalTime_LT_integrableOn_of_bound
import Theorems.hex_21.hex_6b.Thm_PeskirShiryaev_LocalTime_LT_adapted_clockIntegral
import Theorems.hex_61.hex_e2.Thm_PeskirShiryaev_LocalTime_LT_isProgressive_comp
import Theorems.hex_f2.hex_ba.Thm_PeskirShiryaev_LocalTime_LT_regularCurve_jordan
import Theorems.hex_04.hex_e5.Thm_PeskirShiryaev_LocalTime_LT_clm_zero
import Theorems.hex_ff.hex_0e.Thm_PeskirShiryaev_LocalTime_LT_isStochInt_linear
import Theorems.hex_99.hex_2b.Thm_PeskirShiryaev_LocalTime_LT_isStochInt_one
import Theorems.hex_7a.hex_9c.Thm_PeskirShiryaev_LocalTime_LT_hasBracket_of_isStochInt
import Theorems.hex_6e.hex_6d.Thm_PeskirShiryaev_LocalTime_LT_isStochInt_assoc
import Theorems.hex_de.hex_16.Thm_PeskirShiryaev_LocalTime_LT_isStochInt_zero_integrator
import Theorems.hex_8c.hex_4e.Thm_PeskirShiryaev_LocalTime_LT_ito_above_curve
import Theorems.hex_cc.hex_90.Thm_PeskirShiryaev_LocalTime_LT_tanaka_localTime

section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace PeskirShiryaev.LocalTime.LT.KAux

variable {Ω : Type*} [MeasurableSpace Ω]

lemma measurable_sign' : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

lemma abs_sign_le (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h|h|h <;> rw [h] <;> norm_num

lemma regularCurve_neg {c : ℝ≥0 → ℝ} (hc : RegularCurve c) : RegularCurve (fun t => -c t) := by
  refine ⟨hc.1.neg, fun T => ?_⟩
  unfold BoundedVariationOn
  have : eVariationOn (fun t => -c t) (Set.Icc 0 T) = eVariationOn c (Set.Icc 0 T) := by
    simp only [eVariationOn, edist_neg_neg]
  rw [this]; exact hc.2 T

section Side

variable {c : ℝ≥0 → ℝ} {F : ℝ≥0 → ℝ → ℝ}

def F1 (c : ℝ≥0 → ℝ) (F : ℝ≥0 → ℝ → ℝ) : ℝ≥0 → ℝ → ℝ := fun t x => F t (max x (c t))
def F1t (D : SideDerivatives c F) : ℝ≥0 → ℝ → ℝ := fun t x => D.ftPlus t (max x (c t))
def F1x (D : SideDerivatives c F) : ℝ≥0 → ℝ → ℝ := fun t x => D.fxPlus t (max x (c t))
def F1xx (D : SideDerivatives c F) : ℝ≥0 → ℝ → ℝ := fun t x => D.fxxPlus t (max x (c t))

def F2 (c : ℝ≥0 → ℝ) (F : ℝ≥0 → ℝ → ℝ) : ℝ≥0 → ℝ → ℝ := fun t x => F t (min (-x) (c t))
def F2t (D : SideDerivatives c F) : ℝ≥0 → ℝ → ℝ := fun t x => D.ftMinus t (min (-x) (c t))
def F2x (D : SideDerivatives c F) : ℝ≥0 → ℝ → ℝ := fun t x => -D.fxMinus t (min (-x) (c t))
def F2xx (D : SideDerivatives c F) : ℝ≥0 → ℝ → ℝ := fun t x => D.fxxMinus t (min (-x) (c t))

lemma cont_up (hc : Continuous c) :
    Continuous (fun z : ℝ≥0 × ℝ => ((z.1, max z.2 (c z.1)) : ℝ≥0 × ℝ)) :=
  continuous_fst.prodMk (continuous_snd.max (hc.comp continuous_fst))

lemma cont_down (hc : Continuous c) :
    Continuous (fun z : ℝ≥0 × ℝ => ((z.1, min (-z.2) (c z.1)) : ℝ≥0 × ℝ)) :=
  continuous_fst.prodMk (continuous_snd.neg.min (hc.comp continuous_fst))

lemma evEq_time {c : ℝ≥0 → ℝ} (hc : Continuous c) {t : ℝ≥0} {x : ℝ} (h : c t < x) :
    ∀ᶠ r : ℝ in 𝓝 (t : ℝ), c r.toNNReal < x := by
  have hcont : Continuous (fun r : ℝ => c r.toNNReal) := hc.comp continuous_real_toNNReal
  have : (fun r : ℝ => c r.toNNReal) (t : ℝ) < x := by simpa using h
  exact hcont.continuousAt.eventually (gt_mem_nhds this) |>.mono fun r hr => hr

lemma c12_side1 (hc : Continuous c) (D : SideDerivatives c F) :
    C12Above c (F1 c F) (F1t D) (F1x D) (F1xx D) := by
  refine ⟨D.continuous_F.comp (cont_up hc), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact D.cont_tp.comp_continuous (cont_up hc) (fun z => show c z.1 ≤ max z.2 (c z.1) from le_max_right _ _)
  · exact D.cont_xp.comp_continuous (cont_up hc) (fun z => show c z.1 ≤ max z.2 (c z.1) from le_max_right _ _)
  · exact D.cont_xxp.comp_continuous (cont_up hc) (fun z => show c z.1 ≤ max z.2 (c z.1) from le_max_right _ _)
  · intro t x h
    have hd := D.dtp t x h
    unfold F1 F1t
    rw [max_eq_left h.le]
    refine hd.congr_of_eventuallyEq ?_ ?_
    · refine nhdsWithin_le_nhds ((evEq_time hc h).mono fun r hr => ?_)
      simp only [max_eq_left hr.le]
    · simp [max_eq_left h.le]
  · intro t x h
    unfold F1 F1x
    rw [max_eq_left h.le]
    refine (D.dxp t x h).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    simp only [max_eq_left (le_of_lt (Set.mem_Ioi.mp hy))]
  · intro t x h
    unfold F1x F1xx
    rw [max_eq_left h.le]
    refine (D.dxxp t x h).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    simp only [max_eq_left (le_of_lt (Set.mem_Ioi.mp hy))]

lemma c12_side2 (hc : Continuous c) (D : SideDerivatives c F) :
    C12Above (fun t => -c t) (F2 c F) (F2t D) (F2x D) (F2xx D) := by
  refine ⟨D.continuous_F.comp (cont_down hc), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact D.cont_tm.comp_continuous (cont_down hc) (fun z => show min (-z.2) (c z.1) ≤ c z.1 from min_le_right _ _)
  · exact (D.cont_xm.comp_continuous (cont_down hc) (fun z => show min (-z.2) (c z.1) ≤ c z.1 from min_le_right _ _)).neg
  · exact D.cont_xxm.comp_continuous (cont_down hc) (fun z => show min (-z.2) (c z.1) ≤ c z.1 from min_le_right _ _)
  · intro t x h
    have h' : -x < c t := by linarith
    have hd := D.dtm t (-x) h'
    unfold F2 F2t
    rw [min_eq_left h'.le]
    refine hd.congr_of_eventuallyEq ?_ ?_
    · have hcont : Continuous (fun r : ℝ => c r.toNNReal) := hc.comp continuous_real_toNNReal
      have : -x < (fun r : ℝ => c r.toNNReal) (t : ℝ) := by simpa using h'
      refine nhdsWithin_le_nhds ((hcont.continuousAt.eventually (lt_mem_nhds this)).mono
        fun r hr => ?_)
      simp only [min_eq_left hr.le]
    · simp [min_eq_left h'.le]
  · intro t x h
    have h' : -x < c t := by linarith
    unfold F2 F2x
    rw [min_eq_left h'.le]
    have hd : HasDerivAt (fun y => F t (-y)) (D.fxMinus t (-x) * (-1)) x :=
      (D.dxm t (-x) h').comp x (hasDerivAt_neg x)
    rw [show -D.fxMinus t (-x) = D.fxMinus t (-x) * (-1) by ring]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    have : -y < c t := by have := Set.mem_Ioi.mp hy; linarith
    simp only [min_eq_left this.le]
  · intro t x h
    have h' : -x < c t := by linarith
    unfold F2x F2xx
    rw [min_eq_left h'.le]
    have hd : HasDerivAt (fun y => -D.fxMinus t (-y)) (-(D.fxxMinus t (-x) * (-1))) x :=
      ((D.dxxm t (-x) h').comp x (hasDerivAt_neg x)).neg
    rw [show D.fxxMinus t (-x) = -(D.fxxMinus t (-x) * (-1)) by ring]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    have : -y < c t := by have := Set.mem_Ioi.mp hy; linarith
    simp only [min_eq_left this.le]

noncomputable def gw1 (r : ℝ) : ℝ := (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * Real.sign r
noncomputable def gw2 (r : ℝ) : ℝ := (1 / 2 : ℝ) * 1 + (-1 / 2 : ℝ) * Real.sign r
noncomputable def gwh (r : ℝ) : ℝ := (-1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * Real.sign r

lemma gw1_nonneg (r : ℝ) : 0 ≤ gw1 r := by
  unfold gw1; rcases Real.sign_apply_eq r with h|h|h <;> rw [h] <;> norm_num
lemma gw2_nonneg (r : ℝ) : 0 ≤ gw2 r := by
  unfold gw2; rcases Real.sign_apply_eq r with h|h|h <;> rw [h] <;> norm_num
lemma abs_gw1 (r : ℝ) : |gw1 r| ≤ 1 := by
  unfold gw1; rcases Real.sign_apply_eq r with h|h|h <;> rw [h] <;> norm_num
lemma abs_gw2 (r : ℝ) : |gw2 r| ≤ 1 := by
  unfold gw2; rcases Real.sign_apply_eq r with h|h|h <;> rw [h] <;> norm_num
lemma abs_gwh (r : ℝ) : |gwh r| ≤ 1 := by
  unfold gwh; rcases Real.sign_apply_eq r with h|h|h <;> rw [h] <;> norm_num

variable (D : SideDerivatives c F) (t : ℝ≥0) (x : ℝ)

lemma pw_F : F t x = F1 c F t (max x (c t)) + F2 c F t (-(min x (c t))) - F t (c t) := by
  unfold F1 F2
  rcases lt_trichotomy x (c t) with h|h|h
  · simp [max_eq_right h.le, min_eq_left h.le]
  · subst h; simp <;> ring_nf
  · simp [max_eq_left h.le, min_eq_right h.le]

lemma pw_space : D.spaceAverage t x =
    F1x D t (max x (c t)) * gw1 (x - c t) + F2x D t (-(min x (c t))) * gwh (x - c t) := by
  unfold SideDerivatives.spaceAverage F1x F2x gw1 gwh
  rcases lt_trichotomy x (c t) with h|h|h
  · have : x - c t < 0 := by linarith
    simp [h, h.not_gt, max_eq_right h.le, min_eq_left h.le, Real.sign_of_neg this] <;> ring
  · subst h; simp <;> ring_nf
  · have : 0 < x - c t := by linarith
    simp [h, h.not_gt, max_eq_left h.le, min_eq_right h.le, Real.sign_of_pos this] <;> ring

lemma pw_time : D.timeAverage t x =
    gw1 (x - c t) * F1t D t (max x (c t)) + gw2 (x - c t) * F2t D t (-(min x (c t))) := by
  unfold SideDerivatives.timeAverage F1t F2t gw1 gw2
  rcases lt_trichotomy x (c t) with h|h|h
  · have : x - c t < 0 := by linarith
    simp [h, h.not_gt, max_eq_right h.le, min_eq_left h.le, Real.sign_of_neg this] <;> ring
  · subst h; simp <;> ring_nf
  · have : 0 < x - c t := by linarith
    simp [h, h.not_gt, max_eq_left h.le, min_eq_right h.le, Real.sign_of_pos this] <;> ring

lemma pw_second : D.secondOff t x = Real.sign (x - c t) ^ 2 *
    (gw1 (x - c t) ^ 2 * F1xx D t (max x (c t)) +
      gwh (x - c t) ^ 2 * F2xx D t (-(min x (c t)))) := by
  unfold SideDerivatives.secondOff F1xx F2xx gw1 gwh
  rcases lt_trichotomy x (c t) with h|h|h
  · have : x - c t < 0 := by linarith
    simp [h, h.not_gt, max_eq_right h.le, min_eq_left h.le, Real.sign_of_neg this] <;> ring
  · subst h; simp <;> ring_nf
  · have : 0 < x - c t := by linarith
    simp [h, h.not_gt, max_eq_left h.le, min_eq_right h.le, Real.sign_of_pos this] <;> ring

lemma pw_jump : D.jumpOn t x = (1 - Real.sign (x - c t) ^ 2) *
    (F1x D t (max x (c t)) + F2x D t (-(min x (c t)))) := by
  unfold SideDerivatives.jumpOn F1x F2x
  rcases lt_trichotomy x (c t) with h|h|h
  · have : x - c t < 0 := by linarith
    simp [h.ne, Real.sign_of_neg this] <;> ring
  · subst h; simp <;> ring_nf
  · have : 0 < x - c t := by linarith
    simp [h.ne', Real.sign_of_pos this] <;> ring

lemma pw_timeLeft :
    F1t D t (max x (c t)) + F2t D t (-(min x (c t))) - F1t D t (c t) =
      D.timeAverage t x - gw1 (x - c t) * (F1t D t (c t) - F2t D t (-(c t))) := by
  rw [pw_time]
  unfold F1t F2t gw1 gw2
  rcases lt_trichotomy x (c t) with h|h|h
  · have : x - c t < 0 := by linarith
    simp [max_eq_right h.le, min_eq_left h.le, Real.sign_of_neg this] <;> ring
  · subst h; simp <;> ring_nf
  · have : 0 < x - c t := by linarith
    simp [max_eq_left h.le, min_eq_right h.le, Real.sign_of_pos this] <;> ring

lemma pw_pcoef :
    F1x D t (max x (c t)) - gw1 (x - c t) * F1x D t (max x (c t))
      + gw2 (x - c t) * F2x D t (-(min x (c t))) - F2x D t (-(min x (c t))) - F1x D t (c t) =
      -(gw1 (x - c t) * (F1x D t (c t) + F2x D t (-(c t)))) := by
  unfold F1x F2x gw1 gw2
  rcases lt_trichotomy x (c t) with h|h|h
  · have : x - c t < 0 := by linarith
    simp [max_eq_right h.le, min_eq_left h.le, Real.sign_of_neg this] <;> ring
  · subst h; simp <;> ring_nf
  · have : 0 < x - c t := by linarith
    simp [max_eq_left h.le, min_eq_right h.le, Real.sign_of_pos this] <;> ring

lemma F1_curve (t : ℝ≥0) : F1 c F t (c t) = F t (c t) := by simp [F1]
lemma F2_curve (t : ℝ≥0) : F2 c F t (-(c t)) = F t (c t) := by simp [F2]

lemma gwh_eq (r : ℝ) : gwh r = -gw2 r := by unfold gwh gw2; ring

lemma measurable_gw1 : Measurable gw1 := by
  unfold gw1; exact measurable_const.add (measurable_const.mul measurable_sign')
lemma measurable_gw2 : Measurable gw2 := by
  unfold gw2; exact measurable_const.add (measurable_const.mul measurable_sign')
lemma measurable_gwh : Measurable gwh := by
  unfold gwh; exact measurable_const.add (measurable_const.mul measurable_sign')

lemma max_eq_half (x y : ℝ) : max x y = y + ((x - y) + |x - y|) / 2 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring

lemma negmin_eq_half (x y : ℝ) : -(min x y) = -y + (-(x - y) + |x - y|) / 2 := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring

lemma cont_dn (hc : Continuous c) :
    Continuous (fun z : ℝ≥0 × ℝ => ((z.1, -(min z.2 (c z.1))) : ℝ≥0 × ℝ)) :=
  continuous_fst.prodMk (continuous_snd.min (hc.comp continuous_fst)).neg

lemma cont_cv (hc : Continuous c) :
    Continuous (fun z : ℝ≥0 × ℝ => ((z.1, c z.1) : ℝ≥0 × ℝ)) :=
  continuous_fst.prodMk (hc.comp continuous_fst)

lemma cont_ncv (hc : Continuous c) :
    Continuous (fun z : ℝ≥0 × ℝ => ((z.1, -(c z.1)) : ℝ≥0 × ℝ)) :=
  continuous_fst.prodMk (hc.comp continuous_fst).neg

end Side

section Nu

open Set

variable {μ₁ μ₂ μ₃ : Measure ℝ} [IsLocallyFiniteMeasure μ₁] [IsLocallyFiniteMeasure μ₂]
  [IsLocallyFiniteMeasure μ₃] {f₁ f₂ f₃ : ℝ → ℝ}

noncomputable def Pp (μ₁ μ₂ μ₃ : Measure ℝ) (f₁ f₂ f₃ : ℝ → ℝ) (E : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ s in E, ENNReal.ofReal (f₁ s) ∂μ₁ + ∫⁻ s in E, ENNReal.ofReal (f₂ s) ∂μ₂ +
    ∫⁻ s in E, ENNReal.ofReal (f₃ s) ∂μ₃

omit [IsLocallyFiniteMeasure μ₁] [IsLocallyFiniteMeasure μ₂] [IsLocallyFiniteMeasure μ₃] in
lemma pm_iff {E : Set ℝ} (h₁ : IntegrableOn f₁ E μ₁) (h₂ : IntegrableOn f₂ E μ₂)
    (h₃ : IntegrableOn f₃ E μ₃) :
    Pp μ₁ μ₂ μ₃ f₁ f₂ f₃ E = Pp μ₁ μ₂ μ₃ (fun s => -f₁ s) (fun s => -f₂ s) (fun s => -f₃ s) E ↔
      ∫ s in E, f₁ s ∂μ₁ + ∫ s in E, f₂ s ∂μ₂ + ∫ s in E, f₃ s ∂μ₃ = 0 := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part h₁,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part h₂,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part h₃]
  have a₁ := h₁.lintegral_lt_top.ne
  have a₂ := h₂.lintegral_lt_top.ne
  have a₃ := h₃.lintegral_lt_top.ne
  have b₁ := h₁.neg.lintegral_lt_top.ne
  have b₂ := h₂.neg.lintegral_lt_top.ne
  have b₃ := h₃.neg.lintegral_lt_top.ne
  simp only [Pi.neg_apply] at b₁ b₂ b₃
  simp only [Pp]
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨a₁, a₂⟩, a₃⟩)
      (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨b₁, b₂⟩, b₃⟩),
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨a₁, a₂⟩) a₃, ENNReal.toReal_add a₁ a₂,
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨b₁, b₂⟩) b₃, ENNReal.toReal_add b₁ b₂]
  constructor <;> intro h <;> linarith

lemma nu_set (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hf₃ : Continuous f₃)
    (h : ∀ u : ℝ, 0 ≤ u → ∫ s in Ioc 0 u, f₁ s ∂μ₁ + ∫ s in Ioc 0 u, f₂ s ∂μ₂ +
      ∫ s in Ioc 0 u, f₃ s ∂μ₃ = 0)
    (T : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    ∫ s in Ioc 0 T ∩ A, f₁ s ∂μ₁ + ∫ s in Ioc 0 T ∩ A, f₂ s ∂μ₂ +
      ∫ s in Ioc 0 T ∩ A, f₃ s ∂μ₃ = 0 := by
  have split : ∀ (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] (f : ℝ → ℝ), Continuous f →
      ∀ u v : ℝ, 0 ≤ u → u ≤ v →
      ∫ s in Ioc 0 v, f s ∂μ = ∫ s in Ioc 0 u, f s ∂μ + ∫ s in Ioc u v, f s ∂μ := by
    intro μ _ f hf u v hu huv
    rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      hf.integrableOn_Ioc hf.integrableOn_Ioc, Ioc_union_Ioc_eq_Ioc hu huv]
  have hI : ∀ u v : ℝ, 0 ≤ u → ∫ s in Ioc u v, f₁ s ∂μ₁ + ∫ s in Ioc u v, f₂ s ∂μ₂ +
      ∫ s in Ioc u v, f₃ s ∂μ₃ = 0 := by
    intro u v hu
    rcases le_or_gt v u with huv | huv
    · simp [Ioc_eq_empty_of_le huv]
    · have h1 := h u hu
      have h2 := h v (hu.trans huv.le)
      rw [split μ₁ f₁ hf₁ u v hu huv.le, split μ₂ f₂ hf₂ u v hu huv.le,
        split μ₃ f₃ hf₃ u v hu huv.le] at h2
      linarith
  have hint : ∀ (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] (f : ℝ → ℝ), Continuous f →
      ∀ B, B ⊆ Icc 0 T → IntegrableOn f B μ :=
    fun μ _ f hf B hB => hf.integrableOn_Icc.mono_set hB
  let ρp : Measure ℝ := (μ₁.withDensity (fun s => ENNReal.ofReal (f₁ s)) +
    μ₂.withDensity (fun s => ENNReal.ofReal (f₂ s)) +
    μ₃.withDensity (fun s => ENNReal.ofReal (f₃ s))).restrict (Ioc 0 T)
  let ρm : Measure ℝ := (μ₁.withDensity (fun s => ENNReal.ofReal (-f₁ s)) +
    μ₂.withDensity (fun s => ENNReal.ofReal (-f₂ s)) +
    μ₃.withDensity (fun s => ENNReal.ofReal (-f₃ s))).restrict (Ioc 0 T)
  have hρp : ∀ B, MeasurableSet B → ρp B = Pp μ₁ μ₂ μ₃ f₁ f₂ f₃ (B ∩ Ioc 0 T) := by
    intro B hB
    simp only [ρp, Measure.restrict_apply hB, Measure.add_apply,
      withDensity_apply _ (hB.inter measurableSet_Ioc), Pp]
  have hρm : ∀ B, MeasurableSet B → ρm B =
      Pp μ₁ μ₂ μ₃ (fun s => -f₁ s) (fun s => -f₂ s) (fun s => -f₃ s) (B ∩ Ioc 0 T) := by
    intro B hB
    simp only [ρm, Measure.restrict_apply hB, Measure.add_apply,
      withDensity_apply _ (hB.inter measurableSet_Ioc), Pp]
  have hIoc : ∀ a b, ρp (Ioc a b) = ρm (Ioc a b) := by
    intro a b
    rw [hρp _ measurableSet_Ioc, hρm _ measurableSet_Ioc, Ioc_inter_Ioc]
    have hsub : Ioc (max a 0) (min b T) ⊆ Icc 0 T := fun x hx =>
      ⟨(le_max_right a 0).trans hx.1.le, hx.2.trans (min_le_right _ _)⟩
    exact (pm_iff (hint μ₁ f₁ hf₁ _ hsub) (hint μ₂ f₂ hf₂ _ hsub) (hint μ₃ f₃ hf₃ _ hsub)).2
      (hI _ _ (le_max_right _ _))
  have hsubS : Ioc 0 T ⊆ Icc 0 T := Ioc_subset_Icc_self
  have : IsFiniteMeasure ρp := by
    refine ⟨?_⟩
    rw [hρp _ MeasurableSet.univ, univ_inter]
    simp only [Pp]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2
      ⟨(hint μ₁ f₁ hf₁ _ hsubS).lintegral_lt_top, (hint μ₂ f₂ hf₂ _ hsubS).lintegral_lt_top⟩,
      (hint μ₃ f₃ hf₃ _ hsubS).lintegral_lt_top⟩
  have huniv : ρp univ = ρm univ := by
    have := hIoc 0 T
    rw [hρp _ measurableSet_Ioc, hρm _ measurableSet_Ioc, inter_self] at this
    rw [hρp _ MeasurableSet.univ, hρm _ MeasurableSet.univ, univ_inter]
    exact this
  have heq : ρp = ρm := Measure.ext_of_Ioc_finite ρp ρm huniv (fun a b _ => hIoc a b)
  have hA' : ρp A = ρm A := by rw [heq]
  rw [hρp _ hA, hρm _ hA] at hA'
  have hsub : A ∩ Ioc 0 T ⊆ Icc 0 T := fun x hx => Ioc_subset_Icc_self hx.2
  rw [inter_comm]
  exact (pm_iff (hint μ₁ f₁ hf₁ _ hsub) (hint μ₂ f₂ hf₂ _ hsub) (hint μ₃ f₃ hf₃ _ hsub)).1 hA'

lemma nu_gw1 (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hf₃ : Continuous f₃)
    (h : ∀ u : ℝ, 0 ≤ u → ∫ s in Ioc 0 u, f₁ s ∂μ₁ + ∫ s in Ioc 0 u, f₂ s ∂μ₂ +
      ∫ s in Ioc 0 u, f₃ s ∂μ₃ = 0)
    (T : ℝ) {ξ : ℝ → ℝ} (hξ : Measurable ξ) :
    ∫ s in Ioc 0 T, gw1 (ξ s) * f₁ s ∂μ₁ + ∫ s in Ioc 0 T, gw1 (ξ s) * f₂ s ∂μ₂ +
      ∫ s in Ioc 0 T, gw1 (ξ s) * f₃ s ∂μ₃ = 0 := by
  have hA : MeasurableSet {s | 0 < ξ s} := measurableSet_lt measurable_const hξ
  have hB : MeasurableSet {s | ξ s = 0} := measurableSet_eq_fun hξ measurable_const
  have key : ∀ (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] (f : ℝ → ℝ), Continuous f →
      ∫ s in Ioc 0 T, gw1 (ξ s) * f s ∂μ = ∫ s in Ioc 0 T ∩ {s | 0 < ξ s}, f s ∂μ +
        (1 / 2) * ∫ s in Ioc 0 T ∩ {s | ξ s = 0}, f s ∂μ := by
    intro μ _ f hf
    have hpt : ∀ s, gw1 (ξ s) * f s =
        {s | 0 < ξ s}.indicator f s + (1 / 2) * {s | ξ s = 0}.indicator f s := by
      intro s
      simp only [Set.indicator, Set.mem_ofPred_eq, gw1]
      rcases lt_trichotomy (ξ s) 0 with h | h | h
      · simp [h.not_gt, h.ne, Real.sign_of_neg h]
      · simp [h]
      · simp [h, h.ne', Real.sign_of_pos h]; ring
    simp_rw [hpt]
    rw [integral_add (hf.integrableOn_Ioc.indicator hA)
      ((hf.integrableOn_Ioc.indicator hB).const_mul _), integral_const_mul,
      setIntegral_indicator hA, setIntegral_indicator hB]
  rw [key μ₁ f₁ hf₁, key μ₂ f₂ hf₂, key μ₃ f₃ hf₃]
  have e1 := nu_set hf₁ hf₂ hf₃ h T hA
  have e2 := nu_set hf₁ hf₂ hf₃ h T hB
  linarith

end Nu

section Clock

variable {X : ℝ≥0 → Ω → ℝ} {ω : Ω}

def GoodFn (φ : ℝ≥0 → ℝ → ℝ) : Prop :=
  Measurable (fun z : ℝ≥0 × ℝ => φ z.1 z.2) ∧ ∃ ψ : ℝ≥0 → ℝ → ℝ,
    Continuous (fun z : ℝ≥0 × ℝ => ψ z.1 z.2) ∧ ∀ s x, |φ s x| ≤ ψ s x

lemma path_cont (hX : Continuous fun t => X t ω) :
    Continuous (fun s : ℝ => ((s.toNNReal, X s.toNNReal ω) : ℝ≥0 × ℝ)) :=
  continuous_real_toNNReal.prodMk (hX.comp continuous_real_toNNReal)

lemma GoodFn.meas {φ : ℝ≥0 → ℝ → ℝ} (hφ : GoodFn φ) (hX : Continuous fun t => X t ω) :
    Measurable (fun s : ℝ => φ s.toNNReal (X s.toNNReal ω)) :=
  hφ.1.comp (path_cont hX).measurable

lemma GoodFn.int {φ : ℝ≥0 → ℝ → ℝ} (hφ : GoodFn φ) (hX : Continuous fun t => X t ω)
    (K : IncreasingClock Ω) (t : ℝ≥0) :
    IntegrableOn (fun s : ℝ => φ s.toNNReal (X s.toNNReal ω)) (Set.Ioc 0 (t : ℝ))
      (K.path ω).measure := by
  have hm := hφ.meas hX
  obtain ⟨-, ψ, hψ, hb⟩ := hφ
  exact integrableOn_of_bound (H := fun s w => φ s (X s w)) (B := fun s w => ψ s (X s w))
    hm (hψ.comp (continuous_id.prodMk hX)) (fun s => hb s (X s ω)) t

lemma good_cont {φ : ℝ≥0 → ℝ → ℝ} (h : Continuous fun z : ℝ≥0 × ℝ => φ z.1 z.2) : GoodFn φ :=
  ⟨h.measurable, fun s x => |φ s x|, continuous_abs.comp h, fun _ _ => le_rfl⟩

lemma good_w {w : ℝ≥0 → ℝ → ℝ} (hw : Measurable fun z : ℝ≥0 × ℝ => w z.1 z.2)
    (hb : ∀ s x, |w s x| ≤ 1) : GoodFn w :=
  ⟨hw, fun _ _ => 1, continuous_const, hb⟩

lemma good_wmul {w f : ℝ≥0 → ℝ → ℝ} (hw : Measurable fun z : ℝ≥0 × ℝ => w z.1 z.2)
    (hb : ∀ s x, |w s x| ≤ 1) (hf : Continuous fun z : ℝ≥0 × ℝ => f z.1 z.2) :
    GoodFn (fun s x => w s x * f s x) :=
  ⟨hw.mul hf.measurable, fun s x => |f s x|, continuous_abs.comp hf, fun s x => by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hb s x)⟩

lemma ci_lin2 (hX : Continuous fun t => X t ω) (K : IncreasingClock Ω)
    {χ φ₁ φ₂ : ℝ≥0 → ℝ → ℝ} (a₁ a₂ : ℝ) (h₁ : GoodFn φ₁) (h₂ : GoodFn φ₂)
    (h : ∀ s x, χ s x = a₁ * φ₁ s x + a₂ * φ₂ s x) (t : ℝ≥0) :
    clockIntegral K (fun s w => χ s (X s w)) t ω =
      a₁ * clockIntegral K (fun s w => φ₁ s (X s w)) t ω +
        a₂ * clockIntegral K (fun s w => φ₂ s (X s w)) t ω := by
  simp only [clockIntegral]
  simp_rw [h]
  rw [integral_add ((h₁.int hX K t).const_mul a₁) ((h₂.int hX K t).const_mul a₂),
    integral_const_mul, integral_const_mul]

lemma ci_lin5 (hX : Continuous fun t => X t ω) (K : IncreasingClock Ω)
    {χ φ₁ φ₂ φ₃ φ₄ φ₅ : ℝ≥0 → ℝ → ℝ} (a₁ a₂ a₃ a₄ a₅ : ℝ) (h₁ : GoodFn φ₁) (h₂ : GoodFn φ₂)
    (h₃ : GoodFn φ₃) (h₄ : GoodFn φ₄) (h₅ : GoodFn φ₅)
    (h : ∀ s x, χ s x = a₁ * φ₁ s x + a₂ * φ₂ s x + a₃ * φ₃ s x + a₄ * φ₄ s x + a₅ * φ₅ s x)
    (t : ℝ≥0) :
    clockIntegral K (fun s w => χ s (X s w)) t ω =
      a₁ * clockIntegral K (fun s w => φ₁ s (X s w)) t ω +
        a₂ * clockIntegral K (fun s w => φ₂ s (X s w)) t ω +
        a₃ * clockIntegral K (fun s w => φ₃ s (X s w)) t ω +
        a₄ * clockIntegral K (fun s w => φ₄ s (X s w)) t ω +
        a₅ * clockIntegral K (fun s w => φ₅ s (X s w)) t ω := by
  simp only [clockIntegral]
  simp_rw [h]
  have i₁ := (h₁.int hX K t).const_mul a₁
  have i₂ := (h₂.int hX K t).const_mul a₂
  have i₃ := (h₃.int hX K t).const_mul a₃
  have i₄ := (h₄.int hX K t).const_mul a₄
  have i₅ := (h₅.int hX K t).const_mul a₅
  rw [integral_add (by exact ((i₁.add i₂).add i₃).add i₄) i₅,
    integral_add (by exact (i₁.add i₂).add i₃) i₄, integral_add (by exact i₁.add i₂) i₃,
    integral_add i₁ i₂, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul]

lemma ci_null_aux {μ : Measure ℝ} {S A : Set ℝ} (hS : MeasurableSet S) (hA : MeasurableSet A)
    (hfin : μ S < ⊤) (hI : ∫ s in S, A.indicator (fun _ => (1 : ℝ)) s ∂μ = 0) {f g : ℝ → ℝ}
    (h : ∀ s, s ∉ A → f s = g s) : ∫ s in S, f s ∂μ = ∫ s in S, g s ∂μ := by
  rw [setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, measureReal_def] at hI
  have h0 : μ (S ∩ A) = 0 := by
    rcases (ENNReal.toReal_eq_zero_iff _).1 hI with h | h
    · exact h
    · exact absurd h (ne_top_of_le_ne_top hfin.ne (measure_mono Set.inter_subset_left))
  refine setIntegral_congr_ae hS ?_
  have : ∀ᵐ s ∂μ, s ∉ S ∩ A := measure_eq_zero_iff_ae_notMem.1 h0
  filter_upwards [this] with s hs hsS
  exact h s (fun hsA => hs ⟨hsS, hsA⟩)

lemma ci_null_ne {c : ℝ≥0 → ℝ} (hX : Continuous fun t => X t ω) (hc : Continuous c)
    (K : IncreasingClock Ω) {χ ψ : ℝ≥0 → ℝ → ℝ} {t : ℝ≥0}
    (hI : clockIntegral K (fun s w => if X s w - c s = 0 then 0 else 1) t ω = 0)
    (h : ∀ s x, x - c s = 0 → χ s x = ψ s x) :
    clockIntegral K (fun s w => χ s (X s w)) t ω = clockIntegral K (fun s w => ψ s (X s w)) t ω := by
  have hξ : Measurable (fun s : ℝ => X s.toNNReal ω - c s.toNNReal) :=
    ((hX.comp continuous_real_toNNReal).sub (hc.comp continuous_real_toNNReal)).measurable
  have hA : MeasurableSet {s : ℝ | X s.toNNReal ω - c s.toNNReal = 0}ᶜ :=
    (measurableSet_eq_fun hξ measurable_const).compl
  refine ci_null_aux measurableSet_Ioc hA measure_Ioc_lt_top ?_ ?_
  · refine Eq.trans ?_ hI
    unfold clockIntegral; congr 1
    try (funext s; by_cases hs : X s.toNNReal ω - c s.toNNReal = 0 <;> simp [Set.indicator, hs])
  · intro s hs
    exact h _ _ (by simpa using hs)

lemma ci_null_eq {c : ℝ≥0 → ℝ} (hX : Continuous fun t => X t ω) (hc : Continuous c)
    (K : IncreasingClock Ω) {χ ψ : ℝ≥0 → ℝ → ℝ} {t : ℝ≥0}
    (hI : clockIntegral K (fun s w => if X s w - c s = 0 then 1 else 0) t ω = 0)
    (h : ∀ s x, x - c s ≠ 0 → χ s x = ψ s x) :
    clockIntegral K (fun s w => χ s (X s w)) t ω = clockIntegral K (fun s w => ψ s (X s w)) t ω := by
  have hξ : Measurable (fun s : ℝ => X s.toNNReal ω - c s.toNNReal) :=
    ((hX.comp continuous_real_toNNReal).sub (hc.comp continuous_real_toNNReal)).measurable
  have hA : MeasurableSet {s : ℝ | X s.toNNReal ω - c s.toNNReal = 0} :=
    measurableSet_eq_fun hξ measurable_const
  refine ci_null_aux measurableSet_Ioc hA measure_Ioc_lt_top ?_ ?_
  · refine Eq.trans ?_ hI
    unfold clockIntegral; congr 1
    try (funext s; by_cases hs : X s.toNNReal ω - c s.toNNReal = 0 <;> simp [Set.indicator, hs])
  · intro s hs
    exact h _ _ hs

lemma clockAdd_value' (K₁ K₂ : IncreasingClock Ω) (t : ℝ≥0) (ω : Ω) :
    (clockAdd K₁ K₂).value t ω = K₁.value t ω + K₂.value t ω := by simp [clockAdd]
lemma clockScale_value' (a : ℝ≥0) (K : IncreasingClock Ω) (t : ℝ≥0) (ω : Ω) :
    (clockScale a K).value t ω = a * K.value t ω := by simp [clockScale]
lemma zeroClock_value' (t : ℝ≥0) (ω : Ω) : (zeroClock Ω).value t ω = 0 := by
  unfold zeroClock; exact clockOf_value _ _ _ _ t ω

lemma ci_zeroClock (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    clockIntegral (zeroClock Ω) H t ω = 0 := by
  have := (clockIntegral_congr_clock (K₁ := zeroClock Ω) (K₂ := clockScale 0 (zeroClock Ω))
    (ω := ω) (fun t => by simp [zeroClock_value', clockScale_value']) H t).1
  rw [this, clockIntegral_clockScale]; simp

lemma ci_one (K : IncreasingClock Ω) (ω : Ω) (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 (t : ℝ), (1 : ℝ) ∂(K.path ω).measure = K.value t ω := by
  rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, StieltjesFunction.measure_Ioc,
    K.zero_nonpos ω 0 le_rfl, sub_zero, ENNReal.toReal_ofReal]
  · rfl
  · have h := (K.path ω).mono (show (0 : ℝ) ≤ t from t.2)
    rwa [K.zero_nonpos ω 0 le_rfl] at h

lemma intClock_w_value {c : ℝ≥0 → ℝ} (hX : Continuous fun t => X t ω) (hc : Continuous c)
    {K : IncreasingClock Ω} {w : ℝ → ℝ} (a b : ℝ) (hw : ∀ r, w r = a * 1 + b * Real.sign r)
    (hnn : ∀ r, 0 ≤ w r) (t : ℝ≥0) :
    (intClock K (fun s w' => w (X s w' - c s))).value t ω =
      a * K.value t ω + b * clockIntegral K (fun s w' => Real.sign (X s w' - c s)) t ω := by
  have hm : Measurable fun z : ℝ≥0 × ℝ => Real.sign (z.2 - c z.1) :=
    measurable_sign'.comp (continuous_snd.sub (hc.comp continuous_fst)).measurable
  have hsg : GoodFn (fun s x => Real.sign (x - c s)) := good_w hm (fun s x => abs_sign_le _)
  have haff : GoodFn (fun s x => a * 1 + b * Real.sign (x - c s)) :=
    ⟨measurable_const.add (measurable_const.mul hm), fun _ _ => |a| + |b|, continuous_const,
      fun s x => by
        calc |a * 1 + b * Real.sign (x - c s)| ≤ |a * 1| + |b * Real.sign (x - c s)| :=
              abs_add_le _ _
          _ ≤ |a| + |b| := by
              rw [mul_one, abs_mul]
              linarith [mul_le_of_le_one_right (abs_nonneg b) (abs_sign_le (x - c s))]⟩
  have hfun : (fun s w' => w (X s w' - c s)) =
      fun s w' => a * 1 + b * Real.sign (X s w' - c s) :=
    funext fun s => funext fun w' => hw _
  rw [hfun, intClock_value (fun s w' => by rw [← hw]; exact hnn _)
    (fun t => haff.int hX K t) t]
  refine (ci_lin2 (χ := fun s x => a * 1 + b * Real.sign (x - c s)) (φ₁ := fun _ _ => 1)
    (φ₂ := fun s x => Real.sign (x - c s)) hX K a b (good_cont continuous_const) hsg
    (fun s x => rfl) t).trans ?_
  congr 1; congr 1; exact ci_one K ω t

lemma ci_add_clock (hX : Continuous fun t => X t ω) {K₁ K₂ : IncreasingClock Ω}
    {φ : ℝ≥0 → ℝ → ℝ} (hφ : GoodFn φ) (t : ℝ≥0) :
    clockIntegral (clockAdd K₁ K₂) (fun s w => φ s (X s w)) t ω =
      clockIntegral K₁ (fun s w => φ s (X s w)) t ω +
        clockIntegral K₂ (fun s w => φ s (X s w)) t ω :=
  clockIntegral_clockAdd (hφ.int hX K₁ t) (hφ.int hX K₂ t)

lemma ci_intClock_w (hX : Continuous fun t => X t ω) {K : IncreasingClock Ω}
    {wt φ : ℝ≥0 → ℝ → ℝ} (hwnn : ∀ s x, 0 ≤ wt s x) (hw : GoodFn wt) (hφ : GoodFn φ)
    (t : ℝ≥0) :
    clockIntegral (intClock K (fun s w => wt s (X s w))) (fun s w => φ s (X s w)) t ω =
      clockIntegral K (fun s w => wt s (X s w) * φ s (X s w)) t ω :=
  clockIntegral_intClock (fun s w => hwnn s (X s w)) (fun t => hw.int hX K t) (hw.meas hX)
    (hφ.meas hX) t

lemma expand_A (hX : Continuous fun t => X t ω) {K₀ V K' L : IncreasingClock Ω}
    {wt φ : ℝ≥0 → ℝ → ℝ} (hwnn : ∀ s x, 0 ≤ wt s x)
    (hwm : Measurable fun z : ℝ≥0 × ℝ => wt z.1 z.2) (hwb : ∀ s x, |wt s x| ≤ 1)
    (hφ : Continuous fun z : ℝ≥0 × ℝ => φ z.1 z.2) (t : ℝ≥0) :
    clockIntegral (clockAdd K₀ (clockAdd (intClock (clockAdd V K') (fun s w => wt s (X s w)))
        (clockScale 2⁻¹ L))) (fun s w => φ s (X s w)) t ω =
      clockIntegral K₀ (fun s w => φ s (X s w)) t ω +
        (clockIntegral V (fun s w => wt s (X s w) * φ s (X s w)) t ω +
          clockIntegral K' (fun s w => wt s (X s w) * φ s (X s w)) t ω) +
        1 / 2 * clockIntegral L (fun s w => φ s (X s w)) t ω := by
  have gφ := good_cont hφ
  have gw := good_w hwm hwb
  have gwφ := good_wmul hwm hwb hφ
  rw [ci_add_clock hX gφ, ci_add_clock hX gφ, ci_intClock_w hX hwnn gw gφ,
    clockIntegral_clockScale, ci_add_clock hX gwφ]
  push_cast; ring

lemma expand_B (hX : Continuous fun t => X t ω) {K₀ V K' : IncreasingClock Ω}
    {wt φ : ℝ≥0 → ℝ → ℝ} (hwnn : ∀ s x, 0 ≤ wt s x)
    (hwm : Measurable fun z : ℝ≥0 × ℝ => wt z.1 z.2) (hwb : ∀ s x, |wt s x| ≤ 1)
    (hφ : Continuous fun z : ℝ≥0 × ℝ => φ z.1 z.2) (t : ℝ≥0) :
    clockIntegral (clockAdd K₀ (intClock (clockAdd V K') (fun s w => wt s (X s w))))
        (fun s w => φ s (X s w)) t ω =
      clockIntegral K₀ (fun s w => φ s (X s w)) t ω +
        (clockIntegral V (fun s w => wt s (X s w) * φ s (X s w)) t ω +
          clockIntegral K' (fun s w => wt s (X s w) * φ s (X s w)) t ω) := by
  have gφ := good_cont hφ
  have gw := good_w hwm hwb
  have gwφ := good_wmul hwm hwb hφ
  rw [ci_add_clock hX gφ, ci_intClock_w hX hwnn gw gφ, ci_add_clock hX gwφ]

lemma expand_R (hX : Continuous fun t => X t ω) {K : IncreasingClock Ω}
    {wt φ : ℝ≥0 → ℝ → ℝ} (hwm : Measurable fun z : ℝ≥0 × ℝ => wt z.1 z.2)
    (hwb : ∀ s x, |wt s x| ≤ 1) (hφ : Continuous fun z : ℝ≥0 × ℝ => φ z.1 z.2) (t : ℝ≥0) :
    clockIntegral (intClock K (fun s w => wt s (X s w) ^ 2)) (fun s w => φ s (X s w)) t ω =
      clockIntegral K (fun s w => wt s (X s w) ^ 2 * φ s (X s w)) t ω :=
  ci_intClock_w (wt := fun s x => wt s x ^ 2) hX (fun s x => sq_nonneg _)
    (good_w (hwm.pow_const 2) (fun s x => by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hwb s x))) (good_cont hφ) t

end Clock

section Adapt

variable {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}

lemma adapted_det {K : IncreasingClock Ω} {f : ℝ≥0 → ℝ} (h : ∀ t ω, K.value t ω = f t) :
    Adapted ℱ K.value := fun t => by
  have : K.value t = fun _ => f t := funext (h t)
  rw [this]; exact measurable_const

lemma adapted_clockAdd {K₁ K₂ : IncreasingClock Ω} (h₁ : Adapted ℱ K₁.value)
    (h₂ : Adapted ℱ K₂.value) : Adapted ℱ (clockAdd K₁ K₂).value := fun t => by
  have : (clockAdd K₁ K₂).value t = fun ω => K₁.value t ω + K₂.value t ω :=
    funext fun ω => clockAdd_value' K₁ K₂ t ω
  rw [this]; exact (h₁ t).add (h₂ t)

lemma adapted_clockScale (a : ℝ≥0) {K : IncreasingClock Ω} (h : Adapted ℱ K.value) :
    Adapted ℱ (clockScale a K).value := fun t => by
  have : (clockScale a K).value t = fun ω => (a : ℝ) * K.value t ω :=
    funext fun ω => clockScale_value' a K t ω
  rw [this]; exact measurable_const.mul (h t)

lemma adapted_intClock {X : ℝ≥0 → Ω → ℝ} (hXc : ∀ ω, Continuous fun t => X t ω)
    (hXa : Adapted ℱ X) {K : IncreasingClock Ω} (hK : Adapted ℱ K.value)
    {wt : ℝ≥0 → ℝ → ℝ} (hnn : ∀ s x, 0 ≤ wt s x) (hw : GoodFn wt) :
    Adapted ℱ (intClock K (fun s w => wt s (X s w))).value := by
  have : (intClock K (fun s w => wt s (X s w))).value = clockIntegral K (fun s w => wt s (X s w)) := by
    funext t ω; exact intClock_value (fun s w => hnn s (X s w)) (fun t => hw.int (hXc ω) K t) t
  rw [this]; exact adapted_clockIntegral hK (isProgressive_comp hXc hXa hw.1)

lemma locBdd_mul {X : ℝ≥0 → Ω → ℝ} (hXc : ∀ ω, Continuous fun t => X t ω) (hXa : Adapted ℱ X)
    {φ : ℝ≥0 → ℝ → ℝ} (hφ : Continuous fun z : ℝ≥0 × ℝ => φ z.1 z.2) {G : ℝ≥0 → Ω → ℝ}
    (hG : ∀ t ω, |G t ω| ≤ 1) :
    LocBddBy ℱ (fun s ω => φ s (X s ω) * G s ω) (fun s ω => |φ s (X s ω)|) :=
  ⟨fun ω => continuous_abs.comp (hφ.comp (continuous_id.prodMk (hXc ω))),
   fun t => (continuous_abs.comp (hφ.comp ((continuous_const (y := t)).prodMk
     continuous_id))).measurable.comp (hXa t),
   fun t ω => by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hG t ω)⟩

lemma locBdd_one_bdd {G : ℝ≥0 → Ω → ℝ} (hG : ∀ t ω, |G t ω| ≤ 1) :
    LocBddBy ℱ G (fun _ _ => 1) :=
  ⟨fun _ => continuous_const, fun _ => measurable_const, hG⟩

lemma hasBracket_zero {P : Measure Ω} [IsProbabilityMeasure P] :
    HasBracket P ℱ (fun _ _ => (0 : ℝ)) (zeroClock Ω) := by
  have hv : (zeroClock Ω).value = fun _ _ => 0 := by funext t ω; exact zeroClock_value' t ω
  refine ⟨clm_zero, ?_, ?_⟩
  · rw [hv]; exact fun _ => measurable_const
  · show ContinuousLocalMartingale P ℱ (fun t ω => (0 : ℝ) ^ 2 - (zeroClock Ω).value t ω)
    have : (fun t ω => (0 : ℝ) ^ 2 - (zeroClock Ω).value t ω) = fun _ _ => 0 := by
      funext t ω; simp [zeroClock_value']
    rw [this]; exact clm_zero

end Adapt

lemma locBdd {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {X : ℝ≥0 → Ω → ℝ}
    (hXc : ∀ ω, Continuous fun t => X t ω) (hXa : Adapted ℱ X)
    {φ : ℝ≥0 → ℝ → ℝ} (hφ : Continuous fun z : ℝ≥0 × ℝ => φ z.1 z.2) :
    LocBddBy ℱ (fun s ω => φ s (X s ω)) (fun s ω => |φ s (X s ω)|) :=
  ⟨fun ω => continuous_abs.comp (hφ.comp (continuous_id.prodMk (hXc ω))),
   fun t => (continuous_abs.comp (hφ.comp ((continuous_const (y := t)).prodMk
     continuous_id))).measurable.comp (hXa t),
   fun t ω => le_rfl⟩

end PeskirShiryaev.LocalTime.LT.KAux

namespace PeskirShiryaev.LocalTime.LT

open KAux

variable {Ω : Type*} [MeasurableSpace Ω]

theorem curve_formula_strong_pf {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {X M : ℝ≥0 → Ω → ℝ} {Q V₁ V₂ : IncreasingClock Ω}
    (hXc : ∀ ω, Continuous (fun t => X t ω)) (hXa : Adapted ℱ X)
    (hMQ : HasBracket P ℱ M Q) (hV₁ : Adapted ℱ V₁.value) (hV₂ : Adapted ℱ V₂.value)
    (hdec : ∀ᵐ ω ∂P, ∀ t, X t ω = X 0 ω + M t ω + V₁.value t ω - V₂.value t ω)
    {c : ℝ≥0 → ℝ} (hc : RegularCurve c) {F : ℝ≥0 → ℝ → ℝ} (D : SideDerivatives c F) :
    ∃ (L : IncreasingClock Ω) (J : ℝ≥0 → Ω → ℝ),
      HasCurveLocalTime P ℱ X Q c L ∧ (∀ ω, Continuous (fun t => J t ω)) ∧
      IsStochInt P ℱ M Q (fun s ω => D.spaceAverage s (X s ω)) J ∧
      (∀ᵐ ω ∂P, ∀ t, clockIntegral Q (fun s w => if X s w = c s then 1 else 0) t ω = 0) ∧
      (∀ᵐ ω ∂P, ∀ t,
        F t (X t ω) = F 0 (X 0 ω) +
          clockIntegral (timeClock Ω) (fun s w => D.timeAverage s (X s w)) t ω + J t ω +
          (clockIntegral V₁ (fun s w => D.spaceAverage s (X s w)) t ω -
            clockIntegral V₂ (fun s w => D.spaceAverage s (X s w)) t ω) +
          (1 / 2 : ℝ) * clockIntegral Q (fun s w => D.secondOff s (X s w)) t ω +
          (1 / 2 : ℝ) * clockIntegral L (fun s w => D.jumpOn s (X s w)) t ω) := by
  obtain ⟨p, q, hpc, hqc, hpm, hqm, hp0, hq0, hpq⟩ := regularCurve_jordan hc
  have hcc : Continuous c := hc.1
  obtain ⟨cp, hcp⟩ : ∃ K : IncreasingClock Ω, ∀ t ω, K.value t ω = p t :=
    ⟨detClock Ω p hpc hpm hp0, fun t ω => by simp [detClock]⟩
  obtain ⟨cq, hcq⟩ : ∃ K : IncreasingClock Ω, ∀ t ω, K.value t ω = q t :=
    ⟨detClock Ω q hqc hqm hq0, fun t ω => by simp [detClock]⟩
  have hcpa : Adapted ℱ cp.value := adapted_det hcp
  have hcqa : Adapted ℱ cq.value := adapted_det hcq
  have hW₁a : Adapted ℱ (clockAdd V₁ cq).value := adapted_clockAdd hV₁ hcqa
  have hW₂a : Adapted ℱ (clockAdd V₂ cp).value := adapted_clockAdd hV₂ hcpa

  obtain ⟨ℓ, Zs, hℓa, hZsc, hZs, htan, hstrip, hocc, hsupp⟩ :=
    tanaka_localTime (Y := fun t ω => X t ω - c t) (W₁ := clockAdd V₁ cq) (W₂ := clockAdd V₂ cp)
      hcomplete (fun ω => (hXc ω).sub hcc) (fun t => (hXa t).sub measurable_const) hMQ hW₁a hW₂a
      (by
        filter_upwards [hdec] with ω h t
        beta_reduce
        rw [clockAdd_value', clockAdd_value', hcp, hcq]
        linarith [h t, hpq t])

  have hN1 : IsStochInt P ℱ M Q (fun t ω => gw1 (X t ω - c t))
      (fun t ω => 1 / 2 * M t ω + 1 / 2 * Zs t ω) :=
    isStochInt_linear hcomplete (isStochInt_one hMQ) hZs
      (locBdd_one_bdd (fun _ _ => by simp)) (locBdd_one_bdd (fun _ _ => abs_sign_le _)) (1 / 2) (1 / 2)
  have hNh : IsStochInt P ℱ M Q (fun t ω => gwh (X t ω - c t))
      (fun t ω => -1 / 2 * M t ω + 1 / 2 * Zs t ω) :=
    isStochInt_linear hcomplete (isStochInt_one hMQ) hZs
      (locBdd_one_bdd (fun _ _ => by simp)) (locBdd_one_bdd (fun _ _ => abs_sign_le _)) (-1 / 2) (1 / 2)
  have hB1 := hasBracket_of_isStochInt hcomplete hN1
  have hBh := hasBracket_of_isStochInt hcomplete hNh

  have c1 := c12_side1 hcc D
  have c2 := c12_side2 hcc D
  have cU1t : Continuous fun z : ℝ≥0 × ℝ => F1t D z.1 (max z.2 (c z.1)) := c1.2.1.comp (cont_up hcc)
  have cU1x : Continuous fun z : ℝ≥0 × ℝ => F1x D z.1 (max z.2 (c z.1)) := c1.2.2.1.comp (cont_up hcc)
  have cU1xx : Continuous fun z : ℝ≥0 × ℝ => F1xx D z.1 (max z.2 (c z.1)) :=
    c1.2.2.2.1.comp (cont_up hcc)
  have cD1t : Continuous fun z : ℝ≥0 × ℝ => F2t D z.1 (-(min z.2 (c z.1))) :=
    c2.2.1.comp (cont_dn hcc)
  have cD2x : Continuous fun z : ℝ≥0 × ℝ => F2x D z.1 (-(min z.2 (c z.1))) :=
    c2.2.2.1.comp (cont_dn hcc)
  have cD2xx : Continuous fun z : ℝ≥0 × ℝ => F2xx D z.1 (-(min z.2 (c z.1))) :=
    c2.2.2.2.1.comp (cont_dn hcc)
  have cA1 : Continuous fun z : ℝ≥0 × ℝ => F1t D z.1 (c z.1) := c1.2.1.comp (cont_cv hcc)
  have cA2 : Continuous fun z : ℝ≥0 × ℝ => F2t D z.1 (-(c z.1)) := c2.2.1.comp (cont_ncv hcc)
  have cB1 : Continuous fun z : ℝ≥0 × ℝ => F1x D z.1 (c z.1) := c1.2.2.1.comp (cont_cv hcc)
  have cB2 : Continuous fun z : ℝ≥0 × ℝ => F2x D z.1 (-(c z.1)) := c2.2.2.1.comp (cont_ncv hcc)
  have m1 : Measurable fun z : ℝ≥0 × ℝ => gw1 (z.2 - c z.1) :=
    measurable_gw1.comp (continuous_snd.sub (hcc.comp continuous_fst)).measurable
  have m2 : Measurable fun z : ℝ≥0 × ℝ => gw2 (z.2 - c z.1) :=
    measurable_gw2.comp (continuous_snd.sub (hcc.comp continuous_fst)).measurable
  have mh : Measurable fun z : ℝ≥0 × ℝ => gwh (z.2 - c z.1) :=
    measurable_gwh.comp (continuous_snd.sub (hcc.comp continuous_fst)).measurable
  have b1 : ∀ s x, |gw1 (x - c s)| ≤ 1 := fun _ _ => abs_gw1 _
  have b2 : ∀ s x, |gw2 (x - c s)| ≤ 1 := fun _ _ => abs_gw2 _
  have bh : ∀ s x, |gwh (x - c s)| ≤ 1 := fun _ _ => abs_gwh _
  have m1sq : Measurable fun z : ℝ≥0 × ℝ => gw1 (z.2 - c z.1) ^ 2 := m1.pow_const 2
  have mhsq : Measurable fun z : ℝ≥0 × ℝ => gwh (z.2 - c z.1) ^ 2 := mh.pow_const 2
  have b1sq : ∀ s x, |gw1 (x - c s) ^ 2| ≤ 1 := fun s x => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (b1 s x)
  have bhsq : ∀ s x, |gwh (x - c s) ^ 2| ≤ 1 := fun s x => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (bh s x)

  have hU11a : Adapted ℱ (clockAdd cp (clockAdd (intClock (clockAdd V₁ cq) (fun s ω => gw1 (X s ω - c s))) (clockScale 2⁻¹ ℓ))).value :=
    adapted_clockAdd hcpa (adapted_clockAdd (adapted_intClock (wt := fun s x => gw1 (x - c s))
      hXc hXa hW₁a (fun s x => gw1_nonneg _) (good_w m1 b1)) (adapted_clockScale _ hℓa))
  have hU12a : Adapted ℱ (clockAdd cq (intClock (clockAdd V₂ cp) (fun s ω => gw1 (X s ω - c s)))).value :=
    adapted_clockAdd hcqa (adapted_intClock (wt := fun s x => gw1 (x - c s))
      hXc hXa hW₂a (fun s x => gw1_nonneg _) (good_w m1 b1))
  have hdec1 : ∀ᵐ ω ∂P, ∀ t, max (X t ω) (c t) = max (X 0 ω) (c 0) +
      (1 / 2 * M t ω + 1 / 2 * Zs t ω) + (clockAdd cp (clockAdd (intClock (clockAdd V₁ cq) (fun s ω => gw1 (X s ω - c s))) (clockScale 2⁻¹ ℓ))).value t ω - (clockAdd cq (intClock (clockAdd V₂ cp) (fun s ω => gw1 (X s ω - c s)))).value t ω := by
    filter_upwards [hdec, htan] with ω h ht t
    have e1 := intClock_w_value (K := clockAdd V₁ cq) (w := gw1) (hXc ω) hcc (1 / 2) (1 / 2)
      (fun r => rfl) gw1_nonneg t
    have e2 := intClock_w_value (K := clockAdd V₂ cp) (w := gw1) (hXc ω) hcc (1 / 2) (1 / 2)
      (fun r => rfl) gw1_nonneg t
    simp only [clockAdd_value', clockScale_value', hcp, hcq, NNReal.coe_inv,
      NNReal.coe_ofNat] at e1 e2 ⊢
    rw [e1, e2]
    have ht' := ht t
    beta_reduce at ht'
    linarith [h t, hpq t, max_eq_half (X t ω) (c t), max_eq_half (X 0 ω) (c 0)]
  obtain ⟨J1, hJ1c, hJ1s, hS1⟩ := ito_above_curve (Z := fun t ω => max (X t ω) (c t))
    (N := fun t ω => 1 / 2 * M t ω + 1 / 2 * Zs t ω) (R := (intClock Q (fun s ω => gw1 (X s ω - c s) ^ 2)))
    (U₁ := (clockAdd cp (clockAdd (intClock (clockAdd V₁ cq) (fun s ω => gw1 (X s ω - c s))) (clockScale 2⁻¹ ℓ)))) (U₂ := (clockAdd cq (intClock (clockAdd V₂ cp) (fun s ω => gw1 (X s ω - c s))))) (F := F1 c F) (Ft := F1t D) (Fx := F1x D) (Fxx := F1xx D) hcomplete
    (fun ω => (hXc ω).max hcc) (fun t => (hXa t).max measurable_const) hB1 hU11a hU12a hdec1
    (Eventually.of_forall fun ω => ⟨c, hc, c1, fun t => le_max_right _ _⟩)
  have hJ1 : IsStochInt P ℱ M Q
      (fun t ω => F1x D t (max (X t ω) (c t)) * gw1 (X t ω - c t)) J1 :=
    isStochInt_assoc hcomplete hN1 (fun t ω => abs_gw1 _) hJ1s
      (locBdd (φ := fun s x => F1x D s (max x (c s))) hXc hXa cU1x)

  have hU21a : Adapted ℱ (clockAdd cq (clockAdd (intClock (clockAdd V₂ cp) (fun s ω => gw2 (X s ω - c s))) (clockScale 2⁻¹ ℓ))).value :=
    adapted_clockAdd hcqa (adapted_clockAdd (adapted_intClock (wt := fun s x => gw2 (x - c s))
      hXc hXa hW₂a (fun s x => gw2_nonneg _) (good_w m2 b2)) (adapted_clockScale _ hℓa))
  have hU22a : Adapted ℱ (clockAdd cp (intClock (clockAdd V₁ cq) (fun s ω => gw2 (X s ω - c s)))).value :=
    adapted_clockAdd hcpa (adapted_intClock (wt := fun s x => gw2 (x - c s))
      hXc hXa hW₁a (fun s x => gw2_nonneg _) (good_w m2 b2))
  have hdec2 : ∀ᵐ ω ∂P, ∀ t, -(min (X t ω) (c t)) = -(min (X 0 ω) (c 0)) +
      (-1 / 2 * M t ω + 1 / 2 * Zs t ω) + (clockAdd cq (clockAdd (intClock (clockAdd V₂ cp) (fun s ω => gw2 (X s ω - c s))) (clockScale 2⁻¹ ℓ))).value t ω - (clockAdd cp (intClock (clockAdd V₁ cq) (fun s ω => gw2 (X s ω - c s)))).value t ω := by
    filter_upwards [hdec, htan] with ω h ht t
    have e1 := intClock_w_value (K := clockAdd V₂ cp) (w := gw2) (hXc ω) hcc (1 / 2) (-1 / 2)
      (fun r => rfl) gw2_nonneg t
    have e2 := intClock_w_value (K := clockAdd V₁ cq) (w := gw2) (hXc ω) hcc (1 / 2) (-1 / 2)
      (fun r => rfl) gw2_nonneg t
    simp only [clockAdd_value', clockScale_value', hcp, hcq, NNReal.coe_inv,
      NNReal.coe_ofNat] at e1 e2 ⊢
    rw [e1, e2]
    have ht' := ht t
    beta_reduce at ht'
    linarith [h t, hpq t, negmin_eq_half (X t ω) (c t), negmin_eq_half (X 0 ω) (c 0)]
  obtain ⟨J2, hJ2c, hJ2s, hS2⟩ := ito_above_curve (Z := fun t ω => -(min (X t ω) (c t)))
    (N := fun t ω => -1 / 2 * M t ω + 1 / 2 * Zs t ω) (R := (intClock Q (fun s ω => gwh (X s ω - c s) ^ 2)))
    (U₁ := (clockAdd cq (clockAdd (intClock (clockAdd V₂ cp) (fun s ω => gw2 (X s ω - c s))) (clockScale 2⁻¹ ℓ)))) (U₂ := (clockAdd cp (intClock (clockAdd V₁ cq) (fun s ω => gw2 (X s ω - c s))))) (F := F2 c F) (Ft := F2t D) (Fx := F2x D) (Fxx := F2xx D) hcomplete
    (fun ω => ((hXc ω).min hcc).neg) (fun t => ((hXa t).min measurable_const).neg) hBh hU21a hU22a
    hdec2
    (Eventually.of_forall fun ω => ⟨fun t => -c t, regularCurve_neg hc, c2,
      fun t => neg_le_neg (min_le_right _ _)⟩)
  have hJ2 : IsStochInt P ℱ M Q
      (fun t ω => F2x D t (-(min (X t ω) (c t))) * gwh (X t ω - c t)) J2 :=
    isStochInt_assoc hcomplete hNh (fun t ω => abs_gwh _) hJ2s
      (locBdd (φ := fun s x => F2x D s (-(min x (c s)))) hXc hXa cD2x)

  obtain ⟨J3, -, hJ3s, hA⟩ := ito_above_curve (Z := fun t _ => c t) (N := fun _ _ => (0 : ℝ))
    (R := zeroClock Ω) (U₁ := cp) (U₂ := cq) (F := F1 c F) (Ft := F1t D) (Fx := F1x D)
    (Fxx := F1xx D) hcomplete (fun _ => hcc) (fun _ => measurable_const) hasBracket_zero hcpa hcqa
    (Eventually.of_forall fun ω t => by beta_reduce; rw [hcp, hcq]; linarith [hpq t])
    (Eventually.of_forall fun ω => ⟨c, hc, c1, fun t => le_rfl⟩)
  have hJ3 := isStochInt_zero_integrator hJ3s (Eventually.of_forall fun ω t => zeroClock_value' t ω)
  obtain ⟨J4, -, hJ4s, hB⟩ := ito_above_curve (Z := fun t _ => -(c t)) (N := fun _ _ => (0 : ℝ))
    (R := zeroClock Ω) (U₁ := cq) (U₂ := cp) (F := F2 c F) (Ft := F2t D) (Fx := F2x D)
    (Fxx := F2xx D) hcomplete (fun _ => hcc.neg) (fun _ => measurable_const) hasBracket_zero hcqa hcpa
    (Eventually.of_forall fun ω t => by beta_reduce; rw [hcp, hcq]; linarith [hpq t])
    (Eventually.of_forall fun ω => ⟨fun t => -c t, regularCurve_neg hc, c2, fun t => le_rfl⟩)
  have hJ4 := isStochInt_zero_integrator hJ4s (Eventually.of_forall fun ω t => zeroClock_value' t ω)
  have hJ := isStochInt_linear hcomplete hJ1 hJ2
    (locBdd_mul (φ := fun s x => F1x D s (max x (c s))) (G := fun t ω => gw1 (X t ω - c t))
      hXc hXa cU1x (fun t ω => abs_gw1 _))
    (locBdd_mul (φ := fun s x => F2x D s (-(min x (c s)))) (G := fun t ω => gwh (X t ω - c t))
      hXc hXa cD2x (fun t ω => abs_gwh _)) 1 1
  refine ⟨ℓ, fun t ω => 1 * J1 t ω + 1 * J2 t ω, ⟨hℓa, fun t => ?_⟩, fun ω => ?_, ?_, ?_, ?_⟩
  · have hfun : ∀ ε : ℝ, (fun s w => if c s - ε < X s w ∧ X s w < c s + ε then (1 : ℝ) else 0) =
        (fun s w => if -ε < X s w - c s ∧ X s w - c s < ε then 1 else 0) := by
      intro ε; funext s w
      by_cases h : c s - ε < X s w ∧ X s w < c s + ε
      · rw [if_pos h, if_pos ⟨by linarith [h.1], by linarith [h.2]⟩]
      · rw [if_neg h, if_neg (fun h' => h ⟨by linarith [h'.1], by linarith [h'.2]⟩)]
    have hfun' : (fun ε : ℝ => fun ω => (2 * ε)⁻¹ * clockIntegral Q
        (fun s w => if c s - ε < X s w ∧ X s w < c s + ε then 1 else 0) t ω) =
        (fun ε : ℝ => fun ω => (2 * ε)⁻¹ * clockIntegral Q
        (fun s w => if -ε < X s w - c s ∧ X s w - c s < ε then 1 else 0) t ω) := by
      funext ε ω; rw [hfun ε]
    rw [hfun']; exact hstrip t
  · exact (continuous_const.mul (hJ1c ω)).add (continuous_const.mul (hJ2c ω))
  · have hfun : (fun s ω => D.spaceAverage s (X s ω)) = fun t ω =>
        1 * (F1x D t (max (X t ω) (c t)) * gw1 (X t ω - c t)) +
          1 * (F2x D t (-(min (X t ω) (c t))) * gwh (X t ω - c t)) := by
      funext s ω; rw [pw_space]; ring
    rw [hfun]; exact hJ
  · have hfun : (fun s w => if X s w = c s then (1 : ℝ) else 0) =
        (fun s w => if X s w - c s = 0 then 1 else 0) := by
      funext s w; simp only [sub_eq_zero]
    filter_upwards [hocc] with ω h t
    rw [hfun]; exact h t
  filter_upwards [hS1, hS2, hA, hB, hJ3, hJ4, hocc, hsupp] with ω hs1 hs2 ha hb hj3 hj4 hoc hsu t
  have hX := hXc ω
  have gU1t := good_cont (φ := fun s x => F1t D s (max (x) (c s))) cU1t
  have gU2 := good_cont (φ := fun s x => F1x D s (max (x) (c s))) cU1x
  have gD1t := good_cont (φ := fun s x => F2t D s (-(min (x) (c s)))) cD1t
  have gD2 := good_cont (φ := fun s x => F2x D s (-(min (x) (c s)))) cD2x
  have gA1 := good_cont (φ := fun s x => F1t D s (c s)) cA1
  have gA2 := good_cont (φ := fun s x => F2t D s (-(c s))) cA2
  have gB1 := good_cont (φ := fun s x => F1x D s (c s)) cB1
  have gB2 := good_cont (φ := fun s x => F2x D s (-(c s))) cB2
  have gU3 := good_wmul (w := fun s x => gw1 (x - c s)) (f := fun s x => F1x D s (max (x) (c s))) m1 b1 cU1x
  have gD3 := good_wmul (w := fun s x => gw2 (x - c s)) (f := fun s x => F2x D s (-(min (x) (c s)))) m2 b2 cD2x
  have gGA := good_wmul (w := fun s x => gw1 (x - c s))
    (f := fun s x => F1t D s (c s) - F2t D s (-(c s))) m1 b1 (cA1.sub cA2)
  have gU4 := good_wmul (w := fun s x => gw1 (x - c s) ^ 2)
    (f := fun s x => F1xx D s (max x (c s))) m1sq b1sq cU1xx
  have gD4 := good_wmul (w := fun s x => gwh (x - c s) ^ 2)
    (f := fun s x => F2xx D s (-(min x (c s)))) mhsq bhsq cD2xx

  have key : ∀ t' : ℝ≥0, clockIntegral (timeClock Ω) (fun s w => F1t D s (c s) - F2t D s (-(c s))) t' ω +
      clockIntegral cp (fun s w => F1x D s (c s) + F2x D s (-(c s))) t' ω +
      clockIntegral cq (fun s w => -(F1x D s (c s) + F2x D s (-(c s)))) t' ω = 0 := by
    intro t'
    have l1 := ci_lin2 (χ := fun s x => F1t D s (c s) - F2t D s (-(c s))) hX (timeClock Ω) 1 (-1)
      gA1 gA2 (fun s x => by beta_reduce; ring) t'
    have l2 := ci_lin2 (χ := fun s x => F1x D s (c s) + F2x D s (-(c s))) hX cp 1 1
      gB1 gB2 (fun s x => by beta_reduce; ring) t'
    have l3 := ci_lin2 (χ := fun s x => -(F1x D s (c s) + F2x D s (-(c s)))) hX cq (-1) (-1)
      gB1 gB2 (fun s x => by beta_reduce; ring) t'
    have za := ci_zeroClock (fun s w => F1xx D s (c s)) t' ω
    have zb := ci_zeroClock (fun s w => F2xx D s (-(c s))) t' ω
    have h1 := ha t'
    have h2 := hb t'
    have h3 := hj3 t'
    have h4 := hj4 t'
    have f1 := F1_curve (c := c) (F := F) t'
    have f2 := F2_curve (c := c) (F := F) t'
    have f3 := F1_curve (c := c) (F := F) 0
    have f4 := F2_curve (c := c) (F := F) 0
    beta_reduce at l1 l2 l3 h1 h2 ⊢
    linarith
  have hcf1 : Continuous (fun s : ℝ => F1t D s.toNNReal (c s.toNNReal) -
      F2t D s.toNNReal (-(c s.toNNReal))) :=
    (cA1.sub cA2).comp (continuous_real_toNNReal.prodMk (continuous_const (y := (0 : ℝ))))
  have hcf2 : Continuous (fun s : ℝ => F1x D s.toNNReal (c s.toNNReal) +
      F2x D s.toNNReal (-(c s.toNNReal))) :=
    (cB1.add cB2).comp (continuous_real_toNNReal.prodMk (continuous_const (y := (0 : ℝ))))
  have hcf3 : Continuous (fun s : ℝ => -(F1x D s.toNNReal (c s.toNNReal) +
      F2x D s.toNNReal (-(c s.toNNReal)))) := hcf2.neg
  have hξ : Measurable (fun s : ℝ => X s.toNNReal ω - c s.toNNReal) :=
    ((hX.comp continuous_real_toNNReal).sub (hcc.comp continuous_real_toNNReal)).measurable
  have hν0 := nu_gw1 (μ₁ := ((timeClock Ω).path ω).measure) (μ₂ := (cp.path ω).measure)
    (μ₃ := (cq.path ω).measure) hcf1 hcf2 hcf3
    (fun u hu => by
      have := key u.toNNReal
      simp only [clockIntegral, Real.coe_toNNReal _ hu] at this
      exact this) (t : ℝ) hξ
  have e3 : clockIntegral cq (fun s w => gw1 (X s w - c s) * -(F1x D s (c s) + F2x D s (-(c s)))) t ω =
      -clockIntegral cq (fun s w => gw1 (X s w - c s) * (F1x D s (c s) + F2x D s (-(c s)))) t ω := by
    unfold clockIntegral; rw [← integral_neg]; congr 1; funext s; ring
  have hν : clockIntegral (timeClock Ω) (fun s w => gw1 (X s w - c s) * (F1t D s (c s) - F2t D s (-(c s)))) t ω +
      clockIntegral cp (fun s w => gw1 (X s w - c s) * (F1x D s (c s) + F2x D s (-(c s)))) t ω - clockIntegral cq (fun s w => gw1 (X s w - c s) * (F1x D s (c s) + F2x D s (-(c s)))) t ω = 0 := by
    have e0 : clockIntegral (timeClock Ω) (fun s w => gw1 (X s w - c s) * (F1t D s (c s) - F2t D s (-(c s)))) t ω +
        clockIntegral cp (fun s w => gw1 (X s w - c s) * (F1x D s (c s) + F2x D s (-(c s)))) t ω +
        clockIntegral cq (fun s w => gw1 (X s w - c s) * -(F1x D s (c s) + F2x D s (-(c s)))) t ω
        = 0 := hν0
    linarith

  have PT := ci_lin5 (χ := fun s x => D.timeAverage s x) hX (timeClock Ω) 1 1 (-1) 1 0
    gU1t gD1t gA1 gGA gGA (fun s x => by beta_reduce; have := pw_timeLeft D s x; linarith) t
  have PV1 := ci_lin2 (χ := fun s x => D.spaceAverage s x) hX V₁ 1 (-1) gU3 gD3
    (fun s x => by beta_reduce; rw [pw_space, gwh_eq]; ring) t
  have PV2 := ci_lin2 (χ := fun s x => D.spaceAverage s x) hX V₂ 1 (-1) gU3 gD3
    (fun s x => by beta_reduce; rw [pw_space, gwh_eq]; ring) t
  have Pp := ci_lin5 (χ := fun s x => gw1 (x - c s) * (F1x D s (c s) + F2x D s (-(c s)))) hX cp (-1) 1 (-1) 1 1 gU2 gU3 gD3 gD2 gB1
    (fun s x => by beta_reduce; have := pw_pcoef D s x; linarith) t
  have Pq := ci_lin5 (χ := fun s x => gw1 (x - c s) * (F1x D s (c s) + F2x D s (-(c s)))) hX cq (-1) 1 (-1) 1 1 gU2 gU3 gD3 gD2 gB1
    (fun s x => by beta_reduce; have := pw_pcoef D s x; linarith) t
  have n1 := ci_null_ne (χ := fun s x => D.jumpOn s x) (ψ := fun s x => F1x D s (max (x) (c s)) + F2x D s (-(min (x) (c s)))) hX hcc ℓ (hsu t)
    (fun s x hx => by beta_reduce; rw [pw_jump, hx, Real.sign_zero]; ring)
  have n2 := ci_lin2 (χ := fun s x => F1x D s (max (x) (c s)) + F2x D s (-(min (x) (c s)))) hX ℓ 1 1 gU2 gD2 (fun s x => by beta_reduce; ring) t
  have q1 := ci_null_eq (χ := fun s x => D.secondOff s x) (ψ := fun s x => gw1 (x - c s) ^ 2 * F1xx D s (max (x) (c s)) + gwh (x - c s) ^ 2 * F2xx D s (-(min (x) (c s)))) hX hcc Q (hoc t)
    (fun s x hx => by
      beta_reduce
      rcases Real.sign_apply_eq_of_ne_zero _ hx with h' | h' <;> rw [pw_second, h'] <;> ring)
  have q2 := ci_lin2 (χ := fun s x => gw1 (x - c s) ^ 2 * F1xx D s (max (x) (c s)) + gwh (x - c s) ^ 2 * F2xx D s (-(min (x) (c s)))) hX Q 1 1 gU4 gD4 (fun s x => by beta_reduce; ring) t

  have E1 := expand_A (wt := fun s x => gw1 (x - c s)) (φ := fun s x => F1x D s (max (x) (c s))) (K₀ := cp) (V := V₁)
    (K' := cq) (L := ℓ) hX (fun s x => gw1_nonneg _) m1 b1 cU1x t
  have E2 := expand_B (wt := fun s x => gw1 (x - c s)) (φ := fun s x => F1x D s (max (x) (c s))) (K₀ := cq) (V := V₂)
    (K' := cp) hX (fun s x => gw1_nonneg _) m1 b1 cU1x t
  have E3 := expand_R (K := Q) (wt := fun s x => gw1 (x - c s))
    (φ := fun s x => F1xx D s (max x (c s))) hX m1 b1 cU1xx t
  have E4 := expand_A (wt := fun s x => gw2 (x - c s)) (φ := fun s x => F2x D s (-(min (x) (c s)))) (K₀ := cq) (V := V₂)
    (K' := cp) (L := ℓ) hX (fun s x => gw2_nonneg _) m2 b2 cD2x t
  have E5 := expand_B (wt := fun s x => gw2 (x - c s)) (φ := fun s x => F2x D s (-(min (x) (c s)))) (K₀ := cp) (V := V₁)
    (K' := cq) hX (fun s x => gw2_nonneg _) m2 b2 cD2x t
  have E6 := expand_R (K := Q) (wt := fun s x => gwh (x - c s))
    (φ := fun s x => F2xx D s (-(min x (c s)))) hX mh bh cD2xx t
  have Z1 := ci_zeroClock (fun s w => F1xx D s (c s)) t ω
  have F0 := pw_F (c := c) (F := F) t (X t ω)
  have F00 := pw_F (c := c) (F := F) 0 (X 0 ω)
  have h1 := hs1 t
  have h2 := hs2 t
  have h3 := ha t
  have h4 := hj3 t
  have f1 := F1_curve (c := c) (F := F) t
  have f3 := F1_curve (c := c) (F := F) 0
  beta_reduce at PT PV1 PV2 Pp Pq n1 n2 q1 q2 E1 E2 E3 E4 E5 E6 h1 h2 h3 ⊢
  linarith

end PeskirShiryaev.LocalTime.LT

end

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {X M : ℝ≥0 → Ω → ℝ} {Q V₁ V₂ : IncreasingClock Ω}
    (hXc : ∀ ω, Continuous (fun t => X t ω)) (hXa : Adapted ℱ X)
    (hMQ : HasBracket P ℱ M Q) (hV₁ : Adapted ℱ V₁.value) (hV₂ : Adapted ℱ V₂.value)
    (hdec : ∀ᵐ ω ∂P, ∀ t, X t ω = X 0 ω + M t ω + V₁.value t ω - V₂.value t ω)
    {c : ℝ≥0 → ℝ} (hc : RegularCurve c) {F : ℝ≥0 → ℝ → ℝ} (D : SideDerivatives c F) :
    ∃ (L : IncreasingClock Ω) (J : ℝ≥0 → Ω → ℝ),
      HasCurveLocalTime P ℱ X Q c L ∧ (∀ ω, Continuous (fun t => J t ω)) ∧
      IsStochInt P ℱ M Q (fun s ω => D.spaceAverage s (X s ω)) J ∧
      (∀ᵐ ω ∂P, ∀ t, clockIntegral Q (fun s w => if X s w = c s then 1 else 0) t ω = 0) ∧
      (∀ᵐ ω ∂P, ∀ t,
        F t (X t ω) = F 0 (X 0 ω) +
          clockIntegral (timeClock Ω) (fun s w => D.timeAverage s (X s w)) t ω + J t ω +
          (clockIntegral V₁ (fun s w => D.spaceAverage s (X s w)) t ω -
            clockIntegral V₂ (fun s w => D.spaceAverage s (X s w)) t ω) +
          (1 / 2 : ℝ) * clockIntegral Q (fun s w => D.secondOff s (X s w)) t ω +
          (1 / 2 : ℝ) * clockIntegral L (fun s w => D.jumpOn s (X s w)) t ω) :=
  PeskirShiryaev.LocalTime.LT.curve_formula_strong_pf hcomplete hXc hXa hMQ hV₁ hV₂ hdec hc D
