-- Prove2me | solution 1 for CondBasedProd.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T06:34:04.319472+00:00
-- url     : https://prove2.me/submissions/c181ec54-dfbe-4744-9747-78c4147ddf2f

import Mathlib
import Definitions.hex_ca.hex_a8.Def_CondBasedProd_Policy
import Definitions.hex_fb.hex_84.Def_CondBasedProd_IsHJBSolution
import Theorems.hex_a6.hex_0d.Thm_CondBasedProd_hjb_well_posed

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
open GVRPricing.FixedPrice (clockLaw lastTime)

namespace CondBasedProdLem1

open CondBasedProd

/-! ### 1. Hamiltonian and Optimal Measurable Selection from an HJB Solution -/

private noncomputable def ham (M : Model) (y : ℝ) : ℝ :=
  sSup ((fun s => M.r s - M.f s * y) '' Icc 0 M.sbar)

private lemma f_bounds {M : Model} {s : ℝ} (hs : s ∈ Icc 0 M.sbar) :
    0 ≤ M.f s ∧ M.f s ≤ M.f M.sbar := by
  have h0 : (0 : ℝ) ∈ Icc 0 M.sbar := ⟨le_rfl, M.sbar_pos.le⟩
  have h1 : M.sbar ∈ Icc 0 M.sbar := ⟨M.sbar_pos.le, le_rfl⟩
  exact ⟨by rw [← M.f_zero]; exact M.f_mono h0 hs hs.1, M.f_mono hs h1 hs.2⟩

private lemma r_bounds {M : Model} {s : ℝ} (hs : s ∈ Icc 0 M.sbar) :
    M.r 0 ≤ M.r s ∧ M.r s ≤ M.r M.sbar :=
  ⟨M.r_mono ⟨le_rfl, M.sbar_pos.le⟩ hs hs.1, M.r_mono hs ⟨M.sbar_pos.le, le_rfl⟩ hs.2⟩

private lemma isGreatest_ham (M : Model) (lam d : ℝ) :
    IsGreatest ((fun s => M.r s - lam * M.f s * d) '' Icc 0 M.sbar) (ham M (lam * d)) := by
  have hne : (Icc 0 M.sbar).Nonempty := ⟨0, le_rfl, M.sbar_pos.le⟩
  have hcont : ContinuousOn (fun s => M.r s - M.f s * (lam * d)) (Icc 0 M.sbar) :=
    M.r_cont.sub (M.f_cont.mul continuousOn_const)
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  have hgr : IsGreatest ((fun s => M.r s - M.f s * (lam * d)) '' Icc 0 M.sbar)
      (M.r s₀ - M.f s₀ * (lam * d)) :=
    ⟨⟨s₀, hs₀, rfl⟩, by rintro _ ⟨s, hs, rfl⟩; exact hmax hs⟩
  have heq : ham M (lam * d) = M.r s₀ - M.f s₀ * (lam * d) := hgr.csSup_eq
  have himg : (fun s => M.r s - lam * M.f s * d) '' Icc 0 M.sbar =
      (fun s => M.r s - M.f s * (lam * d)) '' Icc 0 M.sbar := by
    congr 1; ext s; ring
  rw [himg, heq]; exact hgr

private lemma continuous_ham (M : Model) : Continuous (ham M) := by
  have hlip : ∀ y₁ y₂ : ℝ, |ham M y₁ - ham M y₂| ≤ M.f M.sbar * |y₁ - y₂| := fun y₁ y₂ => by
    have hstep : ∀ a b : ℝ, ham M a - ham M b ≤ M.f M.sbar * |a - b| := fun a b => by
      have hga := isGreatest_ham M 1 a; have hgb := isGreatest_ham M 1 b
      simp only [one_mul] at hga hgb
      obtain ⟨s, hs, hsa⟩ := hga.1
      have hsb := hgb.2 ⟨s, hs, rfl⟩
      have hf := f_bounds hs
      have hmul : M.f s * (b - a) ≤ M.f M.sbar * |a - b| :=
        calc M.f s * (b - a) ≤ M.f s * |b - a| := mul_le_mul_of_nonneg_left (le_abs_self _) hf.1
          _ = M.f s * |a - b| := by rw [abs_sub_comm]
          _ ≤ M.f M.sbar * |a - b| := mul_le_mul_of_nonneg_right hf.2 (abs_nonneg _)
      linarith
    have h1 := hstep y₁ y₂; have h2 := hstep y₂ y₁; rw [abs_sub_comm y₂ y₁] at h2
    exact abs_le.mpr ⟨by linarith, h1⟩
  refine (LipschitzWith.of_dist_le_mul (K := ⟨M.f M.sbar, (f_bounds ⟨M.sbar_pos.le, le_rfl⟩).1⟩)
    fun y₁ y₂ => by rw [Real.dist_eq, Real.dist_eq]; exact hlip y₁ y₂).continuous

private noncomputable def bracketMax (M : Model) (y : ℝ) : ℝ :=
  sSup {s ∈ Icc 0 M.sbar | M.r s - M.f s * y = ham M y}

private lemma bracketMax_spec (M : Model) (y : ℝ) :
    bracketMax M y ∈ Icc 0 M.sbar ∧
    M.r (bracketMax M y) - M.f (bracketMax M y) * y = ham M y := by
  have hgr := isGreatest_ham M 1 y; simp only [one_mul] at hgr
  obtain ⟨s₀, hs₀, hs₀_eq⟩ := hgr.1
  have hne : {s ∈ Icc 0 M.sbar | M.r s - M.f s * y = ham M y}.Nonempty := ⟨s₀, hs₀, hs₀_eq⟩
  have hcont : ContinuousOn (fun s => M.r s - M.f s * y) (Icc 0 M.sbar) :=
    M.r_cont.sub (M.f_cont.mul continuousOn_const)
  have hcl : IsClosed {s ∈ Icc 0 M.sbar | M.r s - M.f s * y = ham M y} :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hcomp : IsCompact {s ∈ Icc 0 M.sbar | M.r s - M.f s * y = ham M y} :=
    isCompact_Icc.of_isClosed_subset hcl (fun _ h => h.1)
  exact (hcomp.isGreatest_sSup hne).1

private lemma antitone_bracketMax (M : Model) : Antitone (bracketMax M) := by
  intro y₁ y₂ hy
  set s₁ := bracketMax M y₁
  set s₂ := bracketMax M y₂
  have hs₁ := bracketMax_spec M y₁
  have hs₂ := bracketMax_spec M y₂
  have hgr₁ := isGreatest_ham M 1 y₁; simp only [one_mul] at hgr₁
  have hgr₂ := isGreatest_ham M 1 y₂; simp only [one_mul] at hgr₂
  by_contra hlt; push Not at hlt
  have hf : M.f s₁ ≤ M.f s₂ := M.f_mono hs₁.1 hs₂.1 hlt.le
  have h1 : M.r s₂ - M.f s₂ * y₁ ≤ M.r s₁ - M.f s₁ * y₁ := hs₁.2 ▸ hgr₁.2 ⟨s₂, hs₂.1, rfl⟩
  have h2 : M.r s₁ - M.f s₁ * y₂ ≤ M.r s₂ - M.f s₂ * y₂ := hs₂.2 ▸ hgr₂.2 ⟨s₁, hs₁.1, rfl⟩
  have hmul : (M.f s₂ - M.f s₁) * y₁ ≤ (M.f s₂ - M.f s₁) * y₂ :=
    mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hf)
  have heq1 : M.r s₂ - M.f s₂ * y₁ = ham M y₁ := by linarith [hs₁.2]
  have hbdd : BddAbove {s ∈ Icc 0 M.sbar | M.r s - M.f s * y₁ = ham M y₁} := ⟨M.sbar, fun _ h => h.1.2⟩
  have hle : s₂ ≤ s₁ := le_csSup hbdd ⟨hs₂.1, heq1⟩
  linarith

/-! ### 2. 2D Fubini Integration-by-Parts for Bounded Measurable Intensities -/

private lemma integral_mul_pow_Lambda {a : ℝ → ℝ} {L t : ℝ} (ht : 0 ≤ t)
    (ha_m : Measurable a) (ha_bnd : ∀ v, 0 ≤ a v ∧ a v ≤ L) :
    let Λ : ℝ → ℝ := fun v => ∫ w in (0 : ℝ)..v, a w
    ∀ n : ℕ, ((n : ℝ) + 1) * ∫ v in (0 : ℝ)..t, a v * (Λ v) ^ n = (Λ t) ^ (n + 1) := by
  intro Λ n
  have ha_int : ∀ b, 0 ≤ b → IntervalIntegrable a volume 0 b := fun b hb => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
    exact Integrable.of_bound ha_m.aestronglyMeasurable L
      (Eventually.of_forall fun v => by rw [Real.norm_eq_abs, abs_of_nonneg (ha_bnd v).1]; exact (ha_bnd v).2)
  have hΛ_cont : Continuous Λ :=
    intervalIntegral.continuous_primitive (fun x y => by
      refine IntervalIntegrable.mono_fun' (g := fun _ => L) intervalIntegrable_const
        ha_m.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
      dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (ha_bnd v).1]; exact (ha_bnd v).2) 0
  have hΛ_nn : ∀ v, 0 ≤ v → 0 ≤ Λ v := fun v hv =>
    intervalIntegral.integral_nonneg hv fun w _ => (ha_bnd w).1
  suffices h : ∀ k : ℕ, ∀ b, 0 ≤ b → ((k : ℝ) + 1) * ∫ v in (0 : ℝ)..b, a v * (Λ v) ^ k = (Λ b) ^ (k + 1) by
    exact h n t ht
  intro k; induction k with
  | zero => intro b _; simp [Λ]
  | succ k ih =>
    intro b hb
    have hL_nn : 0 ≤ L := (ha_bnd 0).1.trans (ha_bnd 0).2
    let μ := volume.restrict (Ioc (0 : ℝ) b)
    have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
    have hΛ_bnd : ∀ v ∈ Ioc 0 b, 0 ≤ Λ v ∧ Λ v ≤ L * b := fun v hv => by
      refine ⟨hΛ_nn v hv.1.le, ?_⟩
      have h1 : ∫ w in (0 : ℝ)..v, a w ≤ ∫ _w in (0 : ℝ)..v, L :=
        intervalIntegral.integral_mono_on hv.1.le (ha_int v hv.1.le) intervalIntegrable_const fun w _ => (ha_bnd w).2
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
      nlinarith [hv.2]
    let F : ℝ × ℝ → ℝ := fun z => if z.1 ≤ z.2 then a z.2 * (a z.1 * (Λ z.1) ^ k) else 0
    have hF_meas : Measurable F :=
      Measurable.ite (measurableSet_le measurable_fst measurable_snd)
        ((ha_m.comp measurable_snd).mul ((ha_m.comp measurable_fst).mul ((hΛ_cont.measurable.comp measurable_fst).pow_const k)))
        measurable_const
    have hF_int : Integrable F (μ.prod μ) := by
      refine Integrable.of_bound hF_meas.aestronglyMeasurable (L * (L * (L * b) ^ k)) ?_
      have hae : ∀ᵐ z : ℝ × ℝ ∂(μ.prod μ), z.1 ∈ Ioc 0 b ∧ z.2 ∈ Ioc 0 b := by
        have h1 : ∀ᵐ x ∂μ, x ∈ Ioc 0 b := ae_restrict_mem measurableSet_Ioc
        exact (Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h1).and
          (Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h1)
      filter_upwards [hae] with z ⟨hz1, hz2⟩
      dsimp only [F]; split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ha_bnd z.2).1 (mul_nonneg (ha_bnd z.1).1 (pow_nonneg (hΛ_bnd z.1 hz1).1 k)))]
        exact mul_le_mul (ha_bnd z.2).2
          (mul_le_mul (ha_bnd z.1).2 (pow_le_pow_left₀ (hΛ_bnd z.1 hz1).1 (hΛ_bnd z.1 hz1).2 k)
            (pow_nonneg (hΛ_bnd z.1 hz1).1 k) hL_nn)
          (mul_nonneg (ha_bnd z.1).1 (pow_nonneg (hΛ_bnd z.1 hz1).1 k)) hL_nn
      · rw [norm_zero]; positivity
    have hfub : ∫ v, (∫ w, F (w, v) ∂μ) ∂μ = ∫ w, (∫ v, F (w, v) ∂μ) ∂μ :=
      (integral_prod_symm F hF_int).symm.trans (integral_prod F hF_int)
    have hlhs : ∫ v, (∫ w, F (w, v) ∂μ) ∂μ =
        ((k : ℝ) + 1)⁻¹ * ∫ v in (0 : ℝ)..b, a v * (Λ v) ^ (k + 1) := by
      rw [intervalIntegral.integral_of_le hb, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
      have hinner : ∫ w, F (w, v) ∂μ = a v * ∫ w in (0 : ℝ)..v, a w * (Λ w) ^ k := by
        rw [intervalIntegral.integral_of_le hv.1.le, ← integral_const_mul]
        rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        by_cases hw1 : w ∈ Ioc 0 b
        · rw [Set.indicator_of_mem hw1]; dsimp only [F]
          by_cases hwv : w ≤ v
          · rw [if_pos hwv, Set.indicator_of_mem (s := Ioc 0 v) ⟨hw1.1, hwv⟩]
          · rw [if_neg hwv, Set.indicator_of_notMem (s := Ioc 0 v) (fun h => hwv h.2)]
        · rw [Set.indicator_of_notMem hw1, Set.indicator_of_notMem (s := Ioc 0 v) (fun h => hw1 ⟨h.1, h.2.trans hv.2⟩)]
      rw [hinner]
      have hih := ih v hv.1.le
      have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
      calc a v * ∫ w in (0 : ℝ)..v, a w * (Λ w) ^ k
          = a v * (((k : ℝ) + 1)⁻¹ * (((k : ℝ) + 1) * ∫ w in (0 : ℝ)..v, a w * (Λ w) ^ k)) := by
            field_simp [hk_ne]
        _ = ((k : ℝ) + 1)⁻¹ * (a v * (Λ v) ^ (k + 1)) := by rw [hih]; ring
    have hrhs : ∫ w, (∫ v, F (w, v) ∂μ) ∂μ =
        Λ b * (((k : ℝ) + 1)⁻¹ * (Λ b) ^ (k + 1)) - ∫ w in (0 : ℝ)..b, a w * (Λ w) ^ (k + 1) := by
      have hinner : ∀ w ∈ Ioc 0 b, ∫ v, F (w, v) ∂μ = (Λ b - Λ w) * (a w * (Λ w) ^ k) := fun w hw => by
        have hEq : ∫ v in Ioc 0 b, F (w, v) = ∫ v in Ioc w b, a v * (a w * (Λ w) ^ k) := by
          rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
          have hne : ∀ᵐ v : ℝ, v ≠ w := by rw [ae_iff]; simp
          refine integral_congr_ae (hne.mono fun v hvw => ?_)
          by_cases hv1 : v ∈ Ioc 0 b
          · rw [Set.indicator_of_mem hv1]; dsimp only [F]
            by_cases hwv : w ≤ v
            · rw [if_pos hwv, Set.indicator_of_mem (s := Ioc w b) ⟨lt_of_le_of_ne hwv (Ne.symm hvw), hv1.2⟩]
            · rw [if_neg hwv, Set.indicator_of_notMem (s := Ioc w b) (fun h => hwv h.1.le)]
          · rw [Set.indicator_of_notMem hv1, Set.indicator_of_notMem (s := Ioc w b) (fun h => hv1 ⟨hw.1.trans h.1, h.2⟩)]
        rw [hEq, integral_mul_const, ← intervalIntegral.integral_of_le hw.2]
        have hsplit := intervalIntegral.integral_add_adjacent_intervals (ha_int w hw.1.le)
          ((ha_int b hb).mono_set (by rw [Set.uIcc_of_le hw.2, Set.uIcc_of_le hb]; exact Icc_subset_Icc hw.1.le le_rfl))
        have hsub : ∫ v in w..b, a v = Λ b - Λ w := by dsimp only [Λ]; linarith
        rw [hsub]
      rw [setIntegral_congr_fun measurableSet_Ioc hinner]
      have hint1 : Integrable (fun w => Λ b * (a w * (Λ w) ^ k)) μ :=
        Integrable.of_bound (measurable_const.mul (ha_m.mul (hΛ_cont.measurable.pow_const k))).aestronglyMeasurable
          (|Λ b| * (L * (L * b) ^ k)) (by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (ha_bnd w).1 (pow_nonneg (hΛ_bnd w hw).1 k))]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (ha_bnd w).2 (pow_le_pow_left₀ (hΛ_bnd w hw).1 (hΛ_bnd w hw).2 k)
                (pow_nonneg (hΛ_bnd w hw).1 k) hL_nn) (abs_nonneg _))
      have hint2 : Integrable (fun w => a w * (Λ w) ^ (k + 1)) μ :=
        Integrable.of_bound (ha_m.mul (hΛ_cont.measurable.pow_const (k + 1))).aestronglyMeasurable
          (L * (L * b) ^ (k + 1)) (by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ha_bnd w).1 (pow_nonneg (hΛ_bnd w hw).1 (k + 1)))]
            exact mul_le_mul (ha_bnd w).2 (pow_le_pow_left₀ (hΛ_bnd w hw).1 (hΛ_bnd w hw).2 (k + 1))
              (pow_nonneg (hΛ_bnd w hw).1 (k + 1)) hL_nn)
      have hrew : (fun w => (Λ b - Λ w) * (a w * (Λ w) ^ k)) =
          fun w => Λ b * (a w * (Λ w) ^ k) - a w * (Λ w) ^ (k + 1) := by
        ext w; rw [pow_succ]; ring
      rw [hrew, integral_sub hint1 hint2, integral_const_mul,
          ← intervalIntegral.integral_of_le hb, ← intervalIntegral.integral_of_le hb]
      have hih := ih b hb
      have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
      congr 1
      calc Λ b * ∫ w in (0 : ℝ)..b, a w * (Λ w) ^ k
          = Λ b * (((k : ℝ) + 1)⁻¹ * (((k : ℝ) + 1) * ∫ w in (0 : ℝ)..b, a w * (Λ w) ^ k)) := by
            field_simp [hk_ne]
        _ = Λ b * (((k : ℝ) + 1)⁻¹ * (Λ b) ^ (k + 1)) := by rw [hih]
    have heq_fub : ((k : ℝ) + 1)⁻¹ * ∫ v in (0 : ℝ)..b, a v * (Λ v) ^ (k + 1) =
        Λ b * (((k : ℝ) + 1)⁻¹ * (Λ b) ^ (k + 1)) - ∫ w in (0 : ℝ)..b, a w * (Λ w) ^ (k + 1) := by
      rw [← hlhs, ← hrhs]; exact hfub
    have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hmul := congrArg (fun z => ((k : ℝ) + 1) * z) heq_fub
    rw [← mul_assoc, mul_inv_cancel₀ hk_ne, one_mul, mul_sub,
        show ((k : ℝ) + 1) * (Λ b * (((k : ℝ) + 1)⁻¹ * (Λ b) ^ (k + 1))) = (Λ b) ^ (k + 2) by
          rw [pow_succ]; field_simp [hk_ne]; ring] at hmul
    push_cast; linarith

private lemma integral_a_mul_exp_neg_Lambda {a : ℝ → ℝ} {L t : ℝ} (ht : 0 ≤ t)
    (ha_m : Measurable a) (ha_bnd : ∀ v, 0 ≤ a v ∧ a v ≤ L) :
    let Λ : ℝ → ℝ := fun v => ∫ w in (0 : ℝ)..v, a w
    ∫ v in (0 : ℝ)..t, a v * Real.exp (-Λ v) = 1 - Real.exp (-Λ t) := by
  intro Λ
  have hL_nn : 0 ≤ L := (ha_bnd 0).1.trans (ha_bnd 0).2
  have ha_int : ∀ b, 0 ≤ b → IntervalIntegrable a volume 0 b := fun b hb => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
    exact Integrable.of_bound ha_m.aestronglyMeasurable L
      (Eventually.of_forall fun v => by rw [Real.norm_eq_abs, abs_of_nonneg (ha_bnd v).1]; exact (ha_bnd v).2)
  have hΛ_cont : Continuous Λ :=
    intervalIntegral.continuous_primitive (fun x y => by
      refine IntervalIntegrable.mono_fun' (g := fun _ => L) intervalIntegrable_const
        ha_m.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
      dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (ha_bnd v).1]; exact (ha_bnd v).2) 0
  have hΛ_bnd : ∀ v ∈ Ioc 0 t, 0 ≤ Λ v ∧ Λ v ≤ L * t := fun v hv => by
    refine ⟨intervalIntegral.integral_nonneg hv.1.le fun w _ => (ha_bnd w).1, ?_⟩
    have h1 : ∫ w in (0 : ℝ)..v, a w ≤ ∫ _w in (0 : ℝ)..v, L :=
      intervalIntegral.integral_mono_on hv.1.le (ha_int v hv.1.le) intervalIntegrable_const fun w _ => (ha_bnd w).2
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    nlinarith [hv.2]
  let μ := volume.restrict (Ioc (0 : ℝ) t)
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  let S : ℕ → ℝ → ℝ := fun N v => ∑ n ∈ Finset.range N, a v * ((-Λ v) ^ n / (n.factorial : ℝ))
  have hS_tend : ∀ v, Tendsto (fun N => S N v) atTop (𝓝 (a v * Real.exp (-Λ v))) := fun v => by
    have hsum : HasSum (fun n : ℕ => (-Λ v) ^ n / (n.factorial : ℝ)) (Real.exp (-Λ v)) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      exact (Real.summable_pow_div_factorial (-Λ v)).hasSum
    simpa [S] using (hsum.mul_left (a v)).tendsto_sum_nat
  have hS_dom : Tendsto (fun N => ∫ v, S N v ∂μ) atTop (𝓝 (∫ v, a v * Real.exp (-Λ v) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => L * Real.exp (L * t)) ?_ (integrable_const _) ?_
      (Eventually.of_forall hS_tend)
    · intro N
      exact (Finset.measurable_sum _ fun n _ => ha_m.mul (((hΛ_cont.measurable.neg).pow_const n).div_const _)).aestronglyMeasurable
    · intro N; filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      rw [Real.norm_eq_abs]
      calc |S N v| ≤ ∑ n ∈ Finset.range N, |a v * ((-Λ v) ^ n / (n.factorial : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.range N, L * ((L * t) ^ n / (n.factorial : ℝ)) :=
            Finset.sum_le_sum fun n _ => by
              rw [abs_mul, abs_of_nonneg (ha_bnd v).1, abs_div, abs_pow, abs_neg,
                  abs_of_nonneg (hΛ_bnd v hv).1, abs_of_nonneg (Nat.cast_nonneg _)]
              exact mul_le_mul (ha_bnd v).2
                (div_le_div_of_nonneg_right (pow_le_pow_left₀ (hΛ_bnd v hv).1 (hΛ_bnd v hv).2 n) (Nat.cast_nonneg _))
                (div_nonneg (pow_nonneg (hΛ_bnd v hv).1 n) (Nat.cast_nonneg _)) hL_nn
        _ = L * ∑ n ∈ Finset.range N, (L * t) ^ n / (n.factorial : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ L * Real.exp (L * t) := by
            refine mul_le_mul_of_nonneg_left ?_ hL_nn
            rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
            exact (Real.summable_pow_div_factorial (L * t)).sum_le_tsum _ fun n _ => by positivity
  have hS_val : ∀ N : ℕ, ∫ v, S N v ∂μ = 1 - ∑ k ∈ Finset.range (N + 1), (-Λ t) ^ k / (k.factorial : ℝ) := fun N => by
    have hint_n : ∀ n : ℕ, Integrable (fun v => a v * ((-Λ v) ^ n / (n.factorial : ℝ))) μ := fun n =>
      Integrable.of_bound (ha_m.mul (((hΛ_cont.measurable.neg).pow_const n).div_const _)).aestronglyMeasurable
        (L * ((L * t) ^ n / (n.factorial : ℝ))) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha_bnd v).1, abs_div, abs_pow, abs_neg,
              abs_of_nonneg (hΛ_bnd v hv).1, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul (ha_bnd v).2
            (div_le_div_of_nonneg_right (pow_le_pow_left₀ (hΛ_bnd v hv).1 (hΛ_bnd v hv).2 n) (Nat.cast_nonneg _))
            (div_nonneg (pow_nonneg (hΛ_bnd v hv).1 n) (Nat.cast_nonneg _)) hL_nn)
    rw [integral_finsetSum _ fun n _ => hint_n n]
    have hterm : ∀ n : ℕ, ∫ v, a v * ((-Λ v) ^ n / (n.factorial : ℝ)) ∂μ =
        -((-Λ t) ^ (n + 1) / ((n + 1).factorial : ℝ)) := fun n => by
      have hrew : (fun v => a v * ((-Λ v) ^ n / (n.factorial : ℝ))) =
          fun v => ((-1 : ℝ) ^ n / (n.factorial : ℝ)) * (a v * (Λ v) ^ n) := by
        ext v; rw [neg_eq_neg_one_mul, mul_pow]; ring
      rw [hrew, integral_const_mul, ← intervalIntegral.integral_of_le ht]
      have hpow := integral_mul_pow_Lambda ht ha_m ha_bnd n
      have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hne1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hne2 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      calc (-1 : ℝ) ^ n / (n.factorial : ℝ) * ∫ v in (0 : ℝ)..t, a v * (Λ v) ^ n
          = (-1 : ℝ) ^ n / (((n : ℝ) + 1) * (n.factorial : ℝ)) *
              (((n : ℝ) + 1) * ∫ v in (0 : ℝ)..t, a v * (Λ v) ^ n) := by field_simp [hne1, hne2]
        _ = (-1 : ℝ) ^ n / ((n + 1).factorial : ℝ) * (Λ t) ^ (n + 1) := by rw [hpow, hfac]
        _ = -((-Λ t) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
            rw [neg_eq_neg_one_mul, mul_pow, pow_succ]; ring
    simp_rw [hterm, Finset.sum_neg_distrib]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]; ring
  have hlim_rhs : Tendsto (fun N : ℕ => 1 - ∑ k ∈ Finset.range (N + 1), (-Λ t) ^ k / (k.factorial : ℝ))
      atTop (𝓝 (1 - Real.exp (-Λ t))) := by
    have hsum : HasSum (fun k : ℕ => (-Λ t) ^ k / (k.factorial : ℝ)) (Real.exp (-Λ t)) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      exact (Real.summable_pow_div_factorial (-Λ t)).hasSum
    exact tendsto_const_nhds.sub (hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  rw [intervalIntegral.integral_of_le ht]
  exact tendsto_nhds_unique hS_dom (by simpa only [← hS_val] using hlim_rhs)

private lemma ibp_exp_neg_Lambda {a k k' : ℝ → ℝ} {L t : ℝ} (ht : 0 ≤ t)
    (ha_m : Measurable a) (ha_bnd : ∀ v, 0 ≤ a v ∧ a v ≤ L)
    (hk_cont : ContinuousOn k (Icc 0 t))
    (hk_der : ∀ v ∈ Ioo 0 t, HasDerivAt k (k' v) v)
    (hk'_cont : ContinuousOn k' (Icc 0 t)) :
    let Λ : ℝ → ℝ := fun v => ∫ w in (0 : ℝ)..v, a w
    ∫ v in (0 : ℝ)..t, a v * k v * Real.exp (-Λ v) =
      k 0 - k t * Real.exp (-Λ t) + ∫ v in (0 : ℝ)..t, k' v * Real.exp (-Λ v) := by
  intro Λ
  have hL_nn : 0 ≤ L := (ha_bnd 0).1.trans (ha_bnd 0).2
  have ha_int : ∀ x y, IntervalIntegrable a volume x y := fun x y =>
    IntervalIntegrable.mono_fun' (g := fun _ => L) intervalIntegrable_const
      ha_m.aestronglyMeasurable (Eventually.of_forall fun v => by
        dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (ha_bnd v).1]; exact (ha_bnd v).2)
  have hΛ_cont : Continuous Λ := intervalIntegral.continuous_primitive ha_int 0
  have hexp_Λ_cont : Continuous (fun v => Real.exp (-Λ v)) := Real.continuous_exp.comp hΛ_cont.neg
  have hΛ_nn : ∀ v, 0 ≤ v → 0 ≤ Λ v := fun v hv =>
    intervalIntegral.integral_nonneg hv fun w _ => (ha_bnd w).1
  have hftc : ∀ v ∈ Icc 0 t, k v = k 0 + ∫ w in (0 : ℝ)..v, k' w := fun v hv => by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv.1
      (hk_cont.mono (Icc_subset_Icc le_rfl hv.2))
      (fun w hw => hk_der w ⟨hw.1, hw.2.trans_le hv.2⟩)
      ((hk'_cont.mono (Icc_subset_Icc le_rfl hv.2)).intervalIntegrable_of_Icc hv.1)
    linarith
  have htail_exp : ∀ w ∈ Icc 0 t, ∫ v in w..t, a v * Real.exp (-Λ v) = Real.exp (-Λ w) - Real.exp (-Λ t) := fun w hw => by
    have hint_ae : ∀ b, 0 ≤ b → IntervalIntegrable (fun v => a v * Real.exp (-Λ v)) volume 0 b := fun b hb => by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
      exact Integrable.of_bound (ha_m.mul hexp_Λ_cont.measurable).aestronglyMeasurable L
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ha_bnd v).1 (Real.exp_pos _).le)]
            exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith [hΛ_nn v hv.1.le])) (ha_bnd v).1).trans
              (by simpa using (ha_bnd v).2))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint_ae w hw.1)
      ((hint_ae t ht).mono_set (by rw [Set.uIcc_of_le hw.2, Set.uIcc_of_le ht]; exact Icc_subset_Icc hw.1 le_rfl))
    have h1 := integral_a_mul_exp_neg_Lambda hw.1 ha_m ha_bnd
    have h2 := integral_a_mul_exp_neg_Lambda ht ha_m ha_bnd
    linarith
  -- Globally continuous clamp of `k'` on `ℝ`
  let clamp : ℝ → ℝ := fun v => min (max v 0) t
  have hclamp_mem : ∀ v, clamp v ∈ Icc 0 t := fun v => ⟨le_min (le_max_right v 0) ht, min_le_right _ _⟩
  have hclamp_eq : ∀ v ∈ Icc 0 t, clamp v = v := fun v hv => by
    dsimp only [clamp]; rw [max_eq_left hv.1, min_eq_left hv.2]
  let k'_ext : ℝ → ℝ := fun v => k' (clamp v)
  have hk'_ext_cont : Continuous k'_ext :=
    hk'_cont.comp_continuous ((continuous_id.max continuous_const).min continuous_const) hclamp_mem
  obtain ⟨Mk', hMk'⟩ := (isCompact_Icc.image_of_continuousOn hk'_cont.abs).isBounded.subset_closedBall 0
  set Ck' : ℝ := max Mk' 0
  have hk'_ext_bnd : ∀ v, |k'_ext v| ≤ Ck' := fun v => by
    have h1 := hMk' ⟨clamp v, hclamp_mem v, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_abs] at h1
    exact h1.trans (le_max_left _ _)
  let μ := volume.restrict (Ioc (0 : ℝ) t)
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  let F : ℝ × ℝ → ℝ := fun z => if z.1 ≤ z.2 then k'_ext z.1 * (a z.2 * Real.exp (-Λ z.2)) else 0
  have hF_meas : Measurable F :=
    Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      ((hk'_ext_cont.measurable.comp measurable_fst).mul
        ((ha_m.comp measurable_snd).mul (hexp_Λ_cont.measurable.comp measurable_snd)))
      measurable_const
  have hF_int : Integrable F (μ.prod μ) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable (Ck' * L) ?_
    have hae : ∀ᵐ z : ℝ × ℝ ∂(μ.prod μ), z.2 ∈ Ioc 0 t :=
      Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae] with z hz2
    dsimp only [F]; split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (ha_bnd z.2).1, abs_of_nonneg (Real.exp_pos _).le]
      have hexp1 : Real.exp (-Λ z.2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hΛ_nn z.2 hz2.1.le])
      exact mul_le_mul (hk'_ext_bnd z.1)
        ((mul_le_mul_of_nonneg_left hexp1 (ha_bnd z.2).1).trans (by simpa using (ha_bnd z.2).2))
        (mul_nonneg (ha_bnd z.2).1 (Real.exp_pos _).le) (le_max_right _ _)
    · rw [norm_zero]; exact mul_nonneg (le_max_right _ _) hL_nn
  have hfub : ∫ v, (∫ w, F (w, v) ∂μ) ∂μ = ∫ w, (∫ v, F (w, v) ∂μ) ∂μ :=
    (integral_prod_symm F hF_int).symm.trans (integral_prod F hF_int)
  -- LHS of Fubini (outer `v`, inner `w`): `(∫_0^t a v * k v * exp (-Λ v) dv) - k 0 * (1 - exp (-Λ t))`
  have hlhs : ∫ v, (∫ w, F (w, v) ∂μ) ∂μ =
      (∫ v in (0 : ℝ)..t, a v * k v * Real.exp (-Λ v)) - k 0 * (1 - Real.exp (-Λ t)) := by
    have hinner : ∀ v ∈ Ioc 0 t, ∫ w, F (w, v) ∂μ = (k v - k 0) * (a v * Real.exp (-Λ v)) := fun v hv => by
      have hEq : ∫ w in Ioc 0 t, F (w, v) = ∫ w in Ioc 0 v, k'_ext w * (a v * Real.exp (-Λ v)) := by
        rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        by_cases hw1 : w ∈ Ioc 0 t
        · rw [Set.indicator_of_mem hw1]; dsimp only [F]
          by_cases hwv : w ≤ v
          · rw [if_pos hwv, Set.indicator_of_mem (s := Ioc 0 v) ⟨hw1.1, hwv⟩]
          · rw [if_neg hwv, Set.indicator_of_notMem (s := Ioc 0 v) (fun h => hwv h.2)]
        · rw [Set.indicator_of_notMem hw1, Set.indicator_of_notMem (s := Ioc 0 v) (fun h => hw1 ⟨h.1, h.2.trans hv.2⟩)]
      rw [hEq, integral_mul_const]
      have hcongr : ∫ w in Ioc 0 v, k'_ext w = ∫ w in (0 : ℝ)..v, k' w := by
        rw [intervalIntegral.integral_of_le hv.1.le]
        exact setIntegral_congr_fun measurableSet_Ioc fun w hw => by
          dsimp only [k'_ext]; rw [hclamp_eq w ⟨hw.1.le, hw.2.trans hv.2⟩]
      have hfv : ∫ w in (0 : ℝ)..v, k' w = k v - k 0 := by linarith [hftc v ⟨hv.1.le, hv.2⟩]
      rw [hcongr, hfv]
    rw [setIntegral_congr_fun measurableSet_Ioc hinner]
    have hint_ae : Integrable (fun v => a v * Real.exp (-Λ v)) μ :=
      Integrable.of_bound (ha_m.mul hexp_Λ_cont.measurable).aestronglyMeasurable L
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ha_bnd v).1 (Real.exp_pos _).le)]
            exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith [hΛ_nn v hv.1.le])) (ha_bnd v).1).trans
              (by simpa using (ha_bnd v).2))
    let k_ext : ℝ → ℝ := fun v => k (clamp v)
    have hk_ext_cont : Continuous k_ext :=
      hk_cont.comp_continuous ((continuous_id.max continuous_const).min continuous_const) hclamp_mem
    obtain ⟨Mk, hMk⟩ := (isCompact_Icc.image_of_continuousOn hk_cont.abs).isBounded.subset_closedBall 0
    have hint_ak : Integrable (fun v => a v * k_ext v * Real.exp (-Λ v)) μ :=
      Integrable.of_bound ((ha_m.mul hk_ext_cont.measurable).mul hexp_Λ_cont.measurable).aestronglyMeasurable
        (L * max Mk 0) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (ha_bnd v).1, abs_of_nonneg (Real.exp_pos _).le]
          have hkv : |k_ext v| ≤ max Mk 0 := by
            have h1 := hMk ⟨clamp v, hclamp_mem v, rfl⟩
            rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_abs] at h1
            exact h1.trans (le_max_left _ _)
          have hexp1 : Real.exp (-Λ v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hΛ_nn v hv.1.le])
          calc a v * |k_ext v| * Real.exp (-Λ v) ≤ a v * |k_ext v| * 1 :=
                mul_le_mul_of_nonneg_left hexp1 (mul_nonneg (ha_bnd v).1 (abs_nonneg _))
            _ ≤ L * max Mk 0 := by rw [mul_one]; exact mul_le_mul (ha_bnd v).2 hkv (abs_nonneg _) hL_nn)
    have hcongr1 : ∫ v in Ioc 0 t, (k v - k 0) * (a v * Real.exp (-Λ v)) =
        ∫ v in Ioc 0 t, (a v * k_ext v * Real.exp (-Λ v) - k 0 * (a v * Real.exp (-Λ v))) :=
      setIntegral_congr_fun measurableSet_Ioc fun v hv => by
        dsimp only [k_ext]; rw [hclamp_eq v ⟨hv.1.le, hv.2⟩]; ring
    have hcongr2 : ∫ v in Ioc 0 t, a v * k_ext v * Real.exp (-Λ v) =
        ∫ v in (0 : ℝ)..t, a v * k v * Real.exp (-Λ v) := by
      rw [intervalIntegral.integral_of_le ht]
      exact setIntegral_congr_fun measurableSet_Ioc fun v hv => by
        dsimp only [k_ext]; rw [hclamp_eq v ⟨hv.1.le, hv.2⟩]
    rw [hcongr1, integral_sub hint_ak (hint_ae.const_mul (k 0)), hcongr2, integral_const_mul,
        ← intervalIntegral.integral_of_le ht, integral_a_mul_exp_neg_Lambda ht ha_m ha_bnd]
  -- RHS of Fubini (outer `w`, inner `v`): `(∫_0^t k' w * exp (-Λ w) dw) - (k t - k 0) * exp (-Λ t)`
  have hrhs : ∫ w, (∫ v, F (w, v) ∂μ) ∂μ =
      (∫ w in (0 : ℝ)..t, k' w * Real.exp (-Λ w)) - (k t - k 0) * Real.exp (-Λ t) := by
    have hinner : ∀ w ∈ Ioc 0 t, ∫ v, F (w, v) ∂μ = k'_ext w * (Real.exp (-Λ w) - Real.exp (-Λ t)) := fun w hw => by
      have hEq : ∫ v in Ioc 0 t, F (w, v) = ∫ v in Ioc w t, k'_ext w * (a v * Real.exp (-Λ v)) := by
        rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
        have hne : ∀ᵐ v : ℝ, v ≠ w := by rw [ae_iff]; simp
        refine integral_congr_ae (hne.mono fun v hvw => ?_)
        by_cases hv1 : v ∈ Ioc 0 t
        · rw [Set.indicator_of_mem hv1]; dsimp only [F]
          by_cases hwv : w ≤ v
          · rw [if_pos hwv, Set.indicator_of_mem (s := Ioc w t) ⟨lt_of_le_of_ne hwv (Ne.symm hvw), hv1.2⟩]
          · rw [if_neg hwv, Set.indicator_of_notMem (s := Ioc w t) (fun h => hwv h.1.le)]
        · rw [Set.indicator_of_notMem hv1, Set.indicator_of_notMem (s := Ioc w t) (fun h => hv1 ⟨hw.1.trans h.1, h.2⟩)]
      rw [hEq, integral_const_mul, ← intervalIntegral.integral_of_le hw.2, htail_exp w ⟨hw.1.le, hw.2⟩]
    rw [setIntegral_congr_fun measurableSet_Ioc hinner]
    have hint1 : Integrable (fun w => k'_ext w * Real.exp (-Λ w)) μ :=
      (hk'_ext_cont.mul hexp_Λ_cont).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint2 : Integrable (fun w => k'_ext w * Real.exp (-Λ t)) μ :=
      (hk'_ext_cont.mul continuous_const).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hrew : (fun w => k'_ext w * (Real.exp (-Λ w) - Real.exp (-Λ t))) =
        fun w => k'_ext w * Real.exp (-Λ w) - k'_ext w * Real.exp (-Λ t) := by ext w; ring
    rw [hrew, integral_sub hint1 hint2, integral_mul_const]
    have hcongr1 : ∫ w in Ioc 0 t, k'_ext w * Real.exp (-Λ w) = ∫ w in (0 : ℝ)..t, k' w * Real.exp (-Λ w) := by
      rw [intervalIntegral.integral_of_le ht]
      exact setIntegral_congr_fun measurableSet_Ioc fun w hw => by
        dsimp only [k'_ext]; rw [hclamp_eq w ⟨hw.1.le, hw.2⟩]
    have hcongr2 : ∫ w in Ioc 0 t, k'_ext w = k t - k 0 := by
      have h1 : ∫ w in Ioc 0 t, k'_ext w = ∫ w in (0 : ℝ)..t, k' w := by
        rw [intervalIntegral.integral_of_le ht]
        exact setIntegral_congr_fun measurableSet_Ioc fun w hw => by
          dsimp only [k'_ext]; rw [hclamp_eq w ⟨hw.1.le, hw.2⟩]
      rw [h1]; linarith [hftc t ⟨ht, le_rfl⟩]
    rw [hcongr1, hcongr2]
  linarith

/-! ### 3. Exponential Clock Splitting & 1-Step Fubini -/

private def consClock (e₀ : ℝ) (E' : ℕ → ℝ) : ℕ → ℝ
  | 0 => e₀
  | n + 1 => E' n

private lemma measurable_consClock : Measurable (fun z : ℝ × (ℕ → ℝ) => consClock z.1 z.2) := by
  refine measurable_pi_lambda _ fun n => ?_
  cases n with
  | zero => exact measurable_fst
  | succ k => exact (measurable_pi_apply k).comp measurable_snd

private lemma integral_exp_neg_Icc {a b : ℝ} :
    ∫ e in a..b, Real.exp (-e) = Real.exp (-a) - Real.exp (-b) := by
  have h1 := intervalIntegral.integral_comp_neg (a := a) (b := b) (f := Real.exp)
  rw [integral_exp] at h1
  linarith

private lemma map_consClock :
    ((expMeasure 1).prod clockLaw).map (fun z : ℝ × (ℕ → ℝ) => consClock z.1 z.2) = clockLaw := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure clockLaw := by unfold clockLaw; infer_instance
  refine Measure.eq_infinitePi (fun _ : ℕ => expMeasure 1) fun s t ht => ?_
  rw [Measure.map_apply measurable_consClock (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  let s' : Finset ℕ := s.biUnion fun n => match n with | 0 => ∅ | k + 1 => {k}
  let t' : ℕ → Set ℝ := fun k => t (k + 1)
  have ht' : ∀ k, MeasurableSet (t' k) := fun k => ht (k + 1)
  let A : Set ℝ := if (0 : ℕ) ∈ s then t 0 else Set.univ
  have hpre : (fun z : ℝ × (ℕ → ℝ) => consClock z.1 z.2) ⁻¹' ((s : Set ℕ).pi t) =
      A ×ˢ ((s' : Set ℕ).pi t') := by
    ext ⟨e₀, E'⟩
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, A, s', t']
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · split_ifs with h0
        · exact h 0 h0
        · trivial
      · intro k hk
        rw [Finset.mem_biUnion] at hk
        obtain ⟨n, hn, hkn⟩ := hk
        cases n with
        | zero => simp at hkn
        | succ m =>
          simp only [Finset.mem_singleton] at hkn; subst hkn
          exact h (k + 1) hn
    · rintro ⟨h1, h2⟩ n hn
      cases n with
      | zero =>
        simp only [hn, ↓reduceIte] at h1
        exact h1
      | succ k =>
        exact h2 k (Finset.mem_biUnion.mpr ⟨k + 1, hn, Finset.mem_singleton_self k⟩)
  rw [hpre, Measure.prod_prod]
  dsimp only [clockLaw]
  rw [Measure.infinitePi_pi _ fun k _ => ht' k]
  have hprod_s' : ∏ k ∈ s', expMeasure 1 (t (k + 1)) = ∏ n ∈ s.erase 0, expMeasure 1 (t n) := by
    refine Finset.prod_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_biUnion] at hk; obtain ⟨n, hn, hkn⟩ := hk
      cases n with
      | zero => simp at hkn
      | succ m =>
        simp only [Finset.mem_singleton] at hkn; subst hkn
        exact Finset.mem_erase.mpr ⟨Nat.succ_ne_zero k, hn⟩
    · intro a _ b _ hab; omega
    · intro n hn
      have hne0 := (Finset.mem_erase.mp hn).1
      have hns := (Finset.mem_erase.mp hn).2
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne0
      exact ⟨k, Finset.mem_biUnion.mpr ⟨k + 1, hns, Finset.mem_singleton_self k⟩, rfl⟩
    · intro _ _; rfl
  dsimp only [t'] at hprod_s' ⊢
  rw [hprod_s']
  dsimp only [A]
  by_cases h0 : (0 : ℕ) ∈ s
  · simp only [h0, ↓reduceIte]
    exact Finset.mul_prod_erase s (fun n => expMeasure 1 (t n)) h0
  · simp only [h0, ↓reduceIte, measure_univ, one_mul, Finset.erase_eq_of_notMem h0]

private lemma integral_expMeasure_one {g : ℝ → ℝ} :
    ∫ e, g e ∂(expMeasure 1) = ∫ e in Ioi (0 : ℝ), g e * Real.exp (-e) := by
  have hpdf_eq : ∀ e, gammaPDF 1 1 e = ENNReal.ofReal (if 0 ≤ e then Real.exp (-e) else 0) := fun e => by
    unfold gammaPDF gammaPDFReal
    by_cases he : 0 ≤ e <;> simp [he]
  have hpdf_m : Measurable (gammaPDF 1 1) := by
    have heq : gammaPDF 1 1 = fun e => ENNReal.ofReal (if 0 ≤ e then Real.exp (-e) else 0) := funext hpdf_eq
    rw [heq]
    exact ENNReal.measurable_ofReal.comp
      (Measurable.ite (measurableSet_le measurable_const measurable_id)
        (Real.continuous_exp.comp continuous_id.neg).measurable measurable_const)
  have hlt_top : ∀ᵐ e ∂volume, gammaPDF 1 1 e < ⊤ :=
    Eventually.of_forall fun e => by rw [hpdf_eq]; exact ENNReal.ofReal_lt_top
  change ∫ e, g e ∂(volume.withDensity (gammaPDF 1 1)) = _
  rw [integral_withDensity_eq_integral_toReal_smul hpdf_m hlt_top]
  rw [← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  have hne0 : ∀ᵐ e : ℝ, e ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hne0] with e he0
  rw [hpdf_eq, smul_eq_mul]
  by_cases hpos : 0 < e
  · rw [if_pos hpos.le, ENNReal.toReal_ofReal (Real.exp_pos _).le,
        Set.indicator_of_mem (s := Ioi (0 : ℝ)) hpos, mul_comm]
  · have hneg : ¬ 0 ≤ e := fun h => hpos (lt_of_le_of_ne h (Ne.symm he0))
    rw [if_neg hneg, ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_mul,
        Set.indicator_of_notMem (s := Ioi (0 : ℝ)) hpos]

private lemma fubini_tau1 {a h : ℝ → ℝ} {L Ch t : ℝ} (ht : 0 ≤ t)
    (ha_m : Measurable a) (ha_bnd : ∀ v, 0 ≤ a v ∧ a v ≤ L)
    (hh_m : Measurable h) (hh_bnd : ∀ v, |h v| ≤ Ch) :
    let Λ : ℝ → ℝ := fun v => ∫ w in (0 : ℝ)..v, a w
    let τ₁ : ℝ → ℝ := fun e => sInf {v : ℝ | 0 ≤ v ∧ e ≤ Λ v}
    ∫ e in Ioo (0 : ℝ) (Λ t), (∫ v in (0 : ℝ)..(τ₁ e), h v) * Real.exp (-e) =
      ∫ v in (0 : ℝ)..t, h v * (Real.exp (-Λ v) - Real.exp (-Λ t)) := by
  intro Λ τ₁
  have hL_nn : 0 ≤ L := (ha_bnd 0).1.trans (ha_bnd 0).2
  have hCh_nn : 0 ≤ Ch := (abs_nonneg (h 0)).trans (hh_bnd 0)
  have ha_int : ∀ x y, IntervalIntegrable a volume x y := fun x y =>
    IntervalIntegrable.mono_fun' (g := fun _ => L) intervalIntegrable_const
      ha_m.aestronglyMeasurable (Eventually.of_forall fun v => by
        dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (ha_bnd v).1]; exact (ha_bnd v).2)
  have hΛ_cont : Continuous Λ := intervalIntegral.continuous_primitive ha_int 0
  have hΛ_mono : MonotoneOn Λ (Ici 0) := fun u hu v hv huv => by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (ha_int 0 u) (ha_int u v)
    have hnn : 0 ≤ ∫ w in u..v, a w := intervalIntegral.integral_nonneg huv fun w _ => (ha_bnd w).1
    dsimp only [Λ]; linarith
  have hΛ0 : Λ 0 = 0 := by simp [Λ]
  have hΛ_nn : ∀ v, 0 ≤ v → 0 ≤ Λ v := fun v hv => hΛ0 ▸ hΛ_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hv) hv
  -- Characterize `τ₁ e` for `e ∈ Ioo 0 (Λ t)`
  have hτ_prop : ∀ e ∈ Ioo 0 (Λ t), 0 ≤ τ₁ e ∧ τ₁ e ≤ t ∧ ∀ v ∈ Icc 0 t, (v < τ₁ e ↔ Λ v < e) := by
    intro e he
    let S := {v : ℝ | 0 ≤ v ∧ e ≤ Λ v}
    have hS_ne : S.Nonempty := ⟨t, ht, he.2.le⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hv => hv.1⟩
    have hS_cl : IsClosed S :=
      isClosed_Ici.inter (isClosed_le continuous_const hΛ_cont)
    have hτ_mem : τ₁ e ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
    have hτ_le : τ₁ e ≤ t := csInf_le hS_bdd ⟨ht, he.2.le⟩
    refine ⟨hτ_mem.1, hτ_le, fun v hv => ?_⟩
    constructor
    · intro hlt
      by_contra hge; push Not at hge
      exact not_lt_of_ge (csInf_le hS_bdd ⟨hv.1, hge⟩) hlt
    · intro hlt
      by_contra hge; push Not at hge
      have h1 : Λ (τ₁ e) ≤ Λ v := hΛ_mono hτ_mem.1 hv.1 hge
      linarith [hτ_mem.2]
  let μe := volume.restrict (Ioo (0 : ℝ) (Λ t))
  let μv := volume.restrict (Ioc (0 : ℝ) t)
  have : IsFiniteMeasure μe := ⟨by simp [μe, Real.volume_Ioo]⟩
  have : IsFiniteMeasure μv := ⟨by simp [μv, Real.volume_Ioc]⟩
  let F : ℝ × ℝ → ℝ := fun z => if Λ z.2 < z.1 then h z.2 * Real.exp (-z.1) else 0
  have hF_meas : Measurable F :=
    Measurable.ite (measurableSet_lt (hΛ_cont.measurable.comp measurable_snd) measurable_fst)
      ((hh_m.comp measurable_snd).mul ((Real.continuous_exp.comp continuous_id.neg).measurable.comp measurable_fst))
      measurable_const
  have hF_int : Integrable F (μe.prod μv) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable Ch ?_
    have hae : ∀ᵐ z : ℝ × ℝ ∂(μe.prod μv), z.1 ∈ Ioo 0 (Λ t) :=
      Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hae] with z hz1
    dsimp only [F]; split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      have hexp1 : Real.exp (-z.1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hz1.1])
      exact (mul_le_mul_of_nonneg_left hexp1 (abs_nonneg _)).trans (by simpa using hh_bnd z.2)
    · rw [norm_zero]; exact hCh_nn
  have hfub : ∫ e, (∫ v, F (e, v) ∂μv) ∂μe = ∫ v, (∫ e, F (e, v) ∂μe) ∂μv :=
    (integral_prod F hF_int).symm.trans (integral_prod_symm F hF_int)
  -- LHS (outer `e`, inner `v`): `∫ e in Ioo 0 (Λ t), (∫ v in 0..τ₁ e, h v) * exp (-e)`
  have hlhs : ∫ e, (∫ v, F (e, v) ∂μv) ∂μe =
      ∫ e in Ioo (0 : ℝ) (Λ t), (∫ v in (0 : ℝ)..(τ₁ e), h v) * Real.exp (-e) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun e he => ?_
    obtain ⟨hτ0, hτt, hiff⟩ := hτ_prop e he
    rw [intervalIntegral.integral_of_le hτ0, ← integral_mul_const]
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    have hne : ∀ᵐ v : ℝ, v ≠ τ₁ e := by rw [ae_iff]; simp
    refine integral_congr_ae (hne.mono fun v hvne => ?_)
    by_cases hv1 : v ∈ Ioc 0 t
    · rw [Set.indicator_of_mem hv1]; dsimp only [F]
      by_cases hlt : Λ v < e
      · have hv_lt : v < τ₁ e := (hiff v ⟨hv1.1.le, hv1.2⟩).mpr hlt
        rw [if_pos hlt, Set.indicator_of_mem (s := Ioc 0 (τ₁ e)) ⟨hv1.1, hv_lt.le⟩]
      · have hv_ge : ¬ v < τ₁ e := fun h => hlt ((hiff v ⟨hv1.1.le, hv1.2⟩).mp h)
        have hgt : ¬ v ≤ τ₁ e := fun h => hv_ge (lt_of_le_of_ne h hvne)
        rw [if_neg hlt, Set.indicator_of_notMem (s := Ioc 0 (τ₁ e)) (fun h => hgt h.2)]
    · rw [Set.indicator_of_notMem hv1, Set.indicator_of_notMem (s := Ioc 0 (τ₁ e)) (fun h => hv1 ⟨h.1, h.2.trans hτt⟩)]
  -- RHS (outer `v`, inner `e`): `∫ v in 0..t, h v * (exp (-Λ v) - exp (-Λ t))`
  have hrhs : ∫ v, (∫ e, F (e, v) ∂μe) ∂μv =
      ∫ v in (0 : ℝ)..t, h v * (Real.exp (-Λ v) - Real.exp (-Λ t)) := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
    have hΛv_le : Λ v ≤ Λ t := hΛ_mono hv.1.le ht hv.2
    have hΛv_nn : 0 ≤ Λ v := hΛ_nn v hv.1.le
    have hEq : ∫ e in Ioo (0 : ℝ) (Λ t), F (e, v) = ∫ e in Ioc (Λ v) (Λ t), h v * Real.exp (-e) := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioc]
      have hne : ∀ᵐ e : ℝ, e ≠ Λ t := by rw [ae_iff]; simp
      refine integral_congr_ae (hne.mono fun e hene => ?_)
      by_cases he1 : e ∈ Ioo 0 (Λ t)
      · rw [Set.indicator_of_mem he1]; dsimp only [F]
        by_cases hlt : Λ v < e
        · rw [if_pos hlt, Set.indicator_of_mem (s := Ioc (Λ v) (Λ t)) ⟨hlt, he1.2.le⟩]
        · rw [if_neg hlt, Set.indicator_of_notMem (s := Ioc (Λ v) (Λ t)) (fun h => hlt h.1)]
      · rw [Set.indicator_of_notMem he1, Set.indicator_of_notMem (s := Ioc (Λ v) (Λ t))]
        intro h; exact he1 ⟨hΛv_nn.trans_lt h.1, lt_of_le_of_ne h.2 hene⟩
    rw [hEq, integral_const_mul, ← intervalIntegral.integral_of_le hΛv_le, integral_exp_neg_Icc]
  rw [← hlhs, ← hrhs]; exact hfub

/-! ### 4. Measurability & Integrability of `CountingProcess` and `profit` -/

private lemma cumIntensity_eq_ofReal_integral {M : Model} {lam : ℝ} (hlam : 0 ≤ lam)
    (u : Policy M) (j : ℕ) (τ : Fin j → ℝ) {v : ℝ} (hv : lastTime j τ ≤ v) :
    CountingProcess.cumIntensity (u.intensity lam) j τ v =
      ENNReal.ofReal (∫ w in (lastTime j τ)..v, lam * M.f (u.φ j w τ)) := by
  unfold CountingProcess.cumIntensity Policy.intensity
  have hm : Measurable (fun w : ℝ => lam * M.f (u.φ j w τ)) := by
    have hφ : Measurable (fun w : ℝ => u.φ j w τ) := (u.measurable j).comp (measurable_id.prodMk measurable_const)
    let f_ext : ℝ → ℝ := fun s => M.f (min (max s 0) M.sbar)
    have hf_cont : Continuous f_ext :=
      M.f_cont.comp_continuous ((continuous_id.max continuous_const).min continuous_const)
        fun s => ⟨le_min (le_max_right s 0) M.sbar_pos.le, min_le_right _ _⟩
    have heq : (fun w => lam * M.f (u.φ j w τ)) = fun w => lam * f_ext (u.φ j w τ) := by
      ext w; dsimp only [f_ext]
      have hmem := u.mem j w τ
      rw [max_eq_left hmem.1, min_eq_left hmem.2]
    rw [heq]; exact measurable_const.mul (hf_cont.measurable.comp hφ)
  have hint : IntegrableOn (fun w => lam * M.f (u.φ j w τ)) (Ioc (lastTime j τ) v) volume := by
    have : IsFiniteMeasure (volume.restrict (Ioc (lastTime j τ) v)) := ⟨by simp [Real.volume_Ioc]⟩
    refine Integrable.of_bound hm.aestronglyMeasurable (lam * M.f M.sbar) (Eventually.of_forall fun w => ?_)
    have hf := f_bounds (u.mem j w τ)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hlam hf.1)]
    exact mul_le_mul_of_nonneg_left hf.2 hlam
  rw [intervalIntegral.integral_of_le hv,
      ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun w => mul_nonneg hlam (f_bounds (u.mem j w τ)).1)]

private lemma cumIntensity_continuous {M : Model} {lam : ℝ} (hlam : 0 ≤ lam)
    (u : Policy M) (j : ℕ) (τ : Fin j → ℝ) :
    ContinuousOn (fun v => CountingProcess.cumIntensity (u.intensity lam) j τ v) (Ici (lastTime j τ)) := by
  have hm : Measurable (fun w : ℝ => lam * M.f (u.φ j w τ)) := by
    have hφ : Measurable (fun w : ℝ => u.φ j w τ) := (u.measurable j).comp (measurable_id.prodMk measurable_const)
    let f_ext : ℝ → ℝ := fun s => M.f (min (max s 0) M.sbar)
    have hf_cont : Continuous f_ext :=
      M.f_cont.comp_continuous ((continuous_id.max continuous_const).min continuous_const)
        fun s => ⟨le_min (le_max_right s 0) M.sbar_pos.le, min_le_right _ _⟩
    have heq : (fun w => lam * M.f (u.φ j w τ)) = fun w => lam * f_ext (u.φ j w τ) := by
      ext w; dsimp only [f_ext]
      have hmem := u.mem j w τ
      rw [max_eq_left hmem.1, min_eq_left hmem.2]
    rw [heq]; exact measurable_const.mul (hf_cont.measurable.comp hφ)
  have hcont_int : Continuous (fun v => ENNReal.ofReal (∫ w in (lastTime j τ)..v, lam * M.f (u.φ j w τ))) :=
    ENNReal.continuous_ofReal.comp (intervalIntegral.continuous_primitive (fun a b =>
      IntervalIntegrable.mono_fun' (g := fun _ => lam * M.f M.sbar) intervalIntegrable_const
        hm.aestronglyMeasurable (Eventually.of_forall fun w => by
          dsimp only; have hf := f_bounds (u.mem j w τ)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hlam hf.1)]
          exact mul_le_mul_of_nonneg_left hf.2 hlam)) (lastTime j τ))
  exact hcont_int.continuousOn.congr fun v hv => cumIntensity_eq_ofReal_integral hlam u j τ hv

private lemma nextEvent_le_iff {M : Model} {lam : ℝ} (hlam : 0 ≤ lam)
    (u : Policy M) (j : ℕ) (τ : Fin j → ℝ) (e r : ℝ) :
    (∃ v ≤ r, CountingProcess.nextEvent (u.intensity lam) j τ e = some v) ↔
      lastTime j τ ≤ r ∧ ENNReal.ofReal e ≤ CountingProcess.cumIntensity (u.intensity lam) j τ r := by
  classical
  unfold CountingProcess.nextEvent
  let S := {v : ℝ | lastTime j τ ≤ v ∧ ENNReal.ofReal e ≤ CountingProcess.cumIntensity (u.intensity lam) j τ v}
  have hS_bdd : BddBelow S := ⟨lastTime j τ, fun _ h => h.1⟩
  have hS_cl : IsClosed S :=
    (cumIntensity_continuous hlam u j τ).preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  constructor
  · rintro ⟨v, hvr, hsome⟩
    split_ifs at hsome with hne
    · simp only [Option.some.injEq] at hsome
      have hv_mem : v ∈ S := hsome ▸ hS_cl.csInf_mem hne hS_bdd
      refine ⟨hv_mem.1.trans hvr, hv_mem.2.trans ?_⟩
      exact lintegral_mono_set (Ioc_subset_Ioc_right hvr)
  · rintro ⟨hlr, hle⟩
    have hne : S.Nonempty := ⟨r, hlr, hle⟩
    refine ⟨sInf S, csInf_le hS_bdd ⟨hlr, hle⟩, ?_⟩
    simp [hne, S]

private lemma measurable_lastTime (j : ℕ) : Measurable (lastTime j) := by
  cases j with
  | zero => exact measurable_const
  | succ k => exact measurable_pi_apply (Fin.last k)

private lemma measurable_cumIntensity {M : Model} {lam : ℝ} (_hlam : 0 ≤ lam)
    (u : Policy M) (j : ℕ) (r : ℝ) :
    Measurable (fun τ : Fin j → ℝ => CountingProcess.cumIntensity (u.intensity lam) j τ r) := by
  unfold CountingProcess.cumIntensity Policy.intensity
  let f_ext : ℝ → ℝ := fun s => M.f (min (max s 0) M.sbar)
  have hf_cont : Continuous f_ext :=
    M.f_cont.comp_continuous ((continuous_id.max continuous_const).min continuous_const)
      fun s => ⟨le_min (le_max_right s 0) M.sbar_pos.le, min_le_right _ _⟩
  have hjoint : Measurable (fun q : ℝ × (Fin j → ℝ) =>
      Set.indicator {q : ℝ × (Fin j → ℝ) | lastTime j q.2 < q.1 ∧ q.1 ≤ r}
        (fun q => ENNReal.ofReal (lam * f_ext (u.φ j q.1 q.2))) q) := by
    refine (ENNReal.measurable_ofReal.comp
      (measurable_const.mul (hf_cont.measurable.comp (u.measurable j)))).indicator ?_
    exact (measurableSet_lt ((measurable_lastTime j).comp measurable_snd) measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  have heq : (fun τ : Fin j → ℝ => ∫⁻ w in Ioc (lastTime j τ) r, ENNReal.ofReal (lam * M.f (u.φ j w τ))) =
      fun τ => ∫⁻ w : ℝ, Set.indicator {q : ℝ × (Fin j → ℝ) | lastTime j q.2 < q.1 ∧ q.1 ≤ r}
        (fun q => ENNReal.ofReal (lam * f_ext (u.φ j q.1 q.2))) (w, τ) ∂volume := by
    ext τ
    rw [← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun w => ?_
    by_cases hw : w ∈ Ioc (lastTime j τ) r
    · rw [Set.indicator_of_mem hw,
          Set.indicator_of_mem (s := {q : ℝ × (Fin j → ℝ) | lastTime j q.2 < q.1 ∧ q.1 ≤ r}) (a := (w, τ)) hw]
      dsimp only [f_ext]; have hmem := u.mem j w τ
      rw [max_eq_left hmem.1, min_eq_left hmem.2]
    · rw [Set.indicator_of_notMem hw,
          Set.indicator_of_notMem (s := {q : ℝ × (Fin j → ℝ) | lastTime j q.2 < q.1 ∧ q.1 ≤ r}) (a := (w, τ)) hw]
  rw [heq]
  exact hjoint.lintegral_prod_left'

private lemma measurable_history_parts {M : Model} {lam : ℝ} (hlam : 0 ≤ lam) (u : Policy M) :
    ∀ j : ℕ,
      MeasurableSet {E : ℕ → ℝ | (CountingProcess.history (u.intensity lam) E j).isSome} ∧
      Measurable (fun E : ℕ → ℝ => (CountingProcess.history (u.intensity lam) E j).elim 0 id) := by
  intro j; induction j with
  | zero =>
    exact ⟨by simp [CountingProcess.history], measurable_const⟩
  | succ j ih =>
    obtain ⟨hocc_m, hvec_m⟩ := ih
    set occ : (ℕ → ℝ) → Prop := fun E => (CountingProcess.history (u.intensity lam) E j).isSome
    set vec : (ℕ → ℝ) → Fin j → ℝ := fun E => (CountingProcess.history (u.intensity lam) E j).elim 0 id
    have hstep_le : ∀ r : ℝ,
        {E : ℕ → ℝ | ∃ τ, CountingProcess.history (u.intensity lam) E (j + 1) = some τ ∧ lastTime (j + 1) τ ≤ r} =
        {E | occ E} ∩ {E | lastTime j (vec E) ≤ r ∧
          ENNReal.ofReal (E j) ≤ CountingProcess.cumIntensity (u.intensity lam) j (vec E) r} := fun r => by
      ext E; simp only [mem_ofPred_eq, mem_inter_iff, occ, vec, CountingProcess.history]
      cases h : CountingProcess.history (u.intensity lam) E j with
      | none => simp
      | some τ =>
        simp only [Option.isSome_some, Option.elim_some, id_eq, Option.bind_some, Option.map_eq_some_iff, true_and]
        constructor
        · rintro ⟨τ', ⟨v, hv, rfl⟩, hle⟩
          have hvl : v ≤ r := by simpa [lastTime] using hle
          exact (nextEvent_le_iff hlam u j τ (E j) r).mp ⟨v, hvl, hv⟩
        · intro hcond
          obtain ⟨v, hvr, hv⟩ := (nextEvent_le_iff hlam u j τ (E j) r).mpr hcond
          exact ⟨Fin.snoc (α := fun _ => ℝ) τ v, ⟨v, hv, rfl⟩, by simpa [lastTime] using hvr⟩
    have hstep_le_m : ∀ r : ℝ,
        MeasurableSet {E : ℕ → ℝ | ∃ τ, CountingProcess.history (u.intensity lam) E (j + 1) = some τ ∧ lastTime (j + 1) τ ≤ r} := fun r => by
      rw [hstep_le r]
      exact hocc_m.inter ((measurableSet_le ((measurable_lastTime j).comp hvec_m) measurable_const).inter
        (measurableSet_le (ENNReal.measurable_ofReal.comp (measurable_pi_apply j))
          ((measurable_cumIntensity hlam u j r).comp hvec_m)))
    have hocc_succ : MeasurableSet {E : ℕ → ℝ | (CountingProcess.history (u.intensity lam) E (j + 1)).isSome} := by
      have heq : {E : ℕ → ℝ | (CountingProcess.history (u.intensity lam) E (j + 1)).isSome} =
          ⋃ n : ℤ, {E | ∃ τ, CountingProcess.history (u.intensity lam) E (j + 1) = some τ ∧ lastTime (j + 1) τ ≤ (n : ℝ)} := by
        ext E; simp only [mem_ofPred_eq, mem_iUnion]
        cases h : CountingProcess.history (u.intensity lam) E (j + 1) with
        | none => simp
        | some τ =>
          simp only [Option.isSome_some, Option.some.injEq, exists_eq_left', true_iff]
          exact ⟨⌈lastTime (j + 1) τ⌉, Int.le_ceil _⟩
      rw [heq]; exact MeasurableSet.iUnion fun n => hstep_le_m (n : ℝ)
    refine ⟨hocc_succ, measurable_pi_lambda _ fun i => ?_⟩
    refine Fin.lastCases ?_ ?_ i
    · -- Last coordinate: `lastTime (j + 1) τ` when `some τ`, else `0`
      refine measurable_of_Iic fun r => ?_
      have hpre : (fun E : ℕ → ℝ => ((CountingProcess.history (u.intensity lam) E (j + 1)).elim 0 id) (Fin.last j)) ⁻¹' Iic r =
          {E | ∃ τ, CountingProcess.history (u.intensity lam) E (j + 1) = some τ ∧ lastTime (j + 1) τ ≤ r} ∪
          (if 0 ≤ r then {E | (CountingProcess.history (u.intensity lam) E (j + 1)).isSome}ᶜ else ∅) := by
        ext E; simp only [mem_preimage, mem_Iic, mem_union, mem_ofPred_eq]
        cases h : CountingProcess.history (u.intensity lam) E (j + 1) with
        | none =>
          by_cases h0r : 0 ≤ r <;> simp [h, h0r]
        | some τ =>
          by_cases h0r : 0 ≤ r <;> simp [h, h0r, lastTime]
      rw [hpre]
      refine (hstep_le_m r).union ?_
      split_ifs
      · exact hocc_succ.compl
      · exact MeasurableSet.empty
    · -- Earlier coordinates `Fin.castSucc k`: equals `vec E k` when `occurs (j + 1)`, else `0`
      intro k
      classical
      have heq : (fun E : ℕ → ℝ => ((CountingProcess.history (u.intensity lam) E (j + 1)).elim 0 id) k.castSucc) =
          fun E => if (CountingProcess.history (u.intensity lam) E (j + 1)).isSome then vec E k else 0 := by
        ext E; dsimp only [vec]
        change ((CountingProcess.history (u.intensity lam) E j).bind fun τ =>
          (CountingProcess.nextEvent (u.intensity lam) j τ (E j)).map fun v => Fin.snoc (α := fun _ => ℝ) τ v).elim 0 id k.castSucc = _
        cases h : CountingProcess.history (u.intensity lam) E j with
        | none => simp [CountingProcess.history, h]
        | some τ =>
          cases h2 : CountingProcess.nextEvent (u.intensity lam) j τ (E j) with
          | none => simp [CountingProcess.history, h, h2]
          | some v => simp [CountingProcess.history, h, h2]
      rw [heq]
      exact Measurable.ite hocc_succ ((measurable_pi_apply k).comp hvec_m) measurable_const

private lemma eventTime_mono {M : Model} {lam : ℝ} (u : Policy M) (E : ℕ → ℝ) (j : ℕ) :
    CountingProcess.eventTime (u.intensity lam) E j ≤ CountingProcess.eventTime (u.intensity lam) E (j + 1) := by
  unfold CountingProcess.eventTime
  cases h : CountingProcess.history (u.intensity lam) E j with
  | none => simp [CountingProcess.history, h]
  | some τ =>
    simp only [CountingProcess.history, h, Option.bind_some, Option.elim_some]
    cases h2 : CountingProcess.nextEvent (u.intensity lam) j τ (E j) with
    | none => simp
    | some v =>
      simp only [Option.map_some, Option.elim_some, lastTime, Fin.snoc_last, WithTop.coe_le_coe]
      classical
      unfold CountingProcess.nextEvent at h2
      split_ifs at h2 with hne
      · simp only [Option.some.injEq] at h2
        rw [← h2]; exact le_csInf hne fun _ hv => hv.1

private lemma rateAt_mem_Icc {M : Model} {lam : ℝ} (u : Policy M) (n : ℕ) (E : ℕ → ℝ) (v : ℝ) :
    u.rateAt lam n E v ∈ Icc 0 M.sbar := by
  unfold Policy.rateAt
  classical
  by_cases hex : ∃ j ∈ Finset.range n,
      (CountingProcess.history (u.intensity lam) E j).elim False fun τ =>
        lastTime j τ < v ∧ ((v : ℝ) : WithTop ℝ) ≤ CountingProcess.eventTime (u.intensity lam) E (j + 1)
  · obtain ⟨j₀, hj₀, hcond₀⟩ := hex
    have huniq : ∀ j ∈ Finset.range n, j ≠ j₀ →
        ((CountingProcess.history (u.intensity lam) E j).elim 0 fun τ =>
          if lastTime j τ < v ∧ ((v : ℝ) : WithTop ℝ) ≤ CountingProcess.eventTime (u.intensity lam) E (j + 1) then
            u.φ j v τ else 0) = 0 := by
      intro j _ hne
      have hmono : ∀ a b : ℕ, a ≤ b →
          CountingProcess.eventTime (u.intensity lam) E a ≤ CountingProcess.eventTime (u.intensity lam) E b :=
        fun a b hab => by
          induction hab with
          | refl => exact le_rfl
          | step _ ih => exact ih.trans (eventTime_mono u E _)
      cases hj : CountingProcess.history (u.intensity lam) E j with
      | none => simp
      | some τ =>
        cases hj₀h : CountingProcess.history (u.intensity lam) E j₀ with
        | none => simp [hj₀h] at hcond₀
        | some τ₀ =>
          simp only [hj₀h, Option.elim_some] at hcond₀
          simp only [Option.elim_some, ite_eq_right_iff]
          intro ⟨h1, h2⟩
          exfalso
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h3 : CountingProcess.eventTime (u.intensity lam) E (j + 1) ≤
                CountingProcess.eventTime (u.intensity lam) E j₀ := hmono (j + 1) j₀ hlt
            have h4 : CountingProcess.eventTime (u.intensity lam) E j₀ = (lastTime j₀ τ₀ : WithTop ℝ) := by
              simp [CountingProcess.eventTime, hj₀h]
            have h5 : (v : WithTop ℝ) ≤ (lastTime j₀ τ₀ : WithTop ℝ) := h2.trans (h4 ▸ h3)
            exact not_lt_of_ge (WithTop.coe_le_coe.mp h5) hcond₀.1
          · have h3 : CountingProcess.eventTime (u.intensity lam) E (j₀ + 1) ≤
                CountingProcess.eventTime (u.intensity lam) E j := hmono (j₀ + 1) j hgt
            have h4 : CountingProcess.eventTime (u.intensity lam) E j = (lastTime j τ : WithTop ℝ) := by
              simp [CountingProcess.eventTime, hj]
            have h5 : (v : WithTop ℝ) ≤ (lastTime j τ : WithTop ℝ) := hcond₀.2.trans (h4 ▸ h3)
            exact not_lt_of_ge (WithTop.coe_le_coe.mp h5) h1
    rw [Finset.sum_eq_single j₀ huniq (fun h => absurd hj₀ h)]
    cases hj₀h : CountingProcess.history (u.intensity lam) E j₀ with
    | none => simp [hj₀h] at hcond₀
    | some τ₀ =>
      simp only [hj₀h, Option.elim_some] at hcond₀ ⊢
      rw [if_pos hcond₀]; exact u.mem j₀ v τ₀
  · push Not at hex
    have hzero : ∀ j ∈ Finset.range n,
        ((CountingProcess.history (u.intensity lam) E j).elim 0 fun τ =>
          if lastTime j τ < v ∧ ((v : ℝ) : WithTop ℝ) ≤ CountingProcess.eventTime (u.intensity lam) E (j + 1) then
            u.φ j v τ else 0) = 0 := fun j hj => by
      have hc := hex j hj
      cases h : CountingProcess.history (u.intensity lam) E j with
      | none => simp
      | some τ => simp only [h, Option.elim_some] at hc ⊢; rw [if_neg hc]
    rw [Finset.sum_eq_zero hzero]
    exact ⟨le_rfl, M.sbar_pos.le⟩

private lemma integrable_profit {M : Model} {lam : ℝ} (hlam : 0 ≤ lam)
    (u : Policy M) {x : ℕ} (hx : x ≤ M.ξ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (profit M lam u x t) clockLaw := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure clockLaw := by unfold clockLaw; infer_instance
  -- Joint measurability of `(E, v) ↦ u.rateAt lam n E v`
  have hrate_m : ∀ n : ℕ, Measurable (fun q : (ℕ → ℝ) × ℝ => u.rateAt lam n q.1 q.2) := fun n => by
    unfold Policy.rateAt
    refine Finset.measurable_sum (Finset.range n) fun j _ => ?_
    obtain ⟨hocc_j, hvec_j⟩ := measurable_history_parts hlam u j
    obtain ⟨hocc_j1, hvec_j1⟩ := measurable_history_parts hlam u (j + 1)
    let cond : Set ((ℕ → ℝ) × ℝ) :=
      {q | (CountingProcess.history (u.intensity lam) q.1 j).isSome} ∩
      {q | lastTime j ((CountingProcess.history (u.intensity lam) q.1 j).elim 0 id) < q.2} ∩
      ({q | (CountingProcess.history (u.intensity lam) q.1 (j + 1)).isSome}ᶜ ∪
        {q | q.2 ≤ lastTime (j + 1) ((CountingProcess.history (u.intensity lam) q.1 (j + 1)).elim 0 id)})
    have hcond_m : MeasurableSet cond :=
      ((hocc_j.preimage measurable_fst).inter
        (measurableSet_lt ((measurable_lastTime j).comp (hvec_j.comp measurable_fst)) measurable_snd)).inter
      ((hocc_j1.preimage measurable_fst).compl.union
        (measurableSet_le measurable_snd ((measurable_lastTime (j + 1)).comp (hvec_j1.comp measurable_fst))))
    have hterm_eq : (fun q : (ℕ → ℝ) × ℝ =>
        (CountingProcess.history (u.intensity lam) q.1 j).elim 0 fun τ =>
          if lastTime j τ < q.2 ∧ ((q.2 : ℝ) : WithTop ℝ) ≤ CountingProcess.eventTime (u.intensity lam) q.1 (j + 1) then
            u.φ j q.2 τ else 0) =
        fun q => if q ∈ cond then u.φ j q.2 ((CountingProcess.history (u.intensity lam) q.1 j).elim 0 id) else 0 := by
      ext ⟨E, v⟩
      dsimp only [cond, CountingProcess.eventTime, mem_inter_iff, mem_union, mem_compl_iff, mem_ofPred_eq]
      rcases Option.eq_none_or_eq_some (CountingProcess.history (u.intensity lam) E j) with hj | ⟨τ, hj⟩
      · simp [hj]
      · rcases Option.eq_none_or_eq_some (CountingProcess.history (u.intensity lam) E (j + 1)) with hj1 | ⟨τ1, hj1⟩ <;>
          simp [hj, hj1]
    rw [hterm_eq]
    exact Measurable.ite hcond_m ((u.measurable j).comp (measurable_snd.prodMk (hvec_j.comp measurable_fst))) measurable_const
  -- Measurability of `E ↦ ∫ v in 0..t, M.r (u.rateAt lam n E v)`
  have hint_part_m : Measurable (fun E : ℕ → ℝ => ∫ v in (0 : ℝ)..t, M.r (u.rateAt lam (M.ξ - x) E v)) := by
    let r_ext : ℝ → ℝ := fun s => M.r (min (max s 0) M.sbar)
    have hr_cont : Continuous r_ext :=
      M.r_cont.comp_continuous ((continuous_id.max continuous_const).min continuous_const)
        fun s => ⟨le_min (le_max_right s 0) M.sbar_pos.le, min_le_right _ _⟩
    have heq : (fun E : ℕ → ℝ => ∫ v in (0 : ℝ)..t, M.r (u.rateAt lam (M.ξ - x) E v)) =
        fun E => ∫ v, r_ext (u.rateAt lam (M.ξ - x) E v) ∂(volume.restrict (Ioc (0 : ℝ) t)) := by
      ext E; rw [intervalIntegral.integral_of_le ht]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      dsimp only [r_ext]; have hmem := rateAt_mem_Icc (lam := lam) u (M.ξ - x) E v
      rw [max_eq_left hmem.1, min_eq_left hmem.2]
    rw [heq]
    have hjoint : StronglyMeasurable (Function.uncurry fun E v => r_ext (u.rateAt lam (M.ξ - x) E v)) :=
      (hr_cont.measurable.comp (hrate_m (M.ξ - x))).stronglyMeasurable
    exact hjoint.integral_prod_right.measurable
  -- Measurability of `E ↦ M.cm (x + eventsBy ...)`
  have hev_m : Measurable (fun E : ℕ → ℝ => CountingProcess.eventsBy (u.intensity lam) (M.ξ - x) t E) := by
    unfold CountingProcess.eventsBy
    have heq : (fun E : ℕ → ℝ => ((Finset.range (M.ξ - x)).filter fun j =>
        CountingProcess.eventTime (u.intensity lam) E (j + 1) ≤ (t : WithTop ℝ)).card) =
        fun E => ∑ j ∈ Finset.range (M.ξ - x),
          if CountingProcess.eventTime (u.intensity lam) E (j + 1) ≤ (t : WithTop ℝ) then (1 : ℕ) else 0 := by
      ext E; simp [Finset.sum_boole]
    rw [heq]
    refine Finset.measurable_sum _ fun j _ => ?_
    obtain ⟨hocc_j1, hvec_j1⟩ := measurable_history_parts hlam u (j + 1)
    have hset_m : MeasurableSet {E : ℕ → ℝ | CountingProcess.eventTime (u.intensity lam) E (j + 1) ≤ (t : WithTop ℝ)} := by
      have hset_eq : {E : ℕ → ℝ | CountingProcess.eventTime (u.intensity lam) E (j + 1) ≤ (t : WithTop ℝ)} =
          {E | (CountingProcess.history (u.intensity lam) E (j + 1)).isSome} ∩
          {E | lastTime (j + 1) ((CountingProcess.history (u.intensity lam) E (j + 1)).elim 0 id) ≤ t} := by
        ext E; simp only [CountingProcess.eventTime, mem_ofPred_eq, mem_inter_iff]
        cases h : CountingProcess.history (u.intensity lam) E (j + 1) with
        | none => simp
        | some τ => simp
      rw [hset_eq]
      exact hocc_j1.inter (measurableSet_le ((measurable_lastTime (j + 1)).comp hvec_j1) measurable_const)
    exact Measurable.ite hset_m measurable_const measurable_const
  have hprof_m : Measurable (profit M lam u x t) :=
    hint_part_m.sub ((measurable_from_top (f := fun k : ℕ => M.cm (x + k))).comp hev_m)
  -- Uniform bound on `|profit M lam u x t E|`
  set Rmax : ℝ := max |M.r 0| |M.r M.sbar|
  have hRmax : ∀ s ∈ Icc 0 M.sbar, |M.r s| ≤ Rmax := fun s hs => by
    have hb := r_bounds hs
    rw [abs_le]; constructor
    · linarith [neg_le_abs (M.r 0), le_max_left |M.r 0| |M.r M.sbar|]
    · linarith [le_abs_self (M.r M.sbar), le_max_right |M.r 0| |M.r M.sbar|]
  have hcm_le : ∀ y ≤ M.ξ, |M.cm y| ≤ M.cm M.ξ := fun y hy => by
    rw [abs_of_nonneg (M.cm_nonneg y hy)]
    suffices h : ∀ d : ℕ, d ≤ M.ξ → M.cm (M.ξ - d) ≤ M.cm M.ξ by
      simpa [Nat.sub_sub_self hy] using h (M.ξ - y) (Nat.sub_le M.ξ y)
    intro d; induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hstep := M.cm_mono (M.ξ - (d + 1)) (by omega)
      rw [show M.ξ - (d + 1) + 1 = M.ξ - d by omega] at hstep
      exact hstep.trans (ih (by omega))
  refine Integrable.of_bound hprof_m.aestronglyMeasurable (t * Rmax + M.cm M.ξ) (Eventually.of_forall fun E => ?_)
  rw [Real.norm_eq_abs]; unfold profit
  have h1 : |∫ v in (0 : ℝ)..t, M.r (u.rateAt lam (M.ξ - x) E v)| ≤ t * Rmax := by
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun v => M.r (u.rateAt lam (M.ξ - x) E v)) ht
    have hr_int : IntervalIntegrable (fun v => |M.r (u.rateAt lam (M.ξ - x) E v)|) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
      let r_ext : ℝ → ℝ := fun s => M.r (min (max s 0) M.sbar)
      have hr_cont : Continuous r_ext :=
        M.r_cont.comp_continuous ((continuous_id.max continuous_const).min continuous_const)
          fun s => ⟨le_min (le_max_right s 0) M.sbar_pos.le, min_le_right _ _⟩
      have hm_v : Measurable (fun v => M.r (u.rateAt lam (M.ξ - x) E v)) := by
        have heq : (fun v => M.r (u.rateAt lam (M.ξ - x) E v)) = fun v => r_ext (u.rateAt lam (M.ξ - x) E v) := by
          ext v; dsimp only [r_ext]; have hmem := rateAt_mem_Icc (lam := lam) u (M.ξ - x) E v
          rw [max_eq_left hmem.1, min_eq_left hmem.2]
        rw [heq]; exact hr_cont.measurable.comp ((hrate_m (M.ξ - x)).comp (measurable_const.prodMk measurable_id))
      have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) t)) := ⟨by simp [Real.volume_Ioc]⟩
      exact Integrable.of_bound hm_v.abs.aestronglyMeasurable Rmax
        (Eventually.of_forall fun v => by rw [Real.norm_eq_abs, abs_abs]; exact hRmax _ (rateAt_mem_Icc u _ E v))
    have hmono := intervalIntegral.integral_mono_on ht hr_int intervalIntegrable_const
      fun v _ => hRmax _ (rateAt_mem_Icc u _ E v)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    have hnorm' : |∫ v in (0 : ℝ)..t, M.r (u.rateAt lam (M.ξ - x) E v)| ≤
        ∫ v in (0 : ℝ)..t, |M.r (u.rateAt lam (M.ξ - x) E v)| := by
      simpa [Real.norm_eq_abs] using hnorm
    exact hnorm'.trans hmono
  have h2 : |M.cm (x + CountingProcess.eventsBy (u.intensity lam) (M.ξ - x) t E)| ≤ M.cm M.ξ := by
    refine hcm_le _ ?_
    have hcard : CountingProcess.eventsBy (u.intensity lam) (M.ξ - x) t E ≤ M.ξ - x := by
      unfold CountingProcess.eventsBy
      exact (Finset.card_filter_le _ _).trans (by simp)
    omega
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-! ### 5. Shifted Policy and Pathwise 1-Step Decomposition -/

private def shiftPolicy {M : Model} (u : Policy M) (v₁ : ℝ) : Policy M where
  φ := fun j w τ => u.φ (j + 1) (v₁ + w) (Fin.cons v₁ (fun i => v₁ + τ i))
  measurable := fun j => by
    have h1 : Measurable (fun q : ℝ × (Fin j → ℝ) => (v₁ + q.1, Fin.cons (α := fun _ => ℝ) v₁ (fun i => v₁ + q.2 i))) := by
      refine (measurable_const.add measurable_fst).prodMk (measurable_pi_lambda _ fun i => ?_)
      refine Fin.cases ?_ ?_ i
      · simp
      · intro k
        have hEq : (fun q : ℝ × (Fin j → ℝ) => Fin.cons (α := fun _ => ℝ) v₁ (fun i => v₁ + q.2 i) k.succ) =
            fun q => v₁ + q.2 k := by ext q; simp
        rw [hEq]
        exact measurable_const.add ((measurable_pi_apply k).comp measurable_snd)
    exact (u.measurable (j + 1)).comp h1
  mem := fun j w τ => u.mem (j + 1) (v₁ + w) _

private lemma lastTime_cons_add (v₁ : ℝ) (j : ℕ) (τ : Fin j → ℝ) :
    lastTime (j + 1) (Fin.cons (α := fun _ => ℝ) v₁ (fun i => v₁ + τ i)) = v₁ + lastTime j τ := by
  cases j with
  | zero => simp [lastTime]
  | succ k =>
    change Fin.cons (α := fun _ => ℝ) v₁ (fun i => v₁ + τ i) (Fin.last k).succ = v₁ + τ (Fin.last k)
    exact Fin.cons_succ _ _ _

private lemma snoc_cons_add (v₁ : ℝ) (j : ℕ) (τ : Fin j → ℝ) (w : ℝ) :
    Fin.snoc (α := fun _ => ℝ) (Fin.cons (α := fun _ => ℝ) v₁ (fun i => v₁ + τ i)) (v₁ + w) =
      Fin.cons (α := fun _ => ℝ) v₁ (fun i => v₁ + Fin.snoc (α := fun _ => ℝ) τ w i) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [Fin.snoc]
  · intro k
    refine Fin.lastCases ?_ ?_ k
    · simp [Fin.snoc_last]
    · intro r
      rw [show r.castSucc.succ = r.succ.castSucc from rfl, Fin.snoc_castSucc, Fin.cons_succ]
      rw [show r.succ.castSucc = r.castSucc.succ from rfl, Fin.cons_succ, Fin.snoc_castSucc]

private lemma history_consClock_succ {M : Model} {lam : ℝ}
    (u : Policy M) (e₀ v₁ : ℝ) (E' : ℕ → ℝ)
    (h1 : CountingProcess.nextEvent (u.intensity lam) 0 Fin.elim0 e₀ = some v₁) :
    ∀ j : ℕ, CountingProcess.history (u.intensity lam) (consClock e₀ E') (j + 1) =
      (CountingProcess.history ((shiftPolicy u v₁).intensity lam) E' j).map
        (fun τ => Fin.cons (α := fun _ => ℝ) v₁ (fun i => v₁ + τ i)) := by
  intro j; induction j with
  | zero =>
    simp only [CountingProcess.history, Option.bind_some, consClock, h1, Option.map_some, Option.some.injEq]
    ext i; fin_cases i
    change Fin.snoc (α := fun _ => ℝ) Fin.elim0 v₁ (Fin.last 0) = v₁
    exact Fin.snoc_last _ _
  | succ j ih =>
    change (CountingProcess.history (u.intensity lam) (consClock e₀ E') (j + 1)).bind
      (fun τ => (CountingProcess.nextEvent (u.intensity lam) (j + 1) τ (E' j)).map
        fun v => Fin.snoc (α := fun _ => ℝ) τ v) = _
    rw [ih]
    cases h : CountingProcess.history ((shiftPolicy u v₁).intensity lam) E' j with
    | none => simp [CountingProcess.history, h]
    | some τ =>
      simp only [CountingProcess.history, h, Option.map_some, Option.bind_some]
      have hcum : ∀ w : ℝ, CountingProcess.cumIntensity (u.intensity lam) (j + 1)
          (Fin.cons (α := fun _ => ℝ) v₁ (fun i => v₁ + τ i)) (v₁ + w) =
          CountingProcess.cumIntensity ((shiftPolicy u v₁).intensity lam) j τ w := fun w => by
        unfold CountingProcess.cumIntensity Policy.intensity shiftPolicy
        rw [lastTime_cons_add]
        have hpre : (fun y => v₁ + y) ⁻¹' Ioc (v₁ + lastTime j τ) (v₁ + w) = Ioc (lastTime j τ) w := by
          ext y; simp
        have hmp := measurePreserving_add_left volume v₁
        rw [← hpre, ← hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft v₁)]
      have hnext : CountingProcess.nextEvent (u.intensity lam) (j + 1)
          (Fin.cons (α := fun _ => ℝ) v₁ (fun i => v₁ + τ i)) (E' j) =
          (CountingProcess.nextEvent ((shiftPolicy u v₁).intensity lam) j τ (E' j)).map (fun w => v₁ + w) := by
        classical
        unfold CountingProcess.nextEvent
        let S₁ := {v : ℝ | lastTime (j + 1) (Fin.cons (α := fun _ => ℝ) v₁ (fun i => v₁ + τ i)) ≤ v ∧
          ENNReal.ofReal (E' j) ≤ CountingProcess.cumIntensity (u.intensity lam) (j + 1)
            (Fin.cons (α := fun _ => ℝ) v₁ (fun i => v₁ + τ i)) v}
        let S₂ := {w : ℝ | lastTime j τ ≤ w ∧
          ENNReal.ofReal (E' j) ≤ CountingProcess.cumIntensity ((shiftPolicy u v₁).intensity lam) j τ w}
        have hS_eq : S₁ = (fun w => v₁ + w) '' S₂ := by
          ext v; simp only [S₁, S₂, mem_ofPred_eq, mem_image, lastTime_cons_add]
          constructor
          · rintro ⟨hle, hcu⟩
            refine ⟨v - v₁, ⟨by linarith, ?_⟩, by ring⟩
            rw [← hcum (v - v₁), add_sub_cancel]; exact hcu
          · rintro ⟨w, ⟨hle, hcu⟩, rfl⟩
            exact ⟨by linarith, by rw [hcum w]; exact hcu⟩
        have hne_iff : S₁.Nonempty ↔ S₂.Nonempty := by rw [hS_eq, Set.image_nonempty]
        change (if S₁.Nonempty then some (sInf S₁) else none) =
          Option.map (fun w => v₁ + w) (if S₂.Nonempty then some (sInf S₂) else none)
        by_cases hne : S₂.Nonempty
        · have hne1 : S₁.Nonempty := hne_iff.mpr hne
          rw [if_pos hne1, if_pos hne, Option.map_some, hS_eq]
          congr 1
          have hbdd : BddBelow S₂ := ⟨lastTime j τ, fun _ hw => hw.1⟩
          exact (Monotone.map_csInf_of_continuousAt (f := fun w => v₁ + w) (continuous_const.add continuous_id).continuousAt
            (fun a b hab => by linarith) hne hbdd).symm
        · have hne1 : ¬ S₁.Nonempty := fun h => hne (hne_iff.mp h)
          rw [if_neg hne1, if_neg hne, Option.map_none]
      rw [hnext]
      cases hne : CountingProcess.nextEvent ((shiftPolicy u v₁).intensity lam) j τ (E' j) with
      | none => simp
      | some w =>
        simp only [Option.map_some, Option.some.injEq]
        exact snoc_cons_add v₁ j τ w

private lemma eventTime_one_le {M : Model} {lam : ℝ} (u : Policy M) (E : ℕ → ℝ) (j : ℕ) :
    CountingProcess.eventTime (u.intensity lam) E 1 ≤ CountingProcess.eventTime (u.intensity lam) E (j + 1) := by
  induction j with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (eventTime_mono u E (k + 1))

private lemma profit_consClock_gt {M : Model} {lam : ℝ} (hlam : 0 ≤ lam)
    (u : Policy M) {x : ℕ} (hx : x < M.ξ) {t : ℝ} (ht : 0 ≤ t)
    {e₀ : ℝ} (he₀ : ∫ w in (0 : ℝ)..t, lam * M.f (u.φ 0 w Fin.elim0) < e₀) (E' : ℕ → ℝ) :
    profit M lam u x t (consClock e₀ E') = (∫ w in (0 : ℝ)..t, M.r (u.φ 0 w Fin.elim0)) - M.cm x := by
  have hgt_ev1 : (t : WithTop ℝ) < CountingProcess.eventTime (u.intensity lam) (consClock e₀ E') 1 := by
    by_contra hle; push Not at hle
    have hhist1 : CountingProcess.history (u.intensity lam) (consClock e₀ E') 1 =
        (CountingProcess.nextEvent (u.intensity lam) 0 Fin.elim0 e₀).map (fun v => Fin.snoc (α := fun _ => ℝ) Fin.elim0 v) := rfl
    unfold CountingProcess.eventTime at hle
    rw [hhist1] at hle
    cases h1 : CountingProcess.nextEvent (u.intensity lam) 0 Fin.elim0 e₀ with
    | none => simp [h1] at hle
    | some v₁ =>
      simp only [h1, Option.map_some, Option.elim_some, lastTime, Fin.snoc_last, WithTop.coe_le_coe] at hle
      have hcond := (nextEvent_le_iff hlam u 0 Fin.elim0 e₀ t).mp ⟨v₁, hle, h1⟩
      have hcum_eq := cumIntensity_eq_ofReal_integral hlam u 0 Fin.elim0 (by simpa [lastTime] using ht)
      simp only [lastTime] at hcum_eq
      rw [hcum_eq] at hcond
      have hnn : 0 ≤ ∫ w in (0 : ℝ)..t, lam * M.f (u.φ 0 w Fin.elim0) :=
        intervalIntegral.integral_nonneg ht fun w _ => mul_nonneg hlam (f_bounds (u.mem 0 w _)).1
      have hle_r := (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hcond.2
      linarith
  have hev0 : CountingProcess.eventsBy (u.intensity lam) (M.ξ - x) t (consClock e₀ E') = 0 := by
    unfold CountingProcess.eventsBy
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _
    exact not_le_of_gt (hgt_ev1.trans_le (eventTime_one_le u (consClock e₀ E') j))
  have hrate : ∀ v ∈ Ioc 0 t, u.rateAt lam (M.ξ - x) (consClock e₀ E') v = u.φ 0 v Fin.elim0 := fun v hv => by
    unfold Policy.rateAt
    have h0_mem : 0 ∈ Finset.range (M.ξ - x) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 0]
    · simp only [CountingProcess.history, Option.elim_some, lastTime, zero_add]
      exact if_pos ⟨hv.1, (WithTop.coe_le_coe.mpr hv.2).trans hgt_ev1.le⟩
    · intro j _ hj0
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      cases h : CountingProcess.history (u.intensity lam) (consClock e₀ E') (k + 1) with
      | none => simp
      | some τ =>
        simp only [Option.elim_some, ite_eq_right_iff]
        intro ⟨h1, _⟩
        have hlt_v : (v : WithTop ℝ) < (lastTime (k + 1) τ : WithTop ℝ) := by
          have hev_eq : CountingProcess.eventTime (u.intensity lam) (consClock e₀ E') (k + 1) = (lastTime (k + 1) τ : WithTop ℝ) := by
            simp [CountingProcess.eventTime, h]
          exact ((WithTop.coe_le_coe.mpr hv.2).trans_lt hgt_ev1).trans_le (hev_eq ▸ eventTime_one_le u (consClock e₀ E') k)
        exact False.elim (not_lt_of_gt (WithTop.coe_lt_coe.mp hlt_v) h1)
    · intro h; exact absurd h0_mem h
  unfold profit
  rw [hev0, add_zero, intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun v hv => by rw [hrate v hv]

private lemma measurable_rateAt_v {M : Model} {lam : ℝ} (u : Policy M) (n : ℕ) (E : ℕ → ℝ) :
    Measurable (fun v : ℝ => u.rateAt lam n E v) := by
  unfold Policy.rateAt
  refine Finset.measurable_sum _ fun j _ => ?_
  rcases Option.eq_none_or_eq_some (CountingProcess.history (u.intensity lam) E j) with h | ⟨τ, h⟩
  · simp [h]
  · simp only [h, Option.elim_some]
    have hcond : MeasurableSet {v : ℝ | lastTime j τ < v ∧
        (v : WithTop ℝ) ≤ CountingProcess.eventTime (u.intensity lam) E (j + 1)} := by
      cases h2 : CountingProcess.eventTime (u.intensity lam) E (j + 1) with
      | top =>
        have heq : {v : ℝ | lastTime j τ < v ∧ (v : WithTop ℝ) ≤ ⊤} = Ioi (lastTime j τ) := by ext v; simp
        rw [heq]; exact measurableSet_Ioi
      | coe z =>
        have heq : {v : ℝ | lastTime j τ < v ∧ (v : WithTop ℝ) ≤ (z : WithTop ℝ)} = Ioc (lastTime j τ) z := by ext v; simp
        rw [heq]; exact measurableSet_Ioc
    exact Measurable.ite hcond ((u.measurable j).comp (measurable_id.prodMk measurable_const)) measurable_const

private lemma profit_consClock_lt {M : Model} {lam : ℝ} (hlam : 0 ≤ lam)
    (u : Policy M) {x : ℕ} (hx : x < M.ξ) {t : ℝ} (ht : 0 ≤ t)
    {e₀ : ℝ} (_he₀_pos : 0 < e₀) (he₀_lt : e₀ < ∫ w in (0 : ℝ)..t, lam * M.f (u.φ 0 w Fin.elim0))
    (E' : ℕ → ℝ) :
    let v₁ : ℝ := sInf {v : ℝ | 0 ≤ v ∧ e₀ ≤ ∫ w in (0 : ℝ)..v, lam * M.f (u.φ 0 w Fin.elim0)}
    profit M lam u x t (consClock e₀ E') =
      (∫ w in (0 : ℝ)..v₁, M.r (u.φ 0 w Fin.elim0)) +
      profit M lam (shiftPolicy u v₁) (x + 1) (t - v₁) E' := by
  intro v₁
  have hS_eq : {v : ℝ | lastTime 0 Fin.elim0 ≤ v ∧
      ENNReal.ofReal e₀ ≤ CountingProcess.cumIntensity (u.intensity lam) 0 Fin.elim0 v} =
      {v : ℝ | 0 ≤ v ∧ e₀ ≤ ∫ w in (0 : ℝ)..v, lam * M.f (u.φ 0 w Fin.elim0)} := by
    ext v; simp only [lastTime, mem_ofPred_eq]
    constructor
    · rintro ⟨hv, hcu⟩
      rw [cumIntensity_eq_ofReal_integral hlam u 0 Fin.elim0 (by simpa [lastTime] using hv)] at hcu
      simp only [lastTime] at hcu
      exact ⟨hv, (ENNReal.ofReal_le_ofReal_iff (intervalIntegral.integral_nonneg hv fun w _ =>
        mul_nonneg hlam (f_bounds (u.mem 0 w _)).1)).mp hcu⟩
    · rintro ⟨hv, hle⟩
      rw [cumIntensity_eq_ofReal_integral hlam u 0 Fin.elim0 (by simpa [lastTime] using hv)]
      simp only [lastTime]
      exact ⟨hv, ENNReal.ofReal_le_ofReal hle⟩
  have hv₁_ne : {v : ℝ | 0 ≤ v ∧ e₀ ≤ ∫ w in (0 : ℝ)..v, lam * M.f (u.φ 0 w Fin.elim0)}.Nonempty :=
    ⟨t, ht, he₀_lt.le⟩
  have hnext1 : CountingProcess.nextEvent (u.intensity lam) 0 Fin.elim0 e₀ = some v₁ := by
    classical
    unfold CountingProcess.nextEvent
    rw [hS_eq, if_pos hv₁_ne]
  have hv₁_bounds : 0 ≤ v₁ ∧ v₁ ≤ t :=
    ⟨le_csInf hv₁_ne fun _ h => h.1, csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht, he₀_lt.le⟩⟩
  have hhist := history_consClock_succ u e₀ v₁ E' hnext1
  have hev_time : ∀ j : ℕ, CountingProcess.eventTime (u.intensity lam) (consClock e₀ E') (j + 1) =
      (CountingProcess.eventTime ((shiftPolicy u v₁).intensity lam) E' j).map (fun w => v₁ + w) := fun j => by
    unfold CountingProcess.eventTime
    rw [hhist j]
    cases h : CountingProcess.history ((shiftPolicy u v₁).intensity lam) E' j with
    | none => simp
    | some τ => simp [lastTime_cons_add]
  have hev1_eq : CountingProcess.eventTime (u.intensity lam) (consClock e₀ E') 1 = (v₁ : WithTop ℝ) := by
    have h := hev_time 0
    simp only [CountingProcess.eventTime, CountingProcess.history, Option.elim_some, lastTime,
      WithTop.map_coe, add_zero] at h
    exact h
  -- Events count: `eventsBy (M.ξ - x) t = 1 + eventsBy (M.ξ - (x + 1)) (t - v₁)`
  have hev_eq : CountingProcess.eventsBy (u.intensity lam) (M.ξ - x) t (consClock e₀ E') =
      1 + CountingProcess.eventsBy ((shiftPolicy u v₁).intensity lam) (M.ξ - (x + 1)) (t - v₁) E' := by
    unfold CountingProcess.eventsBy
    have hrange : M.ξ - x = (M.ξ - (x + 1)) + 1 := by omega
    rw [hrange, Finset.range_eq_Ico]
    have hsplit : Finset.Ico 0 ((M.ξ - (x + 1)) + 1) =
        insert 0 ((Finset.range (M.ξ - (x + 1))).map ⟨Nat.succ, Nat.succ_injective⟩) := by
      ext j; simp only [Finset.mem_Ico, zero_le, true_and, Finset.mem_insert, Finset.mem_map,
        Finset.mem_range, Function.Embedding.coeFn_mk]
      cases j with
      | zero => simp
      | succ k => simp
    rw [hsplit, Finset.filter_insert, if_pos (by rw [hev1_eq]; exact WithTop.coe_le_coe.mpr hv₁_bounds.2),
        Finset.card_insert_of_notMem (by simp), add_comm 1]
    congr 1
    rw [Finset.filter_map, Finset.card_map]
    congr 1
    refine Finset.filter_congr fun j _ => ?_
    simp only [Function.comp_apply, Function.Embedding.coeFn_mk]
    rw [hev_time (j + 1)]
    cases h : CountingProcess.eventTime ((shiftPolicy u v₁).intensity lam) E' (j + 1) with
    | top => simp
    | coe w =>
      simp only [WithTop.map_coe, WithTop.coe_le_coe]; constructor <;> intro hle <;> linarith
  -- Rate decomposition on `Ioc 0 v₁` and `Ioc v₁ t`
  have hrate1 : ∀ v ∈ Ioc 0 v₁, u.rateAt lam (M.ξ - x) (consClock e₀ E') v = u.φ 0 v Fin.elim0 := fun v hv => by
    unfold Policy.rateAt
    have h0_mem : 0 ∈ Finset.range (M.ξ - x) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 0]
    · simp only [CountingProcess.history, Option.elim_some, lastTime, zero_add, hev1_eq, WithTop.coe_le_coe]
      exact if_pos ⟨hv.1, hv.2⟩
    · intro j _ hj0
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      cases h : CountingProcess.history (u.intensity lam) (consClock e₀ E') (k + 1) with
      | none => simp
      | some τ =>
        simp only [Option.elim_some, ite_eq_right_iff]
        intro ⟨h1, _⟩
        have hle_v : (v : WithTop ℝ) ≤ (lastTime (k + 1) τ : WithTop ℝ) := by
          have hev_k : CountingProcess.eventTime (u.intensity lam) (consClock e₀ E') (k + 1) = (lastTime (k + 1) τ : WithTop ℝ) := by
            simp [CountingProcess.eventTime, h]
          exact ((WithTop.coe_le_coe.mpr hv.2).trans (hev1_eq ▸ eventTime_one_le u (consClock e₀ E') k)).trans_eq hev_k
        exact False.elim (not_lt_of_ge (WithTop.coe_le_coe.mp hle_v) h1)
    · intro h; exact absurd h0_mem h
  have hrate2 : ∀ w ∈ Ioc 0 (t - v₁),
      u.rateAt lam (M.ξ - x) (consClock e₀ E') (v₁ + w) =
        (shiftPolicy u v₁).rateAt lam (M.ξ - (x + 1)) E' w := fun w hw => by
    unfold Policy.rateAt
    have hrange : M.ξ - x = (M.ξ - (x + 1)) + 1 := by omega
    rw [hrange, Finset.sum_range_succ']
    have h0_zero : ((CountingProcess.history (u.intensity lam) (consClock e₀ E') 0).elim 0 fun τ =>
        if lastTime 0 τ < v₁ + w ∧ ((v₁ + w : ℝ) : WithTop ℝ) ≤ CountingProcess.eventTime (u.intensity lam) (consClock e₀ E') 1 then
          u.φ 0 (v₁ + w) τ else 0) = 0 := by
      simp only [CountingProcess.history, Option.elim_some, hev1_eq, WithTop.coe_le_coe]
      rw [if_neg (fun h => by linarith [hw.1, h.2])]
    rw [h0_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hhist j, hev_time (j + 1)]
    cases h : CountingProcess.history ((shiftPolicy u v₁).intensity lam) E' j with
    | none => simp
    | some τ =>
      simp only [Option.map_some, Option.elim_some, lastTime_cons_add]
      have hiff : (v₁ + lastTime j τ < v₁ + w ∧ ((v₁ + w : ℝ) : WithTop ℝ) ≤
            (CountingProcess.eventTime ((shiftPolicy u v₁).intensity lam) E' (j + 1)).map (fun z => v₁ + z)) ↔
          (lastTime j τ < w ∧ ((w : ℝ) : WithTop ℝ) ≤ CountingProcess.eventTime ((shiftPolicy u v₁).intensity lam) E' (j + 1)) := by
        cases h2 : CountingProcess.eventTime ((shiftPolicy u v₁).intensity lam) E' (j + 1) with
        | top => simp [add_lt_add_iff_left]
        | coe z => simp [add_lt_add_iff_left]
      by_cases hc : lastTime j τ < w ∧ ((w : ℝ) : WithTop ℝ) ≤ CountingProcess.eventTime ((shiftPolicy u v₁).intensity lam) E' (j + 1)
      · rw [if_pos (hiff.mpr hc), if_pos hc]; rfl
      · rw [if_neg (fun h' => hc (hiff.mp h')), if_neg hc]
  -- Assemble `profit`
  unfold profit
  rw [hev_eq, show x + (1 + CountingProcess.eventsBy ((shiftPolicy u v₁).intensity lam) (M.ξ - (x + 1)) (t - v₁) E') =
      x + 1 + CountingProcess.eventsBy ((shiftPolicy u v₁).intensity lam) (M.ξ - (x + 1)) (t - v₁) E' by omega]
  have hr_int_full : IntervalIntegrable (fun v => M.r (u.rateAt lam (M.ξ - x) (consClock e₀ E') v)) volume 0 t := by
    have hmem_v : ∀ v, u.rateAt lam (M.ξ - x) (consClock e₀ E') v ∈ Icc 0 M.sbar := fun v => rateAt_mem_Icc u _ _ v
    have hm_v : Measurable (fun v => M.r (u.rateAt lam (M.ξ - x) (consClock e₀ E') v)) := by
      let r_ext : ℝ → ℝ := fun s => M.r (min (max s 0) M.sbar)
      have hr_cont : Continuous r_ext :=
        M.r_cont.comp_continuous ((continuous_id.max continuous_const).min continuous_const)
          fun s => ⟨le_min (le_max_right s 0) M.sbar_pos.le, min_le_right _ _⟩
      have heq : (fun v => M.r (u.rateAt lam (M.ξ - x) (consClock e₀ E') v)) =
          fun v => r_ext (u.rateAt lam (M.ξ - x) (consClock e₀ E') v) := by
        ext v; dsimp only [r_ext]; rw [max_eq_left (hmem_v v).1, min_eq_left (hmem_v v).2]
      rw [heq]; exact hr_cont.measurable.comp (measurable_rateAt_v u (M.ξ - x) (consClock e₀ E'))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) t)) := ⟨by simp [Real.volume_Ioc]⟩
    exact Integrable.of_bound hm_v.aestronglyMeasurable (max |M.r 0| |M.r M.sbar|)
      (Eventually.of_forall fun v => by
        have hb := r_bounds (hmem_v v)
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [neg_le_abs (M.r 0), le_max_left |M.r 0| |M.r M.sbar|],
               by linarith [le_abs_self (M.r M.sbar), le_max_right |M.r 0| |M.r M.sbar|]⟩)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hr_int_full.mono_set (by rw [Set.uIcc_of_le hv₁_bounds.1, Set.uIcc_of_le ht]; exact Icc_subset_Icc le_rfl hv₁_bounds.2))
    (hr_int_full.mono_set (by rw [Set.uIcc_of_le hv₁_bounds.2, Set.uIcc_of_le ht]; exact Icc_subset_Icc hv₁_bounds.1 le_rfl))).symm
  rw [hsplit]
  have hpart1 : ∫ v in (0 : ℝ)..v₁, M.r (u.rateAt lam (M.ξ - x) (consClock e₀ E') v) =
      ∫ w in (0 : ℝ)..v₁, M.r (u.φ 0 w Fin.elim0) := by
    rw [intervalIntegral.integral_of_le hv₁_bounds.1, intervalIntegral.integral_of_le hv₁_bounds.1]
    exact setIntegral_congr_fun measurableSet_Ioc fun v hv => by rw [hrate1 v hv]
  have hpart2 : ∫ v in v₁..t, M.r (u.rateAt lam (M.ξ - x) (consClock e₀ E') v) =
      ∫ w in (0 : ℝ)..(t - v₁), M.r ((shiftPolicy u v₁).rateAt lam (M.ξ - (x + 1)) E' w) := by
    have htr : ∫ w in (0 : ℝ)..(t - v₁), M.r (u.rateAt lam (M.ξ - x) (consClock e₀ E') (w + v₁)) =
        ∫ v in v₁..t, M.r (u.rateAt lam (M.ξ - x) (consClock e₀ E') v) := by
      simpa [zero_add, sub_add_cancel] using
        intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := t - v₁)
          (fun v => M.r (u.rateAt lam (M.ξ - x) (consClock e₀ E') v)) v₁
    rw [← htr, intervalIntegral.integral_of_le (by linarith [hv₁_bounds.2]),
        intervalIntegral.integral_of_le (by linarith [hv₁_bounds.2])]
    exact setIntegral_congr_fun measurableSet_Ioc fun w hw => by rw [add_comm w v₁, hrate2 w hw]
  rw [hpart1, hpart2]; ring

/-! ### 6. Stochastic HJB Verification (`value ≤ J` and Attainment by Optimal Selections) -/

private lemma hjb_verification {M : Model} {lam : ℝ} (hlam : 0 ≤ lam)
    {J : ℕ → ℝ → ℝ} (hJ : IsHJBSolution M lam J) :
    (∀ u : Policy M, ∀ x ≤ M.ξ, ∀ t, 0 ≤ t → value M lam u x t ≤ J x t) ∧
    (∀ (rate : ℕ → ℝ → ℝ)
      (hrate_mem : ∀ y ≤ M.ξ, ∀ t, 0 ≤ t → rate y t ∈ Icc 0 M.sbar)
      (hrate_m : ∀ y ≤ M.ξ, Measurable fun t => rate y (max t 0)),
      (∀ y < M.ξ, ∀ t, 0 ≤ t →
        M.r (rate y t) - lam * M.f (rate y t) * (J y t - J (y + 1) t) = ham M (lam * (J y t - J (y + 1) t))) →
      ∀ x ≤ M.ξ, ∀ t, 0 ≤ t →
        let u : Policy M :=
          { φ := fun j v _ => if x + j ≤ M.ξ then rate (x + j) (max (t - v) 0) else 0
            measurable := fun j => by
              by_cases h : x + j ≤ M.ξ
              · simp only [h, ↓reduceIte]; exact (hrate_m _ h).comp (measurable_const.sub measurable_fst)
              · simp only [h, ↓reduceIte]; exact measurable_const
            mem := fun j v _ => by
              by_cases h : x + j ≤ M.ξ
              · simp only [h, ↓reduceIte]; exact hrate_mem _ h _ (le_max_right _ _)
              · simp only [h, ↓reduceIte]; exact ⟨le_rfl, M.sbar_pos.le⟩ }
        value M lam u x t = J x t) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure clockLaw := by unfold clockLaw; infer_instance
  -- Helper: derivative of `J y` for `y ≤ M.ξ`
  have hJ_der : ∀ y ≤ M.ξ, ∃ dJ : ℝ → ℝ, ContinuousOn dJ (Ici 0) ∧
      (∀ τ, 0 ≤ τ → HasDerivWithinAt (J y) (dJ τ) (Ici 0) τ) ∧
      (∀ hy : y < M.ξ, ∀ τ, 0 ≤ τ → dJ τ = ham M (lam * (J y τ - J (y + 1) τ))) := by
    intro y hy
    by_cases hlt : y < M.ξ
    · refine ⟨fun τ => ham M (lam * (J y τ - J (y + 1) τ)), ?_, ?_, fun _ _ _ => rfl⟩
      · have hcont_y : ContinuousOn (J y) (Ici 0) := fun τ hτ =>
          (hJ.2.1 y hlt τ hτ).choose_spec.2.continuousWithinAt
        have hcont_y1 : ContinuousOn (J (y + 1)) (Ici 0) := fun τ hτ => by
          by_cases h1 : y + 1 < M.ξ
          · exact (hJ.2.1 (y + 1) h1 τ hτ).choose_spec.2.continuousWithinAt
          · have heq : y + 1 = M.ξ := by omega
            rw [heq]; exact (hJ.2.2 τ hτ).continuousWithinAt
        exact (continuous_ham M).comp_continuousOn (continuousOn_const.mul (hcont_y.sub hcont_y1))
      · intro τ hτ
        obtain ⟨v, hv_gr, hv_der⟩ := hJ.2.1 y hlt τ hτ
        have hv_eq : v = ham M (lam * (J y τ - J (y + 1) τ)) := hv_gr.unique (isGreatest_ham M lam _)
        change HasDerivWithinAt (J y) (ham M (lam * (J y τ - J (y + 1) τ))) (Ici 0) τ
        rwa [← hv_eq]
    · have heq : y = M.ξ := by omega
      subst heq
      exact ⟨fun _ => M.r 0, continuousOn_const, fun τ hτ => hJ.2.2 τ hτ, fun h => False.elim (lt_irrefl _ h)⟩
  -- Key 1-step HJB integral identity for any `x < M.ξ`, `t ≥ 0`, and `φ₀ : ℝ → ℝ`
  have h1step : ∀ (x : ℕ), x < M.ξ → ∀ (t : ℝ), 0 ≤ t → ∀ (φ₀ : ℝ → ℝ),
      Measurable φ₀ → (∀ w, φ₀ w ∈ Icc 0 M.sbar) →
      let a : ℝ → ℝ := fun w => lam * M.f (φ₀ w)
      let Λ : ℝ → ℝ := fun v => ∫ w in (0 : ℝ)..v, a w
      let τ₁ : ℝ → ℝ := fun e => sInf {v : ℝ | 0 ≤ v ∧ e ≤ Λ v}
      (∫ e in Ioo (0 : ℝ) (Λ t), ((∫ w in (0 : ℝ)..(τ₁ e), M.r (φ₀ w)) + J (x + 1) (t - τ₁ e)) * Real.exp (-e)) +
      ((∫ w in (0 : ℝ)..t, M.r (φ₀ w)) - M.cm x) * Real.exp (-Λ t) =
      J x t + ∫ v in (0 : ℝ)..t, (M.r (φ₀ v) - a v * (J x (t - v) - J (x + 1) (t - v)) -
        ham M (lam * (J x (t - v) - J (x + 1) (t - v)))) * Real.exp (-Λ v) := by
    intro x hx t ht φ₀ hφ₀_m hφ₀_mem a Λ τ₁
    have ha_m : Measurable a := by
      let f_ext : ℝ → ℝ := fun s => M.f (min (max s 0) M.sbar)
      have hf_cont : Continuous f_ext :=
        M.f_cont.comp_continuous ((continuous_id.max continuous_const).min continuous_const)
          fun s => ⟨le_min (le_max_right s 0) M.sbar_pos.le, min_le_right _ _⟩
      have heq : a = fun w => lam * f_ext (φ₀ w) := by
        ext w; dsimp only [a, f_ext]; rw [max_eq_left (hφ₀_mem w).1, min_eq_left (hφ₀_mem w).2]
      rw [heq]; exact measurable_const.mul (hf_cont.measurable.comp hφ₀_m)
    have ha_bnd : ∀ w, 0 ≤ a w ∧ a w ≤ lam * M.f M.sbar := fun w =>
      ⟨mul_nonneg hlam (f_bounds (hφ₀_mem w)).1, mul_le_mul_of_nonneg_left (f_bounds (hφ₀_mem w)).2 hlam⟩
    have hr_m : Measurable (fun w => M.r (φ₀ w)) := by
      let r_ext : ℝ → ℝ := fun s => M.r (min (max s 0) M.sbar)
      have hr_cont : Continuous r_ext :=
        M.r_cont.comp_continuous ((continuous_id.max continuous_const).min continuous_const)
          fun s => ⟨le_min (le_max_right s 0) M.sbar_pos.le, min_le_right _ _⟩
      have heq : (fun w => M.r (φ₀ w)) = fun w => r_ext (φ₀ w) := by
        ext w; dsimp only [r_ext]; rw [max_eq_left (hφ₀_mem w).1, min_eq_left (hφ₀_mem w).2]
      rw [heq]; exact hr_cont.measurable.comp hφ₀_m
    have hr_bnd : ∀ w, |M.r (φ₀ w)| ≤ max |M.r 0| |M.r M.sbar| := fun w => by
      have hb := r_bounds (hφ₀_mem w); rw [abs_le]
      exact ⟨by linarith [neg_le_abs (M.r 0), le_max_left |M.r 0| |M.r M.sbar|],
             by linarith [le_abs_self (M.r M.sbar), le_max_right |M.r 0| |M.r M.sbar|]⟩
    obtain ⟨dJx, hdJx_cont, hdJx_der, hdJx_eq⟩ := hJ_der x hx.le
    obtain ⟨dJx1, hdJx1_cont, hdJx1_der, _⟩ := hJ_der (x + 1) hx
    have hJx_cont : ContinuousOn (J x) (Ici 0) := fun s hs => (hdJx_der s hs).continuousWithinAt
    have hJx1_cont : ContinuousOn (J (x + 1)) (Ici 0) := fun s hs => (hdJx1_der s hs).continuousWithinAt
    have hJx_rev_cont : ContinuousOn (fun v => J x (t - v)) (Icc 0 t) :=
      hJx_cont.comp (continuousOn_const.sub continuousOn_id) fun v hv => show 0 ≤ t - v by linarith [hv.2]
    have hJx1_rev_cont : ContinuousOn (fun v => J (x + 1) (t - v)) (Icc 0 t) :=
      hJx1_cont.comp (continuousOn_const.sub continuousOn_id) fun v hv => show 0 ≤ t - v by linarith [hv.2]
    have hdJx_rev_cont : ContinuousOn (fun v => -dJx (t - v)) (Icc 0 t) :=
      (hdJx_cont.comp (continuousOn_const.sub continuousOn_id) fun v hv => show 0 ≤ t - v by linarith [hv.2]).neg
    have hdJx1_rev_cont : ContinuousOn (fun v => -dJx1 (t - v)) (Icc 0 t) :=
      (hdJx1_cont.comp (continuousOn_const.sub continuousOn_id) fun v hv => show 0 ≤ t - v by linarith [hv.2]).neg
    have hJx_rev_der : ∀ v ∈ Ioo 0 t, HasDerivAt (fun s => J x (t - s)) (-dJx (t - v)) v := fun v hv => by
      have h1 : HasDerivAt (J x) (dJx (t - v)) (t - v) :=
        (hdJx_der (t - v) (by linarith [hv.2])).hasDerivAt (Ici_mem_nhds (by linarith [hv.2]))
      have h2 : HasDerivAt (fun s : ℝ => t - s) (-1) v := by simpa using (hasDerivAt_id v).const_sub t
      have hc : HasDerivAt (fun s => J x (t - s)) (dJx (t - v) * (-1)) v := h1.comp v h2
      exact hc.congr_deriv (by ring)
    have hJx1_rev_der : ∀ v ∈ Ioo 0 t, HasDerivAt (fun s => J (x + 1) (t - s)) (-dJx1 (t - v)) v := fun v hv => by
      have h1 : HasDerivAt (J (x + 1)) (dJx1 (t - v)) (t - v) :=
        (hdJx1_der (t - v) (by linarith [hv.2])).hasDerivAt (Ici_mem_nhds (by linarith [hv.2]))
      have h2 : HasDerivAt (fun s : ℝ => t - s) (-1) v := by simpa using (hasDerivAt_id v).const_sub t
      have hc : HasDerivAt (fun s => J (x + 1) (t - s)) (dJx1 (t - v) * (-1)) v := h1.comp v h2
      exact hc.congr_deriv (by ring)
    -- Apply `ibp_exp_neg_Lambda` to both `J x (t - v)` and `J (x + 1) (t - v)`
    have hibp_x := ibp_exp_neg_Lambda ht ha_m ha_bnd hJx_rev_cont hJx_rev_der hdJx_rev_cont
    have hibp_x1 := ibp_exp_neg_Lambda ht ha_m ha_bnd hJx1_rev_cont hJx1_rev_der hdJx1_rev_cont
    simp only [sub_zero, sub_self, hJ.1 x hx.le] at hibp_x
    simp only [sub_zero, sub_self] at hibp_x1
    -- Clamp `-dJx1 (t - v)` for `fubini_tau1`
    let clamp : ℝ → ℝ := fun v => min (max v 0) t
    let d1_ext : ℝ → ℝ := fun v => -dJx1 (t - clamp v)
    have hd1_cont : Continuous d1_ext :=
      hdJx1_rev_cont.comp_continuous ((continuous_id.max continuous_const).min continuous_const)
        fun v => ⟨le_min (le_max_right v 0) ht, min_le_right _ _⟩
    obtain ⟨Md1, hMd1⟩ := (isCompact_Icc.image_of_continuousOn hdJx1_rev_cont.abs).isBounded.subset_closedBall 0
    have hd1_bnd : ∀ v, |d1_ext v| ≤ max Md1 0 := fun v => by
      have h1 := hMd1 ⟨clamp v, ⟨le_min (le_max_right v 0) ht, min_le_right _ _⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_abs] at h1
      exact h1.trans (le_max_left _ _)
    have hfub_r := fubini_tau1 ht ha_m ha_bnd hr_m hr_bnd
    have hfub_d1 := fubini_tau1 ht ha_m ha_bnd hd1_cont.measurable hd1_bnd
    have hΛ_nn : 0 ≤ Λ t := intervalIntegral.integral_nonneg ht fun w _ => (ha_bnd w).1
    have hftc_exp : ∫ e in Ioo (0 : ℝ) (Λ t), Real.exp (-e) = 1 - Real.exp (-Λ t) := by
      have h1 : ∫ e in Ioo (0 : ℝ) (Λ t), Real.exp (-e) = ∫ e in (0 : ℝ)..(Λ t), Real.exp (-e) := by
        rw [intervalIntegral.integral_of_le hΛ_nn, integral_Ioc_eq_integral_Ioo]
      rw [h1, integral_exp_neg_Icc, neg_zero, Real.exp_zero]
    -- Express `J (x + 1) (t - τ₁ e) = J (x + 1) t + ∫ v in 0..τ₁ e, d1_ext v` for `e ∈ Ioo 0 (Λ t)`
    have hτ_in : ∀ e ∈ Ioo (0 : ℝ) (Λ t), 0 ≤ τ₁ e ∧ τ₁ e ≤ t := fun e he => by
      have hne : {v : ℝ | 0 ≤ v ∧ e ≤ Λ v}.Nonempty := ⟨t, ht, he.2.le⟩
      exact ⟨le_csInf hne fun _ h => h.1, csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht, he.2.le⟩⟩
    have hJ1_eq : ∀ e ∈ Ioo (0 : ℝ) (Λ t),
        ((∫ w in (0 : ℝ)..(τ₁ e), M.r (φ₀ w)) + J (x + 1) (t - τ₁ e)) * Real.exp (-e) =
        (∫ w in (0 : ℝ)..(τ₁ e), M.r (φ₀ w)) * Real.exp (-e) +
        J (x + 1) t * Real.exp (-e) +
        (∫ v in (0 : ℝ)..(τ₁ e), d1_ext v) * Real.exp (-e) := fun e he => by
      obtain ⟨hτ0, hτt⟩ := hτ_in e he
      have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ0
        (hJx1_rev_cont.mono (Icc_subset_Icc le_rfl hτt))
        (fun w hw => hJx1_rev_der w ⟨hw.1, hw.2.trans_le hτt⟩)
        ((hdJx1_rev_cont.mono (Icc_subset_Icc le_rfl hτt)).intervalIntegrable_of_Icc hτ0)
      have hcongr : ∫ v in (0 : ℝ)..(τ₁ e), d1_ext v = ∫ v in (0 : ℝ)..(τ₁ e), -dJx1 (t - v) := by
        rw [intervalIntegral.integral_of_le hτ0, intervalIntegral.integral_of_le hτ0]
        exact setIntegral_congr_fun measurableSet_Ioc fun v hv => by
          dsimp only [d1_ext, clamp]; rw [max_eq_left hv.1.le, min_eq_left (hv.2.trans hτt)]
      rw [hcongr, hftc1, sub_zero]; ring
    -- Integrability of the three pieces on `Ioo 0 (Λ t)`
    have hτ_m : Measurable (fun e => τ₁ (min (max e 0) (Λ t))) := by
      have hmono_all : Monotone (fun e => τ₁ (min (max e 0) (Λ t))) := fun e₁ e₂ h12 => by
        by_cases h0 : Λ t = 0
        · simp [h0]
        · have hne : ∀ c ∈ Icc 0 (Λ t), {v : ℝ | 0 ≤ v ∧ c ≤ Λ v}.Nonempty := fun c hc => ⟨t, ht, hc.2⟩
          exact csInf_le_csInf ⟨0, fun _ h => h.1⟩ (hne _ ⟨le_min (le_max_right _ _) hΛ_nn, min_le_right _ _⟩)
            fun v ⟨hv, hv2⟩ => ⟨hv, (min_le_min (max_le_max h12 le_rfl) le_rfl).trans hv2⟩
      exact hmono_all.measurable
    let μe := volume.restrict (Ioo (0 : ℝ) (Λ t))
    have : IsFiniteMeasure μe := ⟨by simp [μe, Real.volume_Ioo]⟩
    have hexp_neg_c : Continuous (fun e : ℝ => Real.exp (-e)) := Real.continuous_exp.comp continuous_id.neg
    have hint_r_tau : Integrable (fun e => (∫ w in (0 : ℝ)..(τ₁ e), M.r (φ₀ w)) * Real.exp (-e)) μe := by
      have hcont_int : Continuous (fun u => ∫ w in (0 : ℝ)..u, M.r (φ₀ w)) :=
        intervalIntegral.continuous_primitive (fun p q =>
          IntervalIntegrable.mono_fun' (g := fun _ => max |M.r 0| |M.r M.sbar|) intervalIntegrable_const
            hr_m.aestronglyMeasurable (Eventually.of_forall fun w => by dsimp only; rw [Real.norm_eq_abs]; exact hr_bnd w)) 0
      have haesm : AEStronglyMeasurable (fun e => (∫ w in (0 : ℝ)..(τ₁ e), M.r (φ₀ w)) * Real.exp (-e)) μe := by
        refine ((hcont_int.measurable.comp hτ_m).mul hexp_neg_c.measurable).aestronglyMeasurable.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with e he
        simp only [Pi.mul_apply, Function.comp_apply, max_eq_left he.1.le, min_eq_left he.2.le]
      refine Integrable.of_bound haesm (t * max |M.r 0| |M.r M.sbar|) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with e he
      obtain ⟨hτ0, hτt⟩ := hτ_in e he
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      have h1 : |∫ w in (0 : ℝ)..(τ₁ e), M.r (φ₀ w)| ≤ t * max |M.r 0| |M.r M.sbar| := by
        have ha := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun w => M.r (φ₀ w)) hτ0
        have hm := intervalIntegral.integral_mono_on hτ0
          (IntervalIntegrable.mono_fun' (g := fun _ => max |M.r 0| |M.r M.sbar|) (intervalIntegrable_const (μ := volume))
            hr_m.abs.aestronglyMeasurable (Eventually.of_forall fun w => by dsimp only; rw [Real.norm_eq_abs, abs_abs]; exact hr_bnd w))
          intervalIntegrable_const fun w _ => hr_bnd w
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
        have h2 : τ₁ e * max |M.r 0| |M.r M.sbar| ≤ t * max |M.r 0| |M.r M.sbar| :=
          mul_le_mul_of_nonneg_right hτt (le_trans (abs_nonneg _) (le_max_left _ _))
        have ha' : |∫ w in (0 : ℝ)..(τ₁ e), M.r (φ₀ w)| ≤ ∫ w in (0 : ℝ)..(τ₁ e), |M.r (φ₀ w)| := by
          simpa [Real.norm_eq_abs] using ha
        exact (ha'.trans hm).trans h2
      have hexp1 : Real.exp (-e) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [he.1])
      exact (mul_le_mul_of_nonneg_left hexp1 (abs_nonneg _)).trans (by simpa using h1)
    have hint_d1_tau : Integrable (fun e => (∫ v in (0 : ℝ)..(τ₁ e), d1_ext v) * Real.exp (-e)) μe := by
      have hcont_int : Continuous (fun u => ∫ v in (0 : ℝ)..u, d1_ext v) :=
        intervalIntegral.continuous_primitive (fun p q => hd1_cont.intervalIntegrable p q) 0
      have haesm : AEStronglyMeasurable (fun e => (∫ v in (0 : ℝ)..(τ₁ e), d1_ext v) * Real.exp (-e)) μe := by
        refine ((hcont_int.measurable.comp hτ_m).mul hexp_neg_c.measurable).aestronglyMeasurable.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with e he
        simp only [Pi.mul_apply, Function.comp_apply, max_eq_left he.1.le, min_eq_left he.2.le]
      refine Integrable.of_bound haesm (t * max Md1 0) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with e he
      obtain ⟨hτ0, hτt⟩ := hτ_in e he
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      have h1 : |∫ v in (0 : ℝ)..(τ₁ e), d1_ext v| ≤ t * max Md1 0 := by
        have ha := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := d1_ext) hτ0
        have hm := intervalIntegral.integral_mono_on hτ0 (hd1_cont.abs.intervalIntegrable 0 (τ₁ e))
          (intervalIntegrable_const (μ := volume)) fun v _ => hd1_bnd v
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
        have ha' : |∫ v in (0 : ℝ)..(τ₁ e), d1_ext v| ≤ ∫ v in (0 : ℝ)..(τ₁ e), |d1_ext v| := by
          simpa [Real.norm_eq_abs] using ha
        exact (ha'.trans hm).trans (mul_le_mul_of_nonneg_right hτt (le_max_right _ _))
      have hexp1 : Real.exp (-e) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [he.1])
      exact (mul_le_mul_of_nonneg_left hexp1 (abs_nonneg _)).trans (by simpa using h1)
    have hint_const_exp : Integrable (fun e => J (x + 1) t * Real.exp (-e)) μe :=
      (continuous_const.mul hexp_neg_c).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hsplit_3 : ∫ e in Ioo (0 : ℝ) (Λ t),
        ((∫ w in (0 : ℝ)..(τ₁ e), M.r (φ₀ w)) * Real.exp (-e) + J (x + 1) t * Real.exp (-e) +
          (∫ v in (0 : ℝ)..(τ₁ e), d1_ext v) * Real.exp (-e)) =
        (∫ e in Ioo (0 : ℝ) (Λ t), (∫ w in (0 : ℝ)..(τ₁ e), M.r (φ₀ w)) * Real.exp (-e)) +
        J (x + 1) t * (1 - Real.exp (-Λ t)) +
        (∫ e in Ioo (0 : ℝ) (Λ t), (∫ v in (0 : ℝ)..(τ₁ e), d1_ext v) * Real.exp (-e)) := by
      have h1 := integral_add (μ := μe) (hint_r_tau.add hint_const_exp) hint_d1_tau
      have h2 := integral_add (μ := μe) hint_r_tau hint_const_exp
      simp only [Pi.add_apply] at h1
      change ∫ e, ((∫ w in (0 : ℝ)..(τ₁ e), M.r (φ₀ w)) * Real.exp (-e) + J (x + 1) t * Real.exp (-e) +
          (∫ v in (0 : ℝ)..(τ₁ e), d1_ext v) * Real.exp (-e)) ∂μe = _
      rw [h1, h2, integral_const_mul, hftc_exp]
    rw [setIntegral_congr_fun measurableSet_Ioo hJ1_eq, hsplit_3, hfub_r, hfub_d1]
    have ha_int : ∀ p q, IntervalIntegrable a volume p q := fun p q =>
      IntervalIntegrable.mono_fun' (g := fun _ => lam * M.f M.sbar) intervalIntegrable_const
        ha_m.aestronglyMeasurable (Eventually.of_forall fun v => by
          dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (ha_bnd v).1]; exact (ha_bnd v).2)
    have hΛ_cont : Continuous Λ := intervalIntegral.continuous_primitive ha_int 0
    have hexp_Λ_c : Continuous (fun v => Real.exp (-Λ v)) := Real.continuous_exp.comp hΛ_cont.neg
    have hint_r0 : IntervalIntegrable (fun v => M.r (φ₀ v)) volume 0 t :=
      IntervalIntegrable.mono_fun' (g := fun _ => max |M.r 0| |M.r M.sbar|) intervalIntegrable_const
        hr_m.aestronglyMeasurable (Eventually.of_forall fun v => by dsimp only; rw [Real.norm_eq_abs]; exact hr_bnd v)
    have hint_rexp : IntervalIntegrable (fun v => M.r (φ₀ v) * Real.exp (-Λ v)) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
      have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) t)) := ⟨by simp [Real.volume_Ioc]⟩
      refine Integrable.of_bound (hr_m.mul hexp_Λ_c.measurable).aestronglyMeasurable
        (max |M.r 0| |M.r M.sbar|) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      have hΛv : 0 ≤ Λ v := intervalIntegral.integral_nonneg hv.1.le fun w _ => (ha_bnd w).1
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) (abs_nonneg _)).trans
        (by simpa using hr_bnd v)
    have hsimp_r : (∫ v in (0 : ℝ)..t, M.r (φ₀ v) * (Real.exp (-Λ v) - Real.exp (-Λ t))) +
        (∫ w in (0 : ℝ)..t, M.r (φ₀ w)) * Real.exp (-Λ t) =
        ∫ v in (0 : ℝ)..t, M.r (φ₀ v) * Real.exp (-Λ v) := by
      have hrew : (fun v => M.r (φ₀ v) * (Real.exp (-Λ v) - Real.exp (-Λ t))) =
          fun v => M.r (φ₀ v) * Real.exp (-Λ v) - M.r (φ₀ v) * Real.exp (-Λ t) := by ext v; ring
      rw [hrew, intervalIntegral.integral_sub hint_rexp (hint_r0.mul_const _), intervalIntegral.integral_mul_const]; ring
    have hsimp_d1 : ∫ v in (0 : ℝ)..t, d1_ext v * (Real.exp (-Λ v) - Real.exp (-Λ t)) =
        (∫ v in (0 : ℝ)..t, -dJx1 (t - v) * Real.exp (-Λ v)) -
        (J (x + 1) 0 - J (x + 1) t) * Real.exp (-Λ t) := by
      have hrew : (fun v => d1_ext v * (Real.exp (-Λ v) - Real.exp (-Λ t))) =
          fun v => d1_ext v * Real.exp (-Λ v) - d1_ext v * Real.exp (-Λ t) := by ext v; ring
      have h_int1 : IntervalIntegrable (fun v => d1_ext v * Real.exp (-Λ v)) volume 0 t :=
        (hd1_cont.mul hexp_Λ_c).intervalIntegrable 0 t
      have h_int2 : IntervalIntegrable (fun v => d1_ext v * Real.exp (-Λ t)) volume 0 t :=
        (hd1_cont.mul continuous_const).intervalIntegrable 0 t
      rw [hrew, intervalIntegral.integral_sub h_int1 h_int2, intervalIntegral.integral_mul_const]
      have h1 : ∫ v in (0 : ℝ)..t, d1_ext v * Real.exp (-Λ v) =
          ∫ v in (0 : ℝ)..t, -dJx1 (t - v) * Real.exp (-Λ v) := by
        rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
        exact setIntegral_congr_fun measurableSet_Ioc fun v hv => by
          dsimp only [d1_ext, clamp]; rw [max_eq_left hv.1.le, min_eq_left hv.2]
      have h2 : ∫ v in (0 : ℝ)..t, d1_ext v = J (x + 1) 0 - J (x + 1) t := by
        have hc : ∫ v in (0 : ℝ)..t, d1_ext v = ∫ v in (0 : ℝ)..t, -dJx1 (t - v) := by
          rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
          exact setIntegral_congr_fun measurableSet_Ioc fun v hv => by
            dsimp only [d1_ext, clamp]; rw [max_eq_left hv.1.le, min_eq_left hv.2]
        rw [hc]
        simpa [sub_zero, sub_self] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
          hJx1_rev_cont hJx1_rev_der (hdJx1_rev_cont.intervalIntegrable_of_Icc ht)
      rw [h1, h2]
    have hcomb : (∫ v in (0 : ℝ)..t, M.r (φ₀ v) * Real.exp (-Λ v)) +
        (∫ v in (0 : ℝ)..t, a v * J (x + 1) (t - v) * Real.exp (-Λ v)) -
        (∫ v in (0 : ℝ)..t, a v * J x (t - v) * Real.exp (-Λ v)) +
        (∫ v in (0 : ℝ)..t, -dJx (t - v) * Real.exp (-Λ v)) =
        ∫ v in (0 : ℝ)..t, (M.r (φ₀ v) - a v * (J x (t - v) - J (x + 1) (t - v)) -
          ham M (lam * (J x (t - v) - J (x + 1) (t - v)))) * Real.exp (-Λ v) := by
      have hint_aJx : IntervalIntegrable (fun v => a v * J x (t - v) * Real.exp (-Λ v)) volume 0 t := by
        let k_ext : ℝ → ℝ := fun v => J x (t - clamp v)
        have hk_c : Continuous k_ext :=
          hJx_rev_cont.comp_continuous ((continuous_id.max continuous_const).min continuous_const)
            fun v => ⟨le_min (le_max_right v 0) ht, min_le_right _ _⟩
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
        have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) t)) := ⟨by simp [Real.volume_Ioc]⟩
        obtain ⟨Mk, hMk⟩ := (isCompact_Icc.image_of_continuousOn hJx_rev_cont.abs).isBounded.subset_closedBall 0
        have hint_ext : Integrable (fun v => a v * k_ext v * Real.exp (-Λ v)) (volume.restrict (Ioc (0 : ℝ) t)) :=
          Integrable.of_bound ((ha_m.mul hk_c.measurable).mul hexp_Λ_c.measurable).aestronglyMeasurable
            (lam * M.f M.sbar * max Mk 0) (by
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (ha_bnd v).1, abs_of_nonneg (Real.exp_pos _).le]
              have hkv : |k_ext v| ≤ max Mk 0 := by
                have h1 := hMk ⟨clamp v, ⟨le_min (le_max_right v 0) ht, min_le_right _ _⟩, rfl⟩
                rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_abs] at h1
                exact h1.trans (le_max_left _ _)
              have hΛv : 0 ≤ Λ v := intervalIntegral.integral_nonneg hv.1.le fun w _ => (ha_bnd w).1
              have hexp1 : Real.exp (-Λ v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
              calc a v * |k_ext v| * Real.exp (-Λ v) ≤ a v * |k_ext v| * 1 :=
                    mul_le_mul_of_nonneg_left hexp1 (mul_nonneg (ha_bnd v).1 (abs_nonneg _))
                _ ≤ lam * M.f M.sbar * max Mk 0 := by
                    rw [mul_one]; exact mul_le_mul (ha_bnd v).2 hkv (abs_nonneg _)
                      (mul_nonneg hlam (f_bounds ⟨M.sbar_pos.le, le_rfl⟩).1))
        refine hint_ext.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
        dsimp only [k_ext, clamp]; rw [max_eq_left hv.1.le, min_eq_left hv.2]
      have hint_aJx1 : IntervalIntegrable (fun v => a v * J (x + 1) (t - v) * Real.exp (-Λ v)) volume 0 t := by
        let k_ext : ℝ → ℝ := fun v => J (x + 1) (t - clamp v)
        have hk_c : Continuous k_ext :=
          hJx1_rev_cont.comp_continuous ((continuous_id.max continuous_const).min continuous_const)
            fun v => ⟨le_min (le_max_right v 0) ht, min_le_right _ _⟩
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
        have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) t)) := ⟨by simp [Real.volume_Ioc]⟩
        obtain ⟨Mk, hMk⟩ := (isCompact_Icc.image_of_continuousOn hJx1_rev_cont.abs).isBounded.subset_closedBall 0
        have hint_ext : Integrable (fun v => a v * k_ext v * Real.exp (-Λ v)) (volume.restrict (Ioc (0 : ℝ) t)) :=
          Integrable.of_bound ((ha_m.mul hk_c.measurable).mul hexp_Λ_c.measurable).aestronglyMeasurable
            (lam * M.f M.sbar * max Mk 0) (by
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (ha_bnd v).1, abs_of_nonneg (Real.exp_pos _).le]
              have hkv : |k_ext v| ≤ max Mk 0 := by
                have h1 := hMk ⟨clamp v, ⟨le_min (le_max_right v 0) ht, min_le_right _ _⟩, rfl⟩
                rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_abs] at h1
                exact h1.trans (le_max_left _ _)
              have hΛv : 0 ≤ Λ v := intervalIntegral.integral_nonneg hv.1.le fun w _ => (ha_bnd w).1
              have hexp1 : Real.exp (-Λ v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
              calc a v * |k_ext v| * Real.exp (-Λ v) ≤ a v * |k_ext v| * 1 :=
                    mul_le_mul_of_nonneg_left hexp1 (mul_nonneg (ha_bnd v).1 (abs_nonneg _))
                _ ≤ lam * M.f M.sbar * max Mk 0 := by
                    rw [mul_one]; exact mul_le_mul (ha_bnd v).2 hkv (abs_nonneg _)
                      (mul_nonneg hlam (f_bounds ⟨M.sbar_pos.le, le_rfl⟩).1))
        refine hint_ext.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
        dsimp only [k_ext, clamp]; rw [max_eq_left hv.1.le, min_eq_left hv.2]
      have hint_dJx : IntervalIntegrable (fun v => -dJx (t - v) * Real.exp (-Λ v)) volume 0 t :=
        (hdJx_rev_cont.mul hexp_Λ_c.continuousOn).intervalIntegrable_of_Icc ht
      rw [← intervalIntegral.integral_add hint_rexp hint_aJx1,
          ← intervalIntegral.integral_sub (hint_rexp.add hint_aJx1) hint_aJx,
          ← intervalIntegral.integral_add ((hint_rexp.add hint_aJx1).sub hint_aJx) hint_dJx,
          intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
      refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
      rw [hdJx_eq hx (t - v) (by linarith [hv.2])]; ring
    rw [hsimp_d1]
    have hfinal : (∫ v in (0 : ℝ)..t, M.r (φ₀ v) * (Real.exp (-Λ v) - Real.exp (-Λ t))) +
        J (x + 1) t * (1 - Real.exp (-Λ t)) +
        ((∫ v in (0 : ℝ)..t, -dJx1 (t - v) * Real.exp (-Λ v)) - (J (x + 1) 0 - J (x + 1) t) * Real.exp (-Λ t)) +
        ((∫ w in (0 : ℝ)..t, M.r (φ₀ w)) - M.cm x) * Real.exp (-Λ t) =
        J x t + ((∫ v in (0 : ℝ)..t, M.r (φ₀ v) * Real.exp (-Λ v)) +
        (∫ v in (0 : ℝ)..t, a v * J (x + 1) (t - v) * Real.exp (-Λ v)) -
        (∫ v in (0 : ℝ)..t, a v * J x (t - v) * Real.exp (-Λ v)) +
        (∫ v in (0 : ℝ)..t, -dJx (t - v) * Real.exp (-Λ v))) := by
      linarith [hsimp_r, hibp_x, hibp_x1]
    rw [hfinal, hcomb]
  -- Induction on `n = M.ξ - x` proving BOTH `value ≤ J` and attainment!
  have hmain : ∀ n : ℕ, ∀ x ≤ M.ξ, M.ξ - x = n →
      (∀ u : Policy M, ∀ t, 0 ≤ t → value M lam u x t ≤ J x t) ∧
      (∀ (rate : ℕ → ℝ → ℝ)
        (hrate_mem : ∀ y ≤ M.ξ, ∀ t, 0 ≤ t → rate y t ∈ Icc 0 M.sbar)
        (hrate_m : ∀ y ≤ M.ξ, Measurable fun t => rate y (max t 0)),
        (∀ y < M.ξ, ∀ t, 0 ≤ t →
          M.r (rate y t) - lam * M.f (rate y t) * (J y t - J (y + 1) t) = ham M (lam * (J y t - J (y + 1) t))) →
        ∀ t, 0 ≤ t →
          let u : Policy M :=
            { φ := fun j v _ => if x + j ≤ M.ξ then rate (x + j) (max (t - v) 0) else 0
              measurable := fun j => by
                by_cases h : x + j ≤ M.ξ
                · simp only [h, ↓reduceIte]; exact (hrate_m _ h).comp (measurable_const.sub measurable_fst)
                · simp only [h, ↓reduceIte]; exact measurable_const
              mem := fun j v _ => by
                by_cases h : x + j ≤ M.ξ
                · simp only [h, ↓reduceIte]; exact hrate_mem _ h _ (le_max_right _ _)
                · simp only [h, ↓reduceIte]; exact ⟨le_rfl, M.sbar_pos.le⟩ }
          value M lam u x t = J x t) := by
    intro n; induction n with
    | zero =>
      intro x hx hnx
      have hxξ : x = M.ξ := by omega
      subst hxξ
      have hJξ : ∀ t, 0 ≤ t → J M.ξ t = M.r 0 * t - M.cm M.ξ := fun t ht => by
        have hder : ∀ τ, 0 ≤ τ → HasDerivWithinAt (fun s => J M.ξ s - (M.r 0 * s - M.cm M.ξ)) 0 (Ici 0) τ := fun τ hτ => by
          have hlin : HasDerivWithinAt (fun s : ℝ => M.r 0 * s - M.cm M.ξ) (M.r 0) (Ici 0) τ := by
            simpa using (((hasDerivAt_id τ).const_mul (M.r 0)).sub_const (M.cm M.ξ)).hasDerivWithinAt
          have h1 := (hJ.2.2 τ hτ).sub hlin
          rw [sub_self] at h1; exact h1
        have hcont : ContinuousOn (fun s => J M.ξ s - (M.r 0 * s - M.cm M.ξ)) (Ici 0) :=
          fun τ hτ => (hder τ hτ).continuousWithinAt
        have hle := antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun _ => 0) (convex_Ici 0) hcont
          (fun τ hτ => (hder τ (interior_subset hτ)).mono interior_subset) (fun _ _ => le_rfl)
          (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
        have hge := monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun _ => 0) (convex_Ici 0) hcont
          (fun τ hτ => (hder τ (interior_subset hτ)).mono interior_subset) (fun _ _ => le_rfl)
          (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
        have h0 : J M.ξ 0 - (M.r 0 * 0 - M.cm M.ξ) = 0 := by rw [hJ.1 M.ξ le_rfl]; ring
        linarith
      have hval_eq : ∀ u : Policy M, ∀ t, 0 ≤ t → value M lam u M.ξ t = J M.ξ t := fun u t ht => by
        unfold value profit
        have heq : ∀ E, (∫ v in (0 : ℝ)..t, M.r (u.rateAt lam (M.ξ - M.ξ) E v)) -
            M.cm (M.ξ + CountingProcess.eventsBy (u.intensity lam) (M.ξ - M.ξ) t E) =
            M.r 0 * t - M.cm M.ξ := fun E => by
          simp only [Nat.sub_self, Policy.rateAt, CountingProcess.eventsBy, Finset.range_zero,
            Finset.sum_empty, Finset.filter_empty, Finset.card_empty, add_zero,
            intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t]
        simp_rw [heq]
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul, hJξ t ht]
      exact ⟨fun u t ht => (hval_eq u t ht).le, fun _ _ _ _ t ht => hval_eq _ t ht⟩
    | succ m ih =>
      intro x hx hnx
      have hxlt : x < M.ξ := by omega
      obtain ⟨ih_le, ih_eq⟩ := ih (x + 1) hxlt (by omega)
      -- Common helper: Fubini decomposition of `value M lam u x t`
      have hval_fub : ∀ u : Policy M, ∀ t, 0 ≤ t →
          let φ₀ : ℝ → ℝ := fun w => u.φ 0 w Fin.elim0
          let Λ : ℝ → ℝ := fun v => ∫ w in (0 : ℝ)..v, lam * M.f (φ₀ w)
          let τ₁ : ℝ → ℝ := fun e => sInf {v : ℝ | 0 ≤ v ∧ e ≤ Λ v}
          value M lam u x t =
            (∫ e in Ioo (0 : ℝ) (Λ t), ((∫ w in (0 : ℝ)..(τ₁ e), M.r (φ₀ w)) +
              value M lam (shiftPolicy u (τ₁ e)) (x + 1) (t - τ₁ e)) * Real.exp (-e)) +
            ((∫ w in (0 : ℝ)..t, M.r (φ₀ w)) - M.cm x) * Real.exp (-Λ t) := by
        intro u t ht φ₀ Λ τ₁
        have hint := integrable_profit hlam u hx ht
        have hcomp_int : Integrable (fun z : ℝ × (ℕ → ℝ) => profit M lam u x t (consClock z.1 z.2))
            ((expMeasure 1).prod clockLaw) := by
          have h1 : Integrable (profit M lam u x t) (((expMeasure 1).prod clockLaw).map (fun z : ℝ × (ℕ → ℝ) => consClock z.1 z.2)) := by
            rw [map_consClock]; exact hint
          exact (integrable_map_measure h1.aestronglyMeasurable measurable_consClock.aemeasurable).mp h1
        have hval_step : value M lam u x t =
            ∫ e in Ioi (0 : ℝ), (∫ E', profit M lam u x t (consClock e E') ∂clockLaw) * Real.exp (-e) := by
          unfold value
          conv_lhs => rw [← map_consClock]
          rw [integral_map measurable_consClock.aemeasurable
                (by rw [map_consClock]; exact hint.aestronglyMeasurable),
              integral_prod _ hcomp_int, integral_expMeasure_one]
        rw [hval_step]
        have hΛ_nn : 0 ≤ Λ t := intervalIntegral.integral_nonneg ht fun w _ =>
          mul_nonneg hlam (f_bounds (u.mem 0 w _)).1
        have hsplit_Ioi : Ioi (0 : ℝ) = Ioc 0 (Λ t) ∪ Ioi (Λ t) := (Ioc_union_Ioi_eq_Ioi hΛ_nn).symm
        have hexp_neg_c : Continuous (fun e : ℝ => Real.exp (-e)) := Real.continuous_exp.comp continuous_id.neg
        have hint_outer : IntegrableOn (fun e => (∫ E', profit M lam u x t (consClock e E') ∂clockLaw) * Real.exp (-e))
            (Ioi (0 : ℝ)) volume := by
          have h1 : Integrable (fun e => ∫ E', profit M lam u x t (consClock e E') ∂clockLaw) (expMeasure 1) :=
            hcomp_int.integral_prod_left
          have hpdf_eq : ∀ e, gammaPDF 1 1 e = ENNReal.ofReal (if 0 ≤ e then Real.exp (-e) else 0) := fun e => by
            unfold gammaPDF gammaPDFReal; by_cases he : 0 ≤ e <;> simp [he]
          have hpdf_m : Measurable (gammaPDF 1 1) := by
            have heq : gammaPDF 1 1 = fun e => ENNReal.ofReal (if 0 ≤ e then Real.exp (-e) else 0) := funext hpdf_eq
            rw [heq]
            exact ENNReal.measurable_ofReal.comp
              (Measurable.ite (measurableSet_le measurable_const measurable_id) hexp_neg_c.measurable measurable_const)
          have haesm : AEStronglyMeasurable (fun e => (∫ E', profit M lam u x t (consClock e E') ∂clockLaw) * Real.exp (-e))
              (volume.restrict (Ioi (0 : ℝ))) := by
            have hsm1 : AEStronglyMeasurable (fun e => ∫ E', profit M lam u x t (consClock e E') ∂clockLaw)
                (volume.restrict (Ioi (0 : ℝ))) := by
              have hdom : volume.restrict (Ioi (0 : ℝ)) ≪ expMeasure 1 := by
                refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
                have h0' : ∫⁻ e in s, gammaPDF 1 1 e ∂volume = 0 := by
                  simpa [expMeasure, gammaMeasure, withDensity_apply _ hs] using h0
                have hae0 := (setLIntegral_eq_zero_iff' hs hpdf_m.aemeasurable).mp h0'
                rw [ae_iff] at hae0
                rw [Measure.restrict_apply hs]
                refine measure_mono_null (fun e ⟨hes, hepos⟩ => ?_) hae0
                intro hge
                have hval : gammaPDF 1 1 e = 0 := hge hes
                rw [hpdf_eq, if_pos hepos.le] at hval
                exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hval
              exact h1.aestronglyMeasurable.mono_ac hdom
            exact hsm1.mul hexp_neg_c.measurable.aestronglyMeasurable
          set Cprof : ℝ := t * max |M.r 0| |M.r M.sbar| + M.cm M.ξ
          have hprof_bnd : ∀ e E', |profit M lam u x t (consClock e E')| ≤ Cprof := fun e E' => by
            unfold profit
            have hRmax : ∀ s ∈ Icc 0 M.sbar, |M.r s| ≤ max |M.r 0| |M.r M.sbar| := fun s hs => by
              have hb := r_bounds hs; rw [abs_le]
              exact ⟨by linarith [neg_le_abs (M.r 0), le_max_left |M.r 0| |M.r M.sbar|],
                     by linarith [le_abs_self (M.r M.sbar), le_max_right |M.r 0| |M.r M.sbar|]⟩
            have h1' : |∫ v in (0 : ℝ)..t, M.r (u.rateAt lam (M.ξ - x) (consClock e E') v)| ≤
                t * max |M.r 0| |M.r M.sbar| := by
              have ha := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
                (f := fun v => M.r (u.rateAt lam (M.ξ - x) (consClock e E') v)) ht
              have hmem_v : ∀ v, u.rateAt lam (M.ξ - x) (consClock e E') v ∈ Icc 0 M.sbar := fun v => rateAt_mem_Icc u _ _ v
              have hm_v : Measurable (fun v => M.r (u.rateAt lam (M.ξ - x) (consClock e E') v)) := by
                let r_ext : ℝ → ℝ := fun s => M.r (min (max s 0) M.sbar)
                have hr_c : Continuous r_ext :=
                  M.r_cont.comp_continuous ((continuous_id.max continuous_const).min continuous_const)
                    fun s => ⟨le_min (le_max_right s 0) M.sbar_pos.le, min_le_right _ _⟩
                have heq : (fun v => M.r (u.rateAt lam (M.ξ - x) (consClock e E') v)) =
                    fun v => r_ext (u.rateAt lam (M.ξ - x) (consClock e E') v) := by
                  ext v; dsimp only [r_ext]; rw [max_eq_left (hmem_v v).1, min_eq_left (hmem_v v).2]
                rw [heq]; exact hr_c.measurable.comp (measurable_rateAt_v u (M.ξ - x) (consClock e E'))
              have hr_int : IntervalIntegrable (fun v => |M.r (u.rateAt lam (M.ξ - x) (consClock e E') v)|) volume 0 t := by
                rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
                have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) t)) := ⟨by simp [Real.volume_Ioc]⟩
                exact Integrable.of_bound hm_v.abs.aestronglyMeasurable (max |M.r 0| |M.r M.sbar|)
                  (Eventually.of_forall fun v => by rw [Real.norm_eq_abs, abs_abs]; exact hRmax _ (hmem_v v))
              have hm := intervalIntegral.integral_mono_on ht hr_int intervalIntegrable_const fun v _ => hRmax _ (hmem_v v)
              rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
              have ha' : |∫ v in (0 : ℝ)..t, M.r (u.rateAt lam (M.ξ - x) (consClock e E') v)| ≤
                  ∫ v in (0 : ℝ)..t, |M.r (u.rateAt lam (M.ξ - x) (consClock e E') v)| := by
                simpa [Real.norm_eq_abs] using ha
              exact ha'.trans hm
            have h2' : |M.cm (x + CountingProcess.eventsBy (u.intensity lam) (M.ξ - x) t (consClock e E'))| ≤ M.cm M.ξ := by
              have hcard : CountingProcess.eventsBy (u.intensity lam) (M.ξ - x) t (consClock e E') ≤ M.ξ - x := by
                unfold CountingProcess.eventsBy; exact (Finset.card_filter_le _ _).trans (by simp)
              have hy : x + CountingProcess.eventsBy (u.intensity lam) (M.ξ - x) t (consClock e E') ≤ M.ξ := by omega
              rw [abs_of_nonneg (M.cm_nonneg _ hy)]
              suffices hs : ∀ d : ℕ, d ≤ M.ξ → M.cm (M.ξ - d) ≤ M.cm M.ξ by
                simpa [Nat.sub_sub_self hy] using hs (M.ξ - (x + CountingProcess.eventsBy (u.intensity lam) (M.ξ - x) t (consClock e E'))) (Nat.sub_le M.ξ _)
              intro d; induction d with
              | zero => intro _; simp
              | succ d ihd =>
                intro hd; have hst := M.cm_mono (M.ξ - (d + 1)) (by omega)
                rw [show M.ξ - (d + 1) + 1 = M.ξ - d by omega] at hst; exact hst.trans (ihd (by omega))
            exact (abs_sub _ _).trans (add_le_add h1' h2')
          have hdom_int : IntegrableOn (fun e => Cprof * Real.exp (-e)) (Ioi (0 : ℝ)) volume :=
            (integrableOn_exp_neg_Ioi 0).const_mul Cprof
          refine hdom_int.mono' haesm (Eventually.of_forall fun e => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have h1' := norm_integral_le_of_norm_le_const (μ := clockLaw)
            (f := fun E' => profit M lam u x t (consClock e E')) (C := Cprof)
            (Eventually.of_forall fun E' => by rw [Real.norm_eq_abs]; exact hprof_bnd e E')
          simpa [Real.norm_eq_abs] using h1'
        have hdisj_io : Disjoint (Ioc (0 : ℝ) (Λ t)) (Ioi (Λ t)) :=
          disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
        rw [hsplit_Ioi, setIntegral_union (s := Ioc (0 : ℝ) (Λ t)) (t := Ioi (Λ t)) hdisj_io
              measurableSet_Ioi (hint_outer.mono_set Ioc_subset_Ioi_self)
              (hint_outer.mono_set (Ioi_subset_Ioi hΛ_nn)),
            integral_Ioc_eq_integral_Ioo]
        congr 1
        · refine setIntegral_congr_fun measurableSet_Ioo fun e he => ?_
          congr 1
          have hpt : ∀ E', profit M lam u x t (consClock e E') =
              (∫ w in (0 : ℝ)..(τ₁ e), M.r (φ₀ w)) +
              profit M lam (shiftPolicy u (τ₁ e)) (x + 1) (t - τ₁ e) E' := fun E' =>
            profit_consClock_lt hlam u hxlt ht he.1 he.2 E'
          simp_rw [hpt]
          have hτt : τ₁ e ≤ t := csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht, he.2.le⟩
          have hint_sh := integrable_profit hlam (shiftPolicy u (τ₁ e)) (x := x + 1) hxlt (t := t - τ₁ e) (by linarith)
          rw [integral_add (integrable_const _) hint_sh, integral_const, probReal_univ, smul_eq_mul, one_mul]
          rfl
        · have hgt_eq : ∀ e ∈ Ioi (Λ t),
              (∫ E', profit M lam u x t (consClock e E') ∂clockLaw) * Real.exp (-e) =
              ((∫ w in (0 : ℝ)..t, M.r (φ₀ w)) - M.cm x) * Real.exp (-e) := fun e he => by
            congr 1
            have hpt : ∀ E', profit M lam u x t (consClock e E') =
                (∫ w in (0 : ℝ)..t, M.r (φ₀ w)) - M.cm x := fun E' =>
              profit_consClock_gt hlam u hxlt ht he E'
            simp_rw [hpt]
            rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
          rw [setIntegral_congr_fun measurableSet_Ioi hgt_eq, integral_const_mul]
          have hexp_tail : ∫ e in Ioi (Λ t), Real.exp (-e) = Real.exp (-Λ t) := by
            have htr : ∫ e in Ioi (Λ t), Real.exp (-e) = ∫ s in Ioi (0 : ℝ), Real.exp (-(s + Λ t)) := by
              have hpre : (fun s => s + Λ t) ⁻¹' Ioi (Λ t) = Ioi (0 : ℝ) := by ext s; simp
              have hmp := measurePreserving_add_right volume (Λ t)
              rw [← hpre, ← hmp.setIntegral_preimage_emb (measurableEmbedding_addRight (Λ t))]
            rw [htr]
            have hrew : (fun s : ℝ => Real.exp (-(s + Λ t))) = fun s => Real.exp (-Λ t) * Real.exp (-s) := by
              ext s; rw [← Real.exp_add]; congr 1; ring
            rw [hrew, integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
          rw [hexp_tail]
      constructor
      · -- `value M lam u x t ≤ J x t`
        intro u t ht
        let φ₀ : ℝ → ℝ := fun w => u.φ 0 w Fin.elim0
        let Λ : ℝ → ℝ := fun v => ∫ w in (0 : ℝ)..v, lam * M.f (φ₀ w)
        let τ₁ : ℝ → ℝ := fun e => sInf {v : ℝ | 0 ≤ v ∧ e ≤ Λ v}
        have hφ₀_m : Measurable φ₀ := (u.measurable 0).comp (measurable_id.prodMk measurable_const)
        have hφ₀_mem : ∀ w, φ₀ w ∈ Icc 0 M.sbar := fun w => u.mem 0 w Fin.elim0
        rw [hval_fub u t ht]
        have hΛ_nn : 0 ≤ Λ t := intervalIntegral.integral_nonneg ht fun w _ =>
          mul_nonneg hlam (f_bounds (hφ₀_mem w)).1
        -- Bound the `Ioo 0 (Λ t)` integral using `ih_le`
        have hexp_neg_c : Continuous (fun e : ℝ => Real.exp (-e)) := Real.continuous_exp.comp continuous_id.neg
        have hint_lhs : IntegrableOn (fun e => ((∫ w in (0 : ℝ)..(τ₁ e), M.r (φ₀ w)) +
            value M lam (shiftPolicy u (τ₁ e)) (x + 1) (t - τ₁ e)) * Real.exp (-e)) (Ioo (0 : ℝ) (Λ t)) volume := by
          have hint := integrable_profit hlam u hx ht
          have hcomp_int : Integrable (fun z : ℝ × (ℕ → ℝ) => profit M lam u x t (consClock z.1 z.2))
              ((expMeasure 1).prod clockLaw) := by
            have h1 : Integrable (profit M lam u x t) (((expMeasure 1).prod clockLaw).map (fun z : ℝ × (ℕ → ℝ) => consClock z.1 z.2)) := by
              rw [map_consClock]; exact hint
            exact (integrable_map_measure h1.aestronglyMeasurable measurable_consClock.aemeasurable).mp h1
          have h1 : Integrable (fun e => ∫ E', profit M lam u x t (consClock e E') ∂clockLaw) (expMeasure 1) :=
            hcomp_int.integral_prod_left
          have hpdf_eq : ∀ e, gammaPDF 1 1 e = ENNReal.ofReal (if 0 ≤ e then Real.exp (-e) else 0) := fun e => by
            unfold gammaPDF gammaPDFReal; by_cases he : 0 ≤ e <;> simp [he]
          have hpdf_m : Measurable (gammaPDF 1 1) := by
            have heq : gammaPDF 1 1 = fun e => ENNReal.ofReal (if 0 ≤ e then Real.exp (-e) else 0) := funext hpdf_eq
            rw [heq]
            exact ENNReal.measurable_ofReal.comp
              (Measurable.ite (measurableSet_le measurable_const measurable_id) hexp_neg_c.measurable measurable_const)
          have hdom : volume.restrict (Ioo (0 : ℝ) (Λ t)) ≪ expMeasure 1 := by
            refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
            have h0' : ∫⁻ e in s, gammaPDF 1 1 e ∂volume = 0 := by
              simpa [expMeasure, gammaMeasure, withDensity_apply _ hs] using h0
            have hae0 := (setLIntegral_eq_zero_iff' hs hpdf_m.aemeasurable).mp h0'
            rw [ae_iff] at hae0
            rw [Measure.restrict_apply hs]
            refine measure_mono_null (fun e ⟨hes, heoo⟩ => ?_) hae0
            intro hge; have hval : gammaPDF 1 1 e = 0 := hge hes
            rw [hpdf_eq, if_pos heoo.1.le] at hval
            exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hval
          have haesm : AEStronglyMeasurable (fun e => ((∫ w in (0 : ℝ)..(τ₁ e), M.r (φ₀ w)) +
              value M lam (shiftPolicy u (τ₁ e)) (x + 1) (t - τ₁ e)) * Real.exp (-e)) (volume.restrict (Ioo (0 : ℝ) (Λ t))) := by
            refine ((h1.aestronglyMeasurable.mono_ac hdom).mul hexp_neg_c.measurable.aestronglyMeasurable).congr ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with e he
            dsimp only [Pi.mul_apply]
            congr 1
            have hpt : ∀ E', profit M lam u x t (consClock e E') =
                (∫ w in (0 : ℝ)..(τ₁ e), M.r (φ₀ w)) + profit M lam (shiftPolicy u (τ₁ e)) (x + 1) (t - τ₁ e) E' :=
              fun E' => profit_consClock_lt hlam u hxlt ht he.1 he.2 E'
            simp_rw [hpt]
            have hτt : τ₁ e ≤ t := csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht, he.2.le⟩
            rw [integral_add (integrable_const _) (integrable_profit hlam _ hxlt (by linarith)),
                integral_const, probReal_univ, smul_eq_mul, one_mul]; rfl
          have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) (Λ t))) := ⟨by simp [Real.volume_Ioo]⟩
          set Cprof : ℝ := t * max |M.r 0| |M.r M.sbar| + M.cm M.ξ
          refine Integrable.of_bound haesm Cprof ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with e he
          have hτt : τ₁ e ≤ t := csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht, he.2.le⟩
          have hpt : ∀ E', profit M lam u x t (consClock e E') =
              (∫ w in (0 : ℝ)..(τ₁ e), M.r (φ₀ w)) + profit M lam (shiftPolicy u (τ₁ e)) (x + 1) (t - τ₁ e) E' :=
            fun E' => profit_consClock_lt hlam u hxlt ht he.1 he.2 E'
          have hval_eq_int : (∫ w in (0 : ℝ)..(τ₁ e), M.r (φ₀ w)) +
              value M lam (shiftPolicy u (τ₁ e)) (x + 1) (t - τ₁ e) =
              ∫ E', profit M lam u x t (consClock e E') ∂clockLaw := by
            simp_rw [hpt]
            rw [integral_add (integrable_const _) (integrable_profit hlam _ hxlt (by linarith)),
                integral_const, probReal_univ, smul_eq_mul, one_mul]; rfl
          rw [hval_eq_int, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
          have hexp1 : Real.exp (-e) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [he.1])
          have hni : |∫ E', profit M lam u x t (consClock e E') ∂clockLaw| ≤ Cprof := by
            have h1' := norm_integral_le_of_norm_le_const (μ := clockLaw)
              (f := fun E' => profit M lam u x t (consClock e E')) (C := Cprof) (Eventually.of_forall fun E' => by
                rw [Real.norm_eq_abs]; unfold profit
                have hRmax : ∀ s ∈ Icc 0 M.sbar, |M.r s| ≤ max |M.r 0| |M.r M.sbar| := fun s hs => by
                  have hb := r_bounds hs; rw [abs_le]
                  exact ⟨by linarith [neg_le_abs (M.r 0), le_max_left |M.r 0| |M.r M.sbar|],
                         by linarith [le_abs_self (M.r M.sbar), le_max_right |M.r 0| |M.r M.sbar|]⟩
                have hmem_v : ∀ v, u.rateAt lam (M.ξ - x) (consClock e E') v ∈ Icc 0 M.sbar := fun v => rateAt_mem_Icc u _ _ v
                have hm_v : Measurable (fun v => M.r (u.rateAt lam (M.ξ - x) (consClock e E') v)) := by
                  let r_ext : ℝ → ℝ := fun s => M.r (min (max s 0) M.sbar)
                  have hr_c : Continuous r_ext :=
                    M.r_cont.comp_continuous ((continuous_id.max continuous_const).min continuous_const)
                      fun s => ⟨le_min (le_max_right s 0) M.sbar_pos.le, min_le_right _ _⟩
                  have heq : (fun v => M.r (u.rateAt lam (M.ξ - x) (consClock e E') v)) =
                      fun v => r_ext (u.rateAt lam (M.ξ - x) (consClock e E') v) := by
                    ext v; dsimp only [r_ext]; rw [max_eq_left (hmem_v v).1, min_eq_left (hmem_v v).2]
                  rw [heq]; exact hr_c.measurable.comp (measurable_rateAt_v u (M.ξ - x) (consClock e E'))
                have h1'' : |∫ v in (0 : ℝ)..t, M.r (u.rateAt lam (M.ξ - x) (consClock e E') v)| ≤ t * max |M.r 0| |M.r M.sbar| := by
                  have ha := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
                    (f := fun v => M.r (u.rateAt lam (M.ξ - x) (consClock e E') v)) ht
                  have hr_int : IntervalIntegrable (fun v => |M.r (u.rateAt lam (M.ξ - x) (consClock e E') v)|) volume 0 t := by
                    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
                    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) t)) := ⟨by simp [Real.volume_Ioc]⟩
                    exact Integrable.of_bound hm_v.abs.aestronglyMeasurable (max |M.r 0| |M.r M.sbar|)
                      (Eventually.of_forall fun v => by rw [Real.norm_eq_abs, abs_abs]; exact hRmax _ (hmem_v v))
                  have hm := intervalIntegral.integral_mono_on ht hr_int intervalIntegrable_const fun v _ => hRmax _ (hmem_v v)
                  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
                  have ha' : |∫ v in (0 : ℝ)..t, M.r (u.rateAt lam (M.ξ - x) (consClock e E') v)| ≤
                      ∫ v in (0 : ℝ)..t, |M.r (u.rateAt lam (M.ξ - x) (consClock e E') v)| := by
                    simpa [Real.norm_eq_abs] using ha
                  exact ha'.trans hm
                have h2'' : |M.cm (x + CountingProcess.eventsBy (u.intensity lam) (M.ξ - x) t (consClock e E'))| ≤ M.cm M.ξ := by
                  have hcard : CountingProcess.eventsBy (u.intensity lam) (M.ξ - x) t (consClock e E') ≤ M.ξ - x := by
                    unfold CountingProcess.eventsBy; exact (Finset.card_filter_le _ _).trans (by simp)
                  have hy : x + CountingProcess.eventsBy (u.intensity lam) (M.ξ - x) t (consClock e E') ≤ M.ξ := by omega
                  rw [abs_of_nonneg (M.cm_nonneg _ hy)]
                  suffices hs : ∀ d : ℕ, d ≤ M.ξ → M.cm (M.ξ - d) ≤ M.cm M.ξ by
                    simpa [Nat.sub_sub_self hy] using hs (M.ξ - (x + CountingProcess.eventsBy (u.intensity lam) (M.ξ - x) t (consClock e E'))) (Nat.sub_le M.ξ _)
                  intro d; induction d with
                  | zero => intro _; simp
                  | succ d ihd =>
                    intro hd; have hst := M.cm_mono (M.ξ - (d + 1)) (by omega)
                    rw [show M.ξ - (d + 1) + 1 = M.ξ - d by omega] at hst; exact hst.trans (ihd (by omega))
                exact (abs_sub _ _).trans (add_le_add h1'' h2''))
            simpa [Real.norm_eq_abs] using h1'
          exact (mul_le_mul_of_nonneg_left hexp1 (abs_nonneg _)).trans (by simpa using hni)
        have hint_rhs : IntegrableOn (fun e => ((∫ w in (0 : ℝ)..(τ₁ e), M.r (φ₀ w)) +
            J (x + 1) (t - τ₁ e)) * Real.exp (-e)) (Ioo (0 : ℝ) (Λ t)) volume := by
          have hτ_m : Measurable (fun e => τ₁ (min (max e 0) (Λ t))) := by
            have hmono_all : Monotone (fun e => τ₁ (min (max e 0) (Λ t))) := fun e₁ e₂ h12 => by
              by_cases h0 : Λ t = 0
              · simp [h0]
              · exact csInf_le_csInf ⟨0, fun _ h => h.1⟩ ⟨t, ht, min_le_right _ _⟩
                  fun v ⟨hv, hv2⟩ => ⟨hv, (min_le_min (max_le_max h12 le_rfl) le_rfl).trans hv2⟩
            exact hmono_all.measurable
          have hr_m : Measurable (fun w => M.r (φ₀ w)) := by
            let r_ext : ℝ → ℝ := fun s => M.r (min (max s 0) M.sbar)
            have hr_c : Continuous r_ext :=
              M.r_cont.comp_continuous ((continuous_id.max continuous_const).min continuous_const)
                fun s => ⟨le_min (le_max_right s 0) M.sbar_pos.le, min_le_right _ _⟩
            have heq : (fun w => M.r (φ₀ w)) = fun w => r_ext (φ₀ w) := by
              ext w; dsimp only [r_ext]; rw [max_eq_left (hφ₀_mem w).1, min_eq_left (hφ₀_mem w).2]
            rw [heq]; exact hr_c.measurable.comp hφ₀_m
          have hcont_int : Continuous (fun u => ∫ w in (0 : ℝ)..u, M.r (φ₀ w)) :=
            intervalIntegral.continuous_primitive (fun p q =>
              IntervalIntegrable.mono_fun' (g := fun _ => max |M.r 0| |M.r M.sbar|) intervalIntegrable_const
                hr_m.aestronglyMeasurable (Eventually.of_forall fun w => by
                  dsimp only; have hb := r_bounds (hφ₀_mem w); rw [Real.norm_eq_abs, abs_le]
                  exact ⟨by linarith [neg_le_abs (M.r 0), le_max_left |M.r 0| |M.r M.sbar|],
                         by linarith [le_abs_self (M.r M.sbar), le_max_right |M.r 0| |M.r M.sbar|]⟩)) 0
          obtain ⟨dJx1, _, hdJx1_der, _⟩ := hJ_der (x + 1) hxlt
          have hJx1_cont : ContinuousOn (J (x + 1)) (Ici 0) := fun s hs => (hdJx1_der s hs).continuousWithinAt
          let J1_ext : ℝ → ℝ := fun s => J (x + 1) (max s 0)
          have hJ1_c : Continuous J1_ext := hJx1_cont.comp_continuous (continuous_id.max continuous_const) fun s => le_max_right s 0
          have haesm : AEStronglyMeasurable (fun e => ((∫ w in (0 : ℝ)..(τ₁ e), M.r (φ₀ w)) +
              J (x + 1) (t - τ₁ e)) * Real.exp (-e)) (volume.restrict (Ioo (0 : ℝ) (Λ t))) := by
            have hm_aux : Measurable (fun e => ((∫ w in (0 : ℝ)..(τ₁ (min (max e 0) (Λ t))), M.r (φ₀ w)) +
                J1_ext (t - τ₁ (min (max e 0) (Λ t)))) * Real.exp (-e)) :=
              ((hcont_int.measurable.comp hτ_m).add (hJ1_c.measurable.comp (measurable_const.sub hτ_m))).mul
                hexp_neg_c.measurable
            refine hm_aux.aestronglyMeasurable.congr ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with e he
            have hτt : τ₁ e ≤ t := csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht, he.2.le⟩
            simp only [J1_ext, max_eq_left he.1.le, min_eq_left he.2.le, max_eq_left (sub_nonneg.mpr hτt)]
          obtain ⟨MJ, hMJ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).image_of_continuousOn
            (hJx1_cont.mono Icc_subset_Ici_self |>.abs) |>.isBounded.subset_closedBall 0
          have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) (Λ t))) := ⟨by simp [Real.volume_Ioo]⟩
          refine Integrable.of_bound haesm (t * max |M.r 0| |M.r M.sbar| + max MJ 0) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with e he
          have hτ0 : 0 ≤ τ₁ e := le_csInf ⟨t, ht, he.2.le⟩ fun _ h => h.1
          have hτt : τ₁ e ≤ t := csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht, he.2.le⟩
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
          have hexp1 : Real.exp (-e) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [he.1])
          have h1 : |∫ w in (0 : ℝ)..(τ₁ e), M.r (φ₀ w)| ≤ t * max |M.r 0| |M.r M.sbar| := by
            have ha := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun w => M.r (φ₀ w)) hτ0
            have hm := intervalIntegral.integral_mono_on hτ0
              (IntervalIntegrable.mono_fun' (g := fun _ => max |M.r 0| |M.r M.sbar|) (intervalIntegrable_const (μ := volume))
                hr_m.abs.aestronglyMeasurable (Eventually.of_forall fun w => by
                  dsimp only; have hb := r_bounds (hφ₀_mem w); rw [Real.norm_eq_abs, abs_abs, abs_le]
                  exact ⟨by linarith [neg_le_abs (M.r 0), le_max_left |M.r 0| |M.r M.sbar|],
                         by linarith [le_abs_self (M.r M.sbar), le_max_right |M.r 0| |M.r M.sbar|]⟩))
              (intervalIntegrable_const (μ := volume) (c := max |M.r 0| |M.r M.sbar|)) fun w _ => by
                have hb := r_bounds (hφ₀_mem w); rw [abs_le]
                exact ⟨by linarith [neg_le_abs (M.r 0), le_max_left |M.r 0| |M.r M.sbar|],
                       by linarith [le_abs_self (M.r M.sbar), le_max_right |M.r 0| |M.r M.sbar|]⟩
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
            have ha' : |∫ w in (0 : ℝ)..(τ₁ e), M.r (φ₀ w)| ≤ ∫ w in (0 : ℝ)..(τ₁ e), |M.r (φ₀ w)| := by
              simpa [Real.norm_eq_abs] using ha
            exact (ha'.trans hm).trans
              (mul_le_mul_of_nonneg_right hτt (le_trans (abs_nonneg _) (le_max_left _ _)))
          have h2 : |J (x + 1) (t - τ₁ e)| ≤ max MJ 0 := by
            have hmem : t - τ₁ e ∈ Icc 0 t := ⟨by linarith, by linarith⟩
            have h := hMJ ⟨t - τ₁ e, hmem, rfl⟩
            rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_abs] at h
            exact h.trans (le_max_left _ _)
          calc |(∫ w in (0 : ℝ)..(τ₁ e), M.r (φ₀ w)) + J (x + 1) (t - τ₁ e)| * Real.exp (-e)
              ≤ |(∫ w in (0 : ℝ)..(τ₁ e), M.r (φ₀ w)) + J (x + 1) (t - τ₁ e)| * 1 :=
                mul_le_mul_of_nonneg_left hexp1 (abs_nonneg _)
            _ ≤ t * max |M.r 0| |M.r M.sbar| + max MJ 0 := by
                rw [mul_one]; exact (abs_add_le _ _).trans (add_le_add h1 h2)
        have hstep_le : (∫ e in Ioo (0 : ℝ) (Λ t), ((∫ w in (0 : ℝ)..(τ₁ e), M.r (φ₀ w)) +
            value M lam (shiftPolicy u (τ₁ e)) (x + 1) (t - τ₁ e)) * Real.exp (-e)) ≤
            ∫ e in Ioo (0 : ℝ) (Λ t), ((∫ w in (0 : ℝ)..(τ₁ e), M.r (φ₀ w)) +
            J (x + 1) (t - τ₁ e)) * Real.exp (-e) := by
          refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun e he => ?_
          have hτt : τ₁ e ≤ t := csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht, he.2.le⟩
          refine mul_le_mul_of_nonneg_right (add_le_add le_rfl (ih_le _ (t - τ₁ e) (by linarith))) (Real.exp_pos _).le
        have h1s := h1step x hxlt t ht φ₀ hφ₀_m hφ₀_mem
        have hnonpos : ∫ v in (0 : ℝ)..t, (M.r (φ₀ v) - lam * M.f (φ₀ v) * (J x (t - v) - J (x + 1) (t - v)) -
            ham M (lam * (J x (t - v) - J (x + 1) (t - v)))) * Real.exp (-Λ v) ≤ 0 := by
          rw [intervalIntegral.integral_of_le ht]
          refine setIntegral_nonpos measurableSet_Ioc fun v _ => ?_
          refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
          have hgr := isGreatest_ham M lam (J x (t - v) - J (x + 1) (t - v))
          linarith [hgr.2 ⟨φ₀ v, hφ₀_mem v, rfl⟩]
        linarith
      · -- Attainment for any `J`-optimal selection `rate`
        intro rate hrate_mem hrate_m hrate_opt t ht
        let mkPol : (y : ℕ) → (s : ℝ) → Policy M := fun y s =>
          { φ := fun j v _ => if y + j ≤ M.ξ then rate (y + j) (max (s - v) 0) else 0
            measurable := fun j => by
              by_cases h : y + j ≤ M.ξ
              · simp only [h, ↓reduceIte]; exact (hrate_m _ h).comp (measurable_const.sub measurable_fst)
              · simp only [h, ↓reduceIte]; exact measurable_const
            mem := fun j v _ => by
              by_cases h : y + j ≤ M.ξ
              · simp only [h, ↓reduceIte]; exact hrate_mem _ h _ (le_max_right _ _)
              · simp only [h, ↓reduceIte]; exact ⟨le_rfl, M.sbar_pos.le⟩ }
        have hshift_eq : ∀ v₁ : ℝ, shiftPolicy (mkPol x t) v₁ = mkPol (x + 1) (t - v₁) := fun v₁ => by
          have hφ : (shiftPolicy (mkPol x t) v₁).φ = (mkPol (x + 1) (t - v₁)).φ := by
            funext j w τ
            dsimp only [shiftPolicy, mkPol]
            have h1 : x + (j + 1) = x + 1 + j := by omega
            have h2 : t - (v₁ + w) = t - v₁ - w := by ring
            rw [h1, h2]
          cases h1 : shiftPolicy (mkPol x t) v₁; cases h2 : mkPol (x + 1) (t - v₁)
          rw [h1, h2] at hφ; dsimp only at hφ; subst hφ; rfl
        let u := mkPol x t
        let φ₀ : ℝ → ℝ := fun w => u.φ 0 w Fin.elim0
        let Λ : ℝ → ℝ := fun v => ∫ w in (0 : ℝ)..v, lam * M.f (φ₀ w)
        let τ₁ : ℝ → ℝ := fun e => sInf {v : ℝ | 0 ≤ v ∧ e ≤ Λ v}
        have hφ₀_m : Measurable φ₀ := (u.measurable 0).comp (measurable_id.prodMk measurable_const)
        have hφ₀_mem : ∀ w, φ₀ w ∈ Icc 0 M.sbar := fun w => u.mem 0 w Fin.elim0
        change value M lam u x t = J x t
        rw [hval_fub u t ht]
        have hstep_eq : (∫ e in Ioo (0 : ℝ) (Λ t), ((∫ w in (0 : ℝ)..(τ₁ e), M.r (φ₀ w)) +
            value M lam (shiftPolicy u (τ₁ e)) (x + 1) (t - τ₁ e)) * Real.exp (-e)) =
            ∫ e in Ioo (0 : ℝ) (Λ t), ((∫ w in (0 : ℝ)..(τ₁ e), M.r (φ₀ w)) +
            J (x + 1) (t - τ₁ e)) * Real.exp (-e) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun e he => ?_
          have hτt : τ₁ e ≤ t := csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht, he.2.le⟩
          rw [hshift_eq (τ₁ e), ih_eq rate hrate_mem hrate_m hrate_opt (t - τ₁ e) (by linarith)]
        rw [hstep_eq, h1step x hxlt t ht φ₀ hφ₀_m hφ₀_mem]
        have hzero_int : ∫ v in (0 : ℝ)..t, (M.r (φ₀ v) - lam * M.f (φ₀ v) * (J x (t - v) - J (x + 1) (t - v)) -
            ham M (lam * (J x (t - v) - J (x + 1) (t - v)))) * Real.exp (-Λ v) = 0 := by
          rw [intervalIntegral.integral_of_le ht]
          have h0 : ∀ v ∈ Ioc 0 t,
              (M.r (φ₀ v) - lam * M.f (φ₀ v) * (J x (t - v) - J (x + 1) (t - v)) -
                ham M (lam * (J x (t - v) - J (x + 1) (t - v)))) * Real.exp (-Λ v) = 0 := fun v hv => by
            have hφ_eq : φ₀ v = rate x (t - v) := by
              dsimp only [φ₀, u, mkPol]
              rw [add_zero, if_pos hx, max_eq_left (by linarith [hv.2])]
            rw [hφ_eq, hrate_opt x hxlt (t - v) (by linarith [hv.2]), sub_self, zero_mul]
          rw [setIntegral_congr_fun measurableSet_Ioc h0, integral_zero]
        rw [hzero_int, add_zero]
  exact ⟨fun u x hx t ht => (hmain (M.ξ - x) x hx rfl).1 u t ht,
    fun rate hrm hrmeas hropt x hx t ht => (hmain (M.ξ - x) x hx rfl).2 rate hrm hrmeas hropt t ht⟩

end CondBasedProdLem1

open CondBasedProd

theorem solution (M : Model) (lam : ℝ) (hlam : 0 ≤ lam) :
    IsHJBSolution M lam (optValue M lam) ∧
    (∀ x ≤ M.ξ, ∀ t, 0 ≤ t → BddAbove (Set.range fun u : Policy M => value M lam u x t)) ∧
    ∀ (u : Policy M), ∀ x ≤ M.ξ, ∀ t, 0 ≤ t → Integrable (profit M lam u x t) clockLaw := by
  obtain ⟨J, hJ⟩ := (hjb_well_posed M lam hlam).1
  obtain ⟨hval_le, hval_eq⟩ := CondBasedProdLem1.hjb_verification hlam hJ
  -- Canonical measurable optimal rate selection from `bracketMax`
  let rate : ℕ → ℝ → ℝ := fun y t =>
    if y < M.ξ then CondBasedProdLem1.bracketMax M (lam * (J y t - J (y + 1) t)) else 0
  have hrate_mem : ∀ y ≤ M.ξ, ∀ t, 0 ≤ t → rate y t ∈ Icc 0 M.sbar := fun y _ t _ => by
    dsimp only [rate]; split_ifs
    · exact (CondBasedProdLem1.bracketMax_spec M _).1
    · exact ⟨le_rfl, M.sbar_pos.le⟩
  have hrate_m : ∀ y ≤ M.ξ, Measurable fun t => rate y (max t 0) := fun y _ => by
    dsimp only [rate]; split_ifs with hlt
    · have hcont_y : ContinuousOn (J y) (Ici 0) := fun τ hτ =>
        (hJ.2.1 y hlt τ hτ).choose_spec.2.continuousWithinAt
      have hcont_y1 : ContinuousOn (J (y + 1)) (Ici 0) := fun τ hτ => by
        by_cases h1 : y + 1 < M.ξ
        · exact (hJ.2.1 (y + 1) h1 τ hτ).choose_spec.2.continuousWithinAt
        · have heq : y + 1 = M.ξ := by omega
          rw [heq]; exact (hJ.2.2 τ hτ).continuousWithinAt
      have hcont_arg : Continuous (fun t : ℝ => lam * (J y (max t 0) - J (y + 1) (max t 0))) :=
        continuous_const.mul ((hcont_y.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0).sub
          (hcont_y1.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0))
      exact (CondBasedProdLem1.antitone_bracketMax M).measurable.comp hcont_arg.measurable
    · exact measurable_const
  have hrate_opt : ∀ y < M.ξ, ∀ t, 0 ≤ t →
      M.r (rate y t) - lam * M.f (rate y t) * (J y t - J (y + 1) t) =
        CondBasedProdLem1.ham M (lam * (J y t - J (y + 1) t)) := fun y hy t _ => by
    dsimp only [rate]; rw [if_pos hy]
    have hspec := (CondBasedProdLem1.bracketMax_spec M (lam * (J y t - J (y + 1) t))).2
    linarith [show M.f (CondBasedProdLem1.bracketMax M (lam * (J y t - J (y + 1) t))) *
        (lam * (J y t - J (y + 1) t)) =
      lam * M.f (CondBasedProdLem1.bracketMax M (lam * (J y t - J (y + 1) t))) *
        (J y t - J (y + 1) t) by ring]
  have hbdd : ∀ x ≤ M.ξ, ∀ t, 0 ≤ t → BddAbove (Set.range fun u : Policy M => value M lam u x t) :=
    fun x hx t ht => ⟨J x t, by rintro _ ⟨u, rfl⟩; exact hval_le u x hx t ht⟩
  have hopt_eq : ∀ x ≤ M.ξ, ∀ t, 0 ≤ t → optValue M lam x t = J x t := fun x hx t ht => by
    have : Nonempty (Policy M) := ⟨⟨fun _ _ _ => 0, fun _ => measurable_const, fun _ _ _ => ⟨le_rfl, M.sbar_pos.le⟩⟩⟩
    unfold optValue
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun u => hval_le u x hx t ht
    · have hatt := hval_eq rate hrate_mem hrate_m hrate_opt x hx t ht
      exact hatt.symm.trans_le (le_ciSup (hbdd x hx t ht) _)
  refine ⟨?_, hbdd, fun u x hx t ht => CondBasedProdLem1.integrable_profit hlam u hx ht⟩
  refine ⟨fun x hx => by rw [hopt_eq x hx 0 le_rfl, hJ.1 x hx],
    fun x hx t ht => ?_,
    fun t ht => ?_⟩
  · obtain ⟨v, hv_gr, hv_der⟩ := hJ.2.1 x hx t ht
    refine ⟨v, ?_, hv_der.congr (fun s hs => hopt_eq x hx.le s hs) (hopt_eq x hx.le t ht)⟩
    rwa [hopt_eq x hx.le t ht, hopt_eq (x + 1) hx t ht]
  · exact (hJ.2.2 t ht).congr (fun s hs => hopt_eq M.ξ le_rfl s hs) (hopt_eq M.ξ le_rfl t ht)
