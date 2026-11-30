-- Prove2me | solution 1 for DuffieHedge.Optimal.mean_ZG
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:49:35.882897+00:00
-- url     : https://prove2.me/submissions/de298bed-ee91-4fab-b18e-776511e065cb

import Mathlib
import Definitions.hex_f3.hex_4b.Def_DuffieHedge_Optimal_Basic
import Theorems.hex_99.hex_2c.Thm_Peng1990_SMP_semimart_of_itoProcess
import Theorems.hex_d9.hex_51.Thm_Peng1990_SMP_semimart_expect_mul
import Theorems.hex_23.hex_98.Thm_Peng1990_SMP_semimart_expect_mul_integrable
import Theorems.hex_67.hex_1f.Thm_Peng1990_SMP_semimart_memLp
import Theorems.hex_71.hex_85.Thm_Peng1990_SMP_semimart_momBdd2

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace DuffieHedge.Optimal.ZG

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem prog_sm {E : Type*} [TopologicalSpace E] {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → E}
    (hX : IsStronglyProgressive 𝓕 X) (T : ℝ≥0) :
    ∃ g : ℝ × Ω → E, StronglyMeasurable g ∧ ∀ r ω, r ≤ (T : ℝ) → g (r, ω) = X r.toNNReal ω := by
  refine ⟨fun q => X (min q.1.toNNReal T) q.2, ?_, ?_⟩
  · have h := hX T
    let φ : ℝ × Ω → Set.Iic T × Ω :=
      fun q => (⟨min q.1.toNNReal T, Set.mem_Iic.2 (min_le_right _ _)⟩, q.2)
    have hφ : @Measurable _ _ _ (Subtype.instMeasurableSpace.prod (𝓕 T)) φ := by
      apply Measurable.prodMk
      · exact ((measurable_real_toNNReal.comp measurable_fst).min measurable_const).subtype_mk
      · exact measurable_snd.mono le_rfl (𝓕.le T)
    exact h.comp_measurable hφ
  · intro r ω hr
    simp only
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr)]

theorem ae_fst_mem {ν : Measure Ω} [SFinite ν] (t : ℝ) :
    ∀ᵐ q ∂((volume.restrict (Set.Icc (0 : ℝ) t)).prod ν), q.1 ∈ Set.Icc (0 : ℝ) t := by
  have : (volume.restrict (Set.Icc (0 : ℝ) t)).prod ν =
      ((volume : Measure ℝ).prod ν).restrict (Set.Icc 0 t ×ˢ Set.univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [this]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with q hq using hq.1

theorem prog_aesm {E : Type*} [TopologicalSpace E] {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → E}
    (hX : IsStronglyProgressive 𝓕 X) (ν : Measure Ω) [SFinite ν] (t : ℝ≥0) :
    AEStronglyMeasurable (fun q : ℝ × Ω => X q.1.toNNReal q.2)
      ((volume.restrict (Set.Icc (0 : ℝ) t)).prod ν) := by
  obtain ⟨g, hg, hgX⟩ := prog_sm hX t
  refine hg.aestronglyMeasurable.congr ?_
  filter_upwards [ae_fst_mem (ν := ν) (t : ℝ)] with q hq
  exact hgX q.1 q.2 hq.2

theorem memLp2_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (h : ∫⁻ a, ‖f a‖ₑ ^ 2 ∂μ < ⊤) : MemLp f 2 μ := by
  refine ⟨hf, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by simp)]
  simpa [ENNReal.rpow_natCast] using h

theorem lintegral_lt_top_of_memLp2 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (h : MemLp f 2 μ) : ∫⁻ a, ‖f a‖ₑ ^ 2 ∂μ < ⊤ := by
  have := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (p := 2) (by norm_num) (by simp)).1 h.2
  simpa [ENNReal.rpow_natCast] using this

theorem L2F_memLp2 {𝓕 : Filtration ℝ≥0 mΩ} {Q : Measure Ω} [SFinite Q] {T : ℝ≥0}
    {a : ℝ≥0 → Ω → ℝ} (ha : Peng1990.SMP.L2F 𝓕 Q T a) {t : ℝ≥0} (ht : t ≤ T) :
    MemLp (fun q : ℝ × Ω => a q.1.toNNReal q.2) 2
      ((volume.restrict (Set.Icc (0 : ℝ) t)).prod Q) := by
  refine memLp2_of_lintegral (prog_aesm ha.1 Q t) ?_
  have hae := (prog_aesm ha.1 Q t).enorm.pow_const 2
  rw [lintegral_prod_symm _ hae]
  refine lt_of_le_of_lt ?_ ha.2
  refine lintegral_mono fun ω => ?_
  exact lintegral_mono_set (Set.Icc_subset_Icc le_rfl (by exact_mod_cast ht))

theorem momBdd_memLp2 {𝓕 : Filtration ℝ≥0 mΩ} {Q : Measure Ω} [IsFiniteMeasure Q] {T : ℝ≥0}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsStronglyProgressive 𝓕 X) (hm : Peng1990.SMP.MomBdd Q T 2 X)
    {t : ℝ≥0} (ht : t ≤ T) :
    MemLp (fun q : ℝ × Ω => X q.1.toNNReal q.2) 2
      ((volume.restrict (Set.Icc (0 : ℝ) t)).prod Q) := by
  have hb : ∫⁻ q, ‖X q.1.toNNReal q.2‖ₑ ^ 2 ∂((volume.restrict (Set.Icc (0 : ℝ) t)).prod Q)
      < ⊤ := by
    rw [lintegral_prod _ ((prog_aesm hX Q t).enorm.pow_const 2)]
    calc _ ≤ ∫⁻ s, (⨆ r ≤ T, ∫⁻ ω, ‖X r ω‖ₑ ^ 2 ∂Q) ∂(volume.restrict (Set.Icc (0 : ℝ) t)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          exact le_iSup₂ (f := fun r (_ : r ≤ T) => ∫⁻ ω, ‖X r ω‖ₑ ^ 2 ∂Q) s.toNNReal
            (Real.toNNReal_le_iff_le_coe.2 (hs.2.trans (by exact_mod_cast ht)))
      _ < ⊤ := by
          rw [lintegral_const]
          exact ENNReal.mul_lt_top hm (by simp)
  exact memLp2_of_lintegral (prog_aesm hX Q t) hb

theorem L2F_of_momBdd {𝓕 : Filtration ℝ≥0 mΩ} {Q : Measure Ω} [IsFiniteMeasure Q] {T : ℝ≥0}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsStronglyProgressive 𝓕 X) (hm : Peng1990.SMP.MomBdd Q T 2 X) :
    Peng1990.SMP.L2F 𝓕 Q T X := by
  refine ⟨hX, ?_⟩
  have := lintegral_lt_top_of_memLp2 (momBdd_memLp2 hX hm le_rfl)
  rwa [lintegral_prod_symm _ ((prog_aesm hX Q T).enorm.pow_const 2)] at this

theorem prog_det {𝓕 : Filtration ℝ≥0 mΩ} {c : ℝ≥0 → ℝ} (hc : Measurable c) :
    IsStronglyProgressive 𝓕 (fun s (_ : Ω) => c s) := by
  intro i
  exact (hc.comp (measurable_subtype_coe.comp measurable_fst)).stronglyMeasurable

theorem L2F_detmul {𝓕 : Filtration ℝ≥0 mΩ} {Q : Measure Ω} {T : ℝ≥0} {c : ℝ≥0 → ℝ}
    (hc : Measurable c) {K : ℝ} (hK : ∀ t ≤ T, |c t| ≤ K) {X : ℝ≥0 → Ω → ℝ}
    (hX : Peng1990.SMP.L2F 𝓕 Q T X) : Peng1990.SMP.L2F 𝓕 Q T (fun s ω => c s * X s ω) := by
  refine ⟨(prog_det hc).mul hX.1, ?_⟩
  calc ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ‖c s.toNNReal * X s.toNNReal ω‖ₑ ^ 2 ∂volume ∂Q
      ≤ ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ‖K‖ₑ ^ 2 * ‖X s.toNNReal ω‖ₑ ^ 2 ∂volume ∂Q := by
        refine lintegral_mono fun ω => lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hs.2
        rw [enorm_mul, mul_pow]
        gcongr
        rw [enorm_le_iff_norm_le, Real.norm_eq_abs, Real.norm_eq_abs]
        exact (hK _ hsT).trans (le_abs_self K)
    _ = ‖K‖ₑ ^ 2 * ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ‖X s.toNNReal ω‖ₑ ^ 2 ∂volume ∂Q := by
        rw [← lintegral_const_mul' _ _ (by simp)]
        congr 1; funext ω
        rw [lintegral_const_mul' _ _ (by simp)]
    _ < ⊤ := ENNReal.mul_lt_top (by simp) hX.2

theorem enorm_unit (a : ℝ) : ‖(fun _ : Unit => a)‖ₑ = ‖a‖ₑ := by
  simp [enorm, Pi.nnnorm_def]

theorem prog_unit {𝓕 : Filtration ℝ≥0 mΩ} {x : ℝ≥0 → Ω → ℝ}
    (h : IsStronglyProgressive 𝓕 (fun t ω (_ : Unit) => x t ω)) : IsStronglyProgressive 𝓕 x :=
  fun i => (continuous_apply ()).comp_stronglyMeasurable (h i)

theorem momBdd_unit {Q : Measure Ω} {T : ℝ≥0} {x : ℝ≥0 → Ω → ℝ}
    (h : (⨆ t ≤ T, ∫⁻ ω, ‖(fun (_ : Unit) => x t ω)‖ₑ ^ 2 ∂Q) < ⊤) :
    Peng1990.SMP.MomBdd Q T 2 x := by
  unfold Peng1990.SMP.MomBdd
  simpa only [enorm_unit] using h

variable (M : Market Ω)

theorem S_semimart (hM : M.Standing) :
    Peng1990.SMP.IsSemimart M.filt M.P M.T M.BE M.S (fun _ => M.S0)
      (fun s ω => M.μ s * M.S s ω) (fun j s ω => if j = 0 then M.σ s * M.S s ω else 0) := by
  obtain ⟨hP, -, hμ, -, -, -, -, ⟨K, hK⟩, -, -, -, -, hS, -⟩ := hM
  have hSp : IsStronglyProgressive M.filt M.S := prog_unit hS.1
  have hSm : Peng1990.SMP.MomBdd M.P M.T 2 M.S := momBdd_unit hS.2.1
  have ha := L2F_detmul (c := M.μ) hμ (fun t ht => (hK t ht).1) (L2F_of_momBdd hSp hSm)
  exact Peng1990.SMP.semimart_of_itoProcess M.hBE hS (fun _ => ha) ()

theorem gain_semimart (hM : M.Standing) {θ G : ℝ≥0 → Ω → ℝ} (hθ : M.IsTradingStrategy θ)
    (hG : M.IsGain θ G) :
    Peng1990.SMP.IsSemimart M.filt M.P M.T M.BE G (fun _ => 0)
      (fun s ω => θ s ω * M.m s * M.F s ω)
      (fun j s ω => θ s ω * M.v s * M.F s ω * M.xiLoad j s) := by
  obtain ⟨hP, -, -, -, hm, -, -, ⟨K, hK⟩, -, -, -, -, -, hF⟩ := hM
  have hFp : IsStronglyProgressive M.filt M.F := prog_unit hF.1
  have hθF : Peng1990.SMP.L2F M.filt M.P M.T (fun s ω => θ s ω * M.F s ω) :=
    ⟨hθ.1.mul hFp, hθ.2⟩
  have ha := L2F_detmul (c := M.m) hm (fun t ht => (hK t ht).2.2.1) hθF
  have he : (fun s ω => θ s ω * M.m s * M.F s ω) = fun s ω => M.m s * (θ s ω * M.F s ω) := by
    funext s ω; ring
  have ha' : Peng1990.SMP.L2F M.filt M.P M.T (fun s ω => θ s ω * M.m s * M.F s ω) := by
    rw [he]; exact ha
  exact Peng1990.SMP.semimart_of_itoProcess M.hBE hG (fun _ => ha') ()

end DuffieHedge.Optimal.ZG

namespace DuffieHedge.Optimal.ZG

/-- Product rule: `c·exp(Γ)` times an indefinite integral. -/
theorem ac_prod {T : ℝ} (hT : 0 ≤ T) {γf f : ℝ → ℝ} (hγm : AEStronglyMeasurable γf (volume.restrict (Icc 0 T)))
    {B : ℝ} (hB : ∀ s ∈ Icc (0 : ℝ) T, |γf s| ≤ B) (hf : IntegrableOn f (Icc 0 T)) (c : ℝ) :
    ∀ t ∈ Icc (0 : ℝ) T,
      (c * Real.exp (∫ s in (0 : ℝ)..t, γf s)) * (∫ s in (0 : ℝ)..t, f s) =
        ∫ s in Icc (0 : ℝ) t, (γf s * (c * Real.exp (∫ r in (0 : ℝ)..s, γf r)) *
          (∫ r in (0 : ℝ)..s, f r) + (c * Real.exp (∫ r in (0 : ℝ)..s, γf r)) * f s) := by
  intro t ht
  have huIcc : uIcc (0 : ℝ) T = Icc 0 T := uIcc_of_le hT
  have hγint : IntegrableOn γf (Icc 0 T) :=
    IntegrableOn.of_bound measure_Icc_lt_top hγm B (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs]; exact hB s hs)
  have hγii : IntervalIntegrable γf volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 hγint
  have hfii : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 hf
  set C : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, γf s with hC_def
  set Ψ : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, f s with hΨ_def
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, hT⟩)
  have hC_lip : LipschitzOnWith B.toNNReal C (uIcc 0 T) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [huIcc] at hx hy
    rw [Real.dist_eq, Real.dist_eq]
    have : C x - C y = ∫ s in y..x, γf s := by
      simp only [hC_def]
      rw [intervalIntegral.integral_interval_sub_left]
      · exact hγii.mono_set (by rw [huIcc]; exact uIcc_subset_Icc ⟨le_rfl, hT⟩ hx)
      · exact hγii.mono_set (by rw [huIcc]; exact uIcc_subset_Icc ⟨le_rfl, hT⟩ hy)
    rw [this, Real.coe_toNNReal _ hB0]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (C := B)
      (f := γf) (fun s hs => by
        have hs' : s ∈ Icc (0 : ℝ) T := by
          have := uIoc_subset_uIcc hs
          exact uIcc_subset_Icc hy hx this
        rw [Real.norm_eq_abs]
        exact hB s hs')
    rw [Real.norm_eq_abs] at this
    exact this
  have hC0 : C 0 = 0 := by simp [hC_def]
  set R : ℝ := B * T with hR
  have hC_maps : MapsTo C (uIcc 0 T) (Icc (-R) R) := by
    intro x hx
    have h1 := hC_lip.dist_le_mul x hx 0 (by rw [huIcc]; exact ⟨le_rfl, hT⟩)
    rw [hC0, Real.dist_eq, sub_zero, Real.dist_eq, sub_zero,
      Real.coe_toNNReal _ hB0] at h1
    rw [huIcc] at hx
    have h2 : B * |x| ≤ R := by
      rw [abs_of_nonneg hx.1]; exact mul_le_mul_of_nonneg_left hx.2 hB0
    exact abs_le.1 (h1.trans h2)
  have hexp_lip : LipschitzOnWith (Real.exp R).toNNReal Real.exp (Icc (-R) R) := by
    apply (convex_Icc (-R) R).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := Real.exp)
    · intro x _; exact (Real.hasDerivAt_exp x).hasDerivWithinAt
    · intro x hx
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x),
        Real.coe_toNNReal _ (Real.exp_pos R).le]
      exact Real.exp_le_exp.2 hx.2
  have hE_ac : AbsolutelyContinuousOnInterval (fun x => c * Real.exp (C x)) 0 T :=
    ((hexp_lip.comp hC_lip hC_maps).absolutelyContinuousOnInterval).const_mul c
  have hsub : uIcc (0 : ℝ) t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, huIcc]; exact Icc_subset_Icc le_rfl ht.2
  have hE_ac' := hE_ac.mono hsub
  have hfii' : IntervalIntegrable f volume 0 t := hfii.mono_set hsub
  have hγii' : IntervalIntegrable γf volume 0 t := hγii.mono_set hsub
  have hΨ_ac : AbsolutelyContinuousOnInterval Ψ 0 t :=
    hfii'.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have key := AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub hE_ac' hΨ_ac
  have hΨ0 : Ψ 0 = 0 := by simp [hΨ_def]
  rw [hΨ0, mul_zero, sub_zero] at key
  rw [← key, intervalIntegral.integral_of_le ht.1, integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [hγii'.ae_hasDerivAt_integral, hfii'.ae_hasDerivAt_integral] with x hx1 hx2 hx
  have hxu : x ∈ uIcc (0 : ℝ) t := by
    rw [uIcc_of_le ht.1]; exact Ioc_subset_Icc_self hx
  have d1 : HasDerivAt C (γf x) x := hx1 hxu 0 (by simp)
  have d2 : HasDerivAt Ψ (f x) x := hx2 hxu 0 (by simp)
  have d3 : HasDerivAt (fun x => c * Real.exp (C x)) (c * (Real.exp (C x) * γf x)) x :=
    d1.exp.const_mul c
  rw [d3.deriv, d2.deriv]
  ring

end DuffieHedge.Optimal.ZG

namespace DuffieHedge.Optimal.ZG

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (M : Market Ω)

theorem coef_bdd (hM : M.Standing) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ≤ M.T, |M.μ t| ≤ K ∧ |M.σ t| ≤ K ∧ |M.m t| ≤ K ∧ |M.v t| ≤ K ∧
      |M.ρ t| ≤ K ∧ |M.γ t| ≤ K := by
  obtain ⟨-, -, -, -, -, -, -, ⟨K, hK⟩, ⟨δ, hδ, hδv⟩, -⟩ := hM
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 bot_le).1
  refine ⟨K * K * K / δ + K, by positivity, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hK t ht
  have hv := hδv t ht
  have hK' : K ≤ K * K * K / δ + K := le_add_of_nonneg_left (by positivity)
  refine ⟨h1.trans hK', h2.trans hK', h3.trans hK', h4.trans hK', h5.trans hK', ?_⟩
  unfold Market.γ
  have hvpos : 0 < |M.v t| := hδ.trans_le hv
  have e1 : |M.m t * M.σ t * M.ρ t / M.v t| ≤ K * K * K / δ := by
    rw [abs_div, abs_mul, abs_mul]
    calc |M.m t| * |M.σ t| * |M.ρ t| / |M.v t| ≤ K * K * K / |M.v t| := by
          gcongr
      _ ≤ K * K * K / δ := by gcongr
  calc |M.m t * M.σ t * M.ρ t / M.v t - M.μ t|
      ≤ |M.m t * M.σ t * M.ρ t / M.v t| + |M.μ t| := abs_sub _ _
    _ ≤ K * K * K / δ + K := add_le_add e1 h1

theorem intOn_bdd_mul {T : ℝ} {c g : ℝ → ℝ} (hc : AEStronglyMeasurable c (volume.restrict (Icc 0 T)))
    {B : ℝ} (hB : ∀ s ∈ Icc (0 : ℝ) T, |c s| ≤ B) (hg : IntegrableOn g (Icc 0 T)) :
    IntegrableOn (fun s => c s * g s) (Icc 0 T) :=
  Integrable.bdd_mul hg hc (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs]; exact hB s hs)

theorem toNN_le {T : ℝ≥0} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) : s.toNNReal ≤ T :=
  Real.toNNReal_le_iff_le_coe.2 hs.2

/-- The expectation formula for `E[S_t G_t]`. -/
theorem expect_SG (hM : M.Standing) {θ G : ℝ≥0 → Ω → ℝ} (hθ : M.IsTradingStrategy θ)
    (hG : M.IsGain θ G) :
    (∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) M.T)),
      Integrable (fun ω => M.S s.toNNReal ω * θ s.toNNReal ω * M.F s.toNNReal ω) M.P ∧
      Integrable (fun ω => M.S s.toNNReal ω * G s.toNNReal ω) M.P) ∧
    IntegrableOn (fun s : ℝ => ∫ ω, M.S s.toNNReal ω * θ s.toNNReal ω * M.F s.toNNReal ω ∂M.P)
      (Icc 0 M.T) ∧
    IntegrableOn (fun s : ℝ => ∫ ω, M.S s.toNNReal ω * G s.toNNReal ω ∂M.P) (Icc 0 M.T) ∧
    ∀ t ≤ M.T, ∫ ω, M.S t ω * G t ω ∂M.P = ∫ s in Icc (0 : ℝ) t,
      (M.m s.toNNReal * ∫ ω, M.S s.toNNReal ω * θ s.toNNReal ω * M.F s.toNNReal ω ∂M.P
        + M.μ s.toNNReal * ∫ ω, M.S s.toNNReal ω * G s.toNNReal ω ∂M.P
        + M.σ s.toNNReal * M.v s.toNNReal * M.ρ s.toNNReal *
            ∫ ω, M.S s.toNNReal ω * θ s.toNNReal ω * M.F s.toNNReal ω ∂M.P) := by
  have hSs := S_semimart M hM
  have hGs := gain_semimart M hM hθ hG
  have : IsProbabilityMeasure M.P := hM.1
  have hFp : IsStronglyProgressive M.filt M.F := prog_unit hM.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hθF : Peng1990.SMP.L2F M.filt M.P M.T (fun s ω => θ s ω * M.F s ω) :=
    ⟨hθ.1.mul hFp, hθ.2⟩
  have hSL := momBdd_memLp2 hSs.1 (Peng1990.SMP.semimart_momBdd2 M.hBE hSs) (le_refl M.T)
  have hGL := momBdd_memLp2 hGs.1 (Peng1990.SMP.semimart_momBdd2 M.hBE hGs) (le_refl M.T)
  have hθFL := L2F_memLp2 hθF (le_refl M.T)
  have i1 : Integrable (fun q : ℝ × Ω => M.S q.1.toNNReal q.2 * θ q.1.toNNReal q.2 *
      M.F q.1.toNNReal q.2) ((volume.restrict (Icc (0 : ℝ) M.T)).prod M.P) := by
    have := hSL.integrable_mul hθFL
    refine this.congr (Eventually.of_forall fun q => ?_)
    simp only [Pi.mul_apply]; ring
  have i2 : Integrable (fun q : ℝ × Ω => M.S q.1.toNNReal q.2 * G q.1.toNNReal q.2)
      ((volume.restrict (Icc (0 : ℝ) M.T)).prod M.P) := hSL.integrable_mul hGL
  have hsl : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) M.T)),
      Integrable (fun ω => M.S s.toNNReal ω * θ s.toNNReal ω * M.F s.toNNReal ω) M.P ∧
      Integrable (fun ω => M.S s.toNNReal ω * G s.toNNReal ω) M.P := by
    filter_upwards [i1.prod_right_ae, i2.prod_right_ae] with s h1 h2 using ⟨h1, h2⟩
  refine ⟨hsl, i1.integral_prod_left, i2.integral_prod_left, fun t ht => ?_⟩
  have h1 := Peng1990.SMP.semimart_expect_mul M.hBE hSs hGs ht
  have hint := Peng1990.SMP.semimart_expect_mul_integrable M.hBE hSs hGs ht
  rw [h1]
  simp only [mul_zero, integral_zero, zero_add]
  rw [← integral_integral_swap hint]
  refine setIntegral_congr_ae measurableSet_Icc ?_
  have hsl' := (ae_restrict_iff' measurableSet_Icc).1 hsl
  filter_upwards [hsl'] with s hs hst
  have hsT : s ∈ Icc (0 : ℝ) M.T := ⟨hst.1, hst.2.trans (by exact_mod_cast ht)⟩
  obtain ⟨j1, j2⟩ := hs hsT
  have hsum : ∀ ω, (∑ j : Fin 2, (if j = 0 then M.σ s.toNNReal * M.S s.toNNReal ω else 0) *
      (θ s.toNNReal ω * M.v s.toNNReal * M.F s.toNNReal ω * M.xiLoad j s.toNNReal)) =
      M.σ s.toNNReal * M.v s.toNNReal * M.ρ s.toNNReal *
        (M.S s.toNNReal ω * θ s.toNNReal ω * M.F s.toNNReal ω) := by
    intro ω
    simp [Fin.sum_univ_two, Market.xiLoad]
    ring
  calc ∫ ω, (M.S s.toNNReal ω * (θ s.toNNReal ω * M.m s.toNNReal * M.F s.toNNReal ω)
        + M.μ s.toNNReal * M.S s.toNNReal ω * G s.toNNReal ω
        + ∑ j : Fin 2, (if j = 0 then M.σ s.toNNReal * M.S s.toNNReal ω else 0) *
            (θ s.toNNReal ω * M.v s.toNNReal * M.F s.toNNReal ω * M.xiLoad j s.toNNReal)) ∂M.P
      = ∫ ω, (M.m s.toNNReal * (M.S s.toNNReal ω * θ s.toNNReal ω * M.F s.toNNReal ω)
        + M.μ s.toNNReal * (M.S s.toNNReal ω * G s.toNNReal ω)
        + M.σ s.toNNReal * M.v s.toNNReal * M.ρ s.toNNReal *
            (M.S s.toNNReal ω * θ s.toNNReal ω * M.F s.toNNReal ω)) ∂M.P := by
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp only
        rw [hsum ω]; ring
    _ = _ := by
        rw [integral_add, integral_add, integral_const_mul, integral_const_mul,
          integral_const_mul]
        · exact j1.const_mul _
        · exact j2.const_mul _
        · exact (j1.const_mul _).add (j2.const_mul _)
        · exact j1.const_mul _

end DuffieHedge.Optimal.ZG

open DuffieHedge.Optimal

theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Market Ω) (hM : M.Standing) (k : ℝ)
    (θ G : ℝ≥0 → Ω → ℝ) (hθ : M.IsTradingStrategy θ) (hG : M.IsGain θ G)
    (Xbar : ℝ≥0 → ℝ) (hXbar : ∀ t, Xbar t = ∫ ω, M.Z k t ω * G t ω ∂M.P) :
    (∀ t ≤ M.T, Integrable (fun ω => M.Z k t ω * G t ω) M.P) ∧
    (∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) M.T)),
      Integrable (fun ω => M.Z k s.toNNReal ω * θ s.toNNReal ω * M.F s.toNNReal ω) M.P) ∧
    IntegrableOn (fun s : ℝ =>
        (M.γ s.toNNReal + M.μ s.toNNReal) * Xbar s.toNNReal
        + M.m s.toNNReal *
            ∫ ω, M.Z k s.toNNReal ω * θ s.toNNReal ω * M.F s.toNNReal ω ∂M.P
        + M.σ s.toNNReal * M.v s.toNNReal * M.ρ s.toNNReal *
            ∫ ω, M.Z k s.toNNReal ω * θ s.toNNReal ω * M.F s.toNNReal ω ∂M.P)
      (Set.Icc (0 : ℝ) M.T) ∧
    ∀ t ≤ M.T, Xbar t = Xbar 0 + ∫ s in Set.Icc (0 : ℝ) t,
        ((M.γ s.toNNReal + M.μ s.toNNReal) * Xbar s.toNNReal
        + M.m s.toNNReal *
            ∫ ω, M.Z k s.toNNReal ω * θ s.toNNReal ω * M.F s.toNNReal ω ∂M.P
        + M.σ s.toNNReal * M.v s.toNNReal * M.ρ s.toNNReal *
            ∫ ω, M.Z k s.toNNReal ω * θ s.toNNReal ω * M.F s.toNNReal ω ∂M.P) := by
  obtain ⟨hsl, hAint, hBint, hexp⟩ := ZG.expect_SG M hM hθ hG
  obtain ⟨K, hK0, hK⟩ := ZG.coef_bdd M hM
  have hP : IsProbabilityMeasure M.P := hM.1
  have hM' := hM
  obtain ⟨-, -, hμm, hσm, hmm, hvm, hρm, -⟩ := hM'
  have hγnn : Measurable M.γ := by unfold Market.γ; fun_prop
  have hT0 : (0 : ℝ) ≤ M.T := M.T.2
  have hγB : ∀ s ∈ Set.Icc (0 : ℝ) M.T, |M.γ s.toNNReal| ≤ K :=
    fun s hs => (hK _ (ZG.toNN_le hs)).2.2.2.2.2
  have hγint : IntegrableOn (fun s : ℝ => M.γ s.toNNReal) (Set.Icc 0 M.T) :=
    IntegrableOn.of_bound measure_Icc_lt_top
      (hγnn.comp measurable_real_toNNReal).aestronglyMeasurable K (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [Real.norm_eq_abs]; exact hγB s hs)
  have hγii : IntervalIntegrable (fun s : ℝ => M.γ s.toNNReal) volume 0 M.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT0).2 hγint
  obtain ⟨φc, hφc⟩ : ∃ φc : ℝ, φc = k * Real.exp (-∫ s in (0 : ℝ)..(M.T : ℝ), M.γ s.toNNReal) :=
    ⟨_, rfl⟩
  obtain ⟨Φf, hΦf⟩ : ∃ Φf : ℝ → ℝ, ∀ x, Φf x = φc * Real.exp (∫ s in (0 : ℝ)..x, M.γ s.toNNReal) :=
    ⟨_, fun _ => rfl⟩
  -- relation with Z
  have hZrel : ∀ t : ℝ≥0, t ≤ M.T →
      k * Real.exp (-∫ s in (t : ℝ)..(M.T : ℝ), M.γ s.toNNReal) = Φf t := by
    intro t ht
    have htT : (t : ℝ) ∈ Set.Icc (0 : ℝ) M.T := ⟨t.coe_nonneg, by exact_mod_cast ht⟩
    have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.uIcc 0 M.T := by
      rw [Set.uIcc_of_le t.coe_nonneg, Set.uIcc_of_le hT0]; exact Set.Icc_subset_Icc le_rfl htT.2
    rw [← intervalIntegral.integral_interval_sub_left hγii (hγii.mono_set hsub), hΦf, hφc,
      mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hZG : ∀ t : ℝ≥0, t ≤ M.T → Xbar t = Φf t * ∫ ω, M.S t ω * G t ω ∂M.P := by
    intro t ht
    rw [hXbar, ← hZrel t ht, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [Market.Z]; ring
  have hZθ : ∀ t : ℝ≥0, t ≤ M.T → ∫ ω, M.Z k t ω * θ t ω * M.F t ω ∂M.P =
      Φf t * ∫ ω, M.S t ω * θ t ω * M.F t ω ∂M.P := by
    intro t ht
    rw [← hZrel t ht, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [Market.Z]; ring
  -- the drift of E[SG]
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, ∀ s, f s =
      M.m s.toNNReal * ∫ ω, M.S s.toNNReal ω * θ s.toNNReal ω * M.F s.toNNReal ω ∂M.P
        + M.μ s.toNNReal * ∫ ω, M.S s.toNNReal ω * G s.toNNReal ω ∂M.P
        + M.σ s.toNNReal * M.v s.toNNReal * M.ρ s.toNNReal *
            ∫ ω, M.S s.toNNReal ω * θ s.toNNReal ω * M.F s.toNNReal ω ∂M.P := ⟨_, fun _ => rfl⟩
  have hfint : IntegrableOn f (Set.Icc 0 M.T) := by
    have e : f = fun s => (M.m s.toNNReal * ∫ ω, M.S s.toNNReal ω * θ s.toNNReal ω * M.F s.toNNReal ω ∂M.P
        + M.μ s.toNNReal * ∫ ω, M.S s.toNNReal ω * G s.toNNReal ω ∂M.P)
        + M.σ s.toNNReal * M.v s.toNNReal * M.ρ s.toNNReal *
            ∫ ω, M.S s.toNNReal ω * θ s.toNNReal ω * M.F s.toNNReal ω ∂M.P := funext hf
    rw [e]
    refine IntegrableOn.add (IntegrableOn.add ?_ ?_) ?_
    · exact ZG.intOn_bdd_mul (hmm.comp measurable_real_toNNReal).aestronglyMeasurable
        (fun s hs => (hK _ (ZG.toNN_le hs)).2.2.1) hAint
    · exact ZG.intOn_bdd_mul (hμm.comp measurable_real_toNNReal).aestronglyMeasurable
        (fun s hs => (hK _ (ZG.toNN_le hs)).1) hBint
    · refine ZG.intOn_bdd_mul (B := K * K * K)
        (((hσm.mul hvm).mul hρm).comp measurable_real_toNNReal).aestronglyMeasurable
        (fun s hs => ?_) hAint
      obtain ⟨-, h2, -, h4, h5, -⟩ := hK _ (ZG.toNN_le hs)
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul h2 h4 (abs_nonneg _) hK0) h5 (abs_nonneg _) (by positivity)
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ → ℝ, ∀ x, Ψ x = ∫ s in (0 : ℝ)..x, f s := ⟨_, fun _ => rfl⟩
  have hψ : ∀ t : ℝ≥0, t ≤ M.T → ∫ ω, M.S t ω * G t ω ∂M.P = Ψ t := by
    intro t ht
    rw [hexp t ht, hΨ, intervalIntegral.integral_of_le t.coe_nonneg, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc (fun s _ => (hf s).symm)
  have hBΨ : ∀ s ∈ Set.Icc (0 : ℝ) M.T, ∫ ω, M.S s.toNNReal ω * G s.toNNReal ω ∂M.P = Ψ s := by
    intro s hs
    rw [hψ _ (ZG.toNN_le hs), Real.coe_toNNReal _ hs.1]
  have hXs : ∀ s ∈ Set.Icc (0 : ℝ) M.T, Xbar s.toNNReal = Φf s * Ψ s := by
    intro s hs
    rw [hZG _ (ZG.toNN_le hs), hψ _ (ZG.toNN_le hs), Real.coe_toNNReal _ hs.1]
  have hEs : ∀ s ∈ Set.Icc (0 : ℝ) M.T,
      ∫ ω, M.Z k s.toNNReal ω * θ s.toNNReal ω * M.F s.toNNReal ω ∂M.P =
        Φf s * ∫ ω, M.S s.toNNReal ω * θ s.toNNReal ω * M.F s.toNNReal ω ∂M.P := by
    intro s hs
    rw [hZθ _ (ZG.toNN_le hs), Real.coe_toNNReal _ hs.1]
  -- continuity / bound of Φf
  have hΦc : ContinuousOn Φf (Set.Icc 0 M.T) := by
    have h1 : ContinuousOn (fun x => ∫ s in (0 : ℝ)..x, M.γ s.toNNReal) (Set.uIcc 0 M.T) :=
      intervalIntegral.continuousOn_primitive_interval (by rwa [Set.uIcc_of_le hT0])
    rw [Set.uIcc_of_le hT0] at h1
    have : Φf = fun x => φc * Real.exp (∫ s in (0 : ℝ)..x, M.γ s.toNNReal) := funext hΦf
    rw [this]
    exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn h1)
  obtain ⟨Bφ, hBφ⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦc
  have hΦm : AEStronglyMeasurable Φf (volume.restrict (Set.Icc (0 : ℝ) M.T)) :=
    hΦc.aestronglyMeasurable measurableSet_Icc
  have hΦB : ∀ s ∈ Set.Icc (0 : ℝ) M.T, |Φf s| ≤ Bφ := fun s hs => by
    rw [← Real.norm_eq_abs]; exact hBφ s hs
  have hΦA : IntegrableOn (fun s => Φf s *
      ∫ ω, M.S s.toNNReal ω * θ s.toNNReal ω * M.F s.toNNReal ω ∂M.P) (Set.Icc 0 M.T) :=
    ZG.intOn_bdd_mul hΦm hΦB hAint
  have hΦΨ : IntegrableOn (fun s => Φf s * Ψ s) (Set.Icc 0 M.T) := by
    refine (ZG.intOn_bdd_mul hΦm hΦB hBint).congr_fun (fun s hs => ?_) measurableSet_Icc
    simp only; rw [hBΨ s hs]
  have hSs := ZG.S_semimart M hM
  have hGs := ZG.gain_semimart M hM hθ hG
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    have hS2 := Peng1990.SMP.semimart_memLp M.hBE hSs ht
    have hG2 := Peng1990.SMP.semimart_memLp M.hBE hGs ht
    have := (hS2.integrable_mul hG2).const_mul
      (k * Real.exp (-∫ s in (t : ℝ)..(M.T : ℝ), M.γ s.toNNReal))
    refine this.congr (Eventually.of_forall fun ω => ?_)
    simp only [Pi.mul_apply, Market.Z]; ring
  · filter_upwards [hsl] with s hs
    exact (hs.1.const_mul (k * Real.exp (-∫ r in (s.toNNReal : ℝ)..(M.T : ℝ), M.γ r.toNNReal))).congr
      (Eventually.of_forall fun ω => by simp only [Market.Z]; ring)
  · have hsum : IntegrableOn (fun s : ℝ => (M.γ s.toNNReal + M.μ s.toNNReal) * (Φf s * Ψ s)
        + M.m s.toNNReal * (Φf s * ∫ ω, M.S s.toNNReal ω * θ s.toNNReal ω * M.F s.toNNReal ω ∂M.P)
        + M.σ s.toNNReal * M.v s.toNNReal * M.ρ s.toNNReal * (Φf s * ∫ ω, M.S s.toNNReal ω * θ s.toNNReal ω * M.F s.toNNReal ω ∂M.P)) (Set.Icc 0 M.T) := by
      refine IntegrableOn.add (IntegrableOn.add ?_ ?_) ?_
      · exact ZG.intOn_bdd_mul (c := fun s => M.γ s.toNNReal + M.μ s.toNNReal) (B := K + K)
          ((hγnn.add hμm).comp measurable_real_toNNReal).aestronglyMeasurable
          (fun s hs => (abs_add_le _ _).trans (add_le_add (hK _ (ZG.toNN_le hs)).2.2.2.2.2
            (hK _ (ZG.toNN_le hs)).1)) hΦΨ
      · exact ZG.intOn_bdd_mul (hmm.comp measurable_real_toNNReal).aestronglyMeasurable
          (fun s hs => (hK _ (ZG.toNN_le hs)).2.2.1) hΦA
      · refine ZG.intOn_bdd_mul (B := K * K * K)
          (((hσm.mul hvm).mul hρm).comp measurable_real_toNNReal).aestronglyMeasurable
          (fun s hs => ?_) hΦA
        obtain ⟨-, h2, -, h4, h5, -⟩ := hK _ (ZG.toNN_le hs)
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul h2 h4 (abs_nonneg _) hK0) h5 (abs_nonneg _) (by positivity)
    refine hsum.congr_fun (fun s hs => ?_) measurableSet_Icc
    simp only
    rw [hXs s hs, hEs s hs]
  · intro t ht
    have htT : (t : ℝ) ∈ Set.Icc (0 : ℝ) M.T := ⟨t.coe_nonneg, by exact_mod_cast ht⟩
    have key := ZG.ac_prod hT0 (γf := fun s => M.γ s.toNNReal)
      (hγnn.comp measurable_real_toNNReal).aestronglyMeasurable hγB hfint φc (t : ℝ) htT
    beta_reduce at key
    simp only [← hΦf, ← hΨ] at key
    have hX0 : Xbar 0 = 0 := by
      rw [hZG 0 bot_le, hψ 0 bot_le, hΨ]; simp
    rw [hX0, zero_add, hZG t ht, hψ t ht, key]
    refine setIntegral_congr_fun measurableSet_Icc (fun s hs => ?_)
    have hs' : s ∈ Set.Icc (0 : ℝ) M.T := ⟨hs.1, hs.2.trans htT.2⟩
    rw [hf s, hXs s hs', hEs s hs', hBΨ s hs']
    ring
