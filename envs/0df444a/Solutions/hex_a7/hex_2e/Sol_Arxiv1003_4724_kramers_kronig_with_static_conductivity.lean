-- Prove2me | solution 1 for Arxiv1003_4724.kramers_kronig_with_static_conductivity
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-03T15:21:43.436222+00:00
-- url     : https://prove2.me/submissions/ed4a9441-2b53-4402-8f8f-bfc887576e06

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Arxiv1003_4724_Basic

open MeasureTheory Filter Topology Complex
open Arxiv1003_4724

section Helpers

private lemma pvDomain_pair_eq (x δ R : ℝ) :
    pvDomain {0, x} δ R =
      Set.Icc (-R) R \ (Set.Ioo (-δ) δ ∪ Set.Ioo (x - δ) (x + δ)) := by
  ext ξ
  simp only [pvDomain, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_sdiff, Set.mem_Icc, Set.mem_union, Set.mem_Ioo, not_or, not_and, not_lt]
  constructor
  · rintro ⟨hR, hS⟩
    have h0 : δ ≤ |ξ| := by simpa using hS 0 (Or.inl rfl)
    have hx : δ ≤ |ξ - x| := hS x (Or.inr rfl)
    refine ⟨abs_le.mp hR, ?_, ?_⟩
    · intro h1
      by_contra h2
      push Not at h2
      have : |ξ| < δ := abs_lt.mpr ⟨h1, h2⟩
      linarith
    · intro h1
      by_contra h2
      push Not at h2
      have : |ξ - x| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
  · rintro ⟨hR, h0, hx⟩
    refine ⟨abs_le.mpr hR, ?_⟩
    rintro s (rfl | rfl)
    · rw [sub_zero]
      by_contra hlt
      push Not at hlt
      have ⟨h1, h2⟩ := abs_lt.mp hlt
      exact absurd (h0 h1) (not_le.mpr h2)
    · by_contra hlt
      push Not at hlt
      have ⟨h1, h2⟩ := abs_lt.mp hlt
      exact absurd (hx (by linarith)) (not_le.mpr (by linarith))

private lemma integral_pvDomain_pair_decomp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (x δ R : ℝ) (hδ : 0 < δ) (hδx : 2 * δ < |x|) (hR : |x| + δ < R)
    (hf : ContinuousOn f ({x}ᶜ)) :
    (∫ ξ in pvDomain {0, x} δ R, f ξ) =
      (∫ t in (x - R)..(x - δ), f t) +
      (∫ t in (x + δ)..(x + R), f t) +
      (∫ t in (-R)..(x - R), f t) +
      (∫ t in (x + R)..R, f t) -
      (∫ t in (-δ)..δ, f t) := by
  have hx_le : x ≤ |x| := le_abs_self x
  have hnx_le : -x ≤ |x| := neg_le_abs x
  have h1 : -R < x - δ := by linarith
  have h2 : x - δ < x + δ := by linarith
  have h3 : x + δ < R := by linarith
  have h4 : x - R < x - δ := by linarith [abs_nonneg x]
  have h5 : x + δ < x + R := by linarith [abs_nonneg x]
  have hIoo_sub_Icc : Set.Ioo (-δ) δ ⊆ Set.Icc (-R) R \ Set.Ioo (x - δ) (x + δ) := by
    intro ξ hξ
    refine ⟨⟨by linarith [hξ.1, abs_nonneg x], by linarith [hξ.2, abs_nonneg x]⟩, ?_⟩
    intro hξx
    have : |x| < 2 * δ := by
      rw [abs_lt]
      constructor <;> linarith [hξ.1, hξ.2, hξx.1, hξx.2]
    linarith
  have hdiff_eq :
      Set.Icc (-R) R \ Set.Ioo (x - δ) (x + δ) =
        Set.Icc (-R) (x - δ) ∪ Set.Icc (x + δ) R := by
    ext ξ
    simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ioo, Set.mem_union]
    constructor
    · rintro ⟨⟨hL, hU⟩, hnot⟩
      by_cases hle : ξ ≤ x - δ
      · exact Or.inl ⟨hL, hle⟩
      · right
        push Not at hle
        exact ⟨by by_contra hlt; push Not at hlt; exact hnot ⟨hle, hlt⟩, hU⟩
    · rintro (⟨hL, hU⟩ | ⟨hL, hU⟩)
      · exact ⟨⟨hL, by linarith⟩, fun h => by linarith [h.1]⟩
      · exact ⟨⟨by linarith, hU⟩, fun h => by linarith [h.2]⟩
  have hdisj_sides : Disjoint (Set.Icc (-R) (x - δ)) (Set.Icc (x + δ) R) := by
    rw [Set.disjoint_left]
    intro ξ hL hU
    linarith [hL.2, hU.1]
  have hf_int_Icc : ∀ a b : ℝ, (∀ t ∈ Set.Icc a b, t ≠ x) → IntegrableOn f (Set.Icc a b) := by
    intro a b hab
    exact (hf.mono (fun t ht => hab t ht)).integrableOn_Icc
  have hf_int_uIcc : ∀ a b : ℝ, (∀ t ∈ Set.uIcc a b, t ≠ x) → IntervalIntegrable f volume a b := by
    intro a b hab
    exact (hf.mono (fun t ht => hab t ht)).intervalIntegrable
  have hIntL : IntegrableOn f (Set.Icc (-R) (x - δ)) :=
    hf_int_Icc _ _ (fun t ht => by linarith [ht.2])
  have hIntU : IntegrableOn f (Set.Icc (x + δ) R) :=
    hf_int_Icc _ _ (fun t ht => by linarith [ht.1])
  have hIntWhole : IntegrableOn f (Set.Icc (-R) R \ Set.Ioo (x - δ) (x + δ)) := by
    rw [hdiff_eq]
    exact hIntL.union hIntU
  have hSplit0 :
      (∫ ξ in pvDomain {0, x} δ R, f ξ) + (∫ ξ in Set.Ioo (-δ) δ, f ξ) =
        ∫ ξ in Set.Icc (-R) R \ Set.Ioo (x - δ) (x + δ), f ξ := by
    have hset : pvDomain {0, x} δ R =
        (Set.Icc (-R) R \ Set.Ioo (x - δ) (x + δ)) \ Set.Ioo (-δ) δ := by
      rw [pvDomain_pair_eq, Set.sdiff_sdiff, Set.union_comm]
    rw [hset]
    have hdisj : Disjoint ((Set.Icc (-R) R \ Set.Ioo (x - δ) (x + δ)) \ Set.Ioo (-δ) δ)
        (Set.Ioo (-δ) δ) := disjoint_sdiff_self_left
    rw [← setIntegral_union hdisj measurableSet_Ioo (hIntWhole.mono_set Set.sdiff_subset)
      (hIntWhole.mono_set hIoo_sub_Icc)]
    rw [Set.sdiff_union_of_subset hIoo_sub_Icc]
  have hIoo_eq : (∫ ξ in Set.Ioo (-δ) δ, f ξ) = ∫ t in (-δ)..δ, f t := by
    rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hWhole_eq :
      (∫ ξ in Set.Icc (-R) R \ Set.Ioo (x - δ) (x + δ), f ξ) =
        (∫ t in (-R)..(x - δ), f t) + (∫ t in (x + δ)..R, f t) := by
    rw [hdiff_eq, setIntegral_union hdisj_sides measurableSet_Icc hIntL hIntU]
    rw [intervalIntegral.integral_of_le (le_of_lt h1),
        intervalIntegral.integral_of_le (le_of_lt h3),
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hLeft_add :
      (∫ t in (-R)..(x - R), f t) + (∫ t in (x - R)..(x - δ), f t) =
        ∫ t in (-R)..(x - δ), f t := by
    apply intervalIntegral.integral_add_adjacent_intervals
    · exact hf_int_uIcc _ _ (fun t ht => by
        have hmax : t ≤ max (-R) (x - R) := ht.2
        have : max (-R) (x - R) < x := max_lt (by linarith) (by linarith [abs_nonneg x])
        linarith)
    · exact hf_int_uIcc _ _ (fun t ht => by
        rw [Set.uIcc_of_le (le_of_lt h4)] at ht
        linarith [ht.2])
  have hRight_add :
      (∫ t in (x + δ)..(x + R), f t) + (∫ t in (x + R)..R, f t) =
        ∫ t in (x + δ)..R, f t := by
    apply intervalIntegral.integral_add_adjacent_intervals
    · exact hf_int_uIcc _ _ (fun t ht => by
        rw [Set.uIcc_of_le (le_of_lt h5)] at ht
        linarith [ht.1])
    · exact hf_int_uIcc _ _ (fun t ht => by
        have hmin : min (x + R) R ≤ t := ht.1
        have : x < min (x + R) R := lt_min (by linarith [abs_nonneg x]) (by linarith)
        linarith)
  have hcomb :
      (∫ ξ in pvDomain {0, x} δ R, f ξ) + (∫ t in (-δ)..δ, f t) =
        ((∫ t in (-R)..(x - R), f t) + (∫ t in (x - R)..(x - δ), f t)) +
        ((∫ t in (x + δ)..(x + R), f t) + (∫ t in (x + R)..R, f t)) := by
    rw [← hIoo_eq, hSplit0, hWhole_eq, hLeft_add, hRight_add]
  exact eq_sub_of_add_eq (by
    rw [hcomb]
    abel)

private lemma exp_map_cauchy_identity (g : ℂ → ℂ)
    (hg_hol : DifferentiableOn ℂ g {w : ℂ | 0 < w.im})
    (hg : ContinuousOn g {w : ℂ | 0 ≤ w.im})
    (x δ R : ℝ) (hδ : 0 < δ) (hδR : δ < R) :
    (∫ t in (x - R)..(x - δ), g t / (t - x)) +
      (∫ t in (x + δ)..(x + R), g t / (t - x)) =
      I * (∫ θ in (0 : ℝ)..Real.pi, g (x + δ * Complex.exp (θ * I))) -
      I * (∫ θ in (0 : ℝ)..Real.pi, g (x + R * Complex.exp (θ * I))) := by
  have hR : 0 < R := lt_trans hδ hδR
  have hlog : Real.log δ < Real.log R := Real.log_lt_log hδ hδR
  set F : ℂ → ℂ := fun w => g (x + Complex.exp w)
  set z : ℂ := (Real.log δ : ℂ)
  set w : ℂ := (Real.log R : ℂ) + (Real.pi : ℂ) * I
  have hz_re : z.re = Real.log δ := by simp [z]
  have hz_im : z.im = 0 := by simp [z]
  have hw_re : w.re = Real.log R := by simp [w]
  have hw_im : w.im = Real.pi := by simp [w]
  have hF_cont : ContinuousOn F (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := by
    refine hg.comp (continuous_const.add Complex.continuous_exp).continuousOn ?_
    intro u hu
    simp only [Set.mem_ofPred_eq, add_im, ofReal_im, zero_add, exp_im]
    have him : u.im ∈ Set.Icc 0 Real.pi := by
      have := hu.2
      rw [hz_im, hw_im, Set.uIcc_of_le (le_of_lt Real.pi_pos)] at this
      exact this
    exact mul_nonneg (le_of_lt (Real.exp_pos _)) (Real.sin_nonneg_of_mem_Icc him)
  have hF_diff : DifferentiableOn ℂ F
      (Set.Ioo (min z.re w.re) (max z.re w.re) ×ℂ Set.Ioo (min z.im w.im) (max z.im w.im)) := by
    refine hg_hol.comp ((differentiable_const _).add Complex.differentiable_exp).differentiableOn ?_
    intro u hu
    simp only [Set.mem_ofPred_eq, add_im, ofReal_im, zero_add, exp_im]
    have him : u.im ∈ Set.Ioo 0 Real.pi := by
      have := hu.2
      rw [hz_im, hw_im, min_eq_left (le_of_lt Real.pi_pos),
        max_eq_right (le_of_lt Real.pi_pos)] at this
      exact this
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi him.1 him.2)
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    F z w hF_cont hF_diff
  rw [hz_re, hz_im, hw_re, hw_im] at hcauchy
  -- Simplify each of the four boundary integrals
  have hbot : (∫ u : ℝ in Real.log δ..Real.log R, F (u + (0 : ℝ) * I)) =
      ∫ t in (x + δ)..(x + R), g t / (t - x) := by
    have hsub := intervalIntegral.integral_deriv_smul_comp' (a := Real.log δ) (b := Real.log R)
      (f := fun u : ℝ => x + Real.exp u)
      (f' := fun u : ℝ => Real.exp u)
      (g := fun t : ℝ => g t / (t - x))
      (fun u _ => (hasDerivAt_const u x).add (Real.hasDerivAt_exp u) |>.congr_deriv (by ring))
      Real.continuous_exp.continuousOn
      (by
        have hcont : ContinuousOn (fun t : ℝ => g t / (t - x)) {t : ℝ | t ≠ x} := by
          refine ContinuousOn.div ?_ ?_ ?_
          · exact hg.comp Complex.continuous_ofReal.continuousOn (fun t _ => by simp)
          · exact (Complex.continuous_ofReal.sub continuous_const).continuousOn
          · intro t ht
            exact sub_ne_zero.mpr (by exact_mod_cast ht)
        refine hcont.mono ?_
        rintro _ ⟨u, _, rfl⟩
        simp only [Set.mem_ofPred_eq]
        linarith [Real.exp_pos u])
    rw [Real.exp_log hδ, Real.exp_log hR] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    simp only [F, Function.comp_apply, ofReal_zero, zero_mul, add_zero, Complex.real_smul]
    rw [ofReal_add, Complex.ofReal_exp]
    have hne : Complex.exp (u : ℂ) ≠ 0 := Complex.exp_ne_zero _
    have hsubx : (x : ℂ) + Complex.exp (u : ℂ) - (x : ℂ) = Complex.exp (u : ℂ) := by ring
    rw [hsubx, mul_div_cancel₀ _ hne]
  have htop : (∫ u : ℝ in Real.log δ..Real.log R, F (u + (Real.pi : ℝ) * I)) =
      -(∫ t in (x - R)..(x - δ), g t / (t - x)) := by
    have hsub := intervalIntegral.integral_deriv_smul_comp' (a := Real.log δ) (b := Real.log R)
      (f := fun u : ℝ => x - Real.exp u)
      (f' := fun u : ℝ => -Real.exp u)
      (g := fun t : ℝ => g t / (t - x))
      (fun u _ => (hasDerivAt_const u x).sub (Real.hasDerivAt_exp u) |>.congr_deriv (by ring))
      Real.continuous_exp.neg.continuousOn
      (by
        have hcont : ContinuousOn (fun t : ℝ => g t / (t - x)) {t : ℝ | t ≠ x} := by
          refine ContinuousOn.div ?_ ?_ ?_
          · exact hg.comp Complex.continuous_ofReal.continuousOn (fun t _ => by simp)
          · exact (Complex.continuous_ofReal.sub continuous_const).continuousOn
          · intro t ht
            exact sub_ne_zero.mpr (by exact_mod_cast ht)
        refine hcont.mono ?_
        rintro _ ⟨u, _, rfl⟩
        simp only [Set.mem_ofPred_eq]
        linarith [Real.exp_pos u])
    rw [Real.exp_log hδ, Real.exp_log hR, intervalIntegral.integral_symm (x - R) (x - δ)] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    simp only [F, Function.comp_apply, Complex.real_smul, ofReal_neg, ofReal_sub]
    have hexp : Complex.exp ((u : ℂ) + (Real.pi : ℂ) * I) = -(Real.exp u : ℂ) := by
      rw [Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, Complex.ofReal_exp]
    rw [hexp]
    have hne : -(Real.exp u : ℂ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast (Real.exp_pos u).ne')
    have harg : (x : ℂ) + -(Real.exp u : ℂ) = (x : ℂ) - (Real.exp u : ℂ) := by ring
    have hsubx : (x : ℂ) - (Real.exp u : ℂ) - (x : ℂ) = -(Real.exp u : ℂ) := by ring
    rw [harg, hsubx, mul_div_cancel₀ _ hne]
  have hright : (∫ θ : ℝ in (0 : ℝ)..Real.pi, F ((Real.log R : ℂ) + θ * I)) =
      ∫ θ : ℝ in (0 : ℝ)..Real.pi, g (x + R * Complex.exp (θ * I)) := by
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    simp only [F]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hR]
  have hleft : (∫ θ : ℝ in (0 : ℝ)..Real.pi, F ((Real.log δ : ℂ) + θ * I)) =
      ∫ θ : ℝ in (0 : ℝ)..Real.pi, g (x + δ * Complex.exp (θ * I)) := by
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    simp only [F]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hδ]
  rw [hbot, htop, hright, hleft] at hcauchy
  simp only [smul_eq_mul] at hcauchy
  linear_combination hcauchy

private lemma tendsto_semicircle_small (g : ℂ → ℂ)
    (hg : ContinuousOn g {w : ℂ | 0 ≤ w.im}) (x : ℝ) :
    Tendsto (fun δ : ℝ => I * ∫ θ in (0 : ℝ)..Real.pi, g (x + δ * Complex.exp (θ * I)))
      (𝓝[>] (0 : ℝ)) (𝓝 (I * (Real.pi * g x))) := by
  have hinner : Tendsto (fun δ : ℝ => ∫ θ in (0 : ℝ)..Real.pi, g (x + δ * Complex.exp (θ * I)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi * g x)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε' : 0 < ε / Real.pi := div_pos hε Real.pi_pos
    have hx_mem : (x : ℂ) ∈ {w : ℂ | 0 ≤ w.im} := by simp
    have hcont := (Metric.continuousWithinAt_iff.mp (hg (x : ℂ) hx_mem)) (ε / (2 * Real.pi))
      (div_pos hε (by positivity))
    rcases hcont with ⟨r, hr, hball⟩
    filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ
    have hsub : (∫ θ in (0 : ℝ)..Real.pi, g (x + δ * Complex.exp (θ * I))) - Real.pi * g x =
        ∫ θ in (0 : ℝ)..Real.pi, (g (x + δ * Complex.exp (θ * I)) - g x) := by
      have hconst : (∫ _θ in (0 : ℝ)..Real.pi, g x) = Real.pi * g x := by
        simp [intervalIntegral.integral_const, Complex.real_smul]
      rw [← hconst, ← intervalIntegral.integral_sub]
      · refine ContinuousOn.intervalIntegrable ?_
        refine hg.comp ?_ ?_
        · fun_prop
        · intro θ hθ
          rw [Set.uIcc_of_le (le_of_lt Real.pi_pos)] at hθ
          simp only [Set.mem_ofPred_eq, add_im, ofReal_im, zero_add, mul_im, ofReal_re,
            zero_mul, add_zero, exp_ofReal_mul_I_im]
          exact mul_nonneg (le_of_lt hδ.1) (Real.sin_nonneg_of_mem_Icc hθ)
      · exact intervalIntegrable_const
    rw [dist_eq_norm, hsub]
    have hle : ‖∫ θ in (0 : ℝ)..Real.pi, (g (x + δ * Complex.exp (θ * I)) - g x)‖ ≤
        (ε / (2 * Real.pi)) * |Real.pi - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro θ hθ
      rw [Set.uIoc_of_le (le_of_lt Real.pi_pos)] at hθ
      have hw_mem : ((x : ℂ) + δ * Complex.exp (θ * I)) ∈ {w : ℂ | 0 ≤ w.im} := by
        simp only [Set.mem_ofPred_eq, add_im, ofReal_im, zero_add, mul_im, ofReal_re,
          zero_mul, add_zero, exp_ofReal_mul_I_im]
        exact mul_nonneg (le_of_lt hδ.1) (Real.sin_nonneg_of_mem_Icc ⟨le_of_lt hθ.1, hθ.2⟩)
      have hdist : dist ((x : ℂ) + δ * Complex.exp (θ * I)) (x : ℂ) < r := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hδ.1, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hδ.2
      exact le_of_lt (by simpa [dist_eq_norm] using hball hw_mem hdist)
    rw [sub_zero, abs_of_pos Real.pi_pos] at hle
    have hcalc : (ε / (2 * Real.pi)) * Real.pi = ε / 2 := by
      field_simp [Real.pi_pos.ne']
    linarith
  exact tendsto_const_nhds.mul hinner

private lemma cobounded_uhp_eventually (g : ℂ → ℂ)
    (hinf : Tendsto g (Bornology.cobounded ℂ ⊓ 𝓟 {w : ℂ | 0 ≤ w.im}) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, ∀ w : ℂ, 0 ≤ w.im → M ≤ ‖w‖ → ‖g w‖ < ε := by
  have hmem : {z : ℂ | ‖z‖ < ε} ∈ 𝓝 (0 : ℂ) := by
    simpa [Metric.ball, dist_eq_norm] using Metric.ball_mem_nhds (0 : ℂ) hε
  have hpre := hinf hmem
  rw [Filter.mem_map, Filter.mem_inf_principal] at hpre
  rcases (Metric.hasBasis_cobounded_compl_ball (0 : ℂ)).mem_iff.mp hpre with ⟨M, _, hsub⟩
  refine ⟨M, fun w hw hnorm => ?_⟩
  have hw_mem : w ∈ (Metric.ball (0 : ℂ) M)ᶜ := by
    simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
    exact hnorm
  exact hsub hw_mem hw

private lemma tendsto_semicircle_large (g : ℂ → ℂ)
    (hinf : Tendsto g (Bornology.cobounded ℂ ⊓ 𝓟 {w : ℂ | 0 ≤ w.im}) (𝓝 0)) (x : ℝ) :
    Tendsto (fun R : ℝ => I * ∫ θ in (0 : ℝ)..Real.pi, g (x + R * Complex.exp (θ * I)))
      atTop (𝓝 0) := by
  have hinner : Tendsto (fun R : ℝ => ∫ θ in (0 : ℝ)..Real.pi, g (x + R * Complex.exp (θ * I)))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rcases cobounded_uhp_eventually g hinf (div_pos hε (by positivity : (0 : ℝ) < 2 * Real.pi))
      with ⟨M, hM⟩
    filter_upwards [Filter.eventually_ge_atTop (max 0 (M + |x|))] with R hR
    have hR0 : 0 ≤ R := le_trans (le_max_left _ _) hR
    have hRM : M + |x| ≤ R := le_trans (le_max_right _ _) hR
    rw [dist_zero_right]
    have hle : ‖∫ θ in (0 : ℝ)..Real.pi, g (x + R * Complex.exp (θ * I))‖ ≤
        (ε / (2 * Real.pi)) * |Real.pi - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro θ hθ
      rw [Set.uIoc_of_le (le_of_lt Real.pi_pos)] at hθ
      have hw_im : 0 ≤ ((x : ℂ) + R * Complex.exp (θ * I)).im := by
        simp only [add_im, ofReal_im, zero_add, mul_im, ofReal_re, zero_mul, add_zero,
          exp_ofReal_mul_I_im]
        exact mul_nonneg hR0 (Real.sin_nonneg_of_mem_Icc ⟨le_of_lt hθ.1, hθ.2⟩)
      have hw_norm : M ≤ ‖(x : ℂ) + R * Complex.exp (θ * I)‖ := by
        have htri := norm_sub_norm_le ((R : ℂ) * Complex.exp (θ * I)) (-(x : ℂ))
        simp only [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hR0, Complex.norm_exp_ofReal_mul_I, mul_one] at htri
        rw [add_comm] at htri
        linarith
      exact le_of_lt (hM _ hw_im hw_norm)
    rw [sub_zero, abs_of_pos Real.pi_pos] at hle
    have hcalc : (ε / (2 * Real.pi)) * Real.pi = ε / 2 := by
      field_simp [Real.pi_pos.ne']
    linarith
  simpa using tendsto_const_nhds.mul hinner

private lemma tendsto_hole_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (x : ℝ) (hx : x ≠ 0) (hf : ContinuousOn f ({x}ᶜ)) :
    Tendsto (fun δ : ℝ => ∫ t in (-δ)..δ, f t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hxpos : 0 < |x| / 2 := div_pos (abs_pos.mpr hx) two_pos
  have hsub : Set.Icc (-(|x| / 2)) (|x| / 2) ⊆ ({x}ᶜ : Set ℝ) := by
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro rfl
    have := abs_le.mpr ht
    linarith [abs_pos.mpr hx]
  have hcomp : IsCompact (Set.Icc (-(|x| / 2)) (|x| / 2)) := isCompact_Icc
  rcases hcomp.exists_bound_of_continuousOn (hf.mono hsub) with ⟨C, hC⟩
  set M := max C 0
  have hM0 : 0 ≤ M := le_max_right _ _
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpos : 0 < min (|x| / 2) (ε / (2 * (M + 1))) :=
    lt_min hxpos (div_pos hε (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hpos] with δ hδ
  have hδ1 : δ < |x| / 2 := lt_of_lt_of_le hδ.2 (min_le_left _ _)
  have hδ2 : δ < ε / (2 * (M + 1)) := lt_of_lt_of_le hδ.2 (min_le_right _ _)
  rw [dist_zero_right]
  have hle : ‖∫ t in (-δ)..δ, f t‖ ≤ M * |δ - (-δ)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le (by linarith [hδ.1])] at ht
    have ht' : t ∈ Set.Icc (-(|x| / 2)) (|x| / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact le_trans (hC t ht') (le_max_left _ _)
  have habs : |δ - (-δ)| = 2 * δ := by
    rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by linarith [hδ.1])]
  rw [habs] at hle
  have hlt : M * (2 * δ) < ε := by
    have h1 : (M + 1) * (2 * δ) < ε := by
      have : 2 * (M + 1) * δ < ε := (lt_div_iff₀' (by positivity)).mp hδ2
      linarith
    nlinarith [hδ.1]
  exact lt_of_le_of_lt hle hlt

private lemma tendsto_tail_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (x : ℝ)
    (hbound : ∃ R0 C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, R0 ≤ |t| → ‖f t‖ ≤ C / |t - x|) :
    Tendsto (fun R : ℝ => ∫ t in (-R)..(x - R), f t) atTop (𝓝 0) := by
  rcases hbound with ⟨R0, C, hC, hf⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  set B := max (R0 + |x|) (|x| + (C + 1) * |x| / ε + 1)
  filter_upwards [Filter.eventually_ge_atTop B] with R hR
  have hR1 : R0 + |x| ≤ R := le_trans (le_max_left _ _) hR
  have hR2 : |x| + (C + 1) * |x| / ε + 1 ≤ R := le_trans (le_max_right _ _) hR
  have hRx_pos : 0 < R - |x| := by
    have : 0 ≤ (C + 1) * |x| / ε := div_nonneg (mul_nonneg (by linarith) (abs_nonneg x)) (le_of_lt hε)
    linarith
  rw [dist_zero_right]
  have hle : ‖∫ t in (-R)..(x - R), f t‖ ≤ (C / (R - |x|)) * |(x - R) - (-R)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have ht_le : t ≤ max (-R) (x - R) := (Set.uIoc_subset_uIcc ht).2
    have htx_le : t - x ≤ -R + |x| := by
      have h1 : -R - x ≤ -R + |x| := by linarith [neg_le_abs x]
      have h2 : x - R - x ≤ -R + |x| := by linarith [abs_nonneg x]
      exact le_trans (sub_le_sub_right ht_le x) (by
        rcases le_total (-R) (x - R) with h | h
        · rw [max_eq_right h]; linarith [abs_nonneg x]
        · rw [max_eq_left h]; linarith [neg_le_abs x])
    have ht_abs : R0 ≤ |t| := by
      have ht_le2 : t ≤ -R + |x| := by
        rcases le_total (-R) (x - R) with h | h
        · rw [max_eq_right h] at ht_le; linarith [le_abs_self x]
        · rw [max_eq_left h] at ht_le; linarith [abs_nonneg x]
      have hneg : R - |x| ≤ -t := by linarith
      exact le_trans (by linarith) (le_trans hneg (neg_le_abs t))
    have htx_abs : R - |x| ≤ |t - x| := by
      have hneg : R - |x| ≤ -(t - x) := by linarith
      exact le_trans hneg (neg_le_abs (t - x))
    exact le_trans (hf t ht_abs) (div_le_div_of_nonneg_left hC hRx_pos htx_abs)
  have hdiff : |(x - R) - (-R)| = |x| := by ring_nf
  rw [hdiff] at hle
  have hlt : (C / (R - |x|)) * |x| < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hRx_pos]
    have h2 : (C + 1) * |x| < ε * (R - |x|) := by
      have : (C + 1) * |x| / ε < R - |x| := by linarith
      exact (div_lt_iff₀' hε).mp this
    nlinarith [abs_nonneg x]
  exact lt_of_le_of_lt hle hlt

private lemma tendsto_tail_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (x : ℝ)
    (hbound : ∃ R0 C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, R0 ≤ |t| → ‖f t‖ ≤ C / |t - x|) :
    Tendsto (fun R : ℝ => ∫ t in (x + R)..R, f t) atTop (𝓝 0) := by
  rcases hbound with ⟨R0, C, hC, hf⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  set B := max (R0 + |x|) (|x| + (C + 1) * |x| / ε + 1)
  filter_upwards [Filter.eventually_ge_atTop B] with R hR
  have hR1 : R0 + |x| ≤ R := le_trans (le_max_left _ _) hR
  have hR2 : |x| + (C + 1) * |x| / ε + 1 ≤ R := le_trans (le_max_right _ _) hR
  have hRx_pos : 0 < R - |x| := by
    have : 0 ≤ (C + 1) * |x| / ε := div_nonneg (mul_nonneg (by linarith) (abs_nonneg x)) (le_of_lt hε)
    linarith
  rw [dist_zero_right]
  have hle : ‖∫ t in (x + R)..R, f t‖ ≤ (C / (R - |x|)) * |R - (x + R)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have ht_ge : min (x + R) R ≤ t := (Set.uIoc_subset_uIcc ht).1
    have ht_ge2 : R - |x| ≤ t := by
      rcases le_total (x + R) R with h | h
      · rw [min_eq_left h] at ht_ge; linarith [neg_le_abs x]
      · rw [min_eq_right h] at ht_ge; linarith [abs_nonneg x]
    have htx_ge : R - |x| ≤ t - x := by
      rcases le_total (x + R) R with h | h
      · rw [min_eq_left h] at ht_ge; linarith [abs_nonneg x]
      · rw [min_eq_right h] at ht_ge; linarith [le_abs_self x]
    have ht_abs : R0 ≤ |t| := le_trans (by linarith) (le_trans ht_ge2 (le_abs_self t))
    have htx_abs : R - |x| ≤ |t - x| := le_trans htx_ge (le_abs_self (t - x))
    exact le_trans (hf t ht_abs) (div_le_div_of_nonneg_left hC hRx_pos htx_abs)
  have hdiff : |R - (x + R)| = |x| := by
    have : R - (x + R) = -x := by ring
    rw [this, abs_neg]
  rw [hdiff] at hle
  have hlt : (C / (R - |x|)) * |x| < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hRx_pos]
    have h2 : (C + 1) * |x| < ε * (R - |x|) := by
      have : (C + 1) * |x| / ε < R - |x| := by linarith
      exact (div_lt_iff₀' hε).mp this
    nlinarith [abs_nonneg x]
  exact lt_of_le_of_lt hle hlt

private lemma pv_g_complex (g : ℂ → ℂ)
    (hg_hol : DifferentiableOn ℂ g {w : ℂ | 0 < w.im})
    (hg : ContinuousOn g {w : ℂ | 0 ≤ w.im})
    (hinf : Tendsto g (Bornology.cobounded ℂ ⊓ 𝓟 {w : ℂ | 0 ≤ w.im}) (𝓝 0))
    (x : ℝ) (hx : x ≠ 0) :
    Tendsto (fun p : ℝ × ℝ => ∫ ξ in pvDomain {0, x} p.1 p.2, g ξ / (ξ - x))
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 (I * (Real.pi * g x))) := by
  set f : ℝ → ℂ := fun t => g t / (t - x)
  have hf_cont : ContinuousOn f ({x}ᶜ) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · exact hg.comp Complex.continuous_ofReal.continuousOn (fun t _ => by simp)
    · exact (Complex.continuous_ofReal.sub continuous_const).continuousOn
    · intro t ht
      exact sub_ne_zero.mpr (by exact_mod_cast ht)
  have hf_bound : ∃ R0 C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, R0 ≤ |t| → ‖f t‖ ≤ C / |t - x| := by
    rcases cobounded_uhp_eventually g hinf one_pos with ⟨M, hM⟩
    refine ⟨M, 1, zero_le_one, fun t ht => ?_⟩
    simp only [f, norm_div]
    have hnum : ‖g t‖ ≤ 1 := le_of_lt (hM t (by simp) (by simpa [Complex.norm_real] using ht))
    have hden : ‖(t : ℂ) - (x : ℂ)‖ = |t - x| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hden]
    exact div_le_div_of_nonneg_right hnum (abs_nonneg _)
  have h1 : Tendsto (fun p : ℝ × ℝ =>
      I * (∫ θ in (0 : ℝ)..Real.pi, g (x + p.1 * Complex.exp (θ * I))))
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 (I * (Real.pi * g x))) :=
    (tendsto_semicircle_small g hg x).comp tendsto_fst
  have h2 : Tendsto (fun p : ℝ × ℝ =>
      I * (∫ θ in (0 : ℝ)..Real.pi, g (x + p.2 * Complex.exp (θ * I))))
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 0) :=
    (tendsto_semicircle_large g hinf x).comp tendsto_snd
  have h3 : Tendsto (fun p : ℝ × ℝ => ∫ t in (-p.2)..(x - p.2), f t)
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 0) :=
    (tendsto_tail_left f x hf_bound).comp tendsto_snd
  have h4 : Tendsto (fun p : ℝ × ℝ => ∫ t in (x + p.2)..p.2, f t)
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 0) :=
    (tendsto_tail_right f x hf_bound).comp tendsto_snd
  have h5 : Tendsto (fun p : ℝ × ℝ => ∫ t in (-p.1)..p.1, f t)
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 0) :=
    (tendsto_hole_zero f x hx hf_cont).comp tendsto_fst
  have hsum : Tendsto (fun p : ℝ × ℝ =>
      (I * (∫ θ in (0 : ℝ)..Real.pi, g (x + p.1 * Complex.exp (θ * I))) -
       I * (∫ θ in (0 : ℝ)..Real.pi, g (x + p.2 * Complex.exp (θ * I)))) +
      (∫ t in (-p.2)..(x - p.2), f t) +
      (∫ t in (x + p.2)..p.2, f t) -
      (∫ t in (-p.1)..p.1, f t))
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 (I * (Real.pi * g x))) := by
    simpa using (((h1.sub h2).add h3).add h4).sub h5
  refine hsum.congr' ?_
  have hev1 : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ ∧ 2 * δ < |x| := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos (abs_pos.mpr hx) two_pos)] with δ hδ
    exact ⟨hδ.1, by linarith [hδ.2]⟩
  have hev2 : ∀ᶠ R : ℝ in atTop, |x| + |x| / 2 < R :=
    Filter.eventually_gt_atTop (|x| + |x| / 2)
  filter_upwards [hev1.prod_mk hev2] with p hp
  rcases hp with ⟨⟨hδpos, h2δ⟩, hR⟩
  have hR' : |x| + p.1 < p.2 := by linarith
  have hδR : p.1 < p.2 := by linarith [abs_nonneg x]
  rw [integral_pvDomain_pair_decomp f x p.1 p.2 hδpos h2δ hR' hf_cont]
  rw [exp_map_cauchy_identity g hg_hol hg x p.1 p.2 hδpos hδR]

private lemma inv_odd_cancel (δ R : ℝ) :
    (∫ t in (-R)..(-δ), (1 : ℝ) / t) + (∫ t in δ..R, (1 : ℝ) / t) = 0 := by
  have h1 : (∫ t in (-R)..(-δ), (1 : ℝ) / t) = ∫ t in δ..R, (1 : ℝ) / (-t) := by
    exact (intervalIntegral.integral_comp_neg (a := δ) (b := R)
      (f := fun t : ℝ => (1 : ℝ) / t)).symm
  rw [h1]
  have h2 : (∫ t in δ..R, (1 : ℝ) / (-t)) = -(∫ t in δ..R, (1 : ℝ) / t) := by
    have : (fun t : ℝ => (1 : ℝ) / (-t)) = (fun t : ℝ => -((1 : ℝ) / t)) := by
      ext t; ring
    rw [this, intervalIntegral.integral_neg]
  rw [h2, neg_add_cancel]

private lemma pv_inv_zero (x : ℝ) (hx : x ≠ 0) :
    HasPVIntegral (fun ξ : ℝ => 1 / ξ) {0, x} 0 := by
  have hf_cont : ContinuousOn (fun t : ℝ => (1 : ℝ) / t) ({(0 : ℝ)}ᶜ) := by
    refine ContinuousOn.div continuousOn_const continuousOn_id ?_
    intro t ht; exact ht
  have hhole : Tendsto (fun δ : ℝ => ∫ t in (x - δ)..(x + δ), (1 : ℝ) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hshift : (fun δ : ℝ => ∫ t in (x - δ)..(x + δ), (1 : ℝ) / t) =
        (fun δ : ℝ => ∫ u in (-δ)..δ, (1 : ℝ) / (u + x)) := by
      ext δ
      have := intervalIntegral.integral_comp_add_right (a := -δ) (b := δ)
        (f := fun t : ℝ => (1 : ℝ) / t) x
      rw [show x - δ = -δ + x by ring, show x + δ = δ + x by ring]
      exact this.symm
    rw [hshift]
    have hcont' : ContinuousOn (fun u : ℝ => (1 : ℝ) / (u + x)) ({-x}ᶜ) := by
      refine ContinuousOn.div continuousOn_const (continuousOn_id.add continuousOn_const) ?_
      intro u hu
      intro heq
      apply hu
      simp only [Set.mem_singleton_iff]
      linarith
    exact tendsto_hole_zero (fun u => 1 / (u + x)) (-x) (neg_ne_zero.mpr hx) hcont'
  have hhole_neg : Tendsto (fun δ : ℝ => -(∫ t in (x - δ)..(x + δ), (1 : ℝ) / t))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hhole.neg
  have hlim : Tendsto (fun p : ℝ × ℝ => -(∫ t in (x - p.1)..(x + p.1), (1 : ℝ) / t))
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 0) :=
    hhole_neg.comp tendsto_fst
  refine hlim.congr' ?_
  have hev1 : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ ∧ 2 * δ < |x| := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos (abs_pos.mpr hx) two_pos)] with δ hδ
    exact ⟨hδ.1, by linarith [hδ.2]⟩
  have hev2 : ∀ᶠ R : ℝ in atTop, |x| + |x| / 2 < R :=
    Filter.eventually_gt_atTop (|x| + |x| / 2)
  filter_upwards [hev1.prod_mk hev2] with p hp
  rcases hp with ⟨⟨hδpos, h2δ⟩, hR⟩
  have hR' : |x| + p.1 < p.2 := by linarith
  have hIoo_sub : Set.Ioo (x - p.1) (x + p.1) ⊆ Set.Icc (-p.2) p.2 \ Set.Ioo (-p.1) p.1 := by
    intro ξ hξ
    refine ⟨⟨by linarith [hξ.1, neg_le_abs x], by linarith [hξ.2, le_abs_self x]⟩, ?_⟩
    intro hξ0
    have : |x| < 2 * p.1 := by
      rw [abs_lt]
      constructor <;> linarith [hξ.1, hξ.2, hξ0.1, hξ0.2]
    linarith
  have hdiff_eq :
      Set.Icc (-p.2) p.2 \ Set.Ioo (-p.1) p.1 =
        Set.Icc (-p.2) (-p.1) ∪ Set.Icc p.1 p.2 := by
    ext ξ
    simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ioo, Set.mem_union]
    constructor
    · rintro ⟨⟨hL, hU⟩, hnot⟩
      by_cases hle : ξ ≤ -p.1
      · exact Or.inl ⟨hL, hle⟩
      · right
        push Not at hle
        exact ⟨by by_contra hlt; push Not at hlt; exact hnot ⟨hle, hlt⟩, hU⟩
    · rintro (⟨hL, hU⟩ | ⟨hL, hU⟩)
      · exact ⟨⟨hL, by linarith [abs_nonneg x]⟩, fun h => by linarith [h.1]⟩
      · exact ⟨⟨by linarith [abs_nonneg x], hU⟩, fun h => by linarith [h.2]⟩
  have hdisj_sides : Disjoint (Set.Icc (-p.2) (-p.1)) (Set.Icc p.1 p.2) := by
    rw [Set.disjoint_left]
    intro ξ hL hU
    linarith [hL.2, hU.1]
  have hIntL : IntegrableOn (fun t : ℝ => 1 / t) (Set.Icc (-p.2) (-p.1)) :=
    (hf_cont.mono (fun t ht => by simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.2])).integrableOn_Icc
  have hIntU : IntegrableOn (fun t : ℝ => 1 / t) (Set.Icc p.1 p.2) :=
    (hf_cont.mono (fun t ht => by simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1])).integrableOn_Icc
  have hIntWhole : IntegrableOn (fun t : ℝ => 1 / t) (Set.Icc (-p.2) p.2 \ Set.Ioo (-p.1) p.1) := by
    rw [hdiff_eq]
    exact hIntL.union hIntU
  have hSplit :
      (∫ ξ in pvDomain {0, x} p.1 p.2, (1 : ℝ) / ξ) +
        (∫ ξ in Set.Ioo (x - p.1) (x + p.1), (1 : ℝ) / ξ) =
        ∫ ξ in Set.Icc (-p.2) p.2 \ Set.Ioo (-p.1) p.1, (1 : ℝ) / ξ := by
    have hset : pvDomain {0, x} p.1 p.2 =
        (Set.Icc (-p.2) p.2 \ Set.Ioo (-p.1) p.1) \ Set.Ioo (x - p.1) (x + p.1) := by
      rw [pvDomain_pair_eq, Set.sdiff_sdiff]
    rw [hset]
    rw [← setIntegral_union disjoint_sdiff_self_left measurableSet_Ioo
      (hIntWhole.mono_set Set.sdiff_subset) (hIntWhole.mono_set hIoo_sub)]
    rw [Set.sdiff_union_of_subset hIoo_sub]
  have hWhole :
      (∫ ξ in Set.Icc (-p.2) p.2 \ Set.Ioo (-p.1) p.1, (1 : ℝ) / ξ) = 0 := by
    rw [hdiff_eq, setIntegral_union hdisj_sides measurableSet_Icc hIntL hIntU]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [abs_nonneg x]),
      ← intervalIntegral.integral_of_le (by linarith [abs_nonneg x])]
    exact inv_odd_cancel p.1 p.2
  have hIoo_eq : (∫ ξ in Set.Ioo (x - p.1) (x + p.1), (1 : ℝ) / ξ) =
      ∫ t in (x - p.1)..(x + p.1), (1 : ℝ) / t := by
    rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hWhole, hIoo_eq] at hSplit
  linarith

private lemma pv_inv_shift (x : ℝ) (hx : x ≠ 0) :
    HasPVIntegral (fun ξ : ℝ => 1 / (ξ - x)) {0, x} 0 := by
  set f : ℝ → ℝ := fun t => 1 / (t - x)
  have hf_cont : ContinuousOn f ({x}ᶜ) := by
    refine ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const) ?_
    intro t ht
    exact sub_ne_zero.mpr ht
  have hf_bound : ∃ R0 C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, R0 ≤ |t| → ‖f t‖ ≤ C / |t - x| :=
    ⟨0, 1, zero_le_one, fun t _ => by simp [f, Real.norm_eq_abs]⟩
  have h3 : Tendsto (fun p : ℝ × ℝ => ∫ t in (-p.2)..(x - p.2), f t)
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 0) :=
    (tendsto_tail_left f x hf_bound).comp tendsto_snd
  have h4 : Tendsto (fun p : ℝ × ℝ => ∫ t in (x + p.2)..p.2, f t)
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 0) :=
    (tendsto_tail_right f x hf_bound).comp tendsto_snd
  have h5 : Tendsto (fun p : ℝ × ℝ => ∫ t in (-p.1)..p.1, f t)
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 0) :=
    (tendsto_hole_zero f x hx hf_cont).comp tendsto_fst
  have hlim : Tendsto (fun p : ℝ × ℝ =>
      (∫ t in (-p.2)..(x - p.2), f t) +
      (∫ t in (x + p.2)..p.2, f t) -
      (∫ t in (-p.1)..p.1, f t))
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 0) := by
    simpa using (h3.add h4).sub h5
  refine hlim.congr' ?_
  have hev1 : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ ∧ 2 * δ < |x| := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos (abs_pos.mpr hx) two_pos)] with δ hδ
    exact ⟨hδ.1, by linarith [hδ.2]⟩
  have hev2 : ∀ᶠ R : ℝ in atTop, |x| + |x| / 2 < R :=
    Filter.eventually_gt_atTop (|x| + |x| / 2)
  filter_upwards [hev1.prod_mk hev2] with p hp
  rcases hp with ⟨⟨hδpos, h2δ⟩, hR⟩
  have hR' : |x| + p.1 < p.2 := by linarith
  rw [integral_pvDomain_pair_decomp f x p.1 p.2 hδpos h2δ hR' hf_cont]
  have hcancel : (∫ t in (x - p.2)..(x - p.1), f t) + (∫ t in (x + p.1)..(x + p.2), f t) = 0 := by
    have hL : (∫ t in (x - p.2)..(x - p.1), f t) = ∫ u in (-p.2)..(-p.1), (1 : ℝ) / u := by
      have := intervalIntegral.integral_comp_sub_right (a := x - p.2) (b := x - p.1)
        (f := fun u : ℝ => (1 : ℝ) / u) x
      rw [show x - p.2 - x = -p.2 by ring, show x - p.1 - x = -p.1 by ring] at this
      exact this
    have hU : (∫ t in (x + p.1)..(x + p.2), f t) = ∫ u in p.1..p.2, (1 : ℝ) / u := by
      have := intervalIntegral.integral_comp_sub_right (a := x + p.1) (b := x + p.2)
        (f := fun u : ℝ => (1 : ℝ) / u) x
      rw [show x + p.1 - x = p.1 by ring, show x + p.2 - x = p.2 by ring] at this
      exact this
    rw [hL, hU]
    exact inv_odd_cancel p.1 p.2
  linarith

private lemma pv_pole_term (x : ℝ) (hx : x ≠ 0) :
    HasPVIntegral (fun ξ : ℝ => 1 / (ξ * (ξ - x))) {0, x} 0 := by
  have h1 := pv_inv_shift x hx
  have h2 := pv_inv_zero x hx
  have hlim : Tendsto (fun p : ℝ × ℝ =>
      (1 / x) * ((∫ ξ in pvDomain {0, x} p.1 p.2, (1 : ℝ) / (ξ - x)) -
        (∫ ξ in pvDomain {0, x} p.1 p.2, (1 : ℝ) / ξ)))
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (h1.sub h2)
  refine hlim.congr' ?_
  have hev1 : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  filter_upwards [hev1.prod_mk (Filter.Eventually.of_forall (fun _ => trivial))] with p hp
  have hδ : 0 < p.1 := hp.1
  have hcomp : IsCompact (pvDomain {0, x} p.1 p.2) := by
    rw [pvDomain_pair_eq]
    exact isCompact_Icc.diff (isOpen_Ioo.union isOpen_Ioo)
  have hne0 : ∀ ξ ∈ pvDomain {0, x} p.1 p.2, ξ ≠ 0 := by
    intro ξ hξ h0
    have := hξ.2 0 (Set.mem_insert _ _)
    rw [h0, sub_zero, abs_zero] at this
    linarith
  have hnex : ∀ ξ ∈ pvDomain {0, x} p.1 p.2, ξ - x ≠ 0 := by
    intro ξ hξ hsub
    have := hξ.2 x (Set.mem_insert_of_mem _ rfl)
    rw [hsub, abs_zero] at this
    linarith
  have hInt1 : IntegrableOn (fun ξ : ℝ => 1 / (ξ - x)) (pvDomain {0, x} p.1 p.2) := by
    refine ContinuousOn.integrableOn_compact hcomp ?_
    exact ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const) hnex
  have hInt2 : IntegrableOn (fun ξ : ℝ => 1 / ξ) (pvDomain {0, x} p.1 p.2) := by
    refine ContinuousOn.integrableOn_compact hcomp ?_
    exact ContinuousOn.div continuousOn_const continuousOn_id hne0
  rw [← integral_sub hInt1 hInt2, ← integral_const_mul]
  refine setIntegral_congr_fun hcomp.measurableSet (fun ξ hξ => ?_)
  have hξ0 := hne0 ξ hξ
  have hξx := hnex ξ hξ
  field_simp [hx, hξ0, hξx]
  ring

end Helpers

theorem solution (eps g : ℂ → ℂ) (sigmaSt : ℝ)
    (hhol : DifferentiableOn ℂ eps {w : ℂ | 0 < w.im})
    (hg : ContinuousOn g {w : ℂ | 0 ≤ w.im})
    (heps : ∀ w : ℂ, 0 ≤ w.im → w ≠ 0 →
      eps w = 1 + 4 * Real.pi * Complex.I * sigmaSt / w + g w)
    (hinf : Tendsto g (Bornology.cobounded ℂ ⊓ 𝓟 {w : ℂ | 0 ≤ w.im}) (𝓝 0)) :
    ∀ x : ℝ, x ≠ 0 →
      HasPVIntegral (fun ξ => (eps ξ).im / Real.pi / (ξ - x)) {0, x} ((eps x).re - 1) ∧
      HasPVIntegral (fun ξ => -((eps ξ).re - 1) / Real.pi / (ξ - x)) {0, x}
        ((eps x).im - 4 * Real.pi * sigmaSt / x) := by
  have hg_hol : DifferentiableOn ℂ g {w : ℂ | 0 < w.im} := by
    have hdiff_sub : DifferentiableOn ℂ
        (fun w : ℂ => eps w - (1 + 4 * Real.pi * Complex.I * sigmaSt / w)) {w : ℂ | 0 < w.im} := by
      refine hhol.sub ?_
      refine (differentiableOn_const _).add ?_
      refine (differentiableOn_const _).div differentiableOn_id ?_
      intro w hw h0
      simp only [Set.mem_ofPred_eq] at hw
      rw [h0, zero_im] at hw
      linarith
    refine hdiff_sub.congr (fun w hw => ?_)
    have hw_ne : w ≠ 0 := by
      intro h0
      simp only [Set.mem_ofPred_eq] at hw
      rw [h0, zero_im] at hw
      linarith
    have := heps w (le_of_lt hw) hw_ne
    linear_combination -this
  intro x hx
  have hcmplx := pv_g_complex g hg_hol hg hinf x hx
  have heps_real : ∀ ξ : ℝ, ξ ≠ 0 →
      (eps ξ).re - 1 = (g ξ).re ∧
      (eps ξ).im = 4 * Real.pi * sigmaSt / ξ + (g ξ).im := by
    intro ξ hξ
    have hξc : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ
    have h := heps (ξ : ℂ) (by simp) hξc
    have hterm : (4 * (Real.pi : ℂ) * I * (sigmaSt : ℂ) / (ξ : ℂ)) =
        ((4 * Real.pi * sigmaSt / ξ : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [hterm] at h
    constructor
    · have := congrArg Complex.re h
      simp at this
      linarith
    · have := congrArg Complex.im h
      simp at this
      linarith
  have hx_re : (eps x).re - 1 = (g x).re := (heps_real x hx).1
  have hx_im : (eps x).im - 4 * Real.pi * sigmaSt / x = (g x).im := by
    linarith [(heps_real x hx).2]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  -- Extract real and imaginary parts of `pv_g_complex`
  have hpv_g_im : HasPVIntegral (fun ξ : ℝ => (g ξ).im / Real.pi / (ξ - x)) {0, x} (g x).re := by
    have hlim : Tendsto (fun p : ℝ × ℝ =>
        ((∫ ξ in pvDomain {0, x} p.1 p.2, g ξ / (ξ - x)).im) / Real.pi)
        (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 (g x).re) := by
      have h1 := (Complex.continuous_im.continuousAt.tendsto.comp hcmplx).div_const Real.pi
      have hval : (I * ((Real.pi : ℂ) * g x)).im / Real.pi = (g x).re := by
        simp [mul_im, mul_re]
      rwa [hval] at h1
    refine hlim.congr' ?_
    have hev1 : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
    filter_upwards [hev1.prod_mk (Filter.Eventually.of_forall (fun _ => trivial))] with p hp
    have hδ : 0 < p.1 := hp.1
    have hcomp : IsCompact (pvDomain {0, x} p.1 p.2) := by
      rw [pvDomain_pair_eq]
      exact isCompact_Icc.diff (isOpen_Ioo.union isOpen_Ioo)
    have hnex : ∀ ξ ∈ pvDomain {0, x} p.1 p.2, (ξ : ℂ) - (x : ℂ) ≠ 0 := by
      intro ξ hξ hsub
      have hsub' : ξ - x = 0 := by exact_mod_cast hsub
      have := hξ.2 x (Set.mem_insert_of_mem _ rfl)
      rw [hsub', abs_zero] at this
      linarith
    have hInt : IntegrableOn (fun ξ : ℝ => g ξ / (ξ - x)) (pvDomain {0, x} p.1 p.2) := by
      refine ContinuousOn.integrableOn_compact hcomp ?_
      refine ContinuousOn.div ?_ ?_ hnex
      · exact hg.comp Complex.continuous_ofReal.continuousOn (fun t _ => by simp)
      · exact (Complex.continuous_ofReal.sub continuous_const).continuousOn
    rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hInt]
    rw [← MeasureTheory.integral_div]
    refine setIntegral_congr_fun hcomp.measurableSet (fun ξ _ => ?_)
    simp only [Complex.imCLM_apply]
    rw [← Complex.ofReal_sub, Complex.div_ofReal_im]
    ring
  have hpv_g_re : HasPVIntegral (fun ξ : ℝ => -(g ξ).re / Real.pi / (ξ - x)) {0, x} (g x).im := by
    have hlim : Tendsto (fun p : ℝ × ℝ =>
        -((∫ ξ in pvDomain {0, x} p.1 p.2, g ξ / (ξ - x)).re) / Real.pi)
        (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 (g x).im) := by
      have h1 := ((Complex.continuous_re.continuousAt.tendsto.comp hcmplx).neg).div_const Real.pi
      have hval : -((I * ((Real.pi : ℂ) * g x)).re) / Real.pi = (g x).im := by
        simp [mul_im, mul_re]
      rwa [hval] at h1
    refine hlim.congr' ?_
    have hev1 : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
    filter_upwards [hev1.prod_mk (Filter.Eventually.of_forall (fun _ => trivial))] with p hp
    have hδ : 0 < p.1 := hp.1
    have hcomp : IsCompact (pvDomain {0, x} p.1 p.2) := by
      rw [pvDomain_pair_eq]
      exact isCompact_Icc.diff (isOpen_Ioo.union isOpen_Ioo)
    have hnex : ∀ ξ ∈ pvDomain {0, x} p.1 p.2, (ξ : ℂ) - (x : ℂ) ≠ 0 := by
      intro ξ hξ hsub
      have hsub' : ξ - x = 0 := by exact_mod_cast hsub
      have := hξ.2 x (Set.mem_insert_of_mem _ rfl)
      rw [hsub', abs_zero] at this
      linarith
    have hInt : IntegrableOn (fun ξ : ℝ => g ξ / (ξ - x)) (pvDomain {0, x} p.1 p.2) := by
      refine ContinuousOn.integrableOn_compact hcomp ?_
      refine ContinuousOn.div ?_ ?_ hnex
      · exact hg.comp Complex.continuous_ofReal.continuousOn (fun t _ => by simp)
      · exact (Complex.continuous_ofReal.sub continuous_const).continuousOn
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hInt]
    rw [← MeasureTheory.integral_neg, ← MeasureTheory.integral_div]
    refine setIntegral_congr_fun hcomp.measurableSet (fun ξ _ => ?_)
    simp only [Complex.reCLM_apply]
    rw [← Complex.ofReal_sub, Complex.div_ofReal_re]
    ring
  constructor
  · -- First conjunct: Im(eps)
    rw [hx_re]
    have hpole := pv_pole_term x hx
    have hcomb : Tendsto (fun p : ℝ × ℝ =>
        (4 * sigmaSt) * (∫ ξ in pvDomain {0, x} p.1 p.2, 1 / (ξ * (ξ - x))) +
        (∫ ξ in pvDomain {0, x} p.1 p.2, (g ξ).im / Real.pi / (ξ - x)))
        (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 (g x).re) := by
      simpa using (tendsto_const_nhds.mul hpole).add hpv_g_im
    refine hcomb.congr' ?_
    have hev1 : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
    filter_upwards [hev1.prod_mk (Filter.Eventually.of_forall (fun _ => trivial))] with p hp
    have hδ : 0 < p.1 := hp.1
    have hcomp : IsCompact (pvDomain {0, x} p.1 p.2) := by
      rw [pvDomain_pair_eq]
      exact isCompact_Icc.diff (isOpen_Ioo.union isOpen_Ioo)
    have hne0 : ∀ ξ ∈ pvDomain {0, x} p.1 p.2, ξ ≠ 0 := by
      intro ξ hξ h0
      have := hξ.2 0 (Set.mem_insert _ _)
      rw [h0, sub_zero, abs_zero] at this
      linarith
    have hnex : ∀ ξ ∈ pvDomain {0, x} p.1 p.2, ξ - x ≠ 0 := by
      intro ξ hξ hsub
      have := hξ.2 x (Set.mem_insert_of_mem _ rfl)
      rw [hsub, abs_zero] at this
      linarith
    have hInt1 : IntegrableOn (fun ξ : ℝ => 4 * sigmaSt * (1 / (ξ * (ξ - x))))
        (pvDomain {0, x} p.1 p.2) := by
      refine ContinuousOn.integrableOn_compact hcomp ?_
      refine continuousOn_const.mul (ContinuousOn.div continuousOn_const
        (continuousOn_id.mul (continuousOn_id.sub continuousOn_const)) ?_)
      intro ξ hξ
      exact mul_ne_zero (hne0 ξ hξ) (hnex ξ hξ)
    have hInt2 : IntegrableOn (fun ξ : ℝ => (g ξ).im / Real.pi / (ξ - x))
        (pvDomain {0, x} p.1 p.2) := by
      refine ContinuousOn.integrableOn_compact hcomp ?_
      refine ContinuousOn.div ?_ (continuousOn_id.sub continuousOn_const) hnex
      exact (Complex.continuous_im.comp_continuousOn
        (hg.comp Complex.continuous_ofReal.continuousOn (fun t _ => by simp))).div_const _
    rw [← MeasureTheory.integral_const_mul, ← integral_add hInt1 hInt2]
    refine setIntegral_congr_fun hcomp.measurableSet (fun ξ hξ => ?_)
    have hξ0 := hne0 ξ hξ
    have hξx := hnex ξ hξ
    rw [(heps_real ξ hξ0).2]
    field_simp [hpi_ne, hξ0, hξx]
  · -- Second conjunct: -(Re(eps) - 1)
    rw [hx_im]
    refine hpv_g_re.congr' ?_
    have hev1 : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
    filter_upwards [hev1.prod_mk (Filter.Eventually.of_forall (fun _ => trivial))] with p hp
    have hδ : 0 < p.1 := hp.1
    have hcomp : IsCompact (pvDomain {0, x} p.1 p.2) := by
      rw [pvDomain_pair_eq]
      exact isCompact_Icc.diff (isOpen_Ioo.union isOpen_Ioo)
    refine setIntegral_congr_fun hcomp.measurableSet (fun ξ hξ => ?_)
    have hξ0 : ξ ≠ 0 := by
      intro h0
      have := hξ.2 0 (Set.mem_insert _ _)
      rw [h0, sub_zero, abs_zero] at this
      linarith
    rw [(heps_real ξ hξ0).1]
