-- Prove2me | solution 1 for Loeffen2008.Full.erlang_scale_formula
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-01T03:27:15.114673+00:00
-- url     : https://prove2.me/submissions/2627ce83-dc55-47e4-b102-88ad1df14f80

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false


section -- ErlangAux


open Set MeasureTheory Polynomial
open scoped BigOperators
noncomputable section

namespace ErlangScale

theorem partialFractions (a K : ℂ) (θ : Fin 4 → ℂ)
    (hinj : Function.Injective θ) (z : ℂ) (hz : ∀ j, z ≠ θ j) :
    (a + z)^2 / (K * ∏ j, (z - θ j)) =
      ∑ j, ((a + θ j)^2 / (K * ∏ k ∈ Finset.univ.erase j, (θ j - θ k))) / (z - θ j) := by
  let p : ℂ[X] := (C a + X)^2
  have hp : p.degree < (Finset.univ : Finset (Fin 4)).card := by
    dsimp [p]
    rw [Polynomial.degree_pow, Polynomial.degree_add_eq_right_of_degree_lt]
    · norm_num
    · exact lt_of_le_of_lt (degree_C_le) (by simp)
  have hi : p = Lagrange.interpolate Finset.univ θ (fun j => p.eval (θ j)) :=
    Lagrange.eq_interpolate hinj.injOn hp
  have he := Lagrange.eval_interpolate_not_at_node (s := Finset.univ) (v := θ)
    (x := z) (fun j => p.eval (θ j)) (fun j _ => hz j)
  rw [← hi, Lagrange.eval_nodal] at he
  simp only [p, eval_pow, eval_add, eval_C, eval_X] at he
  rw [he, mul_comm K, mul_div_mul_left _ _]
  · rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Lagrange.nodalWeight, ← Finset.prod_inv_distrib, div_eq_mul_inv, mul_inv_rev]
    ring
  · exact Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hz j)

theorem termLaplace (c z : ℂ) (s : ℝ) (hs : z.re < s) :
    IntegrableOn (fun x : ℝ => Real.exp (-(s*x)) * (c * Complex.exp (z*(x:ℂ))).re) (Ioi 0) ∧
    (∫ x : ℝ in Ioi 0, Real.exp (-(s*x)) * (c * Complex.exp (z*(x:ℂ))).re) =
      (c / ((s:ℂ) - z)).re := by
  have h : (z - (s:ℂ)).re < 0 := by simp [Complex.sub_re, sub_neg.mpr hs]
  have hcz := (integrableOn_exp_mul_complex_Ioi h 0).const_mul c
  have hre : (fun x : ℝ => Real.exp (-(s*x)) * (c * Complex.exp (z*(x:ℂ))).re) =
      fun x : ℝ => (c * Complex.exp ((z - (s:ℂ))*(x:ℂ))).re := by
    funext x
    rw [sub_mul, sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp]
    conv_rhs => arg 1; rw [mul_comm (Complex.exp (z * (x:ℂ))), mul_left_comm c]
    rw [Complex.re_ofReal_mul]
  rw [hre]
  refine ⟨hcz.re, ?_⟩
  have hInt := integral_re hcz
  change (∫ x : ℝ in Ioi 0, (c * Complex.exp ((z - (s:ℂ))*(x:ℂ))).re) =
    (∫ x : ℝ in Ioi 0, c * Complex.exp ((z - (s:ℂ))*(x:ℂ))).re at hInt
  rw [hInt, integral_const_mul, integral_exp_mul_complex_Ioi h]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_eq_mul_inv, neg_one_mul]
  rw [← inv_neg, neg_sub]

theorem sumLaplace (d θ : Fin 4 → ℂ) (s : ℝ) (hs : ∀ j, (θ j).re < s) :
    IntegrableOn (fun x : ℝ => Real.exp (-(s*x)) *
      (∑ j, d j * Complex.exp (θ j*(x:ℂ))).re) (Ioi 0) ∧
    (∫ x : ℝ in Ioi 0, Real.exp (-(s*x)) *
      (∑ j, d j * Complex.exp (θ j*(x:ℂ))).re) =
      (∑ j, d j / ((s:ℂ) - θ j)).re := by
  simp only [Complex.re_sum, Finset.mul_sum]
  refine ⟨integrable_finsetSum _ (fun j _ => (termLaplace (d j) (θ j) s (hs j)).1), ?_⟩
  rw [integral_finsetSum _ (fun j _ => (termLaplace (d j) (θ j) s (hs j)).1)]
  exact Finset.sum_congr rfl fun j _ => (termLaplace (d j) (θ j) s (hs j)).2

end ErlangScale

end

section -- ErlangUnique


open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
noncomputable section

namespace ErlangScale

theorem ext_of_local_mgf {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ s : ℝ, s < 1 → Integrable (fun x : ℝ => Real.exp (s*x)) μ)
    (hν : ∀ s : ℝ, s < 1 → Integrable (fun x : ℝ => Real.exp (s*x)) ν)
    (hm : ∀ s : ℝ, s < 1 → mgf id μ s = mgf id ν s) : μ = ν := by
  let H : Set ℂ := Complex.reLm ⁻¹' Iio 1
  have ha (ρ : Measure ℝ)
      (hρ : ∀ s : ℝ, s < 1 → Integrable (fun x : ℝ => Real.exp (s*x)) ρ) :
      AnalyticOnNhd ℂ (complexMGF id ρ) H := by
    apply analyticOnNhd_complexMGF.mono
    intro z hz
    have hsub : Iio 1 ⊆ integrableExpSet id ρ := fun s hs => hρ s hs
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (Iio_mem_nhds hz) hsub)
  have hf : ∃ᶠ s : ℝ in 𝓝[≠] 0, complexMGF id μ s = complexMGF id ν s := by
    have hsmall : ∀ᶠ s : ℝ in 𝓝[≠] 0, s < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    exact (hsmall.mono fun s hs => by simp only [complexMGF_ofReal, hm s hs]).frequently
  rw [frequently_iff_seq_forall] at hf
  obtain ⟨xs, hxs, hval⟩ := hf
  have hc : Set.EqOn (complexMGF id μ) (complexMGF id ν) H := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (ha μ hμ) (ha ν hν)
      ((convex_Iio (1:ℝ)).linear_preimage Complex.reLm).isPreconnected
      (z₀ := (0:ℂ)) (show (0:ℂ).re < 1 by simp) ?_
    rw [frequently_iff_seq_forall]
    refine ⟨fun n => (xs n : ℂ), ?_, hval⟩
    rw [tendsto_nhdsWithin_iff] at hxs ⊢
    constructor
    · simpa only [Complex.ofReal_zero] using (tendsto_ofReal_iff (x := 0)).2 hxs.1
    · simpa using hxs.2
  apply Measure.ext_of_charFun
  funext s
  have hz : (s:ℂ) * Complex.I ∈ H := show ((s:ℂ) * Complex.I).re < 1 by simp
  have h := hc hz
  rw [charFun_apply_real, charFun_apply_real]
  simpa only [complexMGF, id_eq, mul_assoc, mul_left_comm Complex.I, mul_comm Complex.I] using h

theorem unique_of_laplace (f : ℝ → ℝ) (hf : ContinuousOn f (Ici 0)) (R : ℝ)
    (h : ∀ t : ℝ, R < t →
      IntegrableOn (fun x => Real.exp (-(t*x)) * f x) (Ioi 0) ∧
      (∫ x in Ioi 0, Real.exp (-(t*x)) * f x) = 0) :
    EqOn f 0 (Ici 0) := by
  let m := (volume : Measure ℝ).restrict (Ioi 0)
  let b := R+1
  let d : ℝ → ℝ := fun x => Real.exp (-(b*x))*f x
  let p : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (d x)
  let n : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (-d x)
  let μ := m.withDensity p
  let ν := m.withDensity n
  have hd : Integrable d m := (h b (by dsimp [b]; linarith)).1
  have hp : AEMeasurable p m := hd.aemeasurable.ennreal_ofReal
  have hn : AEMeasurable n m := hd.aemeasurable.neg.ennreal_ofReal
  have hpf : ∀ᵐ x ∂m, p x < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hnf : ∀ᵐ x ∂m, n x < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hp_expr (s x : ℝ) :
      (p x).toReal • Real.exp (s*x) = max (Real.exp (-((b-s)*x))*f x) 0 := by
    rw [smul_eq_mul, mul_comm, show (p x).toReal = max (d x) 0 from ENNReal.toReal_ofReal',
      mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_zero]
    simp only [d, ← mul_assoc, ← Real.exp_add]
    congr 3
    ring
  have hn_expr (s x : ℝ) :
      (n x).toReal • Real.exp (s*x) = max (-(Real.exp (-((b-s)*x))*f x)) 0 := by
    rw [smul_eq_mul, mul_comm, show (n x).toReal = max (-d x) 0 from ENNReal.toReal_ofReal',
      mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_zero, mul_neg]
    simp only [d, ← mul_assoc, ← Real.exp_add]
    congr 4
    ring
  have hpi (s : ℝ) (hs : s < 1) : Integrable (fun x : ℝ => Real.exp (s*x)) μ := by
    rw [show μ = m.withDensity p from rfl, integrable_withDensity_iff_integrable_smul₀' hp hpf]
    simp_rw [hp_expr]
    exact (h (b-s) (by dsimp [b]; linarith)).1.pos_part
  have hni (s : ℝ) (hs : s < 1) : Integrable (fun x : ℝ => Real.exp (s*x)) ν := by
    rw [show ν = m.withDensity n from rfl, integrable_withDensity_iff_integrable_smul₀' hn hnf]
    simp_rw [hn_expr]
    exact (h (b-s) (by dsimp [b]; linarith)).1.neg_part
  have mfin : IsFiniteMeasure μ := (integrable_const_iff_isFiniteMeasure one_ne_zero).mp
    (by simpa using hpi 0 zero_lt_one : Integrable (fun _ : ℝ => (1:ℝ)) μ)
  have nfin : IsFiniteMeasure ν := (integrable_const_iff_isFiniteMeasure one_ne_zero).mp
    (by simpa using hni 0 zero_lt_one : Integrable (fun _ : ℝ => (1:ℝ)) ν)
  have heq : μ = ν := by
    apply ext_of_local_mgf hpi hni
    intro s hs
    unfold mgf μ ν
    simp only [id_eq]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hp hpf,
      integral_withDensity_eq_integral_toReal_smul₀ hn hnf]
    simp_rw [hp_expr, hn_expr]
    have hz := h (b-s) (by dsimp [b]; linarith)
    have hsplit (y : ℝ) : max y 0 - max (-y) 0 = y := by
      by_cases hy : 0 ≤ y <;> simp [max_eq_left, max_eq_right, hy] <;> linarith
    apply sub_eq_zero.mp
    rw [← integral_sub hz.1.pos_part hz.1.neg_part]
    simpa only [hsplit] using hz.2
  have hae : p =ᵐ[m] n := (withDensity_eq_iff_of_sigmaFinite hp hn).mp heq
  have hzero : f =ᵐ[m] 0 := by
    filter_upwards [hae] with x hx
    have hmax := congrArg ENNReal.toReal hx
    change max (d x) 0 = max (-d x) 0 at hmax
    have hd0 : d x = 0 := by
      by_cases hy : 0 ≤ d x
      · rwa [max_eq_left hy, max_eq_right (neg_nonpos.mpr hy)] at hmax
      · rw [max_eq_right (le_of_not_ge hy), max_eq_left (by linarith)] at hmax
        linarith
    exact (mul_eq_zero.mp hd0).resolve_left (Real.exp_ne_zero _)
  apply Measure.eqOn_of_ae_eq (μ := volume) (s := Ici (0:ℝ)) _ hf continuousOn_const
  · simpa only [interior_Ici, closure_Ioi] using (subset_rfl : Ici (0:ℝ) ⊆ Ici (0:ℝ))
  · rwa [← restrict_Ioi_eq_restrict_Ici] 
end ErlangScale

end

section -- ErlangMain

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

namespace ErlangScale

theorem erlang_formula_checked
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (c l α σ : ℝ) (hl : 0 < l) (hα : 0 < α) (hσ : 0 < σ)
    (hψ : ∀ u : ℝ, 0 ≤ u →
      X.ψ u = c*u-l+l*α^2/(α+u)^2+σ^2*u^2/2)
    (θ : Fin 4 → ℂ) (hdist : Function.Injective θ)
    (hfactor : ∀ u : ℂ,
      ((c:ℂ)*u-(l:ℂ)-(q:ℂ)+(σ:ℂ)^2*u^2/2)*((α:ℂ)+u)^2 +
        (l:ℂ)*(α:ℂ)^2 =
      (σ:ℂ)^2/2 * ∏ j, (u-θ j)) :
    ∀ x : ℝ, 0 ≤ x →
      W x = (∑ j : Fin 4,
        ((α:ℂ)+θ j)^2 /
          ((σ:ℂ)^2/2 * ∏ k ∈ Finset.univ.erase j, (θ j-θ k)) *
          Complex.exp (θ j*(x:ℂ))).re := by
  let K : ℝ := σ^2/2
  let A : ℝ := q+l+|c|+1
  let R : ℝ := max (max 1 (A/K)) (∑ j, |(θ j).re|)
  let D : Fin 4 → ℂ := fun j =>
    ((α:ℂ)+θ j)^2 / ((σ:ℂ)^2/2 * ∏ k ∈ Finset.univ.erase j, (θ j-θ k))
  let F : ℝ → ℝ := fun x => (∑ j, D j * Complex.exp (θ j*(x:ℂ))).re
  have hK : 0 < K := by dsimp [K]; positivity
  have hF : Continuous F := by unfold F; fun_prop
  have hz : EqOn (fun x => W x - F x) 0 (Ici 0) := by
    apply unique_of_laplace _ (hW.2.2.1.sub hF.continuousOn) R
    intro t ht
    have h₁ : 1 < t := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt ht)
    have ht0 : 0 ≤ t := by linarith
    have hₐ : A/K < t := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt ht)
    have hAt : A < K*t := by simpa only [mul_comm] using (div_lt_iff₀ hK).mp hₐ
    have hθ (j : Fin 4) : (θ j).re < t := by
      calc
        (θ j).re ≤ |(θ j).re| := le_abs_self _
        _ ≤ ∑ i, |(θ i).re| := Finset.single_le_sum (f := fun i : Fin 4 => |(θ i).re|)
          (fun i _ => abs_nonneg _) (Finset.mem_univ j)
        _ ≤ R := le_max_right _ _
        _ < t := ht
    have hpos : q < X.ψ t := by
      have hnonneg : 0 ≤ l*α^2/(α+t)^2 := by positivity
      have hAt2 : A*t < K*t*t := mul_lt_mul_of_pos_right hAt (by linarith)
      have hc : 0 ≤ (c+|c|)*t := mul_nonneg (by linarith [neg_abs_le c]) ht0
      have hqlt : q+l+1 ≤ (q+l+1)*t := le_mul_of_one_le_right (by positivity) h₁.le
      rw [hψ t ht0]
      change q < c*t-l + l*α^2/(α+t)^2 + σ^2*t^2/2
      dsimp [A, K] at hAt2
      nlinarith only [hAt2, hc, hqlt, hnonneg]
    have hw := hW.2.2.2.2 t ht0 hpos
    have hFint := sumLaplace D θ t hθ
    have habs : (α:ℂ)+(t:ℂ) ≠ 0 := by
      rw [← Complex.ofReal_add, Complex.ofReal_ne_zero]
      exact (add_pos_of_pos_of_nonneg hα ht0).ne'
    have hnc (j : Fin 4) : (t:ℂ) ≠ θ j := by
      intro h
      have hre := congrArg Complex.re h
      simp only [Complex.ofReal_re] at hre
      exact (hθ j).ne hre.symm
    have hfrac := partialFractions (α:ℂ) ((σ:ℂ)^2/2) θ hdist (t:ℂ) hnc
    have hp := hfactor (t:ℂ)
    have hcψ : ((X.ψ t-q:ℝ):ℂ) =
        (c:ℂ)*(t:ℂ)-(l:ℂ)+(l:ℂ)*(α:ℂ)^2/((α:ℂ)+(t:ℂ))^2 +
          (σ:ℂ)^2*(t:ℂ)^2/2-(q:ℂ) := by
      rw [hψ t ht0]
      push_cast
      ring
    have hp' : ((X.ψ t-q:ℝ):ℂ) * ((α:ℂ)+(t:ℂ))^2 =
        (σ:ℂ)^2/2 * ∏ j, ((t:ℂ)-θ j) := by
      rw [hcψ, ← hp]
      field_simp
      <;> ring
    have hfrac' : (∑ j, D j / ((t:ℂ)-θ j)).re = (X.ψ t-q)⁻¹ := by
      change (∑ j, (((α:ℂ)+θ j)^2 /
        ((σ:ℂ)^2/2 * ∏ k ∈ Finset.univ.erase j, (θ j-θ k))) / ((t:ℂ)-θ j)).re = _
      rw [← hfrac, ← hp', mul_comm ((X.ψ t-q:ℝ):ℂ)]
      nth_rw 1 [← mul_one (((α:ℂ)+(t:ℂ))^2)]
      rw [mul_div_mul_left _ _ (pow_ne_zero 2 habs)]
      norm_cast <;> simp only [one_div]
    have hF' : ∫ x in Ioi 0, Real.exp (-(t*x)) * F x = (X.ψ t-q)⁻¹ :=
      hFint.2.trans hfrac'
    have hfsub : (fun x => Real.exp (-(t*x)) * (W x - F x)) =
        fun x => Real.exp (-(t*x)) * W x - Real.exp (-(t*x)) * F x :=
      funext fun _ => mul_sub _ _ _
    simp only [Pi.sub_apply]
    rw [hfsub]
    refine ⟨hw.1.sub hFint.1, ?_⟩
    rw [integral_sub hw.1 hFint.1, hw.2, hF', sub_self]
  intro x hx
  exact sub_eq_zero.mp (hz hx)

end ErlangScale

end

theorem _root_.solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (c l α σ : ℝ) (hl : 0 < l) (hα : 0 < α) (hσ : 0 < σ)
    (hψ : ∀ u : ℝ, 0 ≤ u →
      X.ψ u = c*u-l+l*α^2/(α+u)^2+σ^2*u^2/2)
    (θ : Fin 4 → ℂ) (hdist : Function.Injective θ)
    (hfactor : ∀ u : ℂ,
      ((c:ℂ)*u-(l:ℂ)-(q:ℂ)+(σ:ℂ)^2*u^2/2)*((α:ℂ)+u)^2 +
        (l:ℂ)*(α:ℂ)^2 =
      (σ:ℂ)^2/2 * ∏ j, (u-θ j)) :
    ∀ x : ℝ, 0 ≤ x →
      W x = (∑ j : Fin 4,
        ((α:ℂ)+θ j)^2 /
          ((σ:ℂ)^2/2 * ∏ k ∈ Finset.univ.erase j, (θ j-θ k)) *
          Complex.exp (θ j*(x:ℂ))).re := ErlangScale.erlang_formula_checked X hX hcomplete q hq W hW c l α σ hl hα hσ hψ θ hdist hfactor
