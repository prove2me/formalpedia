-- Prove2me | solution 1 for AMPLowDeg.RankOne.eq_a_2c
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:45:36.870352+00:00
-- url     : https://prove2.me/submissions/53dd259e-3c4f-4636-969a-734e46e605fb

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib
import Theorems.hex_03.hex_cd.Thm_AMPLowDeg_RankOne_bayes_chan
import Theorems.hex_20.hex_7c.Thm_AMPLowDeg_RankOne_post_regular
import Theorems.hex_78.hex_a9.Thm_AMPLowDeg_RankOne_mi_hasDerivAt_pos
import Theorems.hex_58.hex_13.Thm_AMPLowDeg_RankOne_scalarF_hasDerivAt_pos
import Theorems.hex_2b.hex_a0.Thm_InformationTheory_klDiv_compProd_self_eq_lintegral
import Theorems.hex_98.hex_22.Thm_BanditAlgorithm_klDiv_gaussianReal_same_variance

open MeasureTheory ProbabilityTheory Filter Topology InformationTheory
open Classical

namespace AMPLD_FS2
open AMPLowDeg.RankOne

lemma one_add_pow_le (m : ℕ) (x : ℝ) (hx : 0 ≤ x) : (1 + x) ^ m ≤ 2 ^ m * (1 + x ^ m) := by
  rcases le_total x 1 with h | h
  · calc (1 + x) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ ≤ 2 ^ m * (1 + x ^ m) := by
        have : 0 ≤ x ^ m := pow_nonneg hx m
        nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) m]
  · calc (1 + x) ^ m ≤ (2 * x) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ = 2 ^ m * x ^ m := mul_pow _ _ _
      _ ≤ 2 ^ m * (1 + x ^ m) := by
        have := pow_pos (show (0:ℝ) < 2 by norm_num) m
        nlinarith

lemma gauss_abs_pow (m : ℕ) : Integrable (fun z : ℝ => |z| ^ m) (gaussianReal 0 1) := by
  have h : MemLp (id : ℝ → ℝ) ((m : NNReal) : ENNReal) (gaussianReal 0 1) := memLp_id_gaussianReal _
  have h' : MemLp (id : ℝ → ℝ) (m : ENNReal) (gaussianReal 0 1) := by simpa using h
  simpa [Real.norm_eq_abs] using h'.integrable_norm_pow'

lemma int_one_add_pow (ν : Measure ℝ) [IsProbabilityMeasure ν] (m : ℕ)
    (h : Integrable (fun x : ℝ => |x| ^ m) ν) : Integrable (fun x : ℝ => (1 + |x|) ^ m) ν := by
  refine Integrable.mono' (((integrable_const (1:ℝ)).add h).const_mul (2 ^ m))
    (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact one_add_pow_le m |x| (abs_nonneg x)

noncomputable def P (m : ℕ) (p : ℝ × ℝ) : ℝ := ((1 + |p.1|) * (1 + |p.2|)) ^ m

lemma P_one_le (m : ℕ) (p : ℝ × ℝ) : 1 ≤ P m p := by
  unfold P; apply one_le_pow₀
  nlinarith [abs_nonneg p.1, abs_nonneg p.2, mul_nonneg (abs_nonneg p.1) (abs_nonneg p.2)]

lemma P_add (m n : ℕ) (p : ℝ × ℝ) : P (m + n) p = P m p * P n p := by unfold P; rw [pow_add]

lemma intP (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) (m : ℕ) :
    Integrable (P m) (π.prod (gaussianReal 0 1)) := by
  have := (int_one_add_pow π m (hmom m)).mul_prod (int_one_add_pow _ m (gauss_abs_pow m))
  refine this.congr (ae_of_all _ fun p => ?_)
  simp [P, mul_pow]

lemma int_of_le_P (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) {f : ℝ × ℝ → ℝ}
    (hf : AEStronglyMeasurable f (π.prod (gaussianReal 0 1))) (C : ℝ) (m : ℕ)
    (hb : ∀ p, |f p| ≤ C * P m p) : Integrable f (π.prod (gaussianReal 0 1)) :=
  Integrable.mono' ((intP π hmom m).const_mul C) hf (ae_of_all _ fun p => by
    rw [Real.norm_eq_abs]; exact hb p)

lemma lin_le (a b x y : ℝ) :
    1 + |a * x + b * y| ≤ (1 + |a|) * (1 + |b|) * ((1 + |x|) * (1 + |y|)) := by
  have h1 : |a * x + b * y| ≤ |a| * |x| + |b| * |y| := by
    rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
  have ha := abs_nonneg a; have hb := abs_nonneg b
  have hx := abs_nonneg x; have hy := abs_nonneg y
  have e : (1 + |a|) * (1 + |b|) * ((1 + |x|) * (1 + |y|)) =
      ((1 + |a|) * (1 + |x|)) * ((1 + |b|) * (1 + |y|)) := by ring
  have h2 : 1 + |a| * |x| ≤ (1 + |a|) * (1 + |x|) := by nlinarith
  have h3 : 1 + |b| * |y| ≤ (1 + |b|) * (1 + |y|) := by nlinarith
  have h4 : 0 ≤ |a| * |x| := mul_nonneg ha hx
  have h5 : 0 ≤ |b| * |y| := mul_nonneg hb hy
  rw [e]; nlinarith [mul_le_mul h2 h3 (by linarith) (by positivity)]

lemma lin_pow_le (a b x y : ℝ) (m : ℕ) :
    (1 + |a * x + b * y|) ^ m ≤ ((1 + |a|) * (1 + |b|)) ^ m * P m (x, y) := by
  unfold P; rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by simpa [mul_assoc] using lin_le a b x y) m

/-- transfer from the `n = 1` channel law to `π ⊗ 𝒩(0,1)` -/
lemma transfer (π : Measure ℝ) [IsProbabilityMeasure π] (f : ℝ × ℝ → ℝ) :
    ∫ w, f (w.1 0, w.2 0) ∂(chanLaw π 1) = ∫ p, f p ∂(π.prod (gaussianReal 0 1)) := by
  have hmp : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ)
      (MeasurableEquiv.funUnique (Fin 1) ℝ)) (chanLaw π 1) (π.prod (gaussianReal 0 1)) :=
    (measurePreserving_funUnique π (Fin 1)).prod (measurePreserving_funUnique _ (Fin 1))
  exact hmp.integral_comp' f


lemma integral_post (π : Measure ℝ) (s h : ℝ) (g : ℝ → ℝ) :
    ∫ x, g x ∂(post π s h) = (∫ x, g x * Real.exp (h * x - s * x ^ 2 / 2) ∂π) / Zpart π s h := by
  rw [show post π s h = π.tilted (fun x => h * x - s * x ^ 2 / 2) from rfl, integral_tilted]
  simp only [smul_eq_mul]
  rw [← integral_div]; congr 1; funext x; unfold Zpart; ring

lemma sq_int_le (P : Measure ℝ) [IsProbabilityMeasure P] (f : ℝ → ℝ) (h1 : Integrable f P)
    (h2 : Integrable (fun x => f x ^ 2) P) : (∫ x, f x ∂P) ^ 2 ≤ ∫ x, f x ^ 2 ∂P := by
  set c := ∫ x, f x ∂P
  have hI : Integrable (fun x => f x ^ 2 - 2 * c * f x) P := h2.sub (h1.const_mul _)
  have hJ : Integrable (fun x => 2 * c * f x) P := h1.const_mul _
  have e : ∫ x, (f x - c) ^ 2 ∂P = ∫ x, f x ^ 2 ∂P - c ^ 2 := by
    have e1 : ∀ x, (f x - c) ^ 2 = (f x ^ 2 - 2 * c * f x) + c ^ 2 := fun x => by ring
    simp_rw [e1]
    rw [integral_add hI (integrable_const _), integral_sub h2 hJ, integral_const_mul, integral_const]
    simp; ring
  have := integral_nonneg (μ := P) (f := fun x => (f x - c) ^ 2) (fun x => sq_nonneg _)
  linarith

lemma sq_int_le' (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P] (f : ℝ × ℝ → ℝ) (h1 : Integrable f P)
    (h2 : Integrable (fun x => f x ^ 2) P) : (∫ x, f x ∂P) ^ 2 ≤ ∫ x, f x ^ 2 ∂P := by
  set c := ∫ x, f x ∂P
  have hI : Integrable (fun x => f x ^ 2 - 2 * c * f x) P := h2.sub (h1.const_mul _)
  have hJ : Integrable (fun x => 2 * c * f x) P := h1.const_mul _
  have e : ∫ x, (f x - c) ^ 2 ∂P = ∫ x, f x ^ 2 ∂P - c ^ 2 := by
    have e1 : ∀ x, (f x - c) ^ 2 = (f x ^ 2 - 2 * c * f x) + c ^ 2 := fun x => by ring
    simp_rw [e1]
    rw [integral_add hI (integrable_const _), integral_sub h2 hJ, integral_const_mul, integral_const]
    simp; ring
  have := integral_nonneg (μ := P) (f := fun x => (f x - c) ^ 2) (fun x => sq_nonneg _)
  linarith

lemma eta_pow4_le (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (h : ℝ) :
    eta π s h ^ 4 ≤ muPost π s 4 h := by
  obtain ⟨hP, hk, -⟩ := post_regular π s hs
  have := hP h
  have i1 := hk 1 h; have i2 := hk 2 h; have i4 := hk 4 h
  simp only [pow_one] at i1
  have a1 : eta π s h ^ 2 ≤ muPost π s 2 h := sq_int_le _ (fun x => x) i1 i2
  have a2 : muPost π s 2 h ^ 2 ≤ muPost π s 4 h := by
    have := sq_int_le (post π s h) (fun x => x ^ 2) i2 (by simpa [← pow_mul] using i4)
    simpa [muPost, ← pow_mul] using this
  have a0 : 0 ≤ eta π s h ^ 2 := sq_nonneg _
  calc eta π s h ^ 4 = (eta π s h ^ 2) ^ 2 := by ring
    _ ≤ muPost π s 2 h ^ 2 := pow_le_pow_left₀ a0 a1 2
    _ ≤ _ := a2

lemma int_poly (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) (s : ℝ)
    (f : ℝ → ℝ) (hf : PolySmooth f) (k : ℕ) :
    Integrable (fun p : ℝ × ℝ => f (s * p.1 + Real.sqrt s * p.2) ^ k) (π.prod (gaussianReal 0 1)) := by
  obtain ⟨C, L, hCL⟩ := hf.2 0
  simp only [iteratedDeriv_zero] at hCL
  have hC : 0 ≤ C := by have := hCL 0; simp at this; linarith [abs_nonneg (f 0)]
  set K := ((1 + |s|) * (1 + |Real.sqrt s|)) ^ L
  have hb : ∀ p : ℝ × ℝ, |f (s * p.1 + Real.sqrt s * p.2)| ≤ (C * K) * P L p := by
    intro p
    refine (hCL _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa using lin_pow_le s (Real.sqrt s) p.1 p.2 L) hC
  refine int_of_le_P π hmom ((hf.1.continuous.measurable.comp (by fun_prop)).pow_const k).aestronglyMeasurable
    ((C * K) ^ k) (L * k) (fun p => ?_)
  rw [abs_pow]
  calc |f _| ^ k ≤ ((C * K) * P L p) ^ k := pow_le_pow_left₀ (abs_nonneg _) (hb p) k
    _ = (C * K) ^ k * P (L * k) p := by rw [mul_pow]; unfold P; rw [← pow_mul]

/-- Nishimori package at `s > 0` -/
lemma nish (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) (s : ℝ) (hs : 0 < s) :
    ∫ p, eta π s (s * p.1 + Real.sqrt s * p.2) ∂(π.prod (gaussianReal 0 1)) = mean π ∧
    ∫ p, eta π s (s * p.1 + Real.sqrt s * p.2) ^ 4 ∂(π.prod (gaussianReal 0 1)) ≤ ∫ x, x ^ 4 ∂π := by
  set ν := π.prod (gaussianReal 0 1) with hν
  have hfst : ∀ f : ℝ → ℝ, ∫ p, f p.1 ∂ν = ∫ x, f x ∂π := by
    intro f; rw [hν, integral_fun_fst]; simp
  obtain ⟨_, _, _, hps, heta, hprod⟩ := post_regular π s hs
  have hpoly : PolySmooth (eta π s) := by rw [heta]; exact hps 1
  have hηc : Continuous (eta π s) := hpoly.1.continuous
  obtain ⟨C, L, hCL⟩ := hpoly.2 0
  simp only [iteratedDeriv_zero] at hCL
  have hC : 0 ≤ C := by
    have := hCL 0; simp at this; linarith [abs_nonneg (eta π s 0)]
  have hinner : ∀ (k : ℕ) (h : Fin 1 → ℝ),
      ∫ θ, θ 0 ^ k ∂(Measure.pi fun i => post π s (h i)) = muPost π s k (h 0) := by
    intro k h
    have := hprod 1 (fun _ => k) h
    simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton] using this
  have hgb : ∀ k : ℕ, ∃ C : ℝ, ∃ L : ℕ, ∀ θ : Fin 1 → ℝ, |θ 0 ^ k| ≤ C * (1 + ‖θ‖) ^ L :=
    fun k => ⟨1, k, fun θ => by
      have := norm_le_pi_norm θ 0; rw [Real.norm_eq_abs] at this
      rw [one_mul, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [norm_nonneg θ]) k⟩
  have hB1 := bayes_chan π hmom 1 s hs (fun θ => θ 0 ^ 1) (fun _ => 1)
    ((measurable_pi_apply 0).pow_const 1) measurable_const (hgb 1) ⟨1, 0, fun h => by simp⟩
  have hB4 := bayes_chan π hmom 1 s hs (fun θ => θ 0 ^ 4) (fun _ => 1)
    ((measurable_pi_apply 0).pow_const 4) measurable_const (hgb 4) ⟨1, 0, fun h => by simp⟩
  simp only [mul_one, hinner] at hB1 hB4
  have t1 := transfer π (fun p => p.1 ^ 1)
  have t2 := transfer π (fun p => muPost π s 1 (s * p.1 + Real.sqrt s * p.2))
  have t3 := transfer π (fun p => p.1 ^ 4)
  have t4 := transfer π (fun p => muPost π s 4 (s * p.1 + Real.sqrt s * p.2))
  refine ⟨?_, ?_⟩
  · have h1 : ∫ p, p.1 ^ 1 ∂ν = ∫ p, muPost π s 1 (s * p.1 + Real.sqrt s * p.2) ∂ν := by
      rw [← t1, ← t2]; exact hB1
    rw [heta, ← h1, hfst (fun x => x ^ 1)]; simp [mean]
  · have h4 : ∫ p, p.1 ^ 4 ∂ν = ∫ p, muPost π s 4 (s * p.1 + Real.sqrt s * p.2) ∂ν := by
      rw [← t3, ← t4]; exact hB4
    rw [← hfst (fun x => x ^ 4), h4]
    refine integral_mono (int_poly π hmom s _ hpoly 4) ?_ (fun p => eta_pow4_le π s hs _)
    simpa using int_poly π hmom s _ (hps 4) 1

lemma expo_le (θ z x s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) :
    (s * θ + Real.sqrt s * z) * x - s * x ^ 2 / 2 ≤ (|θ| + |z|) ^ 2 / 2 := by
  obtain ⟨r, hr0, rfl⟩ : ∃ r, 0 ≤ r ∧ s = r ^ 2 := ⟨Real.sqrt s, Real.sqrt_nonneg _, (Real.sq_sqrt hs.le).symm⟩
  rw [Real.sqrt_sq hr0]
  have hr1 : r ≤ 1 := by nlinarith
  have h1 : (r ^ 2 * θ + r * z) * x - r ^ 2 * x ^ 2 / 2 ≤ (r * θ + z) ^ 2 / 2 := by
    nlinarith [sq_nonneg (r * θ + z - r * x)]
  have h2 : |r * θ + z| ≤ |θ| + |z| := by
    calc |r * θ + z| ≤ |r * θ| + |z| := abs_add_le _ _
      _ = r * |θ| + |z| := by rw [abs_mul, abs_of_nonneg hr0]
      _ ≤ |θ| + |z| := by nlinarith [abs_nonneg θ]
  have h3 : (r * θ + z) ^ 2 ≤ (|θ| + |z|) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  linarith

lemma Nk_lim (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) (θ z : ℝ) (k : ℕ) :
    Tendsto (fun s => ∫ x, x ^ k * Real.exp ((s * θ + Real.sqrt s * z) * x - s * x ^ 2 / 2) ∂π)
      (𝓝[>] 0) (𝓝 (∫ x, x ^ k ∂π)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => |x| ^ k * Real.exp ((|θ| + |z|) ^ 2 / 2)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun s => (by fun_prop : Measurable fun x : ℝ =>
      x ^ k * Real.exp ((s * θ + Real.sqrt s * z) * x - s * x ^ 2 / 2)).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with s hs
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (expo_le θ z x s hs.1 hs.2))
      (pow_nonneg (abs_nonneg _) _)
  · exact (hmom k).mul_const _
  · refine ae_of_all _ fun x => ?_
    have hc : Continuous (fun s : ℝ => x ^ k * Real.exp ((s * θ + Real.sqrt s * z) * x - s * x ^ 2 / 2)) := by
      have := Real.continuous_sqrt; fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this

lemma eta_lim (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) (θ z : ℝ) :
    Tendsto (fun s => eta π s (s * θ + Real.sqrt s * z)) (𝓝[>] 0) (𝓝 (mean π)) := by
  have h1 := Nk_lim π hmom θ z 1
  have h0 := Nk_lim π hmom θ z 0
  simp only [pow_one, pow_zero, one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at h1 h0
  have := h1.div h0 one_ne_zero
  rw [div_one] at this
  refine this.congr fun s => ?_
  simp only [Pi.div_apply]
  rw [eta, integral_post]; rfl

lemma F_tendsto (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) :
    Tendsto (scalarF π) (𝓝[>] 0) (𝓝 (mean π ^ 2)) := by
  set ν := π.prod (gaussianReal 0 1) with hν
  set m := mean π with hm
  set m4 := ∫ x, x ^ 4 ∂π with hm4
  -- truncated term
  have hT : ∀ K : ℝ, 0 ≤ K → Tendsto (fun s => ∫ p, min ((eta π s (s * p.1 + Real.sqrt s * p.2) - m) ^ 2) K ∂ν)
      (𝓝[>] 0) (𝓝 0) := by
    intro K hK
    have := tendsto_integral_filter_of_dominated_convergence (μ := ν) (l := 𝓝[>] (0:ℝ))
      (F := fun s p => min ((eta π s (s * p.1 + Real.sqrt s * p.2) - m) ^ 2) K) (f := fun _ => 0)
      (fun _ => K) ?_ ?_ (integrable_const K) ?_
    · simpa using this
    · filter_upwards [self_mem_nhdsWithin] with s hs
      obtain ⟨_, _, _, hps, heta, _⟩ := post_regular π s hs
      have hηc : Continuous (eta π s) := by rw [heta]; exact (hps 1).1.continuous
      exact (((hηc.measurable.comp (by fun_prop : Measurable fun p : ℝ × ℝ =>
        s * p.1 + Real.sqrt s * p.2)).sub_const m).pow_const 2).min measurable_const |>.aestronglyMeasurable
    · refine Eventually.of_forall fun s => ae_of_all _ fun p => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) hK)]
      exact min_le_right _ _
    · refine ae_of_all _ fun p => ?_
      have hc : Continuous (fun y : ℝ => min ((y - m) ^ 2) K) := by fun_prop
      have := (hc.tendsto m).comp (eta_lim π hmom p.1 p.2)
      simpa [Function.comp_def, hK] using this
  -- the bound for s > 0
  have hB : ∀ K : ℝ, 0 < K → ∀ s : ℝ, 0 < s → scalarF π s - m ^ 2 ≤
      ∫ p, min ((eta π s (s * p.1 + Real.sqrt s * p.2) - m) ^ 2) K ∂ν + (8 * m4 + 8 * m ^ 4) / K := by
    intro K hK s hs
    obtain ⟨_, _, _, hps, heta, _⟩ := post_regular π s hs
    have hpoly : PolySmooth (eta π s) := by rw [heta]; exact hps 1
    obtain ⟨hA, h4⟩ := nish π hmom s hs
    rw [← hν] at hA h4
    set η := fun p : ℝ × ℝ => eta π s (s * p.1 + Real.sqrt s * p.2) with hη
    have i1 : Integrable η ν := by simpa using int_poly π hmom s _ hpoly 1
    have i2 : Integrable (fun p => η p ^ 2) ν := int_poly π hmom s _ hpoly 2
    have i4 : Integrable (fun p => η p ^ 4) ν := int_poly π hmom s _ hpoly 4
    have hF : scalarF π s = ∫ p, η p ^ 2 ∂ν := by simp [scalarF, hs.ne', hη, hν]
    have hvar : ∫ p, (η p - m) ^ 2 ∂ν = scalarF π s - m ^ 2 := by
      have hI : Integrable (fun p => η p ^ 2 - 2 * m * η p) ν := i2.sub (i1.const_mul _)
      have hJ : Integrable (fun p => 2 * m * η p) ν := i1.const_mul _
      have e1 : ∀ p, (η p - m) ^ 2 = (η p ^ 2 - 2 * m * η p) + m ^ 2 := fun p => by ring
      simp_rw [e1]
      rw [integral_add hI (integrable_const _), integral_sub i2 hJ, integral_const_mul,
        integral_const, hA, hF]
      simp [hν]; ring
    have imin : Integrable (fun p => min ((η p - m) ^ 2) K) ν :=
      (integrable_const K).mono' (((i1.aestronglyMeasurable.sub aestronglyMeasurable_const).pow 2).inf
        aestronglyMeasurable_const) (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) hK.le)]; exact min_le_right _ _)
    have i4' : Integrable (fun p => (8 * η p ^ 4 + 8 * m ^ 4) / K) ν :=
      ((i4.const_mul 8).add (integrable_const _)).div_const K
    have hpt : ∀ p, (η p - m) ^ 2 ≤ min ((η p - m) ^ 2) K + (8 * η p ^ 4 + 8 * m ^ 4) / K := by
      intro p
      have hq : (η p - m) ^ 4 ≤ 8 * η p ^ 4 + 8 * m ^ 4 := by
        have a : (η p - m) ^ 2 ≤ 2 * η p ^ 2 + 2 * m ^ 2 := by nlinarith [sq_nonneg (η p + m)]
        have b : (η p ^ 2 + m ^ 2) ^ 2 ≤ 2 * (η p ^ 4 + m ^ 4) := by nlinarith [sq_nonneg (η p ^ 2 - m ^ 2)]
        have c : ((η p - m) ^ 2) ^ 2 ≤ (2 * η p ^ 2 + 2 * m ^ 2) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) a 2
        nlinarith
      have hpos : 0 ≤ (8 * η p ^ 4 + 8 * m ^ 4) / K := by positivity
      rcases le_total ((η p - m) ^ 2) K with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]
        have : (η p - m) ^ 2 ≤ (η p - m) ^ 4 / K := by
          rw [le_div_iff₀ hK]; nlinarith [sq_nonneg (η p - m)]
        have : (η p - m) ^ 4 / K ≤ (8 * η p ^ 4 + 8 * m ^ 4) / K := div_le_div_of_nonneg_right hq hK.le
        linarith
    have isq : Integrable (fun p => (η p - m) ^ 2) ν :=
      ((i2.sub (i1.const_mul (2 * m))).add (integrable_const (m ^ 2))).congr
        (ae_of_all _ fun p => by simp only [Pi.add_apply, Pi.sub_apply]; ring)
    have hint : ∫ p, (η p - m) ^ 2 ∂ν ≤ ∫ p, (min ((η p - m) ^ 2) K + (8 * η p ^ 4 + 8 * m ^ 4) / K) ∂ν :=
      integral_mono isq (imin.add i4') hpt
    rw [integral_add imin i4', hvar] at hint
    have e2 : ∫ p, (8 * η p ^ 4 + 8 * m ^ 4) / K ∂ν = (8 * ∫ p, η p ^ 4 ∂ν + 8 * m ^ 4) / K := by
      rw [integral_div, integral_add (i4.const_mul 8) (integrable_const _), integral_const_mul,
        integral_const]
      simp [hν]
    rw [e2] at hint
    have : (8 * ∫ p, η p ^ 4 ∂ν + 8 * m ^ 4) / K ≤ (8 * m4 + 8 * m ^ 4) / K :=
      div_le_div_of_nonneg_right (by linarith) hK.le
    linarith
  -- conclude
  have hlow : ∀ s : ℝ, 0 < s → m ^ 2 ≤ scalarF π s := by
    intro s hs
    obtain ⟨_, _, _, hps, heta, _⟩ := post_regular π s hs
    have hpoly : PolySmooth (eta π s) := by rw [heta]; exact hps 1
    obtain ⟨hA, -⟩ := nish π hmom s hs
    have i1 : Integrable (fun p : ℝ × ℝ => eta π s (s * p.1 + Real.sqrt s * p.2)) ν := by
      simpa using int_poly π hmom s _ hpoly 1
    have := sq_int_le' ν _ i1 (int_poly π hmom s _ hpoly 2)
    rw [hA] at this
    have hF : scalarF π s = ∫ p, eta π s (s * p.1 + Real.sqrt s * p.2) ^ 2 ∂ν := by
      simp [scalarF, hs.ne', hν]
    rw [hF]; exact this
  have hm4 : 0 ≤ 8 * m4 + 8 * m ^ 4 := by
    have : 0 ≤ m4 := integral_nonneg fun x => by positivity
    positivity
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact lt_of_lt_of_le ha (hlow s hs)
  · set ε := a - m ^ 2 with hε
    have hεpos : 0 < ε := by linarith
    set K := 2 * (8 * m4 + 8 * m ^ 4) / ε + 1 with hK
    have hKpos : 0 < K := by positivity
    have hKb : (8 * m4 + 8 * m ^ 4) / K < ε / 2 := by
      rw [div_lt_iff₀ hKpos, hK]
      have : ε / 2 * (2 * (8 * m4 + 8 * m ^ 4) / ε + 1) = (8 * m4 + 8 * m ^ 4) + ε / 2 := by
        field_simp
      rw [this]; linarith
    have hT' := (tendsto_order.1 (hT K hKpos.le)).2 (ε / 2) (by linarith)
    filter_upwards [hT', self_mem_nhdsWithin] with s h1 hs
    have := hB K hKpos s hs
    linarith

lemma F_cont (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) :
    ContinuousWithinAt (scalarF π) (Set.Ici 0) 0 := by
  rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
  have h0 : scalarF π 0 = mean π ^ 2 := by simp [scalarF]
  rw [h0]; exact F_tendsto π hmom

lemma klDiv_map_swap (μ ν : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map Prod.swap) (ν.map Prod.swap) = klDiv μ ν := by
  apply le_antisymm (klDiv_map_le μ ν measurable_swap)
  have := klDiv_map_le (μ.map Prod.swap) (ν.map Prod.swap) measurable_swap
  rwa [Measure.map_map measurable_swap measurable_swap, Measure.map_map measurable_swap measurable_swap,
    Prod.swap_swap_eq, Measure.map_id, Measure.map_id] at this

lemma gk_meas (s : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    Measurable (fun θ : ℝ => gaussianReal (Real.sqrt s * θ) 1 B) := by
  have hS : MeasurableSet {p : ℝ × ℝ | Real.sqrt s * p.1 + p.2 ∈ B} :=
    (by fun_prop : Measurable fun p : ℝ × ℝ => Real.sqrt s * p.1 + p.2) hB
  have e : ∀ θ : ℝ, gaussianReal (Real.sqrt s * θ) 1 B =
      gaussianReal 0 1 (Prod.mk θ ⁻¹' {p : ℝ × ℝ | Real.sqrt s * p.1 + p.2 ∈ B}) := by
    intro θ
    rw [← zero_add (Real.sqrt s * θ), ← gaussianReal_map_const_add,
      Measure.map_apply (by fun_prop) hB]
    rfl
  simp_rw [e]
  exact measurable_measure_prodMk_left hS

/-- the Gaussian channel kernel `θ ↦ 𝒩(√s θ, 1)` -/
noncomputable def gk (s : ℝ) : Kernel ℝ ℝ where
  toFun θ := gaussianReal (Real.sqrt s * θ) 1
  measurable' := Measure.measurable_of_measurable_coe _ fun B hB => gk_meas s hB

instance (s : ℝ) : IsMarkovKernel (gk s) :=
  ⟨fun θ => by simp only [gk, Kernel.coe_mk]; infer_instance⟩

lemma chanJoint_eq (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) :
    chanJoint π s = π ⊗ₘ gk s := by
  have hf : Measurable (fun p : ℝ × ℝ => (p.1, Real.sqrt s * p.1 + p.2)) := by fun_prop
  have : IsFiniteMeasure (chanJoint π s) := by unfold chanJoint; infer_instance
  refine Measure.ext_prod fun {A B} hA hB => ?_
  rw [Measure.compProd_apply_prod hA hB, chanJoint, Measure.map_apply hf (hA.prod hB),
    Measure.prod_apply (hf (hA.prod hB)), ← lintegral_indicator hA]
  refine lintegral_congr fun θ => ?_
  by_cases hθ : θ ∈ A
  · rw [Set.indicator_of_mem hθ]
    simp only [gk, Kernel.coe_mk]
    rw [← zero_add (Real.sqrt s * θ), ← gaussianReal_map_const_add,
      Measure.map_apply (by fun_prop) hB]
    congr 1
    ext z; simp [hθ]
  · rw [Set.indicator_of_notMem hθ]
    convert measure_empty (μ := gaussianReal 0 1)
    ext z; simp [hθ]

lemma MI_le (π : Measure ℝ) [IsProbabilityMeasure π] (hm : Integrable (fun x : ℝ => x ^ 2) π)
    (s : ℝ) (hs : 0 ≤ s) : MI π s ≤ s * m2 π / 2 := by
  set J := chanJoint π s with hJ
  have : IsProbabilityMeasure J := by rw [hJ, chanJoint_eq]; infer_instance
  set M := J.map Prod.snd with hM
  have : IsProbabilityMeasure M := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  set ρ := J.map Prod.swap with hρ
  have : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map measurable_swap.aemeasurable
  have hρfst : ρ.fst = M := by rw [hρ, Measure.fst_map_swap]; rfl
  have hdis : M ⊗ₘ ρ.condKernel = ρ := by rw [← hρfst]; exact ρ.disintegrate ρ.condKernel
  -- step 1: klDiv J (π ⊗ M) ≤ klDiv J (π ⊗ γ)
  have h1 : klDiv J (π.prod M) ≤ klDiv J (π.prod (gaussianReal 0 1)) := by
    rw [← klDiv_map_swap J (π.prod M), ← klDiv_map_swap J (π.prod (gaussianReal 0 1)),
      Measure.prod_swap, Measure.prod_swap, ← hρ, ← hdis, ← Measure.compProd_const,
      ← Measure.compProd_const, klDiv_compProd_eq_add (μ := M) (ν := gaussianReal 0 1)]
    exact le_add_self
  -- step 2: klDiv J (π ⊗ γ) = ∫⁻ ofReal (s θ²/2)
  have h2 : klDiv J (π.prod (gaussianReal 0 1)) = ∫⁻ θ, ENNReal.ofReal (s * θ ^ 2 / 2) ∂π := by
    rw [hJ, chanJoint_eq, ← Measure.compProd_const,
      klDiv_compProd_self_eq_lintegral π (gk s) (Kernel.const ℝ (gaussianReal 0 1)) (fun θ => ?_)]
    · refine lintegral_congr fun θ => ?_
      simp only [gk, Kernel.coe_mk, Kernel.const_apply]
      rw [BanditAlgorithm.klDiv_gaussianReal_same_variance one_ne_zero]
      congr 1
      rw [sub_zero, mul_pow, Real.sq_sqrt hs]; simp
    · simp only [gk, Kernel.coe_mk, Kernel.const_apply]
      exact (gaussianReal_absolutelyContinuous _ one_ne_zero).trans
        (gaussianReal_absolutelyContinuous' _ one_ne_zero)
  have hint : Integrable (fun θ : ℝ => s * θ ^ 2 / 2) π := (hm.const_mul s).div_const 2
  have h3 : ∫⁻ θ, ENNReal.ofReal (s * θ ^ 2 / 2) ∂π = ENNReal.ofReal (s * m2 π / 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun θ => by positivity)]
    congr 1
    rw [integral_div, integral_const_mul]; rfl
  have hle := h1.trans (h2.trans h3).le
  unfold MI
  rw [← hJ]
  calc (klDiv J (π.prod M)).toReal ≤ (ENNReal.ofReal (s * m2 π / 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = s * m2 π / 2 := ENNReal.toReal_ofReal (by
        have : 0 ≤ m2 π := integral_nonneg fun x => sq_nonneg x
        positivity)

lemma MI_nonneg (π : Measure ℝ) (s : ℝ) : 0 ≤ MI π s := ENNReal.toReal_nonneg

end AMPLD_FS2

open AMPLowDeg.RankOne AMPLD_FS2

theorem solution (π : Measure ℝ) [IsProbabilityMeasure π] (hmean : mean π ≠ 0)
    (hmom : AllMomentsFinite π) :
    (∀ s : ℝ, 0 < s → HasDerivAt (MI π) ((m2 π - scalarF π s) / 2) s) ∧
    (∀ s : ℝ, 0 < s → HasDerivAt (scalarF π)
      (∫ p, (deriv (eta π s) (s * p.1 + Real.sqrt s * p.2)) ^ 2 ∂(π.prod (gaussianReal 0 1))) s) ∧
    ContinuousWithinAt (scalarF π) (Set.Ici 0) 0 ∧
    HasDerivWithinAt (MI π) ((m2 π - scalarF π 0) / 2) (Set.Ici 0) 0 := by
  have hI : ∀ s : ℝ, 0 < s → HasDerivAt (MI π) ((m2 π - scalarF π s) / 2) s :=
    fun s hs => mi_hasDerivAt_pos π hmom s hs
  have hFc := F_cont π hmom
  refine ⟨hI, fun s hs => scalarF_hasDerivAt_pos π hmom s hs, hFc, ?_⟩
  have hm2 : Integrable (fun x : ℝ => x ^ 2) π :=
    (hmom 2).mono' (by fun_prop) (ae_of_all _ fun x => by simp)
  have hMI0 : MI π 0 = 0 :=
    le_antisymm (by simpa using MI_le π hm2 0 le_rfl) (MI_nonneg π 0)
  refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Set.Ioi 0)
    (fun x hx => (hI x hx).differentiableAt.differentiableWithinAt) ?_ self_mem_nhdsWithin ?_
  · -- continuity of MI at 0 from the right
    rw [ContinuousWithinAt, hMI0]
    have hup : Tendsto (fun s : ℝ => s * m2 π / 2) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous (fun s : ℝ => s * m2 π / 2) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun s => MI_nonneg π s) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact MI_le π hm2 s (le_of_lt hs)
  · have hlim : Tendsto (fun s => (m2 π - scalarF π s) / 2) (𝓝[>] 0) (𝓝 ((m2 π - scalarF π 0) / 2)) :=
      ((tendsto_const_nhds.sub (hFc.tendsto.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self))).div_const 2)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hI s hs).deriv.symm
