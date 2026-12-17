-- Prove2me | solution 1 for LeeYangTensors.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:17:24.662806+00:00
-- url     : https://prove2.me/submissions/f6a56f11-d7ec-4ee9-8826-01537ee35ede

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic
import Definitions.hex_71.hex_02.Def_LeeYangTensors_Qubit

open Real
open Filter Topology

open LeeYangTensors

namespace LY3


/-- Splitting off the first bit of a bit string. -/
def consEquiv2 (k : ℕ) : Fin 2 × (Fin k → Fin 2) ≃ (Fin (k + 1) → Fin 2) where
  toFun p := Fin.cons p.1 p.2
  invFun v := (v 0, Fin.tail v)
  left_inv p := by
    rcases p with ⟨b, x⟩
    simp
  right_inv v := by
    simp

/-- Expansion of the generating polynomial in the first variable:
`f_ψ(z) = A_0(z') + z_0 A_1(z')`. -/
lemma genPoly_cons {k : ℕ} (ψ : Tensor (k + 1)) (z : Fin (k + 1) → ℂ) :
    genPoly ψ z = genPoly (slice ψ 0) (Fin.tail z) + z 0 * genPoly (slice ψ 1) (Fin.tail z) := by
  unfold genPoly slice
  rw [← (consEquiv2 k).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [consEquiv2, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
    rw [if_neg (by decide), one_mul]
  · refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [consEquiv2, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail, if_true]
    ring

/-- A tensor whose generating polynomial vanishes identically is zero. -/
lemma eq_zero_of_genPoly : ∀ {m : ℕ} (ψ : Tensor m), (∀ z, genPoly ψ z = 0) → ψ = 0
  | 0, ψ, h => by
      funext x
      have h0 := h (fun _ => 0)
      unfold genPoly at h0
      rw [Finset.sum_eq_single x (fun y _ hy => absurd (Subsingleton.elim y x) hy)
        (fun hx => absurd (Finset.mem_univ x) hx)] at h0
      simpa using h0
  | k + 1, ψ, h => by
      have h0 : ∀ z', genPoly (slice ψ 0) z' = 0 := by
        intro z'
        have := h (Fin.cons 0 z')
        rw [genPoly_cons] at this
        simpa using this
      have h1 : ∀ z', genPoly (slice ψ 1) z' = 0 := by
        intro z'
        have := h (Fin.cons 1 z')
        rw [genPoly_cons, h0] at this
        simpa using this
      have e0 := eq_zero_of_genPoly (slice ψ 0) h0
      have e1 := eq_zero_of_genPoly (slice ψ 1) h1
      funext x
      rw [← Fin.cons_self_tail x]
      have hb : ∀ b : Fin 2, ψ (Fin.cons b (Fin.tail x)) = 0 := by
        intro b
        fin_cases b
        · exact congrFun e0 (Fin.tail x)
        · exact congrFun e1 (Fin.tail x)
      exact hb _

/-- The restriction of the generating polynomial to the complex line `t ↦ z₀ + t d`. -/
noncomputable def restr {n : ℕ} (φ : Tensor n) (z0 d : Fin n → ℂ) (t : ℂ) : ℂ :=
  genPoly φ (fun a => z0 a + t * d a)

lemma restr_differentiable {n : ℕ} (φ : Tensor n) (z0 d : Fin n → ℂ) :
    Differentiable ℂ (restr φ z0 d) := by
  unfold restr genPoly
  apply Differentiable.fun_sum
  intro x _
  apply Differentiable.mul (differentiable_const _)
  apply Differentiable.fun_finsetProd
  intro a _
  by_cases h : x a = 1
  · simp only [h, if_true]
    fun_prop
  · simp only [h, if_false]
    fun_prop

lemma restr_zero {n : ℕ} (φ : Tensor n) (z0 d : Fin n → ℂ) : restr φ z0 d 0 = genPoly φ z0 := by
  simp [restr]

/-- Uniform control of the difference of two restrictions on a closed disk. -/
lemma restr_sub_le {n : ℕ} (φ ψ : Tensor n) (z0 d : Fin n → ℂ) (ρ : ℝ) (t : ℂ) (ht : ‖t‖ ≤ ρ) :
    ‖restr φ z0 d t - restr ψ z0 d t‖ ≤
      (∑ x, ‖φ x - ψ x‖) * ∏ a, (1 + ‖z0 a‖ + ρ * ‖d a‖) := by
  unfold restr genPoly
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun x _ => ?_))
  rw [← sub_mul, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [norm_prod]
  apply Finset.prod_le_prod
  · intro a _
    exact norm_nonneg _
  · intro a _
    have hρ : 0 ≤ ρ := le_trans (norm_nonneg _) ht
    split_ifs
    · calc ‖z0 a + t * d a‖ ≤ ‖z0 a‖ + ‖t * d a‖ := norm_add_le _ _
        _ = ‖z0 a‖ + ‖t‖ * ‖d a‖ := by rw [norm_mul]
        _ ≤ 1 + ‖z0 a‖ + ρ * ‖d a‖ := by
          nlinarith [norm_nonneg (d a), norm_nonneg (z0 a)]
    · rw [norm_one]
      have := norm_nonneg (z0 a)
      have := norm_nonneg (d a)
      nlinarith


/-- Hurwitz's theorem for generating polynomials: an entrywise limit of tensors in `LY_n(r)`
that is not zero lies in `LY_n(r)`. -/
theorem lyn_of_tendsto {n : ℕ} (r : Fin n → ℝ) (ψs : ℕ → Tensor n) (ψ : Tensor n)
    (hlim : ∀ x, Tendsto (fun j => ψs j x) atTop (𝓝 (ψ x)))
    (hLY : ∀ j, 1 ≤ j → IsLYn r (ψs j)) (hψ : ψ ≠ 0) :
    IsLYn r ψ := by
  refine ⟨(hLY 1 le_rfl).1, ?_⟩
  intro z0 hz0 hzero
  -- a point where the generating polynomial of `ψ` does not vanish
  obtain ⟨w, hw⟩ : ∃ w, genPoly ψ w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hψ (eq_zero_of_genPoly ψ hcon)
  set d : Fin n → ℂ := w - z0 with hd
  have hF1 : restr ψ z0 d 1 = genPoly ψ w := by
    unfold restr
    congr 1
    funext a
    simp [hd]
  -- isolated zeros of the one-variable restriction of `f_ψ`
  have hana : AnalyticAt ℂ (restr ψ z0 d) 0 := (restr_differentiable ψ z0 d).analyticAt 0
  rcases hana.eventually_eq_zero_or_eventually_ne_zero with hev | hev
  · have hon : AnalyticOnNhd ℂ (restr ψ z0 d) Set.univ :=
      fun t _ => (restr_differentiable ψ z0 d).analyticAt t
    have heq := hon.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ 0) hev
    have h1 : restr ψ z0 d 1 = 0 := heq (Set.mem_univ 1)
    rw [hF1] at h1
    exact hw h1
  · -- the line stays in the polydisk near `t = 0`
    have hUopen : IsOpen {t : ℂ | ∀ a, ‖z0 a + t * d a‖ < r a} := by
      have hset : {t : ℂ | ∀ a, ‖z0 a + t * d a‖ < r a} =
          ⋂ a, {t : ℂ | ‖z0 a + t * d a‖ < r a} := by
        ext t
        simp
      rw [hset]
      apply isOpen_iInter_of_finite
      intro a
      exact isOpen_lt (by fun_prop) continuous_const
    have hU0 : (0 : ℂ) ∈ {t : ℂ | ∀ a, ‖z0 a + t * d a‖ < r a} := by
      simpa using hz0
    obtain ⟨ε', hε'pos, hε'⟩ := Metric.isOpen_iff.mp hUopen 0 hU0
    obtain ⟨ε, hεpos, hε⟩ := Metric.mem_nhdsWithin_iff.mp hev
    set ρ : ℝ := min ε ε' / 2 with hρ
    have hρpos : 0 < ρ := by positivity
    have hρε : ρ < ε := by
      have := min_le_left ε ε'
      linarith
    have hρε' : ρ < ε' := by
      have := min_le_right ε ε'
      linarith
    -- the minimum `m > 0` of `|f_ψ|` on the circle `|t| = ρ`
    have hsph : IsCompact (Metric.sphere (0 : ℂ) ρ) := isCompact_sphere 0 ρ
    have hne : (Metric.sphere (0 : ℂ) ρ).Nonempty := by
      refine ⟨(ρ : ℂ), ?_⟩
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρpos]
    obtain ⟨t0, ht0, hmin⟩ :=
      hsph.exists_isMinOn hne (restr_differentiable ψ z0 d).continuous.norm.continuousOn
    set m : ℝ := ‖restr ψ z0 d t0‖ with hm
    have hmpos : 0 < m := by
      have ht0n : ‖t0‖ = ρ := by simpa using ht0
      have hmem : t0 ∈ Metric.ball (0 : ℂ) ε ∩ {(0 : ℂ)}ᶜ := by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right, ht0n]
          exact hρε
        · intro h0
          rw [Set.mem_singleton_iff] at h0
          rw [h0, norm_zero] at ht0n
          linarith
      exact norm_pos_iff.mpr (hε hmem)
    -- uniform convergence on the closed disk and convergence at the centre
    set M : ℝ := ∏ a, (1 + ‖z0 a‖ + ρ * ‖d a‖) with hM
    have hS : Tendsto (fun j => ∑ x, ‖ψs j x - ψ x‖) atTop (𝓝 0) := by
      have h := tendsto_finsetSum (Finset.univ : Finset (Fin n → Fin 2))
        (fun x _ => ((hlim x).sub_const (ψ x)).norm)
      simpa using h
    have hg0 : Tendsto (fun j => restr (ψs j) z0 d 0) atTop (𝓝 0) := by
      have h : Tendsto (fun j => genPoly (ψs j) z0) atTop (𝓝 (genPoly ψ z0)) := by
        unfold genPoly
        exact tendsto_finsetSum _ (fun x _ => (hlim x).mul tendsto_const_nhds)
      rw [hzero] at h
      simpa [restr_zero] using h
    have hev1 : ∀ᶠ j in atTop, (∑ x, ‖ψs j x - ψ x‖) * M < m / 2 := by
      have h := hS.mul_const M
      rw [zero_mul] at h
      exact h.eventually (gt_mem_nhds (by positivity))
    have hev2 : ∀ᶠ j in atTop, ‖restr (ψs j) z0 d 0‖ < m / 2 := by
      have h := hg0.norm
      rw [norm_zero] at h
      exact h.eventually (gt_mem_nhds (by positivity))
    obtain ⟨j, ⟨hj1, hj2⟩, hj3⟩ := (((eventually_ge_atTop 1).and hev1).and hev2).exists
    -- the restriction of `f_{ψ_j}` has no zero on the closed disk of radius `ρ`
    have hnz : ∀ t : ℂ, ‖t‖ ≤ ρ → restr (ψs j) z0 d t ≠ 0 := by
      intro t ht
      apply (hLY j hj1).2
      intro a
      have hmem : t ∈ Metric.ball (0 : ℂ) ε' := by
        rw [Metric.mem_ball, dist_zero_right]
        linarith
      exact hε' hmem a
    -- on the circle, `|f_{ψ_j}| > m/2`
    have hsphere : ∀ t ∈ Metric.sphere (0 : ℂ) ρ,
        ‖(fun t => (restr (ψs j) z0 d t)⁻¹) t‖ ≤ (m / 2)⁻¹ := by
      intro t ht
      have htn : ‖t‖ = ρ := by simpa using ht
      have h1 : m ≤ ‖restr ψ z0 d t‖ := isMinOn_iff.mp hmin t ht
      have h2 : ‖restr (ψs j) z0 d t - restr ψ z0 d t‖ < m / 2 :=
        lt_of_le_of_lt (restr_sub_le (ψs j) ψ z0 d ρ t htn.le) hj2
      have h3 : m / 2 < ‖restr (ψs j) z0 d t‖ := by
        have := norm_sub_norm_le (restr ψ z0 d t) (restr (ψs j) z0 d t)
        rw [norm_sub_rev] at this
        linarith
      show ‖(restr (ψs j) z0 d t)⁻¹‖ ≤ (m / 2)⁻¹
      rw [norm_inv]
      exact inv_anti₀ (by positivity) h3.le
    -- maximum modulus principle for `1 / f_{ψ_j}` on the disk
    have hdc : DiffContOnCl ℂ (fun t => (restr (ψs j) z0 d t)⁻¹) (Metric.ball (0 : ℂ) ρ) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball (0 : ℂ) hρpos.ne']
      intro t ht
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.inv ((restr_differentiable (ψs j) z0 d) t)
      apply hnz t
      simpa using ht
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc
      (fun t ht => hsphere t (by rwa [frontier_ball (0 : ℂ) hρpos.ne'] at ht))
      (subset_closure (Metric.mem_ball_self hρpos))
    have hne0 : restr (ψs j) z0 d 0 ≠ 0 := hnz 0 (by rw [norm_zero]; exact hρpos.le)
    have hpos : 0 < ‖restr (ψs j) z0 d 0‖ := norm_pos_iff.mpr hne0
    have hmax' : ‖restr (ψs j) z0 d 0‖⁻¹ ≤ (m / 2)⁻¹ := by
      have := hmax
      simp only [norm_inv] at this
      exact this
    rw [inv_le_inv₀ hpos (by positivity)] at hmax'
    linarith

/-- Splitting a bit string at position `i`. -/
def insEquiv (k : ℕ) (i : Fin (k + 1)) : Fin 2 × (Fin k → Fin 2) ≃ (Fin (k + 1) → Fin 2) where
  toFun p := Fin.insertNth i p.1 p.2
  invFun v := (v i, fun j => v (i.succAbove j))
  left_inv p := by
    rcases p with ⟨b, x⟩
    simp
  right_inv v := Fin.insertNth_eq_iff.mpr ⟨rfl, rfl⟩

/-- Substituting the constant `c` for the variable `z_i` in `f_ψ`. -/
lemma genPoly_insertNth {k : ℕ} (ψ : Tensor (k + 1)) (i : Fin (k + 1)) (c : ℂ) (z : Fin k → ℂ) :
    genPoly ψ (Fin.insertNth i c z) =
      genPoly (fun x => ψ (Fin.insertNth i 0 x) + c * ψ (Fin.insertNth i 1 x)) z := by
  unfold genPoly
  rw [← (insEquiv k i).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [insEquiv, Equiv.coe_fn_mk]
  rw [Fin.prod_univ_succAbove _ i, Fin.prod_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  simp <;> ring

lemma genPoly_const_mul {k : ℕ} (a : ℂ) (φ : Tensor k) (z : Fin k → ℂ) :
    genPoly (fun x => a * φ x) z = a * genPoly φ z := by
  unfold genPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

end LY3

open LY3 in
theorem solution {k : ℕ} (r : ℝ) (hr : 1 ≤ r) (ψ : Tensor (k + 1)) (hψ : IsLY r ψ)
    (i : Fin (k + 1)) (θ : ℝ) (hθ : θ ∈ Set.Ico 0 (2 * π)) :
    IsLY r (equatorialMeasure θ i ψ) ∨ equatorialMeasure θ i ψ = 0 := by
  by_cases h0 : equatorialMeasure θ i ψ = 0
  · exact Or.inr h0
  left
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  set c : ℂ := Complex.exp (-(θ : ℂ) * Complex.I) with hc
  have hcn : ‖c‖ = 1 := by
    have : c = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
      rw [hc]
      push_cast
      ring_nf
    rw [this, Complex.norm_exp_ofReal_mul_I]
  -- the tensors `x ↦ ψ(x with 0 at i) + c' ψ(x with 1 at i)`
  set φ : ℂ → Tensor k := fun c' x => ψ (Fin.insertNth i 0 x) + c' * ψ (Fin.insertNth i 1 x)
    with hφ
  have hM : equatorialMeasure θ i ψ = fun x => ((Real.sqrt 2)⁻¹ : ℂ) * φ c x := by
    funext x
    simp only [equatorialMeasure, hφ, hc]
  -- approximating constants of modulus `< 1`
  set cs : ℕ → ℂ := fun j => (((j : ℝ) / ((j : ℝ) + 1) : ℝ) : ℂ) * c with hcs
  have hcs_norm : ∀ j, ‖cs j‖ < 1 := by
    intro j
    simp only [hcs, norm_mul, hcn, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity), div_lt_one (by positivity)]
    linarith
  have hcs_lim : Tendsto cs atTop (𝓝 c) := by
    have h1 : Tendsto (fun j : ℕ => (j : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 1) :=
      tendsto_natCast_div_add_atTop (1 : ℝ)
    have h2 := ((Complex.continuous_ofReal.tendsto 1).comp h1).mul_const c
    simpa [hcs, Function.comp] using h2
  have hLYj : ∀ j, 1 ≤ j → IsLYn (fun _ => r) (φ (cs j)) := by
    intro j _
    refine ⟨fun _ => hr0, ?_⟩
    intro z hz
    have heq : genPoly (φ (cs j)) z = genPoly ψ (Fin.insertNth i (cs j) z) := by
      rw [genPoly_insertNth]
    rw [heq]
    apply hψ.2.2
    intro a
    by_cases ha : a = i
    · subst ha
      rw [Fin.insertNth_apply_same]
      exact lt_of_lt_of_le (hcs_norm j) hr
    · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha
      rw [Fin.insertNth_apply_succAbove]
      exact hz b
  have hlim : ∀ x, Tendsto (fun j => φ (cs j) x) atTop (𝓝 (φ c x)) := by
    intro x
    exact tendsto_const_nhds.add (hcs_lim.mul tendsto_const_nhds)
  have hφne : φ c ≠ 0 := by
    intro hzero
    apply h0
    rw [hM, hzero]
    funext x
    simp
  have hφLY := lyn_of_tendsto (fun _ => r) (fun j => φ (cs j)) (φ c) hlim hLYj hφne
  refine ⟨hr0, fun _ => hr0, ?_⟩
  intro z hz
  rw [hM, genPoly_const_mul]
  apply mul_ne_zero
  · simp
  · exact hφLY.2 z hz
