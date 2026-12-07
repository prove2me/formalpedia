-- Prove2me | solution 1 for OnlineUBSR.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T00:40:45.931178+00:00
-- url     : https://prove2.me/submissions/b78f4c7a-5ba5-4cdb-8788-6d6078d6aa8d

import Mathlib
import Definitions.hex_40.hex_90.Def_OnlineUBSR_Supplement_Model

open MeasureTheory ProbabilityTheory Real

open OnlineUBSR
open OnlineUBSR.Supplement

/-- **Theorem 2 (high-probability error bound for `c/k`).**
Hegde, Menon, Prashanth & Jagannathan, arXiv:2111.08805v3, Theorem 2, p.6, (7).

**Formalization Note.** The three corrections already required by the published Theorem 1 are
repeated here: Assumption 3 bounds `g'`; Assumption 4 includes index zero; and `t₀` lies in the
projection interval. The printed `E|t₁-t*|` is read as the deterministic initial error
`|t₀-SR_λ(X)|`, as fixed by Remark 1 and the proof on p.21. Probability is the measure of the
displayed event, and all noninteger powers are real powers.

**Source correction (Lipschitz premise).** The concentration step of the proofs of Theorems 2 and 4
uses "the fact that `ℓ` is `L₁` Lipschitz" (p.20; Theorem 4's proof applies the resulting (35)), which neither printed nor corrected Assumption 3
supplies. Without it the printed bound is false: with `ξ ∈ {0, 1}` (`P(ξ=1)=p`),
`ℓ(x)=x+ψ(x)/p` for the convex `C¹` Huber function `ψ`, Assumptions 1--4 hold with
`μ₁=1, L₁=2, M₀=1`, but a single rare sample at step `n` moves `tₙ` by about `1/(8pn)` (resp.
`1/(8p√n)`), far beyond the right side, with probability `≈ p > δ = p/2` (DISPROOF.md). The
hypothesis `hLip` bounds `|ℓ'|` by `L₁` on `[-M₀-tu, M₀-tl]`, the range of `ξ-t`, which is
the minimal form of the paper's Lipschitz fact. -/
theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : Measurable X)
    (ξ : ℕ → Ω → ℝ) (hξ : ∀ n, Measurable (ξ (n + 1)))
    (hind : iIndepFun (fun n => ξ (n + 1)) μ)
    (hident : ∀ n, IdentDistrib (ξ (n + 1)) (fun ω => -X ω) μ μ)
    (ℓ : ℝ → ℝ) (hℓconv : ConvexOn ℝ Set.univ ℓ) (hℓdiff : Differentiable ℝ ℓ)
    (lam tl tu : ℝ) (htlu : tl < tu)
    (hA1l : 0 < OnlineUBSR.gFun μ ℓ lam X tl)
    (hA1u : OnlineUBSR.gFun μ ℓ lam X tu < 0)
    (M₀ : ℝ) (hA2 : ∀ᵐ ω ∂μ, |X ω| ≤ M₀)
    (μ₁ L₁ : ℝ) (hμ₁ : 0 < μ₁) (hL₁ : 0 < L₁)
    (hA3 : ∀ t ∈ Set.Icc tl tu,
      -L₁ ≤ deriv (OnlineUBSR.gFun μ ℓ lam X) t ∧
        deriv (OnlineUBSR.gFun μ ℓ lam X) t ≤ -μ₁)
    (hLip : ∀ x ∈ Set.Icc (-M₀ - tu) (M₀ - tl), |deriv ℓ x| ≤ L₁)
    (σ : ℝ) (hσ : 0 < σ) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Icc tl tu)
    (c : ℝ) (hc : 1 / 2 < μ₁ * c)
    (hA4 : EstimationNoiseBound μ ℓ lam tl tu t₀ σ X (fun k : ℕ => c / (k : ℝ)) ξ)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (n : ℕ) (hn : 1 ≤ n) :
    let C₁ := (2 * μ₁ * c - 1) /
        ((2 : ℝ) ^ (4 * μ₁ * c + 4) * c ^ 2 * L₁ ^ 2 * M₀ ^ 2) *
          Real.exp (-(L₁ ^ 2 * c ^ 2 * Real.pi ^ 2 / 6))
    ENNReal.ofReal (1 - δ) ≤ μ {ω |
      |OnlineUBSR.iterate ℓ lam tl tu t₀ (fun k : ℕ => c / (k : ℝ)) ξ n ω -
          OnlineUBSR.ubsr μ ℓ lam X| ≤
        Real.sqrt (Real.log (1 / δ) / (C₁ * n)) +
          Real.exp (L₁ ^ 2 * c ^ 2 * Real.pi ^ 2 / 12) *
            (|t₀ - OnlineUBSR.ubsr μ ℓ lam X| / (n : ℝ) ^ (μ₁ * c) +
              c * σ * (2 : ℝ) ^ (2 * μ₁ * c) /
                (Real.sqrt (2 * μ₁ * c - 1) * Real.sqrt n))} := by
                  intro C₁
                  -- basic facts
                  have hℓc : Continuous ℓ := hℓdiff.continuous
                  have hM₀ : 0 ≤ M₀ := by
                    have : ∀ᵐ ω ∂μ, 0 ≤ M₀ := by filter_upwards [hA2] with ω h using (abs_nonneg _).trans h
                    by_contra h
                    have : ∀ᵐ ω ∂μ, False := by filter_upwards [this] with ω h' using h h'
                    simp at this
                    exact IsProbabilityMeasure.ne_zero μ this
                  have hc0 : 0 < c := by
                    exact pos_of_mul_pos_right (by linarith only [hc] : (0:ℝ) < μ₁ * c) hμ₁.le
                  have hμL : μ₁ ≤ L₁ := by
                    have := hA3 tl ⟨le_rfl, htlu.le⟩; linarith
                  set g := OnlineUBSR.gFun μ ℓ lam X with hg
                  set ts := OnlineUBSR.ubsr μ ℓ lam X with hts
                  have hroot : ts ∈ Set.Icc tl tu ∧ g ts = 0 := by
                    clear_value ts
                    subst hts
                    clear * - hX hℓconv hℓdiff htlu hA1l hA1u hA2 hμ₁ hA3 hg
                    have hℓc : Continuous ℓ := hℓdiff.continuous
                    have hint : ∀ t : ℝ, Integrable (fun ω => ℓ (-X ω - t)) μ := by
                      intro t
                      obtain ⟨C, hC⟩ := (isCompact_Icc (a := -M₀ - t) (b := M₀ - t)).exists_bound_of_continuousOn
                        hℓc.continuousOn
                      refine Integrable.of_bound (C := C) ((hℓc.measurable.comp ((hX.neg).sub_const t)).aestronglyMeasurable) ?_
                      filter_upwards [hA2] with ω hω
                      apply hC
                      rw [abs_le] at hω
                      constructor <;> linarith [hω.1, hω.2]
                    have hconv : ConvexOn ℝ Set.univ g := by
                      refine ⟨convex_univ, fun a _ b _ p q hp hq hpq => ?_⟩
                      simp only [hg, OnlineUBSR.gFun, smul_eq_mul]
                      have h1 : ∫ ω, ℓ (-X ω - (p * a + q * b)) ∂μ ≤ ∫ ω, (p * ℓ (-X ω - a) + q * ℓ (-X ω - b)) ∂μ := by
                        apply integral_mono (hint _) (((hint a).const_mul p).add ((hint b).const_mul q))
                        intro ω
                        have := hℓconv.2 (Set.mem_univ (-X ω - a)) (Set.mem_univ (-X ω - b)) hp hq hpq
                        simp only [smul_eq_mul] at this
                        have e : p * (-X ω - a) + q * (-X ω - b) = -X ω - (p * a + q * b) := by
                          have : q = 1 - p := by linarith
                          subst this; ring
                        rw [e] at this; exact this
                      rw [integral_add ((hint a).const_mul p) ((hint b).const_mul q), integral_const_mul,
                        integral_const_mul] at h1
                      have : q = 1 - p := by linarith only [hpq]
                      subst this
                      linarith only [h1]
                    have hdiff : ∀ t ∈ Set.Icc tl tu, DifferentiableAt ℝ g t := by
                      intro t ht
                      by_contra h
                      have := (hA3 t ht).2
                      rw [deriv_zero_of_not_differentiableAt h] at this
                      linarith
                    have hcont : ContinuousOn g (Set.Icc tl tu) := fun t ht => (hdiff t ht).continuousAt.continuousWithinAt
                    have hanti : StrictAntiOn g (Set.Icc tl tu) := by
                      apply strictAntiOn_of_deriv_neg (convex_Icc tl tu) hcont
                      intro x hx
                      rw [interior_Icc] at hx
                      have := (hA3 x (Set.Ioo_subset_Icc_self hx)).2
                      linarith
                    obtain ⟨r, hr, hgr⟩ : ∃ r ∈ Set.Icc tl tu, g r = 0 := by
                      have := intermediate_value_Icc' htlu.le hcont
                      exact this ⟨hA1u.le, hA1l.le⟩
                    have hS : {t : ℝ | (fun ω => t + X ω) ∈ OnlineUBSR.acceptanceSet μ ℓ lam} = {t | g t ≤ 0} := by
                      ext t
                      simp only [OnlineUBSR.acceptanceSet, Set.mem_setOf_eq, hg, OnlineUBSR.gFun]
                      have hm : MemLp (fun ω => t + X ω) ⊤ μ := by
                        refine memLp_top_of_bound ((measurable_const.add hX).aestronglyMeasurable) (|t| + M₀) ?_
                        filter_upwards [hA2] with ω hω
                        rw [Real.norm_eq_abs]
                        calc |t + X ω| ≤ |t| + |X ω| := abs_add_le _ _
                          _ ≤ |t| + M₀ := by linarith
                      have e : (fun ω => ℓ (-(t + X ω))) = fun ω => ℓ (-X ω - t) := by
                        funext ω; congr 1; ring
                      rw [e]
                      constructor
                      · rintro ⟨_, h⟩; linarith
                      · intro h; exact ⟨hm, by linarith⟩
                    have hleast : IsLeast {t | g t ≤ 0} r := by
                      refine ⟨by simp [hgr], fun t ht => ?_⟩
                      simp only [Set.mem_setOf_eq] at ht
                      by_contra hlt
                      push_neg at hlt
                      by_cases htl : tl ≤ t
                      · have := hanti ⟨htl, by linarith [hr.2]⟩ hr hlt
                        linarith
                      · push_neg at htl
                        have hθ : ∃ p q : ℝ, 0 < p ∧ 0 ≤ q ∧ p + q = 1 ∧ p * t + q * tu = tl := by
                          refine ⟨(tu - tl) / (tu - t), (tl - t) / (tu - t), by apply div_pos <;> linarith,
                            by apply div_nonneg <;> linarith, ?_, ?_⟩
                          · have : tu - t ≠ 0 := by linarith
                            field_simp; ring
                          · have : tu - t ≠ 0 := by linarith
                            field_simp; ring
                        obtain ⟨p, q, hp, hq, hpq, he⟩ := hθ
                        have := hconv.2 (Set.mem_univ t) (Set.mem_univ tu) hp.le hq hpq
                        simp only [smul_eq_mul, he] at this
                        have i1 := mul_nonpos_of_nonneg_of_nonpos hp.le ht
                        have i2 := mul_nonpos_of_nonneg_of_nonpos hq hA1u.le
                        linarith only [this, i1, i2, hA1l]
                    have : OnlineUBSR.ubsr μ ℓ lam X = r := by
                      unfold OnlineUBSR.ubsr
                      rw [hS]
                      exact hleast.csInf_eq
                    rw [this]
                    exact ⟨hr, hgr⟩
                  have hdiff : ∀ t ∈ Set.Icc tl tu, DifferentiableAt ℝ g t := by
                    intro t ht
                    by_contra h
                    have := (hA3 t ht).2
                    rw [deriv_zero_of_not_differentiableAt h] at this
                    linarith
                  have hgmono : ∀ x ∈ Set.Icc tl tu, ∀ y ∈ Set.Icc tl tu,
                      (x - y) * (g x - g y) ≤ -μ₁ * (x - y) ^ 2 ∧ |g x - g y| ≤ L₁ * |x - y| := by
                    clear * - hdiff hA3 hμ₁ hL₁
                    have hcont : ContinuousOn g (Set.Icc tl tu) :=
                      fun t ht => (hdiff t ht).continuousAt.continuousWithinAt
                    have h1 : AntitoneOn (fun t => g t + μ₁ * t) (Set.Icc tl tu) := by
                      apply antitoneOn_of_deriv_nonpos (convex_Icc tl tu)
                      · exact hcont.add (continuousOn_const.mul continuousOn_id)
                      · intro x hx
                        rw [interior_Icc] at hx
                        exact ((hdiff x (Set.Ioo_subset_Icc_self hx)).add
                          ((differentiableAt_id).const_mul μ₁)).differentiableWithinAt
                      · intro x hx
                        rw [interior_Icc] at hx
                        have hd := hdiff x (Set.Ioo_subset_Icc_self hx)
                        have : deriv (fun t => g t + μ₁ * t) x = deriv g x + μ₁ := by
                          have h := (hd.hasDerivAt.add ((hasDerivAt_id' x).const_mul μ₁)).deriv
                          rw [mul_one] at h
                          exact h
                        rw [this]; linarith [(hA3 x (Set.Ioo_subset_Icc_self hx)).2]
                    have h2 : MonotoneOn (fun t => g t + L₁ * t) (Set.Icc tl tu) := by
                      apply monotoneOn_of_deriv_nonneg (convex_Icc tl tu)
                      · exact hcont.add (continuousOn_const.mul continuousOn_id)
                      · intro x hx
                        rw [interior_Icc] at hx
                        exact ((hdiff x (Set.Ioo_subset_Icc_self hx)).add
                          ((differentiableAt_id).const_mul L₁)).differentiableWithinAt
                      · intro x hx
                        rw [interior_Icc] at hx
                        have hd := hdiff x (Set.Ioo_subset_Icc_self hx)
                        have : deriv (fun t => g t + L₁ * t) x = deriv g x + L₁ := by
                          have h := (hd.hasDerivAt.add ((hasDerivAt_id' x).const_mul L₁)).deriv
                          rw [mul_one] at h
                          exact h
                        rw [this]; linarith [(hA3 x (Set.Ioo_subset_Icc_self hx)).1]
                    have key : ∀ x ∈ Set.Icc tl tu, ∀ y ∈ Set.Icc tl tu, x ≤ y →
                        μ₁ * (y - x) ≤ g x - g y ∧ g x - g y ≤ L₁ * (y - x) := by
                      intro x hx y hy hxy
                      have a1 := h1 hx hy hxy
                      have a2 := h2 hx hy hxy
                      simp only at a1 a2
                      constructor <;> linarith
                    intro x hx y hy
                    rcases le_total x y with hxy | hxy
                    · obtain ⟨k1, k2⟩ := key x hx y hy hxy
                      have e1 := mul_le_mul_of_nonneg_left k1 (sub_nonneg.2 hxy)
                      have e0 : 0 ≤ μ₁ * (y - x) := mul_nonneg hμ₁.le (sub_nonneg.2 hxy)
                      constructor
                      · nlinarith only [e1]
                      · rw [abs_of_nonpos (by linarith only [hxy] : x - y ≤ 0), abs_le]
                        constructor <;> linarith only [k1, k2, e0]
                    · obtain ⟨k1, k2⟩ := key y hy x hx hxy
                      have e1 := mul_le_mul_of_nonneg_left k1 (sub_nonneg.2 hxy)
                      have e0 : 0 ≤ μ₁ * (x - y) := mul_nonneg hμ₁.le (sub_nonneg.2 hxy)
                      constructor
                      · nlinarith only [e1]
                      · rw [abs_of_nonneg (by linarith only [hxy] : 0 ≤ x - y), abs_le]
                        constructor <;> linarith only [k1, k2, e0]
                  set a : ℕ → ℝ := fun k : ℕ => c / (k : ℝ) with ha
                  set T := OnlineUBSR.iterate ℓ lam tl tu t₀ a ξ with hT
                  set ν : Measure ℝ := μ.map (fun ω => -X ω) with hν
                  have hνprob : IsProbabilityMeasure ν :=
                    Measure.isProbabilityMeasure_map (hX.neg).aemeasurable
                  set ρ : ℕ → ℝ := fun j => 1 - 2 * μ₁ * a j + L₁ ^ 2 * a j ^ 2 with hρ
                  set P : ℕ → ℝ := fun k => ∏ j ∈ Finset.Ioc k n, ρ j with hP
                  set Q : ℝ := ∑ j ∈ Finset.Ioc 0 n, a j ^ 2 * P j with hQ
                  set step : ℕ → ℝ → ℝ → ℝ := fun k x z => OnlineUBSR.proj tl tu (x + a k * (ℓ (z - x) - lam))
                    with hstep
                  have ha0 : ∀ k, 0 ≤ a k := fun k => div_nonneg hc0.le (Nat.cast_nonneg k)
                  have hρnn : ∀ j, 0 ≤ ρ j := by
                    clear * - hμL hμ₁ hL₁ ha0 hρ
                    intro j
                    simp only [hρ]
                    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul hμL hμL hμ₁.le hL₁.le) (sq_nonneg (a j))
                    nlinarith only [sq_nonneg (1 - μ₁ * a j), h1]
                  have hPnn : ∀ k, 0 ≤ P k := fun k => Finset.prod_nonneg fun j _ => hρnn j
                  have hPn : P n = 1 := by simp [hP]
                  have hPsucc : ∀ k, k < n → P k = ρ (k + 1) * P (k + 1) := by
                    intro k hk
                    simp only [hP]
                    have : Finset.Ioc k n = insert (k + 1) (Finset.Ioc (k + 1) n) := by
                      ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
                    rw [this, Finset.prod_insert (by simp)]
                  have hprojmem : ∀ x, OnlineUBSR.proj tl tu x ∈ Set.Icc tl tu := by
                    intro x
                    simp only [OnlineUBSR.proj]
                    constructor
                    · exact le_min (le_max_left _ _) htlu.le
                    · exact min_le_right _ _
                  have hprojid : ∀ x ∈ Set.Icc tl tu, OnlineUBSR.proj tl tu x = x := by
                    intro x hx
                    simp only [OnlineUBSR.proj]
                    rw [max_eq_right hx.1, min_eq_left hx.2]
                  have hprojLip : ∀ x y, |OnlineUBSR.proj tl tu x - OnlineUBSR.proj tl tu y| ≤ |x - y| := by
                    intro x y
                    simp only [OnlineUBSR.proj]
                    calc |min (max tl x) tu - min (max tl y) tu| ≤ max |max tl x - max tl y| |tu - tu| :=
                          abs_min_sub_min_le_max _ _ _ _
                      _ ≤ |x - y| := by
                        rw [sub_self, abs_zero]
                        apply max_le _ (abs_nonneg _)
                        rw [max_comm tl x, max_comm tl y]
                        exact abs_max_sub_max_le_abs _ _ _
                  have hTstep : ∀ k ω, T (k + 1) ω = step (k + 1) (T k ω) (ξ (k + 1) ω) := fun _ _ => rfl
                  have hTmem : ∀ k ω, T k ω ∈ Set.Icc tl tu := by
                    intro k ω
                    cases k with
                    | zero => exact ht₀
                    | succ k => rw [hTstep]; exact hprojmem _
                  have hstepmeas : ∀ k, Measurable (fun p : ℝ × ℝ => step k p.1 p.2) := by
                    intro k
                    apply Continuous.measurable
                    simp only [hstep, OnlineUBSR.proj]
                    fun_prop
                  have hTmeas : ∀ k, Measurable (T k) := by
                    intro k
                    induction k with
                    | zero => exact measurable_const
                    | succ k ih =>
                      change Measurable (fun ω => step (k + 1) (T k ω) (ξ (k + 1) ω))
                      exact (hstepmeas (k + 1)).comp (ih.prodMk (hξ k))
                  have hindep : ∀ k, IndepFun (T k) (ξ (k + 1)) μ := by
                    have hiI := (iIndepFun_iff_iIndep (fun _ => inferInstance) (fun n => ξ (n + 1)) μ).1 hind
                    have hle : ∀ i, MeasurableSpace.comap (ξ (i + 1)) inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
                      fun i => (hξ i).comap_le
                    have hTF : ∀ k, Measurable[⨆ i ∈ Set.Iio k, MeasurableSpace.comap (ξ (i + 1)) inferInstance] (T k) := by
                      intro k
                      induction k with
                      | zero => exact measurable_const
                      | succ k ih =>
                        have h1 : Measurable[⨆ i ∈ Set.Iio (k + 1), MeasurableSpace.comap (ξ (i + 1)) inferInstance] (T k) := by
                          apply ih.mono _ le_rfl
                          apply iSup₂_le
                          intro i hi
                          exact le_iSup₂ (f := fun i (_ : i ∈ Set.Iio (k + 1)) => MeasurableSpace.comap (ξ (i + 1)) inferInstance) i
                            (by simp only [Set.mem_Iio] at hi ⊢; omega)
                        have h2 : Measurable[⨆ i ∈ Set.Iio (k + 1), MeasurableSpace.comap (ξ (i + 1)) inferInstance] (ξ (k + 1)) := by
                          apply Measurable.of_comap_le
                          exact le_iSup₂ (f := fun i (_ : i ∈ Set.Iio (k + 1)) => MeasurableSpace.comap (ξ (i + 1)) inferInstance) k
                            (by simp)
                        exact (hstepmeas (k + 1)).comp (h1.prodMk h2)
                    intro k
                    have hI := indep_iSup_of_disjoint hle hiI (S := Set.Iio k) (T := {k})
                      (Set.disjoint_singleton_right.2 (by simp))
                    rw [IndepFun_iff_Indep]
                    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hI (hTF k).comap_le) ?_
                    exact le_iSup₂ (f := fun i (_ : i ∈ ({k} : Set ℕ)) => MeasurableSpace.comap (ξ (i + 1)) inferInstance) k
                      (by simp)
                  have hξν : ∀ k, μ.map (ξ (k + 1)) = ν := fun k => (hident k).map_eq
                  have hνbd : ∀ᵐ z ∂ν, z ∈ Set.Icc (-M₀) M₀ := by
                    rw [hν]
                    refine (ae_map_iff (p := fun z => z ∈ Set.Icc (-M₀) M₀)
                      (show Measurable (fun ω => -X ω) from hX.neg).aemeasurable measurableSet_Icc).2 ?_
                    filter_upwards [hA2] with ω h
                    rw [abs_le] at h
                    exact ⟨by linarith only [h.2], by linarith only [h.1]⟩
                  have hξbd : ∀ k, ∀ᵐ ω ∂μ, ξ (k + 1) ω ∈ Set.Icc (-M₀) M₀ := by
                    intro k
                    have : ∀ᵐ z ∂(μ.map (ξ (k + 1))), z ∈ Set.Icc (-M₀) M₀ := by rw [hξν k]; exact hνbd
                    exact ae_of_ae_map (hξ k).aemeasurable this
                  have hFF : ∀ k (F : ℝ × ℝ → ℝ), Measurable F →
                      (∃ C, ∀ x ∈ Set.Icc tl tu, ∀ z ∈ Set.Icc (-M₀) M₀, |F (x, z)| ≤ C) →
                      ∫ ω, F (T k ω, ξ (k + 1) ω) ∂μ = ∫ ω, (∫ z, F (T k ω, z) ∂ν) ∂μ := by
                    intro k F hF hFb
                    obtain ⟨C, hC⟩ := hFb
                    have hmap : μ.map (fun ω => (T k ω, ξ (k + 1) ω)) = (μ.map (T k)).prod ν := by
                      rw [← hξν k]
                      exact (indepFun_iff_map_prod_eq_prod_map_map (hTmeas k).aemeasurable (hξ k).aemeasurable).1
                        (hindep k)
                    have hpm : AEMeasurable (fun ω => (T k ω, ξ (k + 1) ω)) μ :=
                      ((hTmeas k).prodMk (hξ k)).aemeasurable
                    have hint : Integrable (fun ω => F (T k ω, ξ (k + 1) ω)) μ := by
                      refine Integrable.of_bound (hF.comp_aemeasurable hpm).aestronglyMeasurable C ?_
                      filter_upwards [hξbd k] with ω hω
                      rw [Real.norm_eq_abs]
                      exact hC _ (hTmem k ω) _ hω
                    have hintP : Integrable F ((μ.map (T k)).prod ν) := by
                      rw [← hmap]
                      exact (integrable_map_measure hF.aestronglyMeasurable.aemeasurable.aestronglyMeasurable hpm).2 hint
                    calc ∫ ω, F (T k ω, ξ (k + 1) ω) ∂μ
                        = ∫ p, F p ∂(μ.map (fun ω => (T k ω, ξ (k + 1) ω))) :=
                          (integral_map hpm hF.aestronglyMeasurable).symm
                      _ = ∫ p, F p ∂((μ.map (T k)).prod ν) := by rw [hmap]
                      _ = ∫ x, ∫ z, F (x, z) ∂ν ∂(μ.map (T k)) := integral_prod F hintP
                      _ = ∫ ω, ∫ z, F (T k ω, z) ∂ν ∂μ :=
                          integral_map (hTmeas k).aemeasurable
                            (hF.stronglyMeasurable.integral_prod_right' (ν := ν)).aestronglyMeasurable
                  have hℓLip : ∀ u ∈ Set.Icc (-M₀ - tu) (M₀ - tl), ∀ v ∈ Set.Icc (-M₀ - tu) (M₀ - tl),
                      |ℓ u - ℓ v| ≤ L₁ * |u - v| := by
                    intro u hu v hv
                    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := ℓ) (fun x _ => hℓdiff x)
                      (fun x hx => by rw [Real.norm_eq_abs]; exact hLip x hx) (convex_Icc _ _) hv hu
                    simpa [Real.norm_eq_abs] using this
                  have hℓint : ∀ x, Integrable (fun z => ℓ (z - x)) ν := by
                    intro x
                    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -M₀ - x) (b := M₀ - x)).exists_bound_of_continuousOn
                      hℓc.continuousOn
                    refine Integrable.of_bound (C := C)
                      ((hℓc.measurable.comp (measurable_id.sub_const x)).aestronglyMeasurable) ?_
                    filter_upwards [hνbd] with z hz
                    exact hC _ ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
                  have hgν : ∀ x, ∫ z, ℓ (z - x) ∂ν = g x + lam := by
                    intro x
                    rw [hν, integral_map (φ := fun ω => -X ω) (f := fun z => ℓ (z - x))
                      (show Measurable (fun ω => -X ω) from hX.neg).aemeasurable
                      (hℓc.comp (continuous_sub_right x)).aestronglyMeasurable]
                    simp only [hg, OnlineUBSR.gFun]
                    ring
                  have hstep2 : ∀ k, ∀ x ∈ Set.Icc tl tu, ∀ y ∈ Set.Icc tl tu,
                      ∫ z, (step k x z - step k y z) ^ 2 ∂ν ≤ ρ k * (x - y) ^ 2 := by
                    clear * - hνbd hprojLip hℓLip hstep hstepmeas hprojmem hℓint hgν hgmono ha0 hρ hνprob
                    intro k x hx y hy
                    have hD : ∀ᵐ z ∂ν, (step k x z - step k y z) ^ 2 ≤
                        (x - y) ^ 2 + 2 * a k * (x - y) * (ℓ (z - x) - ℓ (z - y)) + a k ^ 2 * L₁ ^ 2 * (x - y) ^ 2 := by
                      filter_upwards [hνbd] with z hz
                      have h1 := hprojLip (x + a k * (ℓ (z - x) - lam)) (y + a k * (ℓ (z - y) - lam))
                      have h2 := hℓLip (z - x) ⟨by linarith only [hz.1, hx.2], by linarith only [hz.2, hx.1]⟩
                        (z - y) ⟨by linarith only [hz.1, hy.2], by linarith only [hz.2, hy.1]⟩
                      have h3 : (step k x z - step k y z) ^ 2 ≤ (x - y + a k * (ℓ (z - x) - ℓ (z - y))) ^ 2 := by
                        rw [sq_le_sq]
                        simp only [hstep]
                        calc _ ≤ _ := h1
                          _ = _ := by congr 1; ring
                      have h4 : (ℓ (z - x) - ℓ (z - y)) ^ 2 ≤ L₁ ^ 2 * (x - y) ^ 2 := by
                        rw [show z - x - (z - y) = -(x - y) by ring, abs_neg] at h2
                        calc (ℓ (z - x) - ℓ (z - y)) ^ 2 = |ℓ (z - x) - ℓ (z - y)| ^ 2 := (sq_abs _).symm
                          _ ≤ (L₁ * |x - y|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
                          _ = _ := by rw [mul_pow, sq_abs]
                      have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (a k))
                      linear_combination h3 + h5
                    have hsm : ∀ w, Measurable (fun z => step k w z) := fun w =>
                      (hstepmeas k).comp (measurable_const.prodMk measurable_id)
                    have hint1 : Integrable (fun z => (step k x z - step k y z) ^ 2) ν := by
                      refine Integrable.of_bound (C := (tu - tl) ^ 2)
                        ((((hsm x).sub (hsm y)).pow_const 2).aestronglyMeasurable) (Filter.Eventually.of_forall ?_)
                      intro z
                      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                      have m1 := hprojmem (x + a k * (ℓ (z - x) - lam))
                      have m2 := hprojmem (y + a k * (ℓ (z - y) - lam))
                      have : |step k x z - step k y z| ≤ tu - tl := by
                        simp only [hstep]; rw [abs_le]; constructor <;> linarith only [m1.1, m1.2, m2.1, m2.2]
                      calc (step k x z - step k y z) ^ 2 = |step k x z - step k y z| ^ 2 := (sq_abs _).symm
                        _ ≤ (tu - tl) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
                    have hint2 : Integrable (fun z => (x - y) ^ 2 + 2 * a k * (x - y) * (ℓ (z - x) - ℓ (z - y)) +
                        a k ^ 2 * L₁ ^ 2 * (x - y) ^ 2) ν :=
                      ((integrable_const _).add (((hℓint x).sub (hℓint y)).const_mul _)).add (integrable_const _)
                    have hle := integral_mono_ae hint1 hint2 hD
                    have hcx : ∫ z, (ℓ (z - x) - ℓ (z - y)) ∂ν = g x - g y := by
                      rw [integral_sub (hℓint x) (hℓint y), hgν, hgν]; ring
                    have i1 : Integrable (fun z => 2 * a k * (x - y) * (ℓ (z - x) - ℓ (z - y))) ν :=
                      ((hℓint x).sub (hℓint y)).const_mul _
                    have heq : ∫ z, ((x - y) ^ 2 + 2 * a k * (x - y) * (ℓ (z - x) - ℓ (z - y)) +
                            a k ^ 2 * L₁ ^ 2 * (x - y) ^ 2) ∂ν =
                          (x - y) ^ 2 + 2 * a k * (x - y) * (g x - g y) + a k ^ 2 * L₁ ^ 2 * (x - y) ^ 2 := by
                      have e1 : ∫ z, ((x - y) ^ 2 + 2 * a k * (x - y) * (ℓ (z - x) - ℓ (z - y)) +
                            a k ^ 2 * L₁ ^ 2 * (x - y) ^ 2) ∂ν =
                          ∫ z, ((x - y) ^ 2 + 2 * a k * (x - y) * (ℓ (z - x) - ℓ (z - y))) ∂ν +
                            ∫ _z, (a k ^ 2 * L₁ ^ 2 * (x - y) ^ 2) ∂ν :=
                        integral_add ((integrable_const _).add i1) (integrable_const _)
                      have e2 : ∫ z, ((x - y) ^ 2 + 2 * a k * (x - y) * (ℓ (z - x) - ℓ (z - y))) ∂ν =
                          ∫ _z, (x - y) ^ 2 ∂ν + ∫ z, 2 * a k * (x - y) * (ℓ (z - x) - ℓ (z - y)) ∂ν :=
                        integral_add (integrable_const _) i1
                      have e3 : ∫ z, 2 * a k * (x - y) * (ℓ (z - x) - ℓ (z - y)) ∂ν =
                          2 * a k * (x - y) * (g x - g y) := by
                        rw [integral_const_mul, hcx]
                      have e4 : ∀ C : ℝ, ∫ _z, C ∂ν = C := fun C => by
                        rw [integral_const, probReal_univ, one_smul]
                      rw [e1, e2, e3, e4, e4]
                    have h6 := (hgmono x hx y hy).1
                    have h7 := mul_le_mul_of_nonneg_left h6 (by linarith only [ha0 k] : (0:ℝ) ≤ 2 * a k)
                    have hfin : (x - y) ^ 2 + 2 * a k * (x - y) * (g x - g y) + a k ^ 2 * L₁ ^ 2 * (x - y) ^ 2
                        ≤ ρ k * (x - y) ^ 2 := by
                      simp only [hρ]
                      linear_combination h7
                    rw [heq] at hle
                    exact hle.trans hfin
                  -- value functions
                  let W : ℕ → ℝ → ℝ := fun r => Nat.rec (motive := fun _ => ℝ → ℝ)
                    (fun x => |OnlineUBSR.proj tl tu x - ts|)
                    (fun r Wr x => ∫ z, Wr (step (n - r) x z) ∂ν) r
                  have hW0 : ∀ x, W 0 x = |OnlineUBSR.proj tl tu x - ts| := fun _ => rfl
                  have hWs : ∀ r x, W (r + 1) x = ∫ z, W r (step (n - r) x z) ∂ν := fun _ _ => rfl
                  have hWmeas : ∀ r, Measurable (W r) := by
                    intro r
                    induction r with
                    | zero =>
                      apply Continuous.measurable
                      show Continuous (fun x => |OnlineUBSR.proj tl tu x - ts|)
                      simp only [OnlineUBSR.proj]
                      fun_prop
                    | succ r ih =>
                      show Measurable (fun x => ∫ z, W r (step (n - r) x z) ∂ν)
                      exact ((ih.comp (hstepmeas (n - r))).stronglyMeasurable.integral_prod_right'
                        (ν := ν)).measurable
                  have hWbd : ∀ r x, 0 ≤ W r x ∧ W r x ≤ tu - tl := by
                    intro r
                    induction r with
                    | zero =>
                      intro x
                      rw [hW0]
                      have m1 := hprojmem x
                      refine ⟨abs_nonneg _, ?_⟩
                      rw [abs_le]; constructor <;> linarith only [m1.1, m1.2, hroot.1.1, hroot.1.2]
                    | succ r ih =>
                      intro x
                      rw [hWs]
                      refine ⟨integral_nonneg (fun z => (ih _).1), ?_⟩
                      have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun z => W r (step (n - r) x z))
                        (C := tu - tl) (Filter.Eventually.of_forall (fun z => by
                          rw [Real.norm_eq_abs, abs_of_nonneg (ih _).1]; exact (ih _).2))
                      rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
                      exact (le_abs_self _).trans this
                  have hWLip : ∀ r, r ≤ n → ∀ x ∈ Set.Icc tl tu, ∀ y ∈ Set.Icc tl tu,
                      |W r x - W r y| ≤ Real.sqrt (P (n - r)) * |x - y| := by
                    clear * - hPn hW0 hWs hprojLip hstepmeas hWmeas hWbd hprojmem hstep2 hPsucc hρnn hPnn hstep hνprob
                    have hsm : ∀ k w, Measurable (fun z => step k w z) := fun k w =>
                      (hstepmeas k).comp (measurable_const.prodMk measurable_id)
                    have hWint : ∀ r k w, Integrable (fun z => W r (step k w z)) ν := by
                      intro r k w
                      refine Integrable.of_bound (C := tu - tl) ((hWmeas r).comp (hsm k w)).aestronglyMeasurable
                        (Filter.Eventually.of_forall (fun z => ?_))
                      rw [Real.norm_eq_abs, abs_of_nonneg (hWbd _ _).1]; exact (hWbd _ _).2
                    -- Jensen: ∫|f| ≤ sqrt ∫ f²
                    have hJ : ∀ f : ℝ → ℝ, Integrable f ν → Integrable (fun z => f z ^ 2) ν →
                        ∫ z, |f z| ∂ν ≤ Real.sqrt (∫ z, f z ^ 2 ∂ν) := by
                      intro f hf hf2
                      set m := ∫ z, |f z| ∂ν with hm
                      have hm0 : 0 ≤ m := integral_nonneg (fun _ => abs_nonneg _)
                      have h0 : 0 ≤ ∫ z, (|f z| - m) ^ 2 ∂ν := integral_nonneg (fun _ => sq_nonneg _)
                      have he : ∫ z, (|f z| - m) ^ 2 ∂ν = ∫ z, f z ^ 2 ∂ν - m ^ 2 := by
                        have e1 : (fun z => (|f z| - m) ^ 2) = fun z => (f z ^ 2 - 2 * m * |f z|) + m ^ 2 := by
                          funext z; rw [sub_sq, sq_abs]; ring
                        have e2 : ∫ z, ((f z ^ 2 - 2 * m * |f z|) + m ^ 2) ∂ν =
                            ∫ z, (f z ^ 2 - 2 * m * |f z|) ∂ν + ∫ _z, m ^ 2 ∂ν :=
                          integral_add (hf2.sub (hf.abs.const_mul _)) (integrable_const _)
                        have e3 : ∫ z, (f z ^ 2 - 2 * m * |f z|) ∂ν = ∫ z, f z ^ 2 ∂ν - ∫ z, 2 * m * |f z| ∂ν :=
                          integral_sub hf2 (hf.abs.const_mul _)
                        have e4 : ∫ z, 2 * m * |f z| ∂ν = 2 * m * m := by rw [integral_const_mul, ← hm]
                        have e5 : ∫ _z, m ^ 2 ∂ν = m ^ 2 := by rw [integral_const, probReal_univ, one_smul]
                        rw [e1, e2, e3, e4, e5]; ring
                      rw [he] at h0
                      exact Real.le_sqrt_of_sq_le (by linarith only [h0])
                    intro r
                    induction r with
                    | zero =>
                      intro _ x hx y hy
                      rw [Nat.sub_zero, hPn, Real.sqrt_one, one_mul, hW0, hW0]
                      calc _ ≤ |(OnlineUBSR.proj tl tu x - ts) - (OnlineUBSR.proj tl tu y - ts)| :=
                            abs_abs_sub_abs_le_abs_sub _ _
                        _ = |OnlineUBSR.proj tl tu x - OnlineUBSR.proj tl tu y| := by ring_nf
                        _ ≤ |x - y| := hprojLip x y
                    | succ r ih =>
                      intro hr x hx y hy
                      have ih' := ih (by omega)
                      have hk : n - (r + 1) < n := by omega
                      have hk' : n - (r + 1) + 1 = n - r := by omega
                      have hPe : P (n - (r + 1)) = ρ (n - r) * P (n - r) := by
                        rw [hPsucc _ hk, hk']
                      rw [hWs, hWs, ← integral_sub (hWint _ _ _) (hWint _ _ _)]
                      have hsq : Integrable (fun z => (step (n - r) x z - step (n - r) y z) ^ 2) ν := by
                        refine Integrable.of_bound (C := (tu - tl) ^ 2)
                          ((((hsm _ x).sub (hsm _ y)).pow_const 2).aestronglyMeasurable)
                          (Filter.Eventually.of_forall ?_)
                        intro z
                        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                        have m1 := hprojmem (x + a (n - r) * (ℓ (z - x) - lam))
                        have m2 := hprojmem (y + a (n - r) * (ℓ (z - y) - lam))
                        have : |step (n - r) x z - step (n - r) y z| ≤ tu - tl := by
                          simp only [hstep]; rw [abs_le]; constructor <;> linarith only [m1.1, m1.2, m2.1, m2.2]
                        calc (step (n - r) x z - step (n - r) y z) ^ 2
                            = |step (n - r) x z - step (n - r) y z| ^ 2 := (sq_abs _).symm
                          _ ≤ (tu - tl) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
                      have hdi : Integrable (fun z => step (n - r) x z - step (n - r) y z) ν := by
                        refine Integrable.of_bound (C := tu - tl)
                          (((hsm _ x).sub (hsm _ y)).aestronglyMeasurable) (Filter.Eventually.of_forall ?_)
                        intro z
                        rw [Real.norm_eq_abs]
                        have m1 := hprojmem (x + a (n - r) * (ℓ (z - x) - lam))
                        have m2 := hprojmem (y + a (n - r) * (ℓ (z - y) - lam))
                        simp only [hstep]; rw [abs_le]; constructor <;> linarith only [m1.1, m1.2, m2.1, m2.2]
                      calc |∫ z, (W r (step (n - r) x z) - W r (step (n - r) y z)) ∂ν|
                          ≤ ∫ z, |W r (step (n - r) x z) - W r (step (n - r) y z)| ∂ν :=
                            abs_integral_le_integral_abs
                        _ ≤ ∫ z, Real.sqrt (P (n - r)) * |step (n - r) x z - step (n - r) y z| ∂ν := by
                            apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
                              (hdi.abs.const_mul _)
                            exact Filter.Eventually.of_forall (fun z => ih' _ (hprojmem _) _ (hprojmem _))
                        _ = Real.sqrt (P (n - r)) * ∫ z, |step (n - r) x z - step (n - r) y z| ∂ν :=
                            integral_const_mul _ _
                        _ ≤ Real.sqrt (P (n - r)) * Real.sqrt (ρ (n - r) * (x - y) ^ 2) := by
                            apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
                            exact (hJ _ hdi hsq).trans (Real.sqrt_le_sqrt (hstep2 _ x hx y hy))
                        _ = Real.sqrt (P (n - (r + 1))) * |x - y| := by
                            rw [hPe, Real.sqrt_mul (hρnn _), Real.sqrt_mul (hρnn _), Real.sqrt_sq_eq_abs]
                            ring
                  have hTower : ∀ k, k ≤ n → ∫ ω, W (n - k) (T k ω) ∂μ = W n t₀ := by
                    intro k hk
                    induction k with
                    | zero =>
                      have : ∀ ω, T 0 ω = t₀ := fun _ => rfl
                      simp only [this, Nat.sub_zero, integral_const, probReal_univ, one_smul]
                    | succ k ih =>
                      have hk' : k ≤ n := by omega
                      have e1 : n - k = (n - (k + 1)) + 1 := by omega
                      have e2 : n - (n - (k + 1)) = k + 1 := by omega
                      rw [← ih hk']
                      have hF := hFF k (fun p => W (n - (k + 1)) (step (k + 1) p.1 p.2))
                        ((hWmeas _).comp (hstepmeas _))
                        ⟨tu - tl, fun x _ z _ => by
                          rw [abs_of_nonneg (hWbd _ _).1]; exact (hWbd _ _).2⟩
                      have hth : ∀ ω, W (n - k) (T k ω) = ∫ z, W (n - (k + 1)) (step (k + 1) (T k ω) z) ∂ν := by
                        intro ω; rw [e1, hWs, e2]
                      simp_rw [hth, hTstep]
                      exact hF
                  have hMGF : ∀ θ : ℝ, ∀ k, k ≤ n →
                      ∫ ω, Real.exp (θ * (W (n - k) (T k ω) - W n t₀)) ∂μ ≤
                        Real.exp (θ ^ 2 * (L₁ ^ 2 * M₀ ^ 2 * ∑ j ∈ Finset.Ioc 0 k, a j ^ 2 * P j) / 2) := by
                    intro θ k hk
                    induction k with
                    | zero =>
                      have : ∀ ω, T 0 ω = t₀ := fun _ => rfl
                      simp [this]
                    | succ k ih =>
                      have hk' : k ≤ n := by omega
                      have e1 : n - k = (n - (k + 1)) + 1 := by omega
                      have e2 : n - (n - (k + 1)) = k + 1 := by omega
                      obtain ⟨cc, hcc⟩ : ∃ cc : ℝ, cc = P (k + 1) * a (k + 1) ^ 2 * L₁ ^ 2 * M₀ ^ 2 := ⟨_, rfl⟩
                      have hstepz : ∀ x, Measurable (fun z => step (k + 1) x z) := fun x =>
                        (hstepmeas (k + 1)).comp measurable_prodMk_left
                      have hinner : ∀ x ∈ Set.Icc tl tu,
                          ∫ z, Real.exp (θ * (W (n - (k + 1)) (step (k + 1) x z) - W (n - k) x)) ∂ν ≤
                            Real.exp (θ ^ 2 * cc / 2) := by
                        intro x hx
                        set h : ℝ → ℝ := fun z => W (n - (k + 1)) (step (k + 1) x z) - W (n - k) x with hh
                        have hhm : Measurable h := ((hWmeas _).comp (hstepz x)).sub measurable_const
                        have hWi : Integrable (fun z => W (n - (k + 1)) (step (k + 1) x z)) ν := by
                          refine Integrable.of_bound (C := tu - tl) ((hWmeas _).comp (hstepz x)).aestronglyMeasurable ?_
                          refine Filter.Eventually.of_forall (fun z => ?_)
                          rw [Real.norm_eq_abs, abs_of_nonneg (hWbd _ _).1]; exact (hWbd _ _).2
                        have hmean : ∫ z, h z ∂ν = 0 := by
                          simp only [hh]
                          rw [integral_sub hWi (integrable_const _), integral_const, probReal_univ,
                            one_smul, e1, hWs, e2]
                          ring
                        obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt (P (k + 1)) * a (k + 1) * L₁ * M₀ := ⟨_, rfl⟩
                        have hr0 : 0 ≤ r := hr ▸ mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (ha0 _)) hL₁.le) hM₀
                        obtain ⟨m, hm⟩ : ∃ m : ℝ, m = W (n - (k + 1)) (step (k + 1) x 0) - W (n - k) x := ⟨_, rfl⟩
                        have hb : ∀ᵐ z ∂ν, h z ∈ Set.Icc (m - r) (m + r) := by
                          filter_upwards [hνbd] with z hz
                          have hL := hWLip (n - (k + 1)) (by omega) (step (k + 1) x z) (hprojmem _)
                            (step (k + 1) x 0) (hprojmem _)
                          rw [e2] at hL
                          have hs : |step (k + 1) x z - step (k + 1) x 0| ≤ a (k + 1) * L₁ * M₀ := by
                            refine (hprojLip _ _).trans ?_
                            have hu : z - x ∈ Set.Icc (-M₀ - tu) (M₀ - tl) := ⟨by linarith only [hz.1, hx.2], by linarith only [hz.2, hx.1]⟩
                            have hv : 0 - x ∈ Set.Icc (-M₀ - tu) (M₀ - tl) := ⟨by linarith only [hM₀, hx.2], by linarith only [hM₀, hx.1]⟩
                            have hl := hℓLip _ hu _ hv
                            have hzz : |z - x - (0 - x)| ≤ M₀ := by
                              rw [show z - x - (0 - x) = z by ring, abs_le]; exact ⟨hz.1, hz.2⟩
                            calc |x + a (k + 1) * (ℓ (z - x) - lam) - (x + a (k + 1) * (ℓ (0 - x) - lam))|
                                = a (k + 1) * |ℓ (z - x) - ℓ (0 - x)| := by
                                  rw [show x + a (k + 1) * (ℓ (z - x) - lam) - (x + a (k + 1) * (ℓ (0 - x) - lam))
                                    = a (k + 1) * (ℓ (z - x) - ℓ (0 - x)) by ring, abs_mul, abs_of_nonneg (ha0 _)]
                              _ ≤ a (k + 1) * (L₁ * M₀) := by
                                  apply mul_le_mul_of_nonneg_left _ (ha0 _)
                                  exact hl.trans (mul_le_mul_of_nonneg_left hzz hL₁.le)
                              _ = a (k + 1) * L₁ * M₀ := by ring
                          have hd : |h z - m| ≤ r := by
                            simp only [hh]; rw [hm]
                            rw [show W (n - (k + 1)) (step (k + 1) x z) - W (n - k) x -
                                (W (n - (k + 1)) (step (k + 1) x 0) - W (n - k) x) =
                                W (n - (k + 1)) (step (k + 1) x z) - W (n - (k + 1)) (step (k + 1) x 0) by ring]
                            refine hL.trans ?_
                            rw [hr, mul_assoc, mul_assoc]
                            apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
                            rw [← mul_assoc]; exact hs
                          rw [abs_le] at hd
                          exact ⟨by linarith only [hd.1], by linarith only [hd.2]⟩
                        have hsub := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
                          hhm.aemeasurable hb hmean
                        have hle := hsub.mgf_le θ
                        have hpar : (((‖m + r - (m - r)‖₊ / 2) ^ 2 : NNReal) : ℝ) = cc := by
                          push_cast
                          rw [show m + r - (m - r) = 2 * r by ring, Real.norm_eq_abs,
                            abs_of_nonneg (by linarith only [hr0]), hcc, hr]
                          rw [show (2 * (√(P (k + 1)) * a (k + 1) * L₁ * M₀) / 2) ^ 2 =
                            (√(P (k + 1))) ^ 2 * a (k + 1) ^ 2 * L₁ ^ 2 * M₀ ^ 2 by ring,
                            Real.sq_sqrt (hPnn _)]
                        rw [hpar] at hle
                        simp only [ProbabilityTheory.mgf] at hle
                        refine le_trans (le_of_eq ?_) (hle.trans (le_of_eq ?_))
                        · rfl
                        · congr 1; ring
                      set F : ℝ × ℝ → ℝ := fun p => Real.exp (θ * (W (n - k) p.1 - W n t₀)) *
                        Real.exp (θ * (W (n - (k + 1)) (step (k + 1) p.1 p.2) - W (n - k) p.1)) with hFdef
                      have hFeq : ∀ p, F p = Real.exp (θ * (W (n - (k + 1)) (step (k + 1) p.1 p.2) - W n t₀)) := by
                        intro p; simp only [hFdef]; rw [← Real.exp_add]; congr 1; ring
                      have hFm : Measurable F := by
                        simp only [hFdef]
                        exact (Real.measurable_exp.comp (measurable_const.mul
                          (((hWmeas _).comp measurable_fst).sub measurable_const))).mul
                          (Real.measurable_exp.comp (measurable_const.mul
                          (((hWmeas _).comp (hstepmeas _)).sub ((hWmeas _).comp measurable_fst))))
                      have hFb : ∃ C, ∀ x ∈ Set.Icc tl tu, ∀ z ∈ Set.Icc (-M₀) M₀, |F (x, z)| ≤ C := by
                        refine ⟨Real.exp (|θ| * (tu - tl)), fun x _ z _ => ?_⟩
                        rw [hFeq, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
                        have h1 := hWbd (n - (k + 1)) (step (k + 1) x z)
                        have h2 := hWbd n t₀
                        have hd : |W (n - (k + 1)) (step (k + 1) (x, z).1 (x, z).2) - W n t₀| ≤ tu - tl := by
                          rw [abs_le]; constructor <;> simp only <;> linarith only [h1.1, h1.2, h2.1, h2.2]
                        calc θ * (W (n - (k + 1)) (step (k + 1) (x, z).1 (x, z).2) - W n t₀)
                            ≤ |θ * (W (n - (k + 1)) (step (k + 1) (x, z).1 (x, z).2) - W n t₀)| := le_abs_self _
                          _ = |θ| * |W (n - (k + 1)) (step (k + 1) (x, z).1 (x, z).2) - W n t₀| := abs_mul _ _
                          _ ≤ |θ| * (tu - tl) := mul_le_mul_of_nonneg_left hd (abs_nonneg _)
                      have hFF' := hFF k F hFm hFb
                      have hGi : Integrable (fun ω => Real.exp (θ * (W (n - k) (T k ω) - W n t₀))) μ := by
                        refine Integrable.of_bound (C := Real.exp (|θ| * (tu - tl)))
                          (Real.measurable_exp.comp (measurable_const.mul
                            (((hWmeas _).comp (hTmeas k)).sub measurable_const))).aestronglyMeasurable ?_
                        refine Filter.Eventually.of_forall (fun ω => ?_)
                        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
                        have h1 := hWbd (n - k) (T k ω)
                        have h2 := hWbd n t₀
                        have hd : |W (n - k) (T k ω) - W n t₀| ≤ tu - tl := by
                          rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
                        calc θ * (W (n - k) (T k ω) - W n t₀) ≤ |θ * (W (n - k) (T k ω) - W n t₀)| := le_abs_self _
                          _ = |θ| * |W (n - k) (T k ω) - W n t₀| := abs_mul _ _
                          _ ≤ |θ| * (tu - tl) := mul_le_mul_of_nonneg_left hd (abs_nonneg _)
                      calc ∫ ω, Real.exp (θ * (W (n - (k + 1)) (T (k + 1) ω) - W n t₀)) ∂μ
                          = ∫ ω, F (T k ω, ξ (k + 1) ω) ∂μ := by
                            congr 1; funext ω; rw [hFeq, hTstep]
                        _ = ∫ ω, (∫ z, F (T k ω, z) ∂ν) ∂μ := hFF'
                        _ ≤ ∫ ω, Real.exp (θ * (W (n - k) (T k ω) - W n t₀)) * Real.exp (θ ^ 2 * cc / 2) ∂μ := by
                            refine integral_mono_of_nonneg ?_ (hGi.mul_const _) ?_
                            · refine Filter.Eventually.of_forall (fun ω => ?_)
                              exact integral_nonneg (fun z => by rw [hFeq]; exact (Real.exp_pos _).le)
                            · refine Filter.Eventually.of_forall (fun ω => ?_)
                              simp only [hFdef]
                              rw [integral_const_mul]
                              exact mul_le_mul_of_nonneg_left (hinner _ (hTmem k ω)) (Real.exp_pos _).le
                        _ = (∫ ω, Real.exp (θ * (W (n - k) (T k ω) - W n t₀)) ∂μ) * Real.exp (θ ^ 2 * cc / 2) :=
                            integral_mul_const _ _
                        _ ≤ Real.exp (θ ^ 2 * (L₁ ^ 2 * M₀ ^ 2 * ∑ j ∈ Finset.Ioc 0 k, a j ^ 2 * P j) / 2) *
                              Real.exp (θ ^ 2 * cc / 2) :=
                            mul_le_mul_of_nonneg_right (ih hk') (Real.exp_pos _).le
                        _ = Real.exp (θ ^ 2 * (L₁ ^ 2 * M₀ ^ 2 * ∑ j ∈ Finset.Ioc 0 (k + 1), a j ^ 2 * P j) / 2) := by
                            rw [← Real.exp_add, Finset.sum_Ioc_succ_top (by omega), hcc]; congr 1; ring
                  have hE2 : ∀ k, k ≤ n → (∫ ω, (T k ω - ts) ^ 2 ∂μ) * P k ≤
                      P 0 * (t₀ - ts) ^ 2 + σ ^ 2 * ∑ j ∈ Finset.Ioc 0 k, a j ^ 2 * P j := by
                    clear hMGF hTower hWLip hWbd hWmeas hWs hW0 hstep2 hℓLip hindep hstepmeas hLip hident hind
                      hA1l hA1u hA3 hδ0 hδ1 hc hμL hρnn hPn hprojmem hdiff
                    have hgmeas : Measurable g := by
                      have hm : StronglyMeasurable (fun p : ℝ × Ω => ℓ (-X p.2 - p.1)) :=
                        (hℓc.measurable.comp ((hX.comp measurable_snd).neg.sub measurable_fst)).stronglyMeasurable
                      have := (hm.integral_prod_right' (ν := μ)).measurable
                      exact this.sub_const lam
                    obtain ⟨Cℓ, hCℓ⟩ := (isCompact_Icc (a := -M₀ - tu) (b := M₀ - tl)).exists_bound_of_continuousOn
                      hℓc.continuousOn
                    have hd : ∀ x ∈ Set.Icc tl tu, |x - ts| ≤ tu - tl := by
                      intro x hx
                      rw [abs_le]; constructor <;> linarith only [hx.1, hx.2, hroot.1.1, hroot.1.2]
                    have hgbd : ∀ x ∈ Set.Icc tl tu, |g x| ≤ L₁ * (tu - tl) := by
                      intro x hx
                      have h := (hgmono x hx ts hroot.1).2
                      rw [hroot.2, sub_zero] at h
                      exact h.trans (mul_le_mul_of_nonneg_left (hd x hx) hL₁.le)
                    have hℓbd : ∀ x ∈ Set.Icc tl tu, ∀ z ∈ Set.Icc (-M₀) M₀, |ℓ (z - x)| ≤ Cℓ := by
                      intro x hx z hz
                      have := hCℓ (z - x) (by constructor <;> linarith only [hx.1, hx.2, hz.1, hz.2])
                      rwa [Real.norm_eq_abs] at this
                    have hbint : ∀ f : Ω → ℝ, Measurable f → ∀ C : ℝ, (∀ ω, |f ω| ≤ C) → Integrable f μ :=
                      fun f hf C hC => Integrable.of_bound (C := C) hf.aestronglyMeasurable
                        (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω)
                    set Y : ℝ × ℝ → ℝ := fun p => ℓ (p.2 - p.1) - lam - g p.1 with hY
                    have hYmeas : Measurable Y :=
                      ((hℓc.measurable.comp (measurable_snd.sub measurable_fst)).sub_const lam).sub
                        (hgmeas.comp measurable_fst)
                    have hY2meas : Measurable (fun p => Y p ^ 2) := hYmeas.pow_const 2
                    set K : ℝ := Cℓ + |lam| + L₁ * (tu - tl) with hK
                    have hYbd : ∀ x ∈ Set.Icc tl tu, ∀ z ∈ Set.Icc (-M₀) M₀, |Y (x, z)| ≤ K := by
                      intro x hx z hz
                      have h1 := hℓbd x hx z hz
                      have h2 := hgbd x hx
                      simp only [hY, hK]
                      rw [abs_le] at h1 h2 ⊢
                      have h3 := le_abs_self lam
                      have h4 := neg_abs_le lam
                      constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3, h4]
                    have hY2bd : ∀ x ∈ Set.Icc tl tu, ∀ z ∈ Set.Icc (-M₀) M₀, |Y (x, z) ^ 2| ≤ K ^ 2 := by
                      intro x hx z hz
                      rw [abs_pow]
                      exact pow_le_pow_left₀ (abs_nonneg _) (hYbd x hx z hz) 2
                    set V : ℝ → ℝ := fun x => ∫ z, Y (x, z) ^ 2 ∂ν with hV
                    have hVmeas : Measurable V :=
                      (hY2meas.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
                    have hY2int : ∀ x ∈ Set.Icc tl tu, Integrable (fun z => Y (x, z) ^ 2) ν := by
                      intro x hx
                      refine Integrable.of_bound (C := K ^ 2)
                        (hY2meas.comp measurable_prodMk_left).aestronglyMeasurable ?_
                      filter_upwards [hνbd] with z hz
                      rw [Real.norm_eq_abs]
                      exact hY2bd x hx z hz
                    have hVbd : ∀ x ∈ Set.Icc tl tu, |V x| ≤ K ^ 2 := by
                      intro x hx
                      rw [abs_of_nonneg (integral_nonneg fun z => sq_nonneg _)]
                      have := integral_mono_ae (hY2int x hx) (integrable_const (K ^ 2))
                        (by filter_upwards [hνbd] with z hz; exact (le_abs_self _).trans (hY2bd x hx z hz))
                      simpa using this
                    have hYint : ∀ x, Integrable (fun z => Y (x, z)) ν := by
                      intro x
                      exact ((hℓint x).sub (integrable_const lam)).sub (integrable_const (g x))
                    have hYmean : ∀ x, ∫ z, Y (x, z) ∂ν = 0 := by
                      intro x
                      simp only [hY]
                      rw [integral_sub ?_ (integrable_const _), integral_sub (hℓint x) (integrable_const _), hgν x]
                      · simp
                      · exact (hℓint x).sub (integrable_const _)
                    have hinner : ∀ b : ℝ, ∀ x ∈ Set.Icc tl tu,
                        ∫ z, (x - ts + b * (ℓ (z - x) - lam)) ^ 2 ∂ν = (x - ts + b * g x) ^ 2 + b ^ 2 * V x := by
                      intro b x hx
                      have e : (fun z => (x - ts + b * (ℓ (z - x) - lam)) ^ 2) = fun z =>
                          ((x - ts + b * g x) ^ 2 + (2 * (x - ts + b * g x) * b) * Y (x, z)) + b ^ 2 * Y (x, z) ^ 2 := by
                        funext z; simp only [hY]; ring
                      rw [e, integral_add ?_ ?_, integral_add ?_ ?_, integral_const_mul, integral_const_mul, hYmean x]
                      · simp [hV]
                      all_goals first
                        | exact integrable_const _
                        | exact (hYint x).const_mul _
                        | exact (hY2int x hx).const_mul _
                        | exact (integrable_const _).add ((hYint x).const_mul _)
                    have hone : ∀ k, ∫ ω, (T (k + 1) ω - ts) ^ 2 ∂μ ≤
                        ρ (k + 1) * ∫ ω, (T k ω - ts) ^ 2 ∂μ + a (k + 1) ^ 2 * σ ^ 2 := by
                      intro k
                      set b := a (k + 1) with hb
                      have hb0 : 0 ≤ b := ha0 _
                      have hρe : ρ (k + 1) = 1 - 2 * μ₁ * b + L₁ ^ 2 * b ^ 2 := rfl
                      set F : ℝ × ℝ → ℝ := fun p => (p.1 - ts + b * (ℓ (p.2 - p.1) - lam)) ^ 2 with hF
                      have hFmeas : Measurable F :=
                        (((measurable_fst.sub_const ts).add (measurable_const.mul
                          ((hℓc.measurable.comp (measurable_snd.sub measurable_fst)).sub_const lam)))).pow_const 2
                      have hFbd : ∀ x ∈ Set.Icc tl tu, ∀ z ∈ Set.Icc (-M₀) M₀,
                          |F (x, z)| ≤ ((tu - tl) + b * (Cℓ + |lam|)) ^ 2 := by
                        intro x hx z hz
                        simp only [hF]
                        rw [abs_pow]
                        apply pow_le_pow_left₀ (abs_nonneg _)
                        have h1 := hℓbd x hx z hz
                        have h2 := hd x hx
                        have h3 : |ℓ (z - x) - lam| ≤ Cℓ + |lam| := by
                          rw [abs_le] at h1 ⊢
                          have h5 := le_abs_self lam
                          have h6 := neg_abs_le lam
                          constructor <;> linarith only [h1.1, h1.2, h5, h6]
                        calc |x - ts + b * (ℓ (z - x) - lam)| ≤ |x - ts| + |b * (ℓ (z - x) - lam)| :=
                              abs_add_le _ _
                          _ = |x - ts| + b * |ℓ (z - x) - lam| := by rw [abs_mul, abs_of_nonneg hb0]
                          _ ≤ _ := add_le_add h2 (mul_le_mul_of_nonneg_left h3 hb0)
                      have hstepF : ∀ ω, (T (k + 1) ω - ts) ^ 2 ≤ F (T k ω, ξ (k + 1) ω) := by
                        intro ω
                        rw [hTstep]
                        simp only [hF, hstep]
                        have h := hprojLip (T k ω + b * (ℓ (ξ (k + 1) ω - T k ω) - lam)) ts
                        rw [hprojid ts hroot.1] at h
                        have e : T k ω + b * (ℓ (ξ (k + 1) ω - T k ω) - lam) - ts =
                            T k ω - ts + b * (ℓ (ξ (k + 1) ω - T k ω) - lam) := by ring
                        rw [e] at h
                        exact sq_le_sq.mpr h
                      have hFint : Integrable (fun ω => F (T k ω, ξ (k + 1) ω)) μ := by
                        refine Integrable.of_bound (C := ((tu - tl) + b * (Cℓ + |lam|)) ^ 2)
                          (hFmeas.comp ((hTmeas k).prodMk (hξ k))).aestronglyMeasurable ?_
                        filter_upwards [hξbd k] with ω hω
                        rw [Real.norm_eq_abs]; exact hFbd _ (hTmem k ω) _ hω
                      have h1 : ∫ ω, (T (k + 1) ω - ts) ^ 2 ∂μ ≤ ∫ ω, F (T k ω, ξ (k + 1) ω) ∂μ :=
                        integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => sq_nonneg _) hFint
                          (Filter.Eventually.of_forall hstepF)
                      rw [hFF k F hFmeas ⟨_, hFbd⟩] at h1
                      have h2 : ∫ ω, (∫ z, F (T k ω, z) ∂ν) ∂μ =
                          ∫ ω, ((T k ω - ts + b * g (T k ω)) ^ 2 + b ^ 2 * V (T k ω)) ∂μ := by
                        apply integral_congr_ae
                        exact Filter.Eventually.of_forall fun ω => hinner b (T k ω) (hTmem k ω)
                      have hint1 : Integrable (fun ω => (T k ω - ts) ^ 2) μ :=
                        hbint _ (((hTmeas k).sub_const ts).pow_const 2) ((tu - tl) ^ 2) fun ω => by
                          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hd _ (hTmem k ω)) 2
                      have hint2 : Integrable (fun ω => V (T k ω)) μ :=
                        hbint _ (hVmeas.comp (hTmeas k)) (K ^ 2) fun ω => hVbd _ (hTmem k ω)
                      have h3 : ∫ ω, ((T k ω - ts + b * g (T k ω)) ^ 2 + b ^ 2 * V (T k ω)) ∂μ ≤
                          ∫ ω, (ρ (k + 1) * (T k ω - ts) ^ 2 + b ^ 2 * V (T k ω)) ∂μ := by
                        refine integral_mono_of_nonneg ?_ ((hint1.const_mul _).add (hint2.const_mul _)) ?_
                        · refine Filter.Eventually.of_forall fun ω => ?_
                          have : 0 ≤ V (T k ω) := integral_nonneg fun z => sq_nonneg _
                          exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) this)
                        · refine Filter.Eventually.of_forall fun ω => ?_
                          have hx := hTmem k ω
                          have hg1 := (hgmono (T k ω) hx ts hroot.1).1
                          have hg2 := (hgmono (T k ω) hx ts hroot.1).2
                          rw [hroot.2, sub_zero] at hg1 hg2
                          have hg3 : g (T k ω) ^ 2 ≤ L₁ ^ 2 * (T k ω - ts) ^ 2 := by
                            have := sq_le_sq.mpr (show |g (T k ω)| ≤ abs (L₁ * |T k ω - ts|) by
                              rw [abs_of_nonneg (mul_nonneg hL₁.le (abs_nonneg _) : (0:ℝ) ≤ L₁ * |T k ω - ts|)]; exact hg2)
                            rw [mul_pow, sq_abs] at this; exact this
                          have e1 := mul_le_mul_of_nonneg_left hg1 (by positivity : (0:ℝ) ≤ 2 * b)
                          have e2 := mul_le_mul_of_nonneg_left hg3 (by positivity : (0:ℝ) ≤ b ^ 2)
                          show (T k ω - ts + b * g (T k ω)) ^ 2 + b ^ 2 * V (T k ω) ≤
                            ρ (k + 1) * (T k ω - ts) ^ 2 + b ^ 2 * V (T k ω)
                          rw [hρe]
                          linear_combination e1 + e2
                      have h4 : ∫ ω, (ρ (k + 1) * (T k ω - ts) ^ 2 + b ^ 2 * V (T k ω)) ∂μ =
                          ρ (k + 1) * ∫ ω, (T k ω - ts) ^ 2 ∂μ + b ^ 2 * ∫ ω, V (T k ω) ∂μ := by
                        rw [integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul,
                          integral_const_mul]
                      have h5 : ∫ ω, V (T k ω) ∂μ = ∫ ω, Y (T k ω, ξ (k + 1) ω) ^ 2 ∂μ :=
                        (hFF k (fun p => Y p ^ 2) hY2meas ⟨_, hY2bd⟩).symm
                      have hnoise : ∫ ω, Y (T k ω, ξ (k + 1) ω) ^ 2 ∂μ ≤ σ ^ 2 := by
                        have hle : OnlineUBSR.iterSigma T k ≤ ‹MeasurableSpace Ω› :=
                          iSup₂_le fun j _ => (hTmeas j).comap_le
                        have h4 : μ[fun ω => Y (T k ω, ξ (k + 1) ω) ^ 2 | OnlineUBSR.iterSigma T k]
                            ≤ᵐ[μ] fun _ => σ ^ 2 := hA4 k
                        calc ∫ ω, Y (T k ω, ξ (k + 1) ω) ^ 2 ∂μ
                            = ∫ ω, (μ[fun ω => Y (T k ω, ξ (k + 1) ω) ^ 2 | OnlineUBSR.iterSigma T k]) ω ∂μ :=
                              (integral_condExp hle).symm
                          _ ≤ ∫ ω, σ ^ 2 ∂μ := integral_mono_ae integrable_condExp (integrable_const _) h4
                          _ = σ ^ 2 := by simp
                      have hb2 : 0 ≤ b ^ 2 := sq_nonneg _
                      calc ∫ ω, (T (k + 1) ω - ts) ^ 2 ∂μ ≤ _ := h1
                        _ = _ := h2
                        _ ≤ _ := h3
                        _ = _ := h4
                        _ ≤ ρ (k + 1) * ∫ ω, (T k ω - ts) ^ 2 ∂μ + b ^ 2 * σ ^ 2 := by
                          rw [h5]; exact add_le_add_right (mul_le_mul_of_nonneg_left hnoise hb2) _
                    intro k hk
                    induction k with
                    | zero =>
                      have : ∫ ω, (T 0 ω - ts) ^ 2 ∂μ = (t₀ - ts) ^ 2 := by
                        show ∫ ω, (t₀ - ts) ^ 2 ∂μ = (t₀ - ts) ^ 2
                        rw [integral_const, probReal_univ, one_smul]
                      rw [this, Finset.Ioc_self, Finset.sum_empty, mul_zero, add_zero, mul_comm]
                    | succ k ih =>
                      have ih' := ih (by omega)
                      have h1 := hone k
                      rw [Finset.sum_Ioc_succ_top (by omega)]
                      have hPk := hPsucc k (by omega)
                      have hPk1 := hPnn (k + 1)
                      calc (∫ ω, (T (k + 1) ω - ts) ^ 2 ∂μ) * P (k + 1)
                          ≤ (ρ (k + 1) * ∫ ω, (T k ω - ts) ^ 2 ∂μ + a (k + 1) ^ 2 * σ ^ 2) * P (k + 1) :=
                            mul_le_mul_of_nonneg_right h1 hPk1
                        _ = (∫ ω, (T k ω - ts) ^ 2 ∂μ) * P k + σ ^ 2 * (a (k + 1) ^ 2 * P (k + 1)) := by
                            rw [hPk]; ring
                        _ ≤ _ := by linear_combination ih'
                  -- analytic bounds
                  have hPk : ∀ k, k ≤ n → P k ≤ Real.exp (L₁ ^ 2 * c ^ 2 * Real.pi ^ 2 / 6) *
                      Real.exp (2 * μ₁ * c * (Real.log ((k : ℝ) + 1) - Real.log ((n : ℝ) + 1))) := by
                    clear * - hρnn hρ hP ha hc hc0 hμ₁
                    intro k hk
                    have hρle : ∀ j, ρ j ≤ Real.exp (-2 * μ₁ * a j + L₁ ^ 2 * a j ^ 2) := by
                      intro j
                      have := Real.add_one_le_exp (-2 * μ₁ * a j + L₁ ^ 2 * a j ^ 2)
                      simp only [hρ]; linarith only [this]
                    have h1 : P k ≤ ∏ j ∈ Finset.Ioc k n, Real.exp (-2 * μ₁ * a j + L₁ ^ 2 * a j ^ 2) :=
                      Finset.prod_le_prod (fun j _ => hρnn j) (fun j _ => hρle j)
                    rw [← Real.exp_sum] at h1
                    have hS2 : ∑ j ∈ Finset.Ioc k n, (1 / (j : ℝ) ^ 2) ≤ Real.pi ^ 2 / 6 := by
                      calc ∑ j ∈ Finset.Ioc k n, (1 / (j : ℝ) ^ 2)
                          ≤ ∑ j ∈ Finset.range (n + 1), (1 / (j : ℝ) ^ 2) :=
                            Finset.sum_le_sum_of_subset_of_nonneg
                              (fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Ioc.mp hj).2))
                              (fun j _ _ => one_div_nonneg.mpr (sq_nonneg _))
                        _ ≤ Real.pi ^ 2 / 6 := sum_le_hasSum _ (fun j _ => one_div_nonneg.mpr (sq_nonneg _)) hasSum_zeta_two
                    have hS1 : ∀ m, k ≤ m → Real.log ((m : ℝ) + 1) - Real.log ((k : ℝ) + 1) ≤
                        ∑ j ∈ Finset.Ioc k m, (1 / (j : ℝ)) := by
                      intro m hm
                      induction m, hm using Nat.le_induction with
                      | base => simp
                      | succ m hkm ih =>
                        rw [Finset.sum_Ioc_succ_top hkm]
                        have hpos : (0 : ℝ) < (m : ℝ) + 1 := Nat.cast_add_one_pos m
                        have hl : Real.log ((m : ℝ) + 1 + 1) - Real.log ((m : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
                          rw [← Real.log_div (add_pos hpos one_pos).ne' hpos.ne']
                          have := Real.log_le_sub_one_of_pos (x := ((m : ℝ) + 1 + 1) / ((m : ℝ) + 1)) (div_pos (add_pos hpos one_pos) hpos)
                          have e : ((m : ℝ) + 1 + 1) / ((m : ℝ) + 1) - 1 = 1 / ((m : ℝ) + 1) := by
                            rw [div_sub_one hpos.ne']; ring
                          linarith only [this, e]
                        push_cast
                        linarith only [ih, hl]
                    have hsum : ∑ j ∈ Finset.Ioc k n, (-2 * μ₁ * a j + L₁ ^ 2 * a j ^ 2) =
                        -(2 * μ₁ * c) * ∑ j ∈ Finset.Ioc k n, (1 / (j : ℝ)) +
                          L₁ ^ 2 * c ^ 2 * ∑ j ∈ Finset.Ioc k n, (1 / (j : ℝ) ^ 2) := by
                      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                      apply Finset.sum_congr rfl
                      intro j _
                      simp only [ha]; ring
                    rw [hsum] at h1
                    rw [← Real.exp_add]
                    refine h1.trans (Real.exp_le_exp.mpr ?_)
                    have := hS1 n hk
                    have h2 : 0 < 2 * μ₁ * c := by linarith only [hc]
                    have h3 : 0 ≤ L₁ ^ 2 * c ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
                    linear_combination mul_le_mul_of_nonneg_left hS2 h3 + mul_le_mul_of_nonneg_left this h2.le
                  have hP0 : P 0 * ((n : ℝ) ^ (μ₁ * c)) ^ 2 ≤ Real.exp (L₁ ^ 2 * c ^ 2 * Real.pi ^ 2 / 6) := by
                    clear * - hPk hn hc hμ₁ hc0
                    have h0 := hPk 0 (Nat.zero_le n)
                    simp only [Nat.cast_zero, zero_add, Real.log_one, zero_sub] at h0
                    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
                    rw [Real.rpow_def_of_pos hnpos, sq, ← Real.exp_add]
                    calc P 0 * Real.exp (Real.log n * (μ₁ * c) + Real.log n * (μ₁ * c))
                        ≤ (Real.exp (L₁ ^ 2 * c ^ 2 * Real.pi ^ 2 / 6) *
                            Real.exp (2 * μ₁ * c * -Real.log ((n : ℝ) + 1))) *
                            Real.exp (Real.log n * (μ₁ * c) + Real.log n * (μ₁ * c)) :=
                          mul_le_mul_of_nonneg_right h0 (Real.exp_pos _).le
                      _ = Real.exp (L₁ ^ 2 * c ^ 2 * Real.pi ^ 2 / 6) *
                            Real.exp (2 * μ₁ * c * (Real.log n - Real.log ((n : ℝ) + 1))) := by
                          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
                      _ ≤ Real.exp (L₁ ^ 2 * c ^ 2 * Real.pi ^ 2 / 6) * 1 := by
                          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
                          rw [Real.exp_le_one_iff]
                          have : Real.log n ≤ Real.log ((n : ℝ) + 1) :=
                            Real.log_le_log hnpos (by linarith only [])
                          have h2 : 0 < 2 * μ₁ * c := by linarith only [hc]
                          exact mul_nonpos_of_nonneg_of_nonpos h2.le (by linarith only [this])
                      _ = _ := mul_one _
                  have hQb : Q ≤ c ^ 2 * Real.exp (L₁ ^ 2 * c ^ 2 * Real.pi ^ 2 / 6) * (2 : ℝ) ^ (4 * μ₁ * c) /
                      ((2 * μ₁ * c - 1) * n) := by
                    clear * - hPk hn hc hμ₁ hc0 hQ ha
                    set E := Real.exp (L₁ ^ 2 * c ^ 2 * Real.pi ^ 2 / 6) with hE
                    set r := 2 * μ₁ * c with hr
                    set q := r - 1 with hq
                    have hq0 : 0 < q := by rw [hq, hr]; linarith only [hc]
                    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
                    have hN : (0 : ℝ) < (n : ℝ) + 1 := by linarith only [hnpos]
                    -- telescoping bound
                    have hB1 : ∀ x : ℝ, 1 ≤ x → 1 ≤ q → q * x ^ (q - 1) ≤ (x + 1) ^ q - x ^ q := by
                      intro x hx hq1
                      have hx0 : 0 < x := by linarith only [hx]
                      have h := one_add_mul_self_le_rpow_one_add (s := 1 / x) (by
                        have : 0 < 1 / x := one_div_pos.mpr hx0
                        linarith only [this]) hq1
                      have hxq : 0 < x ^ q := Real.rpow_pos_of_pos hx0 q
                      have e1 : (1 + 1 / x) ^ q * x ^ q = (x + 1) ^ q := by
                        rw [← Real.mul_rpow (by linarith only [one_div_pos.mpr hx0]) hx0.le]; congr 1; rw [add_mul, one_div_mul_cancel hx0.ne']; ring
                      have e2 : x ^ (q - 1) = x ^ q / x := Real.rpow_sub_one hx0.ne' q
                      have := mul_le_mul_of_nonneg_right h hxq.le
                      rw [e1] at this
                      rw [e2]
                      have e3 : (1 + q * (1 / x)) * x ^ q = x ^ q + q * (x ^ q / x) := by ring
                      linear_combination this
                    have hB2 : ∀ x : ℝ, 1 ≤ x → q ≤ 1 → q * x ^ (q - 1) ≤ x ^ q - (x - 1) ^ q := by
                      intro x hx hq1
                      have hx0 : 0 < x := by linarith only [hx]
                      have h := rpow_one_add_le_one_add_mul_self (s := -(1 / x)) (by
                        have : 1 / x ≤ 1 := by rw [div_le_one hx0]; exact hx
                        linarith only [this]) hq0.le hq1
                      have hxq : 0 < x ^ q := Real.rpow_pos_of_pos hx0 q
                      have e1 : (1 + -(1 / x)) ^ q * x ^ q = (x - 1) ^ q := by
                        rw [← Real.mul_rpow (by
                          have : 1 / x ≤ 1 := by rw [div_le_one hx0]; exact hx
                          linarith only [this]) hx0.le]; congr 1; rw [add_mul, neg_mul, one_div_mul_cancel hx0.ne']; ring
                      have e2 : x ^ (q - 1) = x ^ q / x := Real.rpow_sub_one hx0.ne' q
                      have := mul_le_mul_of_nonneg_right h hxq.le
                      rw [e1] at this
                      rw [e2]
                      have e3 : (1 + q * -(1 / x)) * x ^ q = x ^ q - q * (x ^ q / x) := by ring
                      linear_combination this
                    have hTel : ∑ j ∈ Finset.Ioc 0 n, ((j : ℝ) + 1) ^ (q - 1) ≤
                        (2 : ℝ) ^ q * ((n : ℝ) + 1) ^ q / q := by
                      rcases le_or_gt 1 q with hq1 | hq1
                      · have hm : ∀ m : ℕ, ∑ j ∈ Finset.Ioc 0 m, ((j : ℝ) + 1) ^ (q - 1) ≤
                            (((m : ℝ) + 2) ^ q - 2 ^ q) / q := by
                          intro m
                          induction m with
                          | zero => simp
                          | succ m ih =>
                            rw [Finset.sum_Ioc_succ_top (Nat.zero_le m)]
                            have := hB1 ((m : ℝ) + 2) (by linarith only [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]) hq1
                            push_cast
                            have e : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
                            have e' : (m : ℝ) + 1 + 2 = (m : ℝ) + 2 + 1 := by ring
                            rw [e, e']
                            have ih' := (le_div_iff₀ hq0).mp ih
                            rw [le_div_iff₀ hq0, add_mul]
                            linear_combination ih' + this
                        refine (hm n).trans ?_
                        rw [div_le_div_iff_of_pos_right hq0]
                        have h2q : 0 < (2 : ℝ) ^ q := Real.rpow_pos_of_pos two_pos q
                        have : ((n : ℝ) + 2) ^ q ≤ (2 : ℝ) ^ q * ((n : ℝ) + 1) ^ q := by
                          rw [← Real.mul_rpow zero_le_two hN.le]
                          exact Real.rpow_le_rpow (by linarith only [hnpos]) (by linarith only []) hq0.le
                        linarith only [h2q, this]
                      · have hm : ∀ m : ℕ, ∑ j ∈ Finset.Ioc 0 m, ((j : ℝ) + 1) ^ (q - 1) ≤
                            (((m : ℝ) + 1) ^ q - 1) / q := by
                          intro m
                          induction m with
                          | zero => simp
                          | succ m ih =>
                            rw [Finset.sum_Ioc_succ_top (Nat.zero_le m)]
                            have := hB2 ((m : ℝ) + 2) (by linarith only [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]) hq1.le
                            push_cast
                            have e : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
                            have e' : (m : ℝ) + 2 - 1 = (m : ℝ) + 1 := by ring
                            rw [e]
                            rw [e'] at this
                            have ih' := (le_div_iff₀ hq0).mp ih
                            rw [le_div_iff₀ hq0, add_mul]
                            linear_combination ih' + this
                        refine (hm n).trans ?_
                        rw [div_le_div_iff_of_pos_right hq0]
                        have h2q : 1 ≤ (2 : ℝ) ^ q := Real.one_le_rpow one_le_two hq0.le
                        have hnq : 0 ≤ ((n : ℝ) + 1) ^ q := (Real.rpow_pos_of_pos hN q).le
                        have := mul_le_mul_of_nonneg_right h2q hnq
                        linarith only [this]
                    -- termwise bound
                    have hterm : ∀ j ∈ Finset.Ioc 0 n, a j ^ 2 * P j ≤
                        4 * c ^ 2 * E / ((n : ℝ) + 1) ^ r * ((j : ℝ) + 1) ^ (q - 1) := by
                      intro j hj
                      have hj1 : 1 ≤ j := (Finset.mem_Ioc.mp hj).1
                      have hjn : j ≤ n := (Finset.mem_Ioc.mp hj).2
                      have hjpos : (0 : ℝ) < j := by exact_mod_cast hj1
                      have hJ : (0 : ℝ) < (j : ℝ) + 1 := by linarith only [hjpos]
                      have h := hPk j hjn
                      have eexp : Real.exp (r * (Real.log ((j : ℝ) + 1) - Real.log ((n : ℝ) + 1))) =
                          ((j : ℝ) + 1) ^ r / ((n : ℝ) + 1) ^ r := by
                        rw [Real.rpow_def_of_pos hJ, Real.rpow_def_of_pos hN, ← Real.exp_sub]; congr 1; ring
                      rw [eexp] at h
                      have ejr : ((j : ℝ) + 1) ^ r = ((j : ℝ) + 1) ^ (q - 1) * ((j : ℝ) + 1) ^ 2 := by
                        rw [← Real.rpow_natCast, ← Real.rpow_add hJ]; congr 1; rw [hq]; push_cast; ring
                      have haj : a j ^ 2 = c ^ 2 / (j : ℝ) ^ 2 := by simp only [ha]; rw [div_pow]
                      rw [haj]
                      have hjq : 0 ≤ ((j : ℝ) + 1) ^ (q - 1) := (Real.rpow_pos_of_pos hJ _).le
                      have hnr : 0 < ((n : ℝ) + 1) ^ r := Real.rpow_pos_of_pos hN r
                      have hE0 : 0 < E := Real.exp_pos _
                      have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
                      have h4 : ((j : ℝ) + 1) ^ 2 ≤ 4 * (j : ℝ) ^ 2 := by
                        have h2j : (j : ℝ) + 1 ≤ 2 * j := by linarith only [hj1']
                        calc ((j : ℝ) + 1) ^ 2 ≤ (2 * (j : ℝ)) ^ 2 := pow_le_pow_left₀ hJ.le h2j 2
                          _ = 4 * (j : ℝ) ^ 2 := by ring
                      calc c ^ 2 / (j : ℝ) ^ 2 * P j ≤ c ^ 2 / (j : ℝ) ^ 2 *
                            (E * (((j : ℝ) + 1) ^ (q - 1) * ((j : ℝ) + 1) ^ 2 / ((n : ℝ) + 1) ^ r)) := by
                            rw [← ejr]; exact mul_le_mul_of_nonneg_left h (div_nonneg (sq_nonneg _) (sq_nonneg _))
                        _ = c ^ 2 * E / ((n : ℝ) + 1) ^ r * ((j : ℝ) + 1) ^ (q - 1) *
                            (((j : ℝ) + 1) ^ 2 / (j : ℝ) ^ 2) := by ring
                        _ ≤ c ^ 2 * E / ((n : ℝ) + 1) ^ r * ((j : ℝ) + 1) ^ (q - 1) * 4 := by
                            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) hE0.le) hnr.le) hjq)
                            rw [div_le_iff₀ (pow_pos hjpos 2)]; linarith only [h4]
                        _ = _ := by ring
                    have hsum := Finset.sum_le_sum hterm
                    rw [← Finset.mul_sum] at hsum
                    have hK : 0 ≤ 4 * c ^ 2 * E / ((n : ℝ) + 1) ^ r := by
                      have := Real.exp_pos (L₁ ^ 2 * c ^ 2 * Real.pi ^ 2 / 6)
                      have := Real.rpow_pos_of_pos hN r
                      exact div_nonneg (mul_nonneg (mul_nonneg zero_le_four (sq_nonneg c)) (Real.exp_pos _).le) (Real.rpow_pos_of_pos hN r).le
                    have hQ1 := hsum.trans (mul_le_mul_of_nonneg_left hTel hK)
                    refine hQ1.trans ?_
                    -- 4 c² E / (n+1)^r * (2^q (n+1)^q / q) ≤ c² E 2^(2r) / (q n)
                    have hr' : r = q + 1 := by rw [hq]; ring
                    have e1 : ((n : ℝ) + 1) ^ r = ((n : ℝ) + 1) ^ q * ((n : ℝ) + 1) := by
                      rw [hr', Real.rpow_add hN, Real.rpow_one]
                    have e2 : (2 : ℝ) ^ (4 * μ₁ * c) = (2 : ℝ) ^ q * 2 ^ (r + 1) := by
                      rw [← Real.rpow_add two_pos]; congr 1; rw [hq, hr]; ring
                    have h2r : (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ (r + 1) :=
                      Real.rpow_le_rpow_of_exponent_le one_le_two (by rw [hr]; linarith only [hc])
                    have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]; norm_num
                    rw [e1, e2]
                    have hnq : 0 < ((n : ℝ) + 1) ^ q := Real.rpow_pos_of_pos hN q
                    have h2q : 0 < (2 : ℝ) ^ q := Real.rpow_pos_of_pos two_pos q
                    have hE0 : 0 < E := Real.exp_pos _
                    have hqr : 2 * μ₁ * c - 1 = q := by rw [hq, hr]
                    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (mul_pos hnq hN) hq0) (mul_pos hq0 hnpos)]
                    rw [h22] at h2r
                    have h4 : 4 * (q * n) ≤ 2 ^ (r + 1) * (q * ((n : ℝ) + 1)) :=
                      mul_le_mul h2r (mul_le_mul_of_nonneg_left (by linarith only []) hq0.le) (mul_pos hq0 hnpos).le (Real.rpow_pos_of_pos two_pos _).le
                    have hA : 0 ≤ c ^ 2 * E * 2 ^ q * ((n : ℝ) + 1) ^ q :=
                      (mul_pos (mul_pos (mul_pos (pow_pos hc0 2) hE0) h2q) hnq).le
                    calc 4 * c ^ 2 * E * (2 ^ q * ((n : ℝ) + 1) ^ q) * (q * n)
                        = (c ^ 2 * E * 2 ^ q * ((n : ℝ) + 1) ^ q) * (4 * (q * n)) := by ring
                      _ ≤ (c ^ 2 * E * 2 ^ q * ((n : ℝ) + 1) ^ q) * (2 ^ (r + 1) * (q * ((n : ℝ) + 1))) :=
                          mul_le_mul_of_nonneg_left h4 hA
                      _ = _ := by ring
                  -- final assembly
                  clear * - hW0 hprojid hTmem hTower hTmeas hroot hWbd hWmeas hE2 hPn hP0 hQb hPnn hMGF hn hc hμ₁ hσ hc0 hδ0 hδ1 hM₀ hL₁ hQ
                  have hf : ∀ ω, W 0 (T n ω) = |T n ω - ts| := by
                    intro ω; rw [hW0, hprojid _ (hTmem n ω)]
                  have hm0 : W n t₀ = ∫ ω, |T n ω - ts| ∂μ := by
                    have := hTower n le_rfl
                    simp only [Nat.sub_self] at this
                    rw [← this]
                    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => hf ω)
                  have hTnmeas : Measurable (fun ω => T n ω - ts) := (hTmeas n).sub_const ts
                  have hebd : ∀ ω, |T n ω - ts| ≤ tu - tl := by
                    intro ω
                    have h1 := hTmem n ω; have h2 := hroot.1
                    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
                  have hint_abs : Integrable (fun ω => |T n ω - ts|) μ := by
                    refine Integrable.of_bound (C := tu - tl) (hTnmeas.abs).aestronglyMeasurable ?_
                    exact Filter.Eventually.of_forall fun ω => by
                      rw [Real.norm_eq_abs, abs_abs]; exact hebd ω
                  have hint_sq : Integrable (fun ω => (T n ω - ts) ^ 2) μ := by
                    refine Integrable.of_bound (C := (tu - tl) ^ 2) (hTnmeas.pow_const 2).aestronglyMeasurable ?_
                    exact Filter.Eventually.of_forall fun ω => by
                      rw [Real.norm_eq_abs, abs_pow]
                      exact pow_le_pow_left₀ (abs_nonneg _) (hebd ω) 2
                  set m0 := W n t₀ with hm0def
                  have hm0nn : 0 ≤ m0 := (hWbd n t₀).1
                  -- Jensen: m0^2 ≤ ∫ e^2
                  have hjen : m0 ^ 2 ≤ ∫ ω, (T n ω - ts) ^ 2 ∂μ := by
                    clear * - hint_abs hint_sq hm0
                    have h1 : ∫ ω, 2 * m0 * |T n ω - ts| ∂μ ≤ ∫ ω, ((T n ω - ts) ^ 2 + m0 ^ 2) ∂μ := by
                      apply integral_mono (hint_abs.const_mul _) (hint_sq.add (integrable_const _))
                      intro ω
                      show 2 * m0 * |T n ω - ts| ≤ (T n ω - ts) ^ 2 + m0 ^ 2
                      have h := sq_nonneg (|T n ω - ts| - m0)
                      have hx : (|T n ω - ts| - m0) ^ 2 =
                          (T n ω - ts) ^ 2 - 2 * m0 * |T n ω - ts| + m0 ^ 2 := by
                        rw [sub_sq, sq_abs]; ring
                      linarith only [h, hx]
                    rw [integral_const_mul, integral_add hint_sq (integrable_const _), integral_const,
                      ← hm0] at h1
                    have hu : μ.real Set.univ = 1 := by simp [Measure.real]
                    rw [hu, one_smul] at h1
                    have e : 2 * m0 * m0 = 2 * m0 ^ 2 := by ring
                    linarith only [h1, e]
                  have hE2n := hE2 n le_rfl
                  rw [hPn, mul_one] at hE2n
                  -- mean term
                  set E6 := Real.exp (L₁ ^ 2 * c ^ 2 * Real.pi ^ 2 / 6) with hE6
                  set E12 := Real.exp (L₁ ^ 2 * c ^ 2 * Real.pi ^ 2 / 12) with hE12
                  have hE12sq : E12 ^ 2 = E6 := by
                    rw [hE12, hE6, sq, ← Real.exp_add]; ring_nf
                  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
                  have hD : 0 < 2 * μ₁ * c - 1 := by linarith only [hc]
                  set A := |t₀ - ts| / (n : ℝ) ^ (μ₁ * c) with hA
                  set B := c * σ * (2 : ℝ) ^ (2 * μ₁ * c) / (Real.sqrt (2 * μ₁ * c - 1) * Real.sqrt n) with hB
                  have hnpow : 0 < (n : ℝ) ^ (μ₁ * c) := Real.rpow_pos_of_pos hnpos _
                  have hA0 : 0 ≤ A := div_nonneg (abs_nonneg _) hnpow.le
                  have hB0 : 0 ≤ B := by
                    apply div_nonneg
                    · exact mul_nonneg (mul_nonneg hc0.le hσ.le) (Real.rpow_nonneg (by norm_num) _)
                    · exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
                  have hE12pos : 0 < E12 := Real.exp_pos _
                  have hE6pos : 0 < E6 := Real.exp_pos _
                  have hAsq : P 0 * (t₀ - ts) ^ 2 ≤ (E12 * A) ^ 2 := by
                    rw [mul_pow, hE12sq, hA, div_pow, sq_abs]
                    rw [mul_div_assoc', le_div_iff₀ (pow_pos hnpow 2)]
                    calc P 0 * (t₀ - ts) ^ 2 * ((n : ℝ) ^ (μ₁ * c)) ^ 2
                        = (P 0 * ((n : ℝ) ^ (μ₁ * c)) ^ 2) * (t₀ - ts) ^ 2 := by ring
                      _ ≤ E6 * (t₀ - ts) ^ 2 := mul_le_mul_of_nonneg_right hP0 (sq_nonneg _)
                  have hQnn : 0 ≤ Q := Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hPnn j)
                  have h2pow : ((2 : ℝ) ^ (2 * μ₁ * c)) ^ 2 = (2 : ℝ) ^ (4 * μ₁ * c) := by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
                  have hBsq : σ ^ 2 * Q ≤ (E12 * B) ^ 2 := by
                    rw [mul_pow, hE12sq, hB, div_pow, mul_pow, mul_pow, mul_pow, h2pow,
                      Real.sq_sqrt hD.le, Real.sq_sqrt hnpos.le]
                    calc σ ^ 2 * Q ≤ σ ^ 2 * (c ^ 2 * E6 * (2 : ℝ) ^ (4 * μ₁ * c) / ((2 * μ₁ * c - 1) * n)) :=
                          mul_le_mul_of_nonneg_left hQb (sq_nonneg _)
                      _ = E6 * (c ^ 2 * σ ^ 2 * (2 : ℝ) ^ (4 * μ₁ * c) / ((2 * μ₁ * c - 1) * n)) := by ring
                  have hmean : m0 ≤ E12 * (A + B) := by
                    clear * - hjen hE2n hAsq hBsq hm0nn hE12pos hA0 hB0
                    have hsq : m0 ^ 2 ≤ (E12 * A + E12 * B) ^ 2 := by
                      have hx := mul_nonneg (mul_nonneg hE12pos.le hA0) (mul_nonneg hE12pos.le hB0)
                      have he : (E12 * A + E12 * B) ^ 2 = (E12 * A) ^ 2 + (E12 * B) ^ 2 +
                        2 * ((E12 * A) * (E12 * B)) := by ring
                      rw [he]
                      linarith only [hjen, hE2n, hAsq, hBsq, hx]
                    rw [mul_add]
                    exact (pow_le_pow_iff_left₀ hm0nn (add_nonneg (mul_nonneg hE12pos.le hA0)
                      (mul_nonneg hE12pos.le hB0)) (by norm_num : (2:ℕ) ≠ 0)).mp hsq
                  -- subgaussian
                  set S := L₁ ^ 2 * M₀ ^ 2 * Q with hSdef
                  have hS0 : 0 ≤ S := mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hQnn
                  set Z : Ω → ℝ := fun ω => W 0 (T n ω) - m0 with hZ
                  have hZmeas : Measurable Z := ((hWmeas 0).comp (hTmeas n)).sub_const _
                  have hZbd : ∀ ω, |Z ω| ≤ tu - tl := by
                    intro ω
                    have h1 := hWbd 0 (T n ω); have h2 := hWbd n t₀
                    simp only [hZ]; rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
                  have hsub : HasSubgaussianMGF Z ⟨S, hS0⟩ μ := by
                    refine ⟨fun θ => ?_, fun θ => ?_⟩
                    · refine Integrable.of_bound (C := Real.exp (|θ| * (tu - tl)))
                        ((measurable_const.mul hZmeas).exp).aestronglyMeasurable ?_
                      refine Filter.Eventually.of_forall fun ω => ?_
                      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
                      apply Real.exp_le_exp.mpr
                      calc θ * Z ω ≤ |θ * Z ω| := le_abs_self _
                        _ = |θ| * |Z ω| := abs_mul _ _
                        _ ≤ |θ| * (tu - tl) := mul_le_mul_of_nonneg_left (hZbd ω) (abs_nonneg _)
                    · have := hMGF θ n le_rfl
                      show ProbabilityTheory.mgf Z μ θ ≤ Real.exp (S * θ ^ 2 / 2)
                      simp only [Nat.sub_self] at this
                      simp only [ProbabilityTheory.mgf, NNReal.coe_mk]
                      refine this.trans (le_of_eq ?_)
                      congr 1; simp only [hSdef, hQ]; ring
                  -- event
                  set s := Real.sqrt (Real.log (1 / δ) / (C₁ * n)) with hs
                  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
                  set Ev := {ω | |T n ω - ts| ≤ s + E12 * (A + B)} with hEv
                  have hcomp_sub : Evᶜ ⊆ {ω | s < Z ω} := by
                    intro ω hω
                    simp only [hEv, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hω
                    simp only [Set.mem_setOf_eq, hZ, hf]
                    linarith only [hω, hmean]
                  have hcomp : μ Evᶜ ≤ ENNReal.ofReal δ := by
                    clear * - hcomp_sub hsub hS0 hs hs0 hδ0 hδ1 hM₀ hSdef hQb hnpos hD hE6pos hE6 hc0 hL₁ hμ₁
                    refine (measure_mono hcomp_sub).trans ?_
                    rcases hS0.eq_or_lt with hS | hS
                    · have hsub0 : HasSubgaussianMGF Z 0 μ := by
                        have e : (⟨S, hS0⟩ : NNReal) = 0 := NNReal.eq (by exact hS.symm)
                        exact e ▸ hsub
                      have hae := hsub0.ae_eq_zero_of_hasSubgaussianMGF_zero
                      have : μ {ω | s < Z ω} = 0 := by
                        refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp hae)
                        simp only [Set.mem_setOf_eq, Pi.zero_apply] at hω ⊢
                        intro h; rw [h] at hω; linarith only [hω, hs0]
                      rw [this]; exact bot_le
                    · have hM0 : M₀ ≠ 0 := by
                        intro h; rw [hSdef, h] at hS; simp at hS
                      have hch := hsub.measure_ge_le hs0
                      change _ ≤ Real.exp (-s ^ 2 / (2 * S)) at hch
                      have hmono : μ {ω | s < Z ω} ≤ μ {ω | s ≤ Z ω} :=
                        measure_mono (fun ω (hω : s < Z ω) => (le_of_lt hω : s ≤ Z ω))
                      refine hmono.trans ?_
                      rw [← ofReal_measureReal (measure_ne_top μ _)]
                      apply ENNReal.ofReal_le_ofReal
                      refine hch.trans ?_
                      have hlog : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
                      have hM0pos : 0 < M₀ := lt_of_le_of_ne hM₀ (Ne.symm hM0)
                      set K := (2 : ℝ) ^ (4 * μ₁ * c) with hKdef
                      have hK : 0 < K := Real.rpow_pos_of_pos two_pos _
                      have h24 : (2 : ℝ) ^ (4 * μ₁ * c + 4) = K * 16 := by
                        rw [Real.rpow_add two_pos, hKdef]; norm_num
                      set R := (2 * μ₁ * c - 1) / (K * 16 * c ^ 2 * L₁ ^ 2 * M₀ ^ 2) * E6⁻¹ with hRdef
                      have hC₁ : C₁ = R := by
                        show (2 * μ₁ * c - 1) / ((2 : ℝ) ^ (4 * μ₁ * c + 4) * c ^ 2 * L₁ ^ 2 * M₀ ^ 2) *
                          Real.exp (-(L₁ ^ 2 * c ^ 2 * Real.pi ^ 2 / 6)) = R
                        rw [h24, Real.exp_neg]
                      have hRpos : 0 < R := by
                        rw [hRdef]; exact mul_pos (div_pos hD (mul_pos (mul_pos (mul_pos (mul_pos hK (by norm_num)) (pow_pos hc0 2)) (pow_pos hL₁ 2)) (pow_pos hM0pos 2))) (inv_pos.mpr hE6pos)
                      have hnQ : (n : ℝ) * Q ≤ c ^ 2 * E6 * K / (2 * μ₁ * c - 1) := by
                        have h1 := hQb
                        rw [le_div_iff₀ (mul_pos hD hnpos)] at h1
                        rw [le_div_iff₀ hD]
                        have e : Q * ((2 * μ₁ * c - 1) * n) = n * Q * (2 * μ₁ * c - 1) := by ring
                        linarith only [h1, e]
                      have hkey : R * n * (2 * S) ≤ 1 := by
                        calc R * n * (2 * S) = 2 * L₁ ^ 2 * M₀ ^ 2 * R * (n * Q) := by rw [hSdef]; ring
                          _ ≤ 2 * L₁ ^ 2 * M₀ ^ 2 * R * (c ^ 2 * E6 * K / (2 * μ₁ * c - 1)) :=
                              mul_le_mul_of_nonneg_left hnQ (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (sq_nonneg _)) hRpos.le)
                          _ = 1 / 8 := by
                              rw [hRdef]; field_simp; ring
                          _ ≤ 1 := by norm_num
                      have hCpos : 0 < R * n * (2 * S) := mul_pos (mul_pos hRpos hnpos) (mul_pos two_pos hS)
                      have hs2 : s ^ 2 = Real.log (1 / δ) / (R * n) := by
                        rw [hs, hC₁, Real.sq_sqrt (div_nonneg hlog.le (mul_pos hRpos hnpos).le)]
                      have hlogδ : Real.log δ = - Real.log (1 / δ) := by
                        rw [one_div, Real.log_inv, neg_neg]
                      have hge : Real.log (1 / δ) ≤ Real.log (1 / δ) / (R * n * (2 * S)) := by
                        rw [le_div_iff₀ hCpos]
                        calc Real.log (1 / δ) * (R * n * (2 * S)) ≤ Real.log (1 / δ) * 1 :=
                              mul_le_mul_of_nonneg_left hkey hlog.le
                          _ = Real.log (1 / δ) := mul_one _
                      have hfin : -s ^ 2 / (2 * S) ≤ Real.log δ := by
                        rw [hs2, neg_div, div_div, hlogδ, neg_le_neg_iff]; exact hge
                      exact (Real.exp_le_exp.mpr hfin).trans_eq (Real.exp_log hδ0)
                  have h1 : (1 : ENNReal) ≤ μ Ev + ENNReal.ofReal δ := by
                    have := measure_univ_le_add_compl (μ := μ) Ev
                    rw [measure_univ] at this
                    exact this.trans (add_le_add le_rfl hcomp)
                  rw [ENNReal.ofReal_sub _ hδ0.le, ENNReal.ofReal_one]
                  exact tsub_le_iff_right.mpr h1
