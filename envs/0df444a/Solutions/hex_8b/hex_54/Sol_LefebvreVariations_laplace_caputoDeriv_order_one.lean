-- Prove2me | solution 1 for LefebvreVariations.laplace_caputoDeriv_order_one
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-12T01:11:59.27545+00:00
-- url     : https://prove2.me/submissions/0f08ac37-8eaa-4241-b0cf-8813e9e63255

import Mathlib
import Definitions.hex_93.hex_63.Def_FractionalCalc_rlIntegral
import Definitions.hex_f2.hex_24.Def_FractionalCalc_caputoDeriv
import Definitions.hex_70.hex_17.Def_FractionalCalc_rlDeriv
import Definitions.hex_0f.hex_c5.Def_FractionalCalc_mittagLeffler
import Definitions.hex_9d.hex_ab.Def_QueueingFundamentals_Transient_laplace

set_option autoImplicit false

open MeasureTheory Set Classical QueueingFundamentals.Transient


/-- **Laplace transform of the Caputo derivative of order one.** For `f` of class `C¹` on `[0, ∞)` with
`|f|` and `|f'|` eventually at most `M e^{α t}`, and `Re s > max(α, 0)`, the Caputo derivative of order
`ν = 1` is `f'` and
`L[D^1 f](s) = s L[f](s) - f(0)`, the classical rule for differentiation (Podlubny, *Fractional Differential
Equations*, Academic Press 1999, Section 2.8, cited from memory; the general formula is Eq. 24 of the same
treatment of fractional calculus).

**Formalization Note.** Exactly the hypotheses of `FractionalCalc.laplace_caputoDeriv`, with `ν = 1`,
`n = ⌈ν⌉ = 1`: smoothness is only `ContDiffOn` on `[0, ∞)`, which is enough at order one because only `f(0)`
(the term `k = 0`) occurs and `f'` is computed on `(0, ∞)`. -/
theorem solution (α : ℝ) (f : ℝ → ℝ) (s : ℂ)
    (hsmooth : ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) f (Ici (0 : ℝ)))
    (hexp : ∃ M T : ℝ, 0 < M ∧ 0 < T ∧ ∀ t ≥ T, |f t| ≤ M * Real.exp (α * t))
    (hexpn : ∃ M T : ℝ, 0 < M ∧ 0 < T ∧ ∀ t ≥ T, |iteratedDeriv 1 f t| ≤ M * Real.exp (α * t))
    (hsα : α < s.re) (hs0 : 0 < s.re) :
    laplace (FractionalCalc.caputoDeriv 0 1 f) s =
      s ^ ((1 : ℝ) : ℂ) * laplace f s -
        Finset.sum (Finset.range 1) (fun k => s ^ ((1 : ℝ) - k - 1 : ℂ) * Complex.ofReal (iteratedDeriv k f (0 : ℝ))) := by
  obtain ⟨M₁, T₁, hM₁, hT₁, hfB⟩ := hexp
  obtain ⟨M₂, T₂, hM₂, hT₂, hdB⟩ := hexpn
  have hβ : 0 < s.re - α := sub_pos.mpr hsα
  have hcap : FractionalCalc.caputoDeriv 0 1 f = deriv f := by
    funext x
    simp only [FractionalCalc.caputoDeriv, Nat.ceil_one, Nat.cast_one, sub_self]
    simp [FractionalCalc.rlIntegral, iteratedDeriv_one]
  have hcont_f : ContinuousOn f (Ici 0) := hsmooth.continuousOn
  have hcont_dw : ContinuousOn (derivWithin f (Ici 0)) (Ici 0) := by
    have h := hsmooth.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) (uniqueDiffOn_Ici 0)
    rwa [iteratedDerivWithin_one] at h
  have hdw_eq : ∀ x ∈ Ioi (0:ℝ), derivWithin f (Ici 0) x = deriv f x :=
    fun x hx => derivWithin_of_mem_nhds (Ici_mem_nhds hx)
  have key_bound : ∀ (g : ℝ → ℝ) (M T : ℝ), 0 < M → 0 < T →
      ContinuousOn g (Ici 0) → (∀ t ≥ T, ‖g t‖ ≤ M * Real.exp (α * t)) →
      ∃ K : ℝ, 0 < K ∧ ∀ t ≥ 0, ‖g t‖ ≤ K * (Real.exp (α * t) + 1) := by
    intro g M T hM hT hgcont hgB
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hgcont.mono (fun t ht => ht.1))
    have hmax0 : (0:ℝ) ≤ max C M := le_max_of_le_right hM.le
    refine ⟨max C M + 1, by linarith, ?_⟩
    intro t ht
    have hK0 : (0:ℝ) ≤ max C M + 1 := by linarith
    have hCle : C ≤ max C M + 1 := le_trans (le_max_left _ _) (by linarith)
    have hMle : M ≤ max C M + 1 := le_trans (le_max_right _ _) (by linarith)
    have he1 : (1:ℝ) ≤ Real.exp (α * t) + 1 := by
      have := (Real.exp_pos (α * t)).le; linarith
    have he2 : Real.exp (α * t) ≤ Real.exp (α * t) + 1 := by linarith
    by_cases htT : t ≤ T
    · calc ‖g t‖ ≤ C := hC t ⟨ht, htT⟩
        _ ≤ (max C M + 1) * 1 := by rwa [mul_one]
        _ ≤ (max C M + 1) * (Real.exp (α * t) + 1) := mul_le_mul_of_nonneg_left he1 hK0
    · have htT' : T ≤ t := (not_le.mp htT).le
      calc ‖g t‖ ≤ M * Real.exp (α * t) := hgB t htT'
        _ ≤ (max C M + 1) * Real.exp (α * t) := mul_le_mul_of_nonneg_right hMle (Real.exp_pos _).le
        _ ≤ (max C M + 1) * (Real.exp (α * t) + 1) := mul_le_mul_of_nonneg_left he2 hK0
  obtain ⟨K₁, hK₁pos, hK₁⟩ := key_bound f M₁ T₁ hM₁ hT₁ hcont_f
    (fun t ht => by rw [Real.norm_eq_abs]; exact hfB t ht)
  obtain ⟨K₂, hK₂pos, hK₂⟩ := key_bound (derivWithin f (Ici 0)) M₂ T₂ hM₂ hT₂ hcont_dw (by
    intro t ht
    have ht0 : (0:ℝ) < t := lt_of_lt_of_le hT₂ ht
    rw [hdw_eq t ht0, Real.norm_eq_abs]
    have h := hdB t ht
    rwa [iteratedDeriv_one] at h)
  have hexp_norm : ∀ t : ℝ, ‖Complex.exp (-s * (t : ℂ))‖ = Real.exp (-(s.re * t)) := by
    intro t
    simp [Complex.norm_exp]
  have hprod_bound : ∀ (g : ℝ → ℝ) (K : ℝ), (∀ t : ℝ, t ≥ 0 → ‖g t‖ ≤ K * (Real.exp (α * t) + 1)) →
      ∀ t : ℝ, t ≥ 0 → ‖Complex.exp (-s * (t:ℂ)) * ((g t : ℝ) : ℂ)‖ ≤
        K * (Real.exp (-(s.re * t)) + Real.exp (-((s.re - α) * t))) := by
    intro g K hK t ht
    have h1 : ‖Complex.exp (-s * (t:ℂ)) * ((g t : ℝ) : ℂ)‖ = Real.exp (-(s.re * t)) * ‖g t‖ := by
      rw [norm_mul, hexp_norm]
      simp
    rw [h1]
    have h2 : Real.exp (-(s.re * t)) * ‖g t‖ ≤ Real.exp (-(s.re * t)) * (K * (Real.exp (α * t) + 1)) :=
      mul_le_mul_of_nonneg_left (hK t ht) (Real.exp_pos _).le
    refine le_trans h2 (le_of_eq ?_)
    have e1 : Real.exp (-(s.re * t)) * Real.exp (α * t) = Real.exp (-((s.re - α) * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-(s.re * t)) * (K * (Real.exp (α * t) + 1))
        = K * (Real.exp (-(s.re * t)) * Real.exp (α * t) + Real.exp (-(s.re * t))) := by ring
      _ = K * (Real.exp (-(s.re * t)) + Real.exp (-((s.re - α) * t))) := by rw [e1]; ring
  have hexp_int : ∀ c : ℝ, 0 < c → IntegrableOn (fun t : ℝ => Real.exp (-(c * t))) (Ioi (0:ℝ)) := by
    intro c hc
    have h := integrableOn_exp_mul_Ioi (a := -c) (by linarith) (0:ℝ)
    apply h.congr_fun _ measurableSet_Ioi
    intro t _
    show Real.exp (-c * t) = Real.exp (-(c * t))
    congr 1
    ring
  have hbound_int : ∀ K : ℝ, IntegrableOn
      (fun t : ℝ => K * (Real.exp (-(s.re * t)) + Real.exp (-((s.re - α) * t)))) (Ioi (0:ℝ)) := by
    intro K
    exact ((hexp_int s.re hs0).add (hexp_int _ hβ)).const_mul K
  have hu_cont : Continuous fun t : ℝ => Complex.exp (-s * (t : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hint_f : IntegrableOn (fun t : ℝ => Complex.exp (-s * (t:ℂ)) * ((f t : ℝ) : ℂ)) (Ioi (0:ℝ)) := by
    apply Integrable.mono' (hbound_int K₁)
    · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      apply ContinuousOn.mul hu_cont.continuousOn
      exact Complex.continuous_ofReal.comp_continuousOn (hcont_f.mono Ioi_subset_Ici_self)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hprod_bound f K₁ hK₁ t ht.le
  have hint_dw : IntegrableOn
      (fun t : ℝ => Complex.exp (-s * (t:ℂ)) * ((derivWithin f (Ici 0) t : ℝ) : ℂ)) (Ioi (0:ℝ)) := by
    apply Integrable.mono' (hbound_int K₂)
    · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      apply ContinuousOn.mul hu_cont.continuousOn
      exact Complex.continuous_ofReal.comp_continuousOn (hcont_dw.mono Ioi_subset_Ici_self)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hprod_bound (derivWithin f (Ici 0)) K₂ hK₂ t ht.le
  have htendsto_Ioi : ∀ g : ℝ → ℂ, IntegrableOn g (Ioi (0:ℝ)) →
      Filter.Tendsto (fun n : ℕ => ∫ t in (0:ℝ)..(n:ℝ), g t) Filter.atTop (nhds (∫ t in Ioi (0:ℝ), g t)) := by
    intro g hg
    have hU : (⋃ n : ℕ, Ioc (0:ℝ) (n:ℝ)) = Ioi (0:ℝ) := by
      ext t
      simp only [mem_iUnion, mem_Ioc, mem_Ioi]
      constructor
      · rintro ⟨n, hn1, -⟩; exact hn1
      · intro ht
        obtain ⟨n, hn⟩ := exists_nat_gt t
        exact ⟨n, ht, hn.le⟩
    have h := tendsto_setIntegral_of_monotone (s := fun n : ℕ => Ioc (0:ℝ) (n:ℝ))
      (μ := volume) (f := g) (fun n => measurableSet_Ioc)
      (by intro i j hij x hx; exact ⟨hx.1, le_trans hx.2 (by exact_mod_cast hij)⟩)
      (hU ▸ hg)
    rw [hU] at h
    apply h.congr'
    filter_upwards with n
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
  have hexp_tendsto : ∀ c : ℝ, 0 < c → Filter.Tendsto (fun R : ℝ => Real.exp (-c * R)) Filter.atTop (nhds 0) := by
    intro c hc
    have h1 : Filter.Tendsto (fun R : ℝ => c * R) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hc Filter.tendsto_id
    have h2 : Filter.Tendsto (fun R : ℝ => -(c * R)) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp h1
    have h3 := Real.tendsto_exp_atBot.comp h2
    apply h3.congr
    intro R
    simp only [Function.comp_apply, neg_mul]
  have hbound_tendsto : Filter.Tendsto
      (fun n : ℕ => K₁ * (Real.exp (-(s.re * (n:ℝ))) + Real.exp (-((s.re - α) * (n:ℝ))))) Filter.atTop (nhds 0) := by
    have e1 : Filter.Tendsto (fun n : ℕ => Real.exp (-(s.re * (n:ℝ)))) Filter.atTop (nhds 0) := by
      apply Filter.Tendsto.congr _ ((hexp_tendsto s.re hs0).comp tendsto_natCast_atTop_atTop)
      intro n
      simp only [Function.comp_apply]
      congr 1
      ring
    have e2 : Filter.Tendsto (fun n : ℕ => Real.exp (-((s.re - α) * (n:ℝ)))) Filter.atTop (nhds 0) := by
      apply Filter.Tendsto.congr _ ((hexp_tendsto _ hβ).comp tendsto_natCast_atTop_atTop)
      intro n
      simp only [Function.comp_apply]
      congr 1
      ring
    simpa using (e1.add e2).const_mul K₁
  have hbdy : Filter.Tendsto (fun n : ℕ => Complex.exp (-s * ((n:ℝ) : ℂ)) * (((f (n:ℝ)) : ℝ) : ℂ)) Filter.atTop (nhds 0) := by
    apply squeeze_zero_norm _ hbound_tendsto
    intro n
    exact hprod_bound f K₁ hK₁ (n:ℝ) (Nat.cast_nonneg n)
  have hu_deriv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (-s * (t : ℂ)))
      (Complex.exp (-s * (x : ℂ)) * (-s)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -s * (t : ℂ)) (-s) x := by
      simpa using ((hasDerivAt_id x).ofReal_comp.const_mul (-s))
    exact h1.cexp
  have hIBP : ∀ n : ℕ, (∫ t in (0:ℝ)..(n:ℝ),
        Complex.exp (-s * (t:ℂ)) * ((derivWithin f (Ici 0) t : ℝ) : ℂ))
      = Complex.exp (-s * ((n:ℝ):ℂ)) * ((f (n:ℝ) : ℝ) : ℂ) - ((f 0 : ℝ) : ℂ)
        - (-s) * (∫ t in (0:ℝ)..(n:ℝ), Complex.exp (-s * (t:ℂ)) * ((f t : ℝ) : ℂ)) := by
    intro n
    have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    have huIcc : Set.uIcc (0:ℝ) (n:ℝ) ⊆ Ici 0 := by
      rw [Set.uIcc_of_le hn0]; exact Icc_subset_Ici_self
    have hvderiv : ∀ x ∈ Set.Ioo (min (0:ℝ) (n:ℝ)) (max (0:ℝ) (n:ℝ)),
        HasDerivWithinAt (fun t : ℝ => ((f t : ℝ) : ℂ))
          (((derivWithin f (Ici 0)) x : ℝ) : ℂ) (Set.Ioi x) x := by
      intro x hx
      have hx0 : (0:ℝ) < x := by
        have hmin : min (0:ℝ) (n:ℝ) = 0 := min_eq_left hn0
        rw [hmin] at hx; exact hx.1
      have hcd : ContDiffAt ℝ ((1:ℕ) : WithTop ℕ∞) f x :=
        (hsmooth x (mem_Ici.mpr hx0.le)).contDiffAt (Ici_mem_nhds hx0)
      have hd : DifferentiableAt ℝ f x := hcd.differentiableAt (by norm_num)
      have hder : HasDerivWithinAt (fun t : ℝ => ((f t : ℝ) : ℂ)) ((deriv f x : ℝ) : ℂ) (Set.Ioi x) x :=
        hd.hasDerivAt.ofReal_comp.hasDerivWithinAt
      rw [hdw_eq x hx0]
      exact hder
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
      (a := (0:ℝ)) (b := ((n:ℝ) : ℝ))
      (u := fun t : ℝ => Complex.exp (-s * (t:ℂ)))
      (v := fun t : ℝ => ((f t : ℝ) : ℂ))
      (u' := fun t : ℝ => Complex.exp (-s * (t:ℂ)) * (-s))
      (v' := fun t : ℝ => ((derivWithin f (Ici 0) t : ℝ) : ℂ))
      hu_cont.continuousOn
      (Complex.continuous_ofReal.comp_continuousOn (hcont_f.mono huIcc))
      (fun x _ => (hu_deriv x).hasDerivWithinAt)
      hvderiv
      ((hu_cont.mul_const (-s)).intervalIntegrable 0 (n:ℝ))
      ((Complex.continuous_ofReal.comp_continuousOn (hcont_dw.mono huIcc)).intervalIntegrable)
    rw [h]
    have hconst : (∫ t in (0:ℝ)..(n:ℝ), (Complex.exp (-s * (t:ℂ)) * (-s)) * ((f t : ℝ) : ℂ))
        = (-s) * (∫ t in (0:ℝ)..(n:ℝ), Complex.exp (-s * (t:ℂ)) * ((f t : ℝ) : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      ring
    rw [hconst]
    simp
  have hlim_dw := htendsto_Ioi _ hint_dw
  have hlim_f := htendsto_Ioi _ hint_f
  have hlim_eq : (∫ t in Ioi (0:ℝ), Complex.exp (-s * (t:ℂ)) * ((derivWithin f (Ici 0) t : ℝ) : ℂ))
      = 0 - ((f 0 : ℝ) : ℂ)
        - (-s) * (∫ t in Ioi (0:ℝ), Complex.exp (-s * (t:ℂ)) * ((f t : ℝ) : ℂ)) := by
    refine tendsto_nhds_unique hlim_dw ?_
    refine Filter.Tendsto.congr' (Filter.Eventually.of_forall (fun n => (hIBP n).symm)) ?_
    exact (hbdy.sub tendsto_const_nhds).sub (hlim_f.const_mul _)
  rw [hcap]
  have hlap : laplace (deriv f) s
      = ∫ t in Ioi (0:ℝ), Complex.exp (-s * (t:ℂ)) * ((derivWithin f (Ici 0) t : ℝ) : ℂ) := by
    unfold QueueingFundamentals.Transient.laplace
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp only [hdw_eq t ht]
  rw [hlap, hlim_eq]
  have hRHS : s ^ ((1 : ℝ) : ℂ) * laplace f s -
        Finset.sum (Finset.range 1) (fun k => s ^ ((1 : ℝ) - k - 1 : ℂ) * Complex.ofReal (iteratedDeriv k f (0 : ℝ)))
      = s * laplace f s - ((f 0 : ℝ) : ℂ) := by simp
  rw [hRHS]
  unfold QueueingFundamentals.Transient.laplace
  ring

