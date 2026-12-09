-- Prove2me | solution 1 for NonconvexSaddle.PGDVar.lemma_21
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-09T14:26:58.09382+00:00
-- url     : https://prove2.me/submissions/2483c11f-cab9-4381-9c5a-223933f66d41

import Mathlib
import Definitions.hex_ca.hex_27.Def_NonconvexSaddle_PGDVar_Setting

open scoped RealInnerProductSpace

namespace NSAux

open NonconvexSaddle.PGDVar

set_option maxHeartbeats 1600000 in
lemma descent {d : ℕ} (f : NonconvexSaddle.PSGD.E d → ℝ) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hdiff : Differentiable ℝ f)
    (hlip : ∀ a b : NonconvexSaddle.PSGD.E d, ‖gradient f a - gradient f b‖ ≤ ℓ * ‖a - b‖)
    (x v : NonconvexSaddle.PSGD.E d) :
    f (x + v) ≤ f x + inner ℝ (gradient f x) v + ℓ / 2 * ‖v‖ ^ 2 := by
  have hgc : Continuous (gradient f) := by
    have hL : LipschitzWith ℓ.toNNReal (gradient f) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro a b
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal ℓ hℓ.le]
      exact hlip a b
    exact hL.continuous
  have hpath : Continuous (fun t : ℝ => x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  set g : ℝ → ℝ := fun t => inner ℝ (gradient f (x + t • v)) v with hg
  have hcont : Continuous g := (hgc.comp hpath).inner continuous_const
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s => f (x + s • v)) (g t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa using (((hasDerivAt_id t).smul_const v).const_add x)
    have h2 : HasFDerivAt f (fderiv ℝ f (x + t • v)) (x + t • v) := (hdiff _).hasFDerivAt
    have h3 := h2.comp_hasDerivAt t h1
    show HasDerivAt (fun s => f (x + s • v)) (inner ℝ (gradient f (x + t • v)) v) t
    rw [inner_gradient_left]
    exact h3
  have hFTC : f (x + v) - f x = ∫ t in (0:ℝ)..1, g t := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := (1:ℝ))
      (fun t _ => hderiv t) (hcont.intervalIntegrable 0 1)
    simpa using hh.symm
  have hbound : ∀ t ∈ Set.Icc (0:ℝ) 1, g t ≤ inner ℝ (gradient f x) v + ℓ * ‖v‖ ^ 2 * t := by
    intro t ht
    show (inner ℝ (gradient f (x + t • v)) v : ℝ) ≤ inner ℝ (gradient f x) v + ℓ * ‖v‖ ^ 2 * t
    have hdec : (inner ℝ (gradient f (x + t • v)) v : ℝ)
        = inner ℝ (gradient f x) v + inner ℝ (gradient f (x + t • v) - gradient f x) v := by
      rw [inner_sub_left]; ring
    rw [hdec]
    have hcs : (inner ℝ (gradient f (x + t • v) - gradient f x) v : ℝ)
        ≤ ‖gradient f (x + t • v) - gradient f x‖ * ‖v‖ := real_inner_le_norm _ _
    have he : ‖(x + t • v) - x‖ = t * ‖v‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have hlt : ‖gradient f (x + t • v) - gradient f x‖ ≤ ℓ * (t * ‖v‖) := by
      have := hlip (x + t • v) x; rw [he] at this; exact this
    nlinarith [hcs, mul_le_mul_of_nonneg_right hlt (norm_nonneg v), norm_nonneg v]
  have hcompute : (∫ t in (0:ℝ)..1, (inner ℝ (gradient f x) v + (ℓ * ‖v‖ ^ 2) * t))
      = inner ℝ (gradient f x) v + ℓ * ‖v‖ ^ 2 / 2 := by
    have hdrv : ∀ t : ℝ, HasDerivAt
        (fun s => inner ℝ (gradient f x) v * s + ℓ * ‖v‖ ^ 2 / 2 * s ^ 2)
        (inner ℝ (gradient f x) v + (ℓ * ‖v‖ ^ 2) * t) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => inner ℝ (gradient f x) v * s)
          (inner ℝ (gradient f x) v) t := by
        simpa using (hasDerivAt_id t).const_mul (inner ℝ (gradient f x) v)
      have h2 : HasDerivAt (fun s : ℝ => ℓ * ‖v‖ ^ 2 / 2 * s ^ 2) ((ℓ * ‖v‖ ^ 2) * t) t := by
        have h := (hasDerivAt_pow 2 t).const_mul (ℓ * ‖v‖ ^ 2 / 2)
        have e : ℓ * ‖v‖ ^ 2 / 2 * ((2 : ℕ) * t ^ (2 - 1)) = ℓ * ‖v‖ ^ 2 * t := by push_cast; ring
        rw [e] at h
        exact h
      exact h1.add h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdrv t)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    norm_num
  have hle : (∫ t in (0:ℝ)..1, g t) ≤ inner ℝ (gradient f x) v + ℓ * ‖v‖ ^ 2 / 2 := by
    rw [← hcompute]
    apply intervalIntegral.integral_mono_on (by norm_num) (hcont.intervalIntegrable 0 1)
      (by apply Continuous.intervalIntegrable; fun_prop)
    exact hbound
  have := hFTC
  linarith [hle, this]

end NSAux

open NonconvexSaddle.PGDVar

theorem solution {d : ℕ} (f : NonconvexSaddle.PSGD.E d → ℝ) (ℓ ρ η : ℝ) (hℓ : 0 < ℓ) (hρ : 0 < ρ)
    (hA : NonconvexSaddle.PSGD.AssumptionA f ℓ ρ) (hη : 0 < η) (hηℓ : η ≤ 1 / ℓ) (x₀ : NonconvexSaddle.PSGD.E d) (τ t : ℕ)
    (hτ : 0 < τ) (hτt : τ ≤ t) :
    ‖(gdStep f η)^[τ] x₀ - x₀‖ ≤
      Real.sqrt (2 * η * t * (f x₀ - f ((gdStep f η)^[t] x₀))) := by
  classical
  obtain ⟨⟨hdiff, hlip⟩, _⟩ := hA
  set F := gdStep f η with hF
  set X : ℕ → NonconvexSaddle.PSGD.E d := fun k => F^[k] x₀ with hX
  have hX0 : X 0 = x₀ := rfl
  have hXsucc : ∀ k, X (k + 1) = F (X k) := by
    intro k; show F^[k+1] x₀ = F (F^[k] x₀); rw [Function.iterate_succ']; rfl
  have hdiff' : Differentiable ℝ f := hdiff
  have hdelta : ∀ k, X (k + 1) - X k = -(η • gradient f (X k)) := by
    intro k; rw [hXsucc, hF, gdStep]; abel
  have hηℓ' : η * ℓ ≤ 1 := (le_div_iff₀ hℓ).mp hηℓ
  have hg0 : ∀ k, f (X (k + 1)) ≤ f (X k) - (η / 2) * ‖gradient f (X k)‖ ^ 2 := by
    intro k
    have hd := NSAux.descent f ℓ hℓ hdiff' hlip (X k) (-(η • gradient f (X k)))
    have hxe : X (k + 1) = X k + -(η • gradient f (X k)) := by rw [hXsucc, hF, gdStep]; abel
    rw [← hxe] at hd
    have hin : (inner ℝ (gradient f (X k)) (-(η • gradient f (X k))) : ℝ)
        = -η * ‖gradient f (X k)‖ ^ 2 := by
      rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
    have hnm : ‖-(η • gradient f (X k))‖ ^ 2 = η ^ 2 * ‖gradient f (X k)‖ ^ 2 := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hin, hnm] at hd
    nlinarith [hd, sq_nonneg ‖gradient f (X k)‖, hη,
      mul_nonneg hη.le (sq_nonneg ‖gradient f (X k)‖)]
  have hΔnn : ∀ k, 0 ≤ f (X k) - f (X (k + 1)) := by
    intro k; nlinarith [hg0 k, sq_nonneg ‖gradient f (X k)‖, hη.le]
  have hanti : Antitone (fun k => f (X k)) :=
    antitone_nat_of_succ_le (fun k => by linarith [hΔnn k])
  have hak : ∀ k, ‖X (k + 1) - X k‖ ^ 2 = η ^ 2 * ‖gradient f (X k)‖ ^ 2 := by
    intro k; rw [hdelta, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hasq : ∀ k, ‖X (k + 1) - X k‖ ^ 2 ≤ 2 * η * (f (X k) - f (X (k + 1))) := by
    intro k; rw [hak]; nlinarith [hg0 k, hη.le]
  -- triangle
  have htri : ‖X τ - x₀‖ ≤ ∑ k ∈ Finset.range τ, ‖X (k + 1) - X k‖ := by
    have hsplit : X τ - x₀ = ∑ k ∈ Finset.range τ, (X (k + 1) - X k) := by
      rw [← hX0, Finset.sum_range_sub (fun k => X k)]
    rw [hsplit]; exact norm_sum_le _ _
  -- Cauchy-Schwarz
  have hcs : (∑ k ∈ Finset.range τ, ‖X (k + 1) - X k‖) ^ 2
      ≤ (τ : ℝ) * ∑ k ∈ Finset.range τ, ‖X (k + 1) - X k‖ ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.range τ) (f := fun k => ‖X (k + 1) - X k‖)
    rwa [Finset.card_range] at h
  -- sum of asq
  have hsumsq : ∑ k ∈ Finset.range τ, ‖X (k + 1) - X k‖ ^ 2 ≤ 2 * η * (f x₀ - f (X τ)) := by
    calc ∑ k ∈ Finset.range τ, ‖X (k + 1) - X k‖ ^ 2
        ≤ ∑ k ∈ Finset.range τ, 2 * η * (f (X k) - f (X (k + 1))) :=
          Finset.sum_le_sum (fun k _ => hasq k)
      _ = 2 * η * (f x₀ - f (X τ)) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k => f (X k)), hX0]
  have hτtR : (τ : ℝ) ≤ t := by exact_mod_cast hτt
  have hmono : f (X t) ≤ f (X τ) := hanti hτt
  have hAτ : 0 ≤ f x₀ - f (X τ) := by
    have h := hanti (Nat.zero_le τ); simp only [hX0] at h; linarith
  set A := ∑ k ∈ Finset.range τ, ‖X (k + 1) - X k‖ with hA'
  have hAnn : 0 ≤ A :=
    Finset.sum_nonneg (fun k _ => norm_nonneg _)
  have hτR0 : (0 : ℝ) ≤ τ := by positivity
  have hfin : ‖X τ - x₀‖ ^ 2 ≤ 2 * η * t * (f x₀ - f (X t)) := by
    have h1 : A ^ 2 ≤ (τ : ℝ) * (2 * η * (f x₀ - f (X τ))) :=
      le_trans hcs (mul_le_mul_of_nonneg_left hsumsq hτR0)
    have h2 : (τ : ℝ) * (2 * η * (f x₀ - f (X τ))) ≤ 2 * η * t * (f x₀ - f (X t)) := by
      have hCD : 2 * η * (f x₀ - f (X τ)) ≤ 2 * η * (f x₀ - f (X t)) := by nlinarith [hmono, hη.le]
      have hC0 : 0 ≤ 2 * η * (f x₀ - f (X τ)) := mul_nonneg (by positivity) hAτ
      calc (τ : ℝ) * (2 * η * (f x₀ - f (X τ)))
          ≤ (t : ℝ) * (2 * η * (f x₀ - f (X τ))) := mul_le_mul_of_nonneg_right hτtR hC0
        _ ≤ (t : ℝ) * (2 * η * (f x₀ - f (X t))) := mul_le_mul_of_nonneg_left hCD (by positivity)
        _ = 2 * η * t * (f x₀ - f (X t)) := by ring
    have h3 : ‖X τ - x₀‖ ^ 2 ≤ A ^ 2 := by gcongr
    linarith
  show ‖X τ - x₀‖ ≤ Real.sqrt (2 * η * t * (f x₀ - f (X t)))
  have hrad : 0 ≤ 2 * η * (t : ℝ) * (f x₀ - f (X t)) := by
    have h := hanti (Nat.zero_le t); simp only [hX0] at h
    positivity
  exact (Real.le_sqrt (norm_nonneg _) hrad).mpr hfin
