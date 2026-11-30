-- Prove2me | solution 1 for NonlinearICAAux.order_one_violates_variability
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:22:07.859646+00:00
-- url     : https://prove2.me/submissions/02a6974e-183c-4bed-859e-6f1c06beac8c

import Mathlib
import Definitions.hex_79.hex_2f.Def_NonlinearICAAux_Basic

open MeasureTheory
open scoped ENNReal

namespace NonlinearICAAux

theorem _root_.solution {n m : ℕ} (μ : Measure (Fin m → ℝ)) [IsProbabilityMeasure μ]
    (q : Fin n → ℝ → (Fin m → ℝ) → ℝ) (f : (Fin n → ℝ) ≃ (Fin n → ℝ))
    (hM : IsAuxICAModel μ q f) (hq : ∀ i u, ContDiff ℝ 2 (fun s => q i s u)) (hn : 1 ≤ n)
    (hce : ∀ i, IsCondExp q i 1) :
    ¬ Variability q := by
  intro hvar
  have hce' := hce
  unfold IsCondExp at hce'
  choose Q Z qt lam hce' using hce'
  have hq_eq (i : Fin n) (u : Fin m → ℝ) (s : ℝ) :
      q i s u = Real.log (Q i s) + qt i 0 s * lam i 0 u +
        (Real.log (∫ t, Real.exp (q i t u)) - Real.log (Z i u)) := by
    obtain ⟨hQ, hZ, _, hEq⟩ := hce' i
    have h := hEq u s
    unfold condMarginal at h
    rw [Fin.sum_univ_one] at h
    have hpos : 0 < Q i s / Z i u * Real.exp (qt i 0 s * lam i 0 u) :=
      mul_pos (div_pos (hQ s) (hZ u)) (Real.exp_pos _)
    have hC : (∫ t, Real.exp (q i t u)) ≠ 0 := by
      intro h0
      rw [h0, div_zero] at h
      exact hpos.ne h
    have hlog := congr_arg Real.log h
    rw [Real.log_div (Real.exp_ne_zero _) hC, Real.log_exp,
      Real.log_mul (div_ne_zero (hQ s).ne' (hZ u).ne') (Real.exp_ne_zero _),
      Real.log_div (hQ s).ne' (hZ u).ne', Real.log_exp] at hlog
    linarith
  have hq_sub (i : Fin n) (u u₀ : Fin m → ℝ) (s : ℝ) :
      q i s u - q i s u₀ = (lam i 0 u - lam i 0 u₀) * qt i 0 s +
        ((Real.log (∫ t, Real.exp (q i t u)) - Real.log (Z i u)) -
         (Real.log (∫ t, Real.exp (q i t u₀)) - Real.log (Z i u₀))) := by
    rw [hq_eq i u s, hq_eq i u₀ s]
    ring
  have hdiff0 (i : Fin n) (u : Fin m → ℝ) : Differentiable ℝ (fun s => q i s u) := by
    simpa only [iteratedDeriv_zero] using
      (hq i u).differentiable_iteratedDeriv 0 (by decide)
  have hdiff1 (i : Fin n) (u : Fin m → ℝ) : Differentiable ℝ (deriv (fun s => q i s u)) := by
    simpa only [iteratedDeriv_one] using
      (hq i u).differentiable_iteratedDeriv 1 (by decide)
  have hderiv1 (i : Fin n) (u u₀ : Fin m → ℝ) (x : ℝ) :
      deriv (fun s => q i s u) x - deriv (fun s => q i s u₀) x =
        (lam i 0 u - lam i 0 u₀) * deriv (qt i 0) x := by
    rw [← ((hdiff0 i u x).hasDerivAt.sub (hdiff0 i u₀ x).hasDerivAt).deriv]
    change deriv (fun s => q i s u - q i s u₀) x = _
    simp_rw [hq_sub i u u₀]
    rw [deriv_add_const, deriv_const_mul_field]
  have hderiv2 (i : Fin n) (u u₀ : Fin m → ℝ) (x : ℝ) :
      iteratedDeriv 2 (fun s => q i s u) x - iteratedDeriv 2 (fun s => q i s u₀) x =
        (lam i 0 u - lam i 0 u₀) * iteratedDeriv 2 (qt i 0) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_succ, iteratedDeriv_one]
    rw [← ((hdiff1 i u x).hasDerivAt.sub (hdiff1 i u₀ x).hasDerivAt).deriv]
    change deriv (fun s => deriv (fun t => q i t u) s - deriv (fun t => q i t u₀) s) x = _
    simp_rw [hderiv1 i u u₀]
    exact deriv_const_mul_field (lam i 0 u - lam i 0 u₀)
  let y : Fin n → ℝ := 0
  obtain ⟨u₀, us, hlin⟩ := hvar y
  let T : (Fin n → ℝ) →ₗ[ℝ] (Fin n ⊕ Fin n → ℝ) :=
    { toFun := fun c => Sum.elim (fun i => c i * deriv (qt i 0) (y i))
        (fun i => c i * iteratedDeriv 2 (qt i 0) (y i))
      map_add' := fun c₁ c₂ => by ext (i | i) <;> simp [add_mul]
      map_smul' := fun r c => by ext (i | i) <;> simp [mul_assoc] }
  let g : Fin (2 * n) → (Fin n → ℝ) := fun j i => lam i 0 (us j) - lam i 0 u₀
  have hw : (fun j => wVec q y (us j) - wVec q y u₀) = T ∘ g := by
    ext j (i | i)
    · exact hderiv1 i (us j) u₀ (y i)
    · exact hderiv2 i (us j) u₀ (y i)
  rw [hw] at hlin
  have hg : LinearIndependent ℝ g := LinearIndependent.of_comp T hlin
  have hcard := hg.fintype_card_le_finrank
  simp only [Fintype.card_fin, Module.finrank_pi] at hcard
  omega

end NonlinearICAAux
