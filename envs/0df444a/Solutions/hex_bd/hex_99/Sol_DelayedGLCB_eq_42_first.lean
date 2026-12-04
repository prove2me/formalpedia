-- Prove2me | solution 1 for DelayedGLCB.eq_42_first
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T00:54:42.682512+00:00
-- url     : https://prove2.me/submissions/4fb95453-3f4e-4fb7-856e-2d765ea344c1

import Mathlib
import Definitions.hex_50.hex_9e.Def_MostlyExplorationFree_GreedyBandit_Matrix
import Definitions.hex_1f.hex_04.Def_DelayedGLCB_DUCB

open DelayedGLCB

namespace DelayedGLCBAux

open Matrix MostlyExplorationFree.GreedyBandit

theorem self_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem self_le_one {d : ℕ} (x : Fin d → ℝ) (hx : l2norm x ≤ 1) : x ⬝ᵥ x ≤ 1 := by
  unfold l2norm at hx
  have h := Real.sq_sqrt (self_nonneg x)
  nlinarith [Real.sqrt_nonneg (x ⬝ᵥ x)]

theorem conv_norm {d : ℕ} (x y : Fin d → ℝ) (hx : l2norm x ≤ 1) (hy : l2norm y ≤ 1) (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : l2norm ((1 - s) • x + s • y) ≤ 1 := by
  have ha := self_le_one x hx
  have hb := self_le_one y hy
  have hp : 0 ≤ (x - y) ⬝ᵥ (x - y) := self_nonneg _
  simp only [sub_dotProduct, dotProduct_sub] at hp
  rw [dotProduct_comm y x] at hp
  unfold l2norm
  refine Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
  rw [one_pow]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm y x]
  have h1 : 0 ≤ 1 - s := by linarith
  nlinarith [mul_nonneg (mul_nonneg hs0 h1) hp, mul_nonneg hs0 (sub_nonneg.mpr hb),
    mul_nonneg h1 (sub_nonneg.mpr ha)]

theorem step {d : ℕ} (g : ℝ → ℝ) (θ : Fin d → ℝ) (κ Lg : ℝ) (hg : Differentiable ℝ g)
    (hκ : 0 < κ) (hκle : ∀ x : Fin d → ℝ, l2norm x ≤ 1 → κ ≤ deriv g (x ⬝ᵥ θ))
    (hLg : ∀ z, deriv g z ≤ Lg) (x y : Fin d → ℝ) (hx : l2norm x ≤ 1) (hy : l2norm y ≤ 1)
    (hle : g (y ⬝ᵥ θ) ≤ g (x ⬝ᵥ θ)) :
    g (x ⬝ᵥ θ) - g (y ⬝ᵥ θ) ≤ Lg * (x ⬝ᵥ θ - y ⬝ᵥ θ) := by
  rcases lt_trichotomy (y ⬝ᵥ θ) (x ⬝ᵥ θ) with h | h | h
  · obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope g h hg.continuous.continuousOn
      (hg.differentiableOn)
    have hpos : 0 < x ⬝ᵥ θ - y ⬝ᵥ θ := by linarith
    have e : g (x ⬝ᵥ θ) - g (y ⬝ᵥ θ) = deriv g c * (x ⬝ᵥ θ - y ⬝ᵥ θ) := by
      rw [hc]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (hLg c) hpos.le
  · rw [h]; simp
  · exfalso
    obtain ⟨c, hcm, hc⟩ := exists_deriv_eq_slope g h hg.continuous.continuousOn
      (hg.differentiableOn)
    have hpos : 0 < y ⬝ᵥ θ - x ⬝ᵥ θ := by linarith
    have e : g (y ⬝ᵥ θ) - g (x ⬝ᵥ θ) = deriv g c * (y ⬝ᵥ θ - x ⬝ᵥ θ) := by
      rw [hc]; field_simp
    have hs0 : 0 ≤ (c - x ⬝ᵥ θ) / (y ⬝ᵥ θ - x ⬝ᵥ θ) :=
      div_nonneg (by linarith [hcm.1]) hpos.le
    have hs1 : (c - x ⬝ᵥ θ) / (y ⬝ᵥ θ - x ⬝ᵥ θ) ≤ 1 := by
      rw [div_le_one hpos]; linarith [hcm.2]
    have hcx : ((1 - (c - x ⬝ᵥ θ) / (y ⬝ᵥ θ - x ⬝ᵥ θ)) • x +
        ((c - x ⬝ᵥ θ) / (y ⬝ᵥ θ - x ⬝ᵥ θ)) • y) ⬝ᵥ θ = c := by
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
      field_simp
      ring
    have hk := hκle _ (conv_norm x y hx hy _ hs0 hs1)
    rw [hcx] at hk
    have : 0 < deriv g c * (y ⬝ᵥ θ - x ⬝ᵥ θ) := mul_pos (lt_of_lt_of_le hκ hk) hpos
    linarith

end DelayedGLCBAux

open Matrix MostlyExplorationFree.GreedyBandit in
theorem solution {Ω : Type*} {d K : ℕ} (E : Env Ω d K) (g : ℝ → ℝ) (θstar : Fin d → ℝ) (κ Lg : ℝ)
    (act : ℕ → Ω → Fin K) (τ T : ℕ) (ω : Ω) (hx : ∀ t a, l2norm (E.x t ω a) ≤ 1)
    (hg : Differentiable ℝ g) (hκ : 0 < κ)
    (hκle : ∀ x : Fin d → ℝ, l2norm x ≤ 1 → κ ≤ deriv g (x ⬝ᵥ θstar))
    (hLg : ∀ z, deriv g z ≤ Lg)
    (hg01 : ∀ x : Fin d → ℝ, l2norm x ≤ 1 → g (x ⬝ᵥ θstar) ∈ Set.Icc (0 : ℝ) 1)
    (bstar : ℕ → Fin K)
    (hb : ∀ t a, g (E.x t ω a ⬝ᵥ θstar) ≤ g (E.x t ω (bstar t) ⬝ᵥ θstar)) :
    regret E g θstar act T ω ≤
      τ + Lg * ∑ t ∈ Finset.Ioc τ T,
        (E.x t ω (bstar t) ⬝ᵥ θstar - E.x t ω (act t ω) ⬝ᵥ θstar) := by
  classical
  have : Nonempty (Fin K) := ⟨bstar 0⟩
  have hsup : ∀ t, (⨆ a : Fin K, g (E.x t ω a ⬝ᵥ θstar)) = g (E.x t ω (bstar t) ⬝ᵥ θstar) := by
    intro t
    apply le_antisymm
    · exact ciSup_le (hb t)
    · exact le_ciSup (Set.finite_range fun a : Fin K => g (E.x t ω a ⬝ᵥ θstar)).bddAbove (bstar t)
  unfold regret
  simp only [hsup]
  have hterm : ∀ t ∈ Finset.Icc 1 T,
      g (E.x t ω (bstar t) ⬝ᵥ θstar) - g (E.x t ω (act t ω) ⬝ᵥ θstar) ≤
        if t ≤ τ then (1 : ℝ) else
          Lg * (E.x t ω (bstar t) ⬝ᵥ θstar - E.x t ω (act t ω) ⬝ᵥ θstar) := by
    intro t _
    split_ifs with h
    · have h1 := (hg01 _ (hx t (bstar t))).2
      have h2 := (hg01 _ (hx t (act t ω))).1
      linarith
    · exact DelayedGLCBAux.step g θstar κ Lg hg hκ hκle hLg _ _ (hx t (bstar t))
        (hx t (act t ω)) (hb t (act t ω))
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
  have hf : (Finset.Icc 1 T).filter (fun t => ¬ t ≤ τ) = Finset.Ioc τ T := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hc : ((Finset.Icc 1 T).filter (fun t => t ≤ τ)).card ≤ τ := by
    have hsub : (Finset.Icc 1 T).filter (fun t => t ≤ τ) ⊆ Finset.Icc 1 τ := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_Icc] at ht ⊢
      omega
    have := Finset.card_le_card hsub
    simpa using this
  rw [hf]
  have hc' : (((Finset.Icc 1 T).filter (fun t => t ≤ τ)).card : ℝ) ≤ τ := by exact_mod_cast hc
  linarith
