-- Prove2me | solution 1 for PhaseEncodedQGE.lemma_B_19
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-29T03:09:32.389856+00:00
-- url     : https://prove2.me/submissions/396c43ef-8fad-46ff-8b0a-7193d0417495

import Mathlib
import Definitions.hex_8b.hex_6f.Def_PhaseEncodedQGE_Circuit

set_option autoImplicit false
open PhaseEncodedQGE Matrix

lemma edge_flip {n : ℕ} (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) (i : Fin n) :
    edgePhase G γ (PhaseEncodedQGE.flip x i) =
      edgePhase G γ x * Complex.exp (Complex.I * γ * (spin x i : ℂ) * (spinSum G x i : ℂ)) := by
  classical
  have key : ∀ e : Fin n × Fin n, e.1 < e.2 →
      spin (PhaseEncodedQGE.flip x i) e.1 * spin (PhaseEncodedQGE.flip x i) e.2 =
        spin x e.1 * spin x e.2 - 2 * spin x i * (if e.1 = i then spin x e.2 else 0)
          - 2 * spin x i * (if e.2 = i then spin x e.1 else 0) := by
    rintro ⟨u, v⟩ huv
    simp only at huv ⊢
    have hne : u ≠ v := ne_of_lt huv
    by_cases hu : u = i
    · subst hu
      have hv : v ≠ u := fun h => hne h.symm
      simp only [spin, PhaseEncodedQGE.flip, Function.update_self, Function.update_of_ne hv,
        if_true, if_neg hv]
      cases x u <;> cases x v <;> simp
    · by_cases hv : v = i
      · subst hv
        simp only [spin, PhaseEncodedQGE.flip, Function.update_self, Function.update_of_ne hu,
          if_true, if_neg hu]
        cases x u <;> cases x v <;> simp
      · simp only [spin, PhaseEncodedQGE.flip, Function.update_of_ne hu, Function.update_of_ne hv,
          if_neg hu, if_neg hv]
        ring
  set F := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)
  have hsum : ∑ e ∈ F, ((if e.1 = i then spin x e.2 else 0) + (if e.2 = i then spin x e.1 else 0))
      = spinSum G x i := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp only [spinSum, nbrs]
    have h1 : ∀ u v : Fin n, (if u < v ∧ G.Adj u v then
        ((if u = i then spin x v else 0) + (if v = i then spin x u else 0)) else 0) =
        (if u = i then (if i < v ∧ G.Adj i v then spin x v else 0) else 0) +
        (if v = i then (if u < i ∧ G.Adj u i then spin x u else 0) else 0) := by
      intro u v
      by_cases hu : u = i <;> by_cases hv : v = i <;> subst_vars <;> simp_all
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_add_distrib]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : G.Adj i v
    · have : i ≠ v := G.ne_of_adj hv
      rcases lt_or_gt_of_ne this with h | h
      · simp [hv, h, not_lt.mpr h.le, hv.symm]
      · simp [hv, h, not_lt.mpr h.le, hv.symm]
    · have : ¬ G.Adj v i := fun h => hv h.symm
      simp [hv, this]
  unfold edgePhase
  rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  rw [Finset.sum_congr rfl (fun e he => by
    rw [key e (Finset.mem_filter.mp he).2.1])]
  rw [← hsum]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  ring

lemma edge_ne {n : ℕ} (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) : edgePhase G γ x ≠ 0 := by
  unfold edgePhase
  exact Finset.prod_ne_zero_iff.mpr (fun _ _ => Complex.exp_ne_zero _)


lemma chi_flip {n : ℕ} (θ φ : ℝ)
    (hc : Real.cos (θ / 2) ≠ 0) (hs : Real.sin (θ / 2) ≠ 0) (i : Fin n) (x : Outcome n) :
    chiPrep n θ φ (PhaseEncodedQGE.flip x i) = chiPrep n θ φ x *
      (Complex.exp (Complex.I * φ * (spin x i : ℂ)) * (Real.tan (θ / 2) : ℂ) ^ (spin x i)) ∧
      chiPrep n θ φ x ≠ 0 := by
  classical
  set a : Bool → ℂ := fun b => if b then Complex.exp (Complex.I * φ) * (Real.sin (θ / 2) : ℂ)
    else (Real.cos (θ / 2) : ℂ) with ha
  have hrep : ∀ y : Outcome n, chiPrep n θ φ y = ∏ v, a (y v) := fun y => rfl
  have hc' : (Real.cos (θ / 2) : ℂ) ≠ 0 := by exact_mod_cast hc
  have hs' : (Real.sin (θ / 2) : ℂ) ≠ 0 := by exact_mod_cast hs
  have hane : ∀ b, a b ≠ 0 := by
    intro b; cases b
    · simpa [a] using hc'
    · simp only [a, if_true]; exact mul_ne_zero (Complex.exp_ne_zero _) hs'
  have hR : a (!x i) = a (x i) *
      (Complex.exp (Complex.I * φ * (spin x i : ℂ)) * (Real.tan (θ / 2) : ℂ) ^ (spin x i)) := by
    rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div]
    simp only [a]
    generalize (Real.sin (θ / 2) : ℂ) = S at hs' ⊢
    generalize (Real.cos (θ / 2) : ℂ) = C at hc' ⊢
    have hE := Complex.exp_ne_zero (Complex.I * φ)
    cases hxi : x i
    · simp only [spin, hxi, Bool.not_false, if_true, Bool.false_eq_true, if_false]
      simp only [Int.cast_one, zpow_one, mul_one]
      field_simp
    · simp only [spin, hxi, Bool.not_true, if_true, Bool.false_eq_true, if_false]
      simp only [Int.cast_neg, Int.cast_one, _root_.zpow_neg_one, mul_neg, mul_one, Complex.exp_neg]
      field_simp
  refine ⟨?_, ?_⟩
  · rw [hrep, hrep, Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i (fun v => a (x v))]
    have hrest : ∏ v ∈ ({i}ᶜ : Finset (Fin n)), a (PhaseEncodedQGE.flip x i v) =
        ∏ v ∈ ({i}ᶜ : Finset (Fin n)), a (x v) := by
      refine Finset.prod_congr rfl (fun v hv => ?_)
      have : v ≠ i := by simpa using hv
      simp [PhaseEncodedQGE.flip, Function.update_of_ne this]
    rw [hrest]
    simp only [PhaseEncodedQGE.flip, Function.update_self]
    rw [hR]; ring
  · rw [hrep]; exact Finset.prod_ne_zero_iff.mpr (fun v _ => hane _)

theorem solution (n : ℕ) (G : SimpleGraph (Fin n)) (hG : IsCubic G) (θ φ γ : ℝ)
    (hc : Real.cos (θ / 2) ≠ 0) (hs : Real.sin (θ / 2) ≠ 0) (i : Fin n) (x : Outcome n) :
    preMixer (chiPrep n θ φ) 1 G γ (PhaseEncodedQGE.flip x i) / preMixer (chiPrep n θ φ) 1 G γ x =
      Complex.exp (Complex.I * φ * (spin x i : ℂ)) * (Real.tan (θ / 2) : ℂ) ^ (spin x i) *
        Complex.exp (Complex.I * γ * (spin x i : ℂ) * (spinSum G x i : ℂ)) := by
  obtain ⟨hp, hp0⟩ := chi_flip θ φ hc hs i x
  unfold preMixer
  rw [edge_flip, hp, pow_one, pow_one]
  have h0 : edgePhase G γ x * chiPrep n θ φ x ≠ 0 := mul_ne_zero (edge_ne G γ x) hp0
  rw [show edgePhase G γ x * Complex.exp (Complex.I * γ * (spin x i : ℂ) * (spinSum G x i : ℂ)) *
      (chiPrep n θ φ x * (Complex.exp (Complex.I * φ * (spin x i : ℂ)) * (Real.tan (θ / 2) : ℂ) ^ (spin x i))) =
      (edgePhase G γ x * chiPrep n θ φ x) * (Complex.exp (Complex.I * φ * (spin x i : ℂ)) *
        (Real.tan (θ / 2) : ℂ) ^ (spin x i) *
        Complex.exp (Complex.I * γ * (spin x i : ℂ) * (spinSum G x i : ℂ))) by ring]
  rw [mul_div_cancel_left₀ _ h0]
