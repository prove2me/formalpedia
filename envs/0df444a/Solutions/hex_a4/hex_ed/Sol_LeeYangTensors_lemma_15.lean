-- Prove2me | solution 1 for LeeYangTensors.lemma_15
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:27:17.655141+00:00
-- url     : https://prove2.me/submissions/8eab30fa-8be0-47d5-b98e-0962e7b7cf9b

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic

open ComplexConjugate

open LeeYangTensors

namespace LY15

/-- Splitting off the first bit of a bit string. -/
def consEquiv2 (k : ℕ) : Fin 2 × (Fin k → Fin 2) ≃ (Fin (k + 1) → Fin 2) where
  toFun p := Fin.cons p.1 p.2
  invFun v := (v 0, Fin.tail v)
  left_inv p := by
    rcases p with ⟨b, x⟩
    simp
  right_inv v := by
    simp

lemma sum_cons {k : ℕ} (F : (Fin (k + 1) → Fin 2) → ℝ) :
    ∑ y, F y = ∑ x, F (Fin.cons 0 x) + ∑ x, F (Fin.cons 1 x) := by
  rw [← (consEquiv2 k).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
  rfl

lemma flipBits_involutive {n : ℕ} : Function.Involutive (flipBits (n := n)) := by
  intro x
  funext a
  unfold flipBits
  generalize x a = u
  fin_cases u <;> simp

lemma flipBits_cons {k : ℕ} (b : Fin 2) (x : Fin k → Fin 2) :
    flipBits (Fin.cons b x : Fin (k + 1) → Fin 2) =
      Fin.cons (if b = 0 then 1 else 0) (flipBits x) := by
  funext a
  refine Fin.cases ?_ (fun i => ?_) a
  · simp [flipBits]
  · simp [flipBits]

lemma flipBits_apply_eq_one {n : ℕ} (x : Fin n → Fin 2) (a : Fin n) :
    flipBits x a = 1 ↔ ¬ x a = 1 := by
  unfold flipBits
  generalize x a = u
  fin_cases u <;> simp

/-- The generating polynomial, as a function of one coordinate, is entire. -/
lemma genPoly_update_diff {k : ℕ} (φ : Tensor k) (s : Fin k → ℂ) (a : Fin k) :
    Differentiable ℂ (fun w => genPoly φ (Function.update s a w)) := by
  unfold genPoly
  apply Differentiable.fun_sum
  intro x _
  apply Differentiable.mul (differentiable_const _)
  apply Differentiable.fun_finsetProd
  intro b _
  by_cases hx : x b = 1
  · simp only [hx, if_true]
    by_cases hb : b = a
    · subst hb
      simp only [Function.update_self]
      exact differentiable_id
    · simp only [Function.update_of_ne hb]
      exact differentiable_const _
  · simp only [hx, if_false]
    exact differentiable_const _

end LY15

open LY15 in
theorem solution {k : ℕ} (ψ : Tensor (k + 1)) (σ : ℂ) (hσ : σ = 1 ∨ σ = -1)
    (h6 : ∀ x, ψ (flipBits x) = σ * conj (ψ x))
    (h89 : (1 / 4 : ℝ) * ∑ y, ‖ψ y‖ < ‖ψ 0‖) :
    (∀ s : Fin k → ℂ, (∀ a, ‖s a‖ ≤ 1) → genPoly (slice ψ 0) s ≠ 0) ∧
      (∀ s : Fin k → ℂ, (∀ a, ‖s a‖ ≤ 1) →
        ‖genPoly (slice ψ 1) s / genPoly (slice ψ 0) s‖ ≤ 1) ∧
      ∃ s : Fin k → ℂ, (∀ a, ‖s a‖ ≤ 1) ∧
        ‖genPoly (slice ψ 1) s / genPoly (slice ψ 0) s‖ = 1 := by
  have hσn : ‖σ‖ = 1 := by
    rcases hσ with h | h <;> simp [h]
  have hσc : conj σ = σ := by
    rcases hσ with h | h <;> simp [h]
  -- consequences of the symmetry (6)
  have hnorm_flip : ∀ x, ‖ψ (flipBits x)‖ = ‖ψ x‖ := by
    intro x
    rw [h6, norm_mul, Complex.norm_conj, hσn, one_mul]
  have hsym : ∀ x : Fin k → Fin 2,
      conj (ψ (Fin.cons 1 x)) = σ * ψ (Fin.cons 0 (flipBits x)) := by
    intro x
    have h := h6 (Fin.cons 0 (flipBits x))
    rw [flipBits_cons, flipBits_involutive x] at h
    simp only [if_true] at h
    rw [h, map_mul, hσc, Complex.conj_conj]
  -- Eq. (90): the all-zero entry dominates the other entries of the slice `x₁ = 0`
  have hS : ∑ y, ‖ψ y‖ = 2 * ∑ x, ‖ψ (Fin.cons 0 x)‖ := by
    rw [sum_cons]
    have h1 : ∑ x, ‖ψ (Fin.cons 1 x)‖ = ∑ x, ‖ψ (Fin.cons 0 x)‖ := by
      rw [← Equiv.sum_comp (Function.Involutive.toPerm _ flipBits_involutive)]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp only [Function.Involutive.coe_toPerm]
      rw [← hnorm_flip (Fin.cons 0 x), flipBits_cons]
      simp
    rw [h1]
    ring
  have hψ0 : ψ 0 = ψ (Fin.cons 0 0) := by
    congr 1
    funext a
    refine Fin.cases ?_ (fun i => ?_) a <;> simp
  have h90 : ∑ x ∈ Finset.univ.erase 0, ‖ψ (Fin.cons 0 x)‖ < ‖ψ (Fin.cons 0 0)‖ := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun x => ‖ψ (Fin.cons 0 x)‖)
      (Finset.mem_univ 0)
    rw [hS, hψ0] at h89
    linarith
  -- (92): `A₀` has no zero on the closed unit polydisk
  have hA0 : ∀ s : Fin k → ℂ, (∀ a, ‖s a‖ ≤ 1) → genPoly (slice ψ 0) s ≠ 0 := by
    intro s hs hzero
    unfold genPoly slice at hzero
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)] at hzero
    have hfirst : (∏ a, if (0 : Fin k → Fin 2) a = 1 then s a else 1) = 1 := by
      apply Finset.prod_eq_one
      intro a _
      simp
    rw [hfirst, mul_one] at hzero
    have hbound : ‖∑ x ∈ Finset.univ.erase 0,
        ψ (Fin.cons 0 x) * ∏ a, (if x a = 1 then s a else 1)‖
        ≤ ∑ x ∈ Finset.univ.erase 0, ‖ψ (Fin.cons 0 x)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun x _ => ?_))
      rw [norm_mul]
      apply mul_le_of_le_one_right (norm_nonneg _)
      rw [norm_prod]
      apply Finset.prod_le_one (fun a _ => norm_nonneg _)
      intro a _
      split_ifs
      · exact hs a
      · simp
    have heq := eq_neg_of_add_eq_zero_left hzero
    have hn := congrArg norm heq
    rw [norm_neg] at hn
    linarith
  -- on the torus `|A₁| = |A₀|`
  have htorus_id : ∀ s : Fin k → ℂ, (∀ a, ‖s a‖ = 1) →
      (∏ a, s a) * conj (genPoly (slice ψ 1) s) = σ * genPoly (slice ψ 0) s := by
    intro s hs
    unfold genPoly slice
    rw [map_sum, Finset.mul_sum, Finset.mul_sum]
    conv_rhs => rw [← Equiv.sum_comp (Function.Involutive.toPerm _ flipBits_involutive)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [Function.Involutive.coe_toPerm]
    rw [map_mul, hsym x, map_prod]
    have hprod : (∏ a, s a) * ∏ a, conj (if x a = 1 then s a else 1) =
        ∏ a, (if flipBits x a = 1 then s a else 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun a _ => ?_)
      by_cases hx : x a = 1
      · have hf : ¬ flipBits x a = 1 := by
          rw [flipBits_apply_eq_one]
          exact not_not.mpr hx
        rw [if_pos hx, if_neg hf, Complex.mul_conj, Complex.normSq_eq_norm_sq, hs a]
        simp
      · have hf : flipBits x a = 1 := by
          rw [flipBits_apply_eq_one]
          exact hx
        rw [if_neg hx, if_pos hf, map_one, mul_one]
    calc (∏ a, s a) * (σ * ψ (Fin.cons 0 (flipBits x)) * ∏ a, conj (if x a = 1 then s a else 1))
        = σ * ψ (Fin.cons 0 (flipBits x)) * ((∏ a, s a) * ∏ a, conj (if x a = 1 then s a else 1)) := by
          ring
      _ = σ * (ψ (Fin.cons 0 (flipBits x)) * ∏ a, (if flipBits x a = 1 then s a else 1)) := by
          rw [hprod]
          ring
  have htorus : ∀ s : Fin k → ℂ, (∀ a, ‖s a‖ = 1) →
      ‖genPoly (slice ψ 1) s / genPoly (slice ψ 0) s‖ = 1 := by
    intro s hs
    have hne := hA0 s (fun a => (hs a).le)
    have h := congrArg norm (htorus_id s hs)
    rw [norm_mul, norm_mul, norm_prod, Complex.norm_conj, hσn, one_mul] at h
    have hp : ∏ a, ‖s a‖ = 1 := Finset.prod_eq_one (fun a _ => hs a)
    rw [hp, one_mul] at h
    rw [norm_div, h, div_self (norm_ne_zero_iff.mpr hne)]
  -- the maximum over the closed polydisk is attained on the torus
  have hind : ∀ N : ℕ, ∀ s : Fin k → ℂ, (∀ a, ‖s a‖ ≤ 1) →
      (Finset.univ.filter (fun a => ‖s a‖ < 1)).card ≤ N →
      ‖genPoly (slice ψ 1) s / genPoly (slice ψ 0) s‖ ≤ 1 := by
    intro N
    induction N with
    | zero =>
      intro s hs hcard
      have hon : ∀ a, ‖s a‖ = 1 := by
        intro a
        rcases (hs a).lt_or_eq with hlt | heq
        · exfalso
          have hmem : a ∈ Finset.univ.filter (fun a => ‖s a‖ < 1) := by simp [hlt]
          have := Finset.card_pos.mpr ⟨a, hmem⟩
          omega
        · exact heq
      exact (htorus s hon).le
    | succ N ih =>
      intro s hs hcard
      by_cases hc : (Finset.univ.filter (fun a => ‖s a‖ < 1)).card ≤ N
      · exact ih s hs hc
      · have hpos : 0 < (Finset.univ.filter (fun a => ‖s a‖ < 1)).card := by omega
        obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
        have hsa : ‖s a‖ < 1 := (Finset.mem_filter.mp ha).2
        have hupd : ∀ w : ℂ, ‖w‖ ≤ 1 → ∀ b, ‖Function.update s a w b‖ ≤ 1 := by
          intro w hw b
          by_cases hba : b = a
          · subst hba
            rw [Function.update_self]
            exact hw
          · rw [Function.update_of_ne hba]
            exact hs b
        have hcircle : ∀ w ∈ Metric.sphere (0 : ℂ) 1,
            ‖genPoly (slice ψ 1) (Function.update s a w) /
              genPoly (slice ψ 0) (Function.update s a w)‖ ≤ 1 := by
          intro w hw
          have hw1 : ‖w‖ = 1 := by simpa using hw
          apply ih
          · exact hupd w hw1.le
          · have hsub : Finset.univ.filter (fun b => ‖Function.update s a w b‖ < 1) ⊆
                (Finset.univ.filter (fun b => ‖s b‖ < 1)).erase a := by
              intro b hb
              rw [Finset.mem_filter] at hb
              rw [Finset.mem_erase, Finset.mem_filter]
              by_cases hba : b = a
              · subst hba
                rw [Function.update_self, hw1] at hb
                exact absurd hb.2 (lt_irrefl 1)
              · rw [Function.update_of_ne hba] at hb
                exact ⟨hba, Finset.mem_univ _, hb.2⟩
            have hle := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem ha] at hle
            omega
        have hdc : DiffContOnCl ℂ (fun w => genPoly (slice ψ 1) (Function.update s a w) /
            genPoly (slice ψ 0) (Function.update s a w)) (Metric.ball 0 1) := by
          apply DifferentiableOn.diffContOnCl
          rw [closure_ball (0 : ℂ) one_ne_zero]
          intro w hw
          have hw1 : ‖w‖ ≤ 1 := by simpa using hw
          apply DifferentiableAt.differentiableWithinAt
          apply DifferentiableAt.div
          · exact (genPoly_update_diff _ s a) w
          · exact (genPoly_update_diff _ s a) w
          · exact hA0 _ (hupd w hw1)
        have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc
          (fun w hw => hcircle w (by rwa [frontier_ball (0 : ℂ) one_ne_zero] at hw))
          (show s a ∈ closure (Metric.ball (0 : ℂ) 1) from
            subset_closure (by simpa using hsa))
        simpa [Function.update_eq_self] using hmax
  refine ⟨hA0, fun s hs => hind _ s hs le_rfl, ⟨fun _ => 1, fun _ => by simp, ?_⟩⟩
  exact htorus _ (fun _ => by simp)
