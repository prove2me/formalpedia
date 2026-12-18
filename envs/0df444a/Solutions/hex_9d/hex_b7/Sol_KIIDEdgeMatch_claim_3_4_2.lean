-- Prove2me | solution 2 for KIIDEdgeMatch.claim_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:16:47.948457+00:00
-- url     : https://prove2.me/submissions/6347c6e6-98bd-4f22-bbe1-6b05cedd4264

import Mathlib

namespace KIIDEdgeMatch
namespace ClaimsAux

def aff (a b : ℝ) : ℝ →ᵃ[ℝ] ℝ where
  toFun x := a * x + b
  linear := a • LinearMap.id
  map_vadd' p v := by simp [vadd_eq_add]; ring

theorem aff_apply (a b x : ℝ) : aff a b x = a * x + b := rfl

theorem concave_one_sub_exp_neg : ConcaveOn ℝ Set.univ (fun x : ℝ => 1 - Real.exp (-x)) := by
  have h1 : ConvexOn ℝ Set.univ (fun x : ℝ => Real.exp (-x)) := by
    have := convexOn_exp.comp_affineMap (aff (-1) 0)
    simpa [Function.comp_def, aff_apply] using this
  have h2 := h1.neg
  have h3 := h2.add (concaveOn_const (c := (1 : ℝ)) convex_univ)
  refine h3.congr ?_
  intro x _; simp; ring

theorem convex_claim35 (c₁ c₂ : ℝ) (h₁ : 0 < c₁) (h₂ : 0 < c₂) :
    ConvexOn ℝ (Set.Icc 0 c₁) fun x => (c₁ - x) * Real.log ((c₁ - x) / (c₂ + x)) := by
  have hA : ConvexOn ℝ (Set.Icc 0 c₁) fun x => (c₁ - x) * Real.log (c₁ - x) := by
    have := Real.convexOn_mul_log.comp_affineMap (aff (-1) c₁)
    refine (this.subset ?_ (convex_Icc 0 c₁)).congr ?_
    · intro x hx; simp only [Set.mem_preimage, aff_apply, Set.mem_Ici]; linarith [hx.2]
    · intro x _; simp [aff_apply]; ring_nf
  have hB : ConvexOn ℝ (Set.Icc 0 c₁) fun x => (c₂ + x) * Real.log (c₂ + x) := by
    have := Real.convexOn_mul_log.comp_affineMap (aff 1 c₂)
    refine (this.subset ?_ (convex_Icc 0 c₁)).congr ?_
    · intro x hx; simp only [Set.mem_preimage, aff_apply, Set.mem_Ici]; linarith [hx.1]
    · intro x _; simp [aff_apply]; ring_nf
  have hC : ConvexOn ℝ (Set.Icc 0 c₁) fun x => -((c₁ + c₂) * Real.log (c₂ + x)) := by
    have := (strictConcaveOn_log_Ioi.concaveOn.comp_affineMap (aff 1 c₂))
    have h' := (this.subset (s := Set.Icc 0 c₁) ?_ (convex_Icc 0 c₁)).smul (c := c₁ + c₂) (by linarith)
    · refine h'.neg.congr ?_
      intro x _; simp [aff_apply, add_comm]
    · intro x hx; simp only [Set.mem_preimage, aff_apply, Set.mem_Ioi]; linarith [hx.1]
  refine ((hA.add hB).add hC).congr ?_
  intro x hx
  have hx2 : 0 < c₂ + x := by linarith [hx.1]
  rcases eq_or_lt_of_le hx.2 with h | h
  · subst h; simp; ring
  · have hx1 : 0 < c₁ - x := by linarith
    simp only [Pi.add_apply]
    rw [Real.log_div hx1.ne' hx2.ne']
    ring

end ClaimsAux

end KIIDEdgeMatch

open KIIDEdgeMatch

theorem solution (ℓ : ℕ) (d : Fin ℓ → ℝ) (hd : ∀ i, 0 ≤ d i) :
    ∑ i, (1 - Real.exp (-d i)) ≤ (ℓ : ℝ) * (1 - Real.exp (-((1 / (ℓ : ℝ)) * ∑ i, d i))) := by
  rcases Nat.eq_zero_or_pos ℓ with h | h
  · subst h; simp
  · have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast h
    have := ClaimsAux.concave_one_sub_exp_neg.le_map_sum (t := Finset.univ) (w := fun _ => 1 / (ℓ : ℝ))
      (p := d) (fun _ _ => by positivity) (by simp; field_simp) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul, ← Finset.mul_sum] at this
    have h2 := mul_le_mul_of_nonneg_left this hℓ.le
    rw [← mul_assoc, mul_one_div_cancel hℓ.ne', one_mul] at h2
    exact h2

