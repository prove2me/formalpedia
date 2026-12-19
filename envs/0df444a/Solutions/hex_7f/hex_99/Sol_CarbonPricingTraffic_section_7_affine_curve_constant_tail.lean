-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_affine_curve_constant_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:26:45.057806+00:00
-- url     : https://prove2.me/submissions/b12395e1-c4eb-46dd-adb5-6015250828ce

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Theorems.hex_32.hex_e4.Thm_CarbonPricingTraffic_section_7_affine_curve_breakpoint_bound
import Theorems.hex_29.hex_ed.Thm_CarbonPricingTraffic_lemma_3_1

namespace CarbonPricingTraffic.CT

/-- An affine function of `l` that stays in `[0, D]` for all `l ≥ a` has zero slope. -/
lemma slope_zero (u v a D : ℝ) (h : ∀ l, a ≤ l → 0 ≤ u + l * v ∧ u + l * v ≤ D) : v = 0 := by
  by_contra hv
  rcases lt_or_gt_of_ne hv with hneg | hpos
  · have hl : (u + 1) / (-v) ≤ max a ((u + 1) / (-v)) := le_max_right _ _
    rw [div_le_iff₀ (by linarith)] at hl
    have := (h _ (le_max_left a ((u + 1) / (-v)))).1
    nlinarith
  · have hl : (D - u + 1) / v ≤ max a ((D - u + 1) / v) := le_max_right _ _
    rw [div_le_iff₀ hpos] at hl
    have := (h _ (le_max_left a ((D - u + 1) / v))).2
    nlinarith

/-- If `T + l D ≥ 0` for all `l ≥ a`, then `D ≥ 0`. -/
lemma nonneg_of_ray (T D a : ℝ) (h : ∀ l, a ≤ l → 0 ≤ T + l * D) : 0 ≤ D := by
  by_contra hD
  push Not at hD
  have hl : (T + 1) / (-D) ≤ max a ((T + 1) / (-D)) := le_max_right _ _
  rw [div_le_iff₀ (by linarith)] at hl
  have := h _ (le_max_left a ((T + 1) / (-D)))
  nlinarith

lemma flow_le_demand (N : Inst) (x : N.Flow) (hx : x ∈ N.feasible) (ip : N.Path) :
    0 ≤ x ip ∧ x ip ≤ N.d ip.1 := by
  refine ⟨hx.1 ip, ?_⟩
  rw [← hx.2 ip.1]
  exact Finset.single_le_sum (f := fun q : N.P ip.1 => x ⟨ip.1, q⟩)
    (fun q _ => hx.1 _) (Finset.mem_univ ip.2)

end CarbonPricingTraffic.CT

open CarbonPricingTraffic in
theorem solution (N : Inst) (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ) (g0 : N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ xf : ℝ → N.Flow, (∀ (l : ℝ) (y : N.Flow), y ∈ N.WE1 τ g0 l ↔ y = xf l) ∧
      ∃ n : ℕ, n ≤ 2 ^ Fintype.card N.Path ∧ ∃ t : Fin (n + 1) → ℝ, t 0 = 0 ∧ StrictMono t ∧
        (∀ k : Fin n, AffineOnSet xf (Set.Icc (t k.castSucc) (t k.succ))) ∧
        (∀ l, t (Fin.last n) ≤ l → xf l = xf (t (Fin.last n))) ∧
        (∀ y ∈ N.feasible, N.G1 g0 (xf (t (Fin.last n))) ≤ N.G1 g0 y) ∧
        ∀ B : ℝ, (∃ y ∈ N.feasible, N.G1 g0 y ≤ B) →
          ∀ l, t (Fin.last n) ≤ l → N.G1 g0 (xf l) ≤ B := by
  intro τ
  obtain ⟨xf, hu, n, hn, -, t, ht0, htm, hpc, htl⟩ :=
    section_7_affine_curve_breakpoint_bound N A b g0 hA
  set a := t (Fin.last n) with ha
  have hmem : ∀ l, xf l ∈ N.WE1 τ g0 l := fun l => (hu l (xf l)).mpr rfl
  have hfeas : ∀ l, xf l ∈ N.feasible := fun l => (hmem l).1
  -- the tail piece is constant
  have htail : ∀ l, a ≤ l → xf l = xf a := by
    obtain ⟨α, β, hαβ⟩ := htl
    have hβ : β = 0 := by
      funext ip
      apply CT.slope_zero (α ip) (β ip) a (N.d ip.1)
      intro l hl
      have := CT.flow_le_demand N (xf l) (hfeas l) ip
      rw [hαβ l hl] at this
      simpa [smul_eq_mul, mul_comm] using this
    intro l hl
    rw [hαβ l hl, hαβ a (Set.mem_Ici.mpr le_rfl), hβ, smul_zero, smul_zero]
  -- the tail flow minimizes total externality
  have hminG : ∀ y ∈ N.feasible, N.G1 g0 (xf a) ≤ N.G1 g0 y := by
    intro y hy
    have key : ∀ l, a ≤ l → 0 ≤ (∑ ip, τ (xf a) ip * (y ip - xf a ip)) +
        l * (N.G1 g0 y - N.G1 g0 (xf a)) := by
      intro l hl
      have hW : N.IsWardrop (Inst.pricedCost τ (N.single g0) (fun _ => l)) (xf a) := by
        have := hmem l
        rw [htail l hl] at this
        exact this
      have hvi := (lemma_3_1 N _ (xf a) (hfeas a)).mp hW y hy
      simp only [Inst.pricedCost, Inst.single, Finset.univ_unique, Finset.sum_singleton] at hvi
      have e : ∑ ip, (τ (xf a) ip + l * g0 ip) * (y ip - xf a ip) =
          (∑ ip, τ (xf a) ip * (y ip - xf a ip)) + l * (N.G1 g0 y - N.G1 g0 (xf a)) := by
        simp only [Inst.G1, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro ip _; ring
      rw [← e]; exact hvi
    have := CT.nonneg_of_ray _ _ a key
    linarith
  refine ⟨xf, hu, n, hn, t, ht0, htm, hpc, htail, hminG, ?_⟩
  intro B ⟨y, hy, hyB⟩ l hl
  rw [htail l hl]
  exact (hminG y hy).trans hyB
