-- Prove2me | solution 1 for CarbonPricingTraffic.section_6_bpr_gap_load_distance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:54:13.088762+00:00
-- url     : https://prove2.me/submissions/7d48590e-bad0-441b-917f-f3482d1591a5

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_29.hex_ed.Thm_CarbonPricingTraffic_lemma_3_1
import Theorems.hex_00.hex_59.Thm_CarbonPricingTraffic_section_6_frank_wolfe_gap

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (α β γ θ : E → ℝ) (κ : ℝ)
    (hκ : 0 ≤ κ) (hκe : ∀ e, κ ≤ α e * β e / γ e ^ 4) (x xs : N.Flow) (hx : x ∈ N.feasible) :
    let load : N.Flow → E → ℝ := fun z e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), z ip
    let c : N.Flow → N.Flow := fun z ip => ∑ e ∈ Finset.univ.filter (uses ip),
      (α e * (1 + β e * (load z e / γ e) ^ 4) + θ e)
    N.IsWardrop c xs →
    let gap : ℝ := ∑ ip, c x ip * x ip -
      ∑ i, N.d i * Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => c x ⟨i, p⟩)
    κ * ∑ e, |load x e - load xs e| ^ 5 ≤ gap ∧ ∀ e, κ * |load x e - load xs e| ^ 5 ≤ gap := by
  intro load c hxs gap
  obtain ⟨FW, -⟩ := section_6_frank_wolfe_gap N c x hx
  have fw : ∑ ip, c x ip * (x ip - xs ip) ≤ gap := FW xs hxs.1
  have vi : 0 ≤ ∑ ip, c xs ip * (x ip - xs ip) := (lemma_3_1 N c xs hxs.1).1 hxs x hx
  have swap : ∀ (H : E → ℝ) (v : N.Flow),
      ∑ ip, (∑ e ∈ Finset.univ.filter (uses ip), H e) * v ip =
        ∑ e, H e * ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), v ip := by
    intro H v
    simp_rw [Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun ip _ => ?_
    split_ifs <;> simp
  set h : E → ℝ → ℝ := fun e z => α e * (1 + β e * (z / γ e) ^ 4) + θ e with hh
  have edge : ∀ z : N.Flow, ∑ ip, c z ip * (x ip - xs ip) =
      ∑ e, h e (load z e) * (load x e - load xs e) := by
    intro z
    rw [swap (fun e => h e (load z e)) (fun ip => x ip - xs ip)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_sub_distrib]
  rw [edge] at fw vi
  have key : ∑ e, (h e (load x e) - h e (load xs e)) * (load x e - load xs e) ≤ gap := by
    have : ∑ e, (h e (load x e) - h e (load xs e)) * (load x e - load xs e) =
        ∑ e, h e (load x e) * (load x e - load xs e) -
          ∑ e, h e (load xs e) * (load x e - load xs e) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      ring
    rw [this]; linarith
  -- loads of feasible flows are nonnegative
  have lnn : ∀ z : N.Flow, z ∈ N.feasible → ∀ e, 0 ≤ load z e := fun z hz e =>
    Finset.sum_nonneg fun ip _ => hz.1 ip
  -- the quartic inequality
  have quart : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |a - b| ^ 5 ≤ (a ^ 4 - b ^ 4) * (a - b) := by
    intro a b ha hb
    rcases le_total b a with hab | hab
    · rw [abs_of_nonneg (by linarith)]
      have h3 : (a - b) ^ 3 ≤ a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 := by
        have : (a - b) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
        nlinarith [mul_nonneg (mul_nonneg ha ha) hb, mul_nonneg ha (mul_nonneg hb hb),
          pow_nonneg hb 3]
      have e1 : (a ^ 4 - b ^ 4) * (a - b) =
          (a - b) ^ 2 * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by ring
      have e2 : (a - b) ^ 5 = (a - b) ^ 2 * (a - b) ^ 3 := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    · rw [abs_of_nonpos (by linarith)]
      have h3 : (b - a) ^ 3 ≤ a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 := by
        have : (b - a) ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
        nlinarith [mul_nonneg (mul_nonneg ha ha) hb, mul_nonneg ha (mul_nonneg hb hb),
          pow_nonneg ha 3]
      have e1 : (a ^ 4 - b ^ 4) * (a - b) =
          (a - b) ^ 2 * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by ring
      have e2 : (-(a - b)) ^ 5 = (a - b) ^ 2 * (b - a) ^ 3 := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  have term : ∀ e, κ * |load x e - load xs e| ^ 5 ≤
      (h e (load x e) - h e (load xs e)) * (load x e - load xs e) := by
    intro e
    have ha := lnn x hx e
    have hb := lnn xs hxs.1 e
    have hdiff : (h e (load x e) - h e (load xs e)) * (load x e - load xs e) =
        α e * β e / γ e ^ 4 * ((load x e ^ 4 - load xs e ^ 4) * (load x e - load xs e)) := by
      simp only [hh]
      rcases eq_or_ne (γ e) 0 with hg | hg
      · simp [hg]
      · field_simp
        ring
    rw [hdiff]
    have q := quart _ _ ha hb
    have hq0 : 0 ≤ |load x e - load xs e| ^ 5 := pow_nonneg (abs_nonneg _) 5
    calc κ * |load x e - load xs e| ^ 5 ≤ α e * β e / γ e ^ 4 * |load x e - load xs e| ^ 5 :=
          mul_le_mul_of_nonneg_right (hκe e) hq0
      _ ≤ α e * β e / γ e ^ 4 * ((load x e ^ 4 - load xs e ^ 4) * (load x e - load xs e)) :=
          mul_le_mul_of_nonneg_left q (le_trans hκ (hκe e))
  have part1 : κ * ∑ e, |load x e - load xs e| ^ 5 ≤ gap := by
    refine le_trans ?_ key
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => term e
  refine ⟨part1, fun e => le_trans ?_ part1⟩
  apply mul_le_mul_of_nonneg_left _ hκ
  exact Finset.single_le_sum (f := fun e => |load x e - load xs e| ^ 5)
    (fun e _ => pow_nonneg (abs_nonneg _) 5) (Finset.mem_univ e)
