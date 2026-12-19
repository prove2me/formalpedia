-- Prove2me | solution 1 for CarbonPricingTraffic.section_6_gap_load_distance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:49:58.807891+00:00
-- url     : https://prove2.me/submissions/0f9562d2-b704-4fb1-934d-b48642e28ef0

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_29.hex_ed.Thm_CarbonPricingTraffic_lemma_3_1
import Theorems.hex_00.hex_59.Thm_CarbonPricingTraffic_section_6_frank_wolfe_gap

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (h : E → ℝ → ℝ) (μ : ℝ)
    (hμ : 0 < μ) (hmon : ∀ e a b, μ * (a - b) ^ 2 ≤ (h e a - h e b) * (a - b))
    (x xs : N.Flow) (hx : x ∈ N.feasible) :
    let load : N.Flow → E → ℝ := fun z e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), z ip
    let c : N.Flow → N.Flow := fun z ip => ∑ e ∈ Finset.univ.filter (uses ip), h e (load z e)
    N.IsWardrop c xs →
    let gap : ℝ := ∑ ip, c x ip * x ip -
      ∑ i, N.d i * Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => c x ⟨i, p⟩)
    μ * ∑ e, (load x e - load xs e) ^ 2 ≤ gap ∧
    ∀ w : E → ℝ, μ * (∑ e, w e * load x e - ∑ e, w e * load xs e) ^ 2 ≤ (∑ e, w e ^ 2) * gap := by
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
  have part1 : μ * ∑ e, (load x e - load xs e) ^ 2 ≤ gap := by
    refine le_trans ?_ key
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => hmon e _ _
  refine ⟨part1, fun w => ?_⟩
  have hdiff : ∑ e, w e * load x e - ∑ e, w e * load xs e =
      ∑ e, w e * (load x e - load xs e) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  rw [hdiff]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun e => load x e - load xs e)
  have hw : 0 ≤ ∑ e, w e ^ 2 := Finset.sum_nonneg fun e _ => sq_nonneg _
  calc μ * (∑ e, w e * (load x e - load xs e)) ^ 2
      ≤ μ * ((∑ e, w e ^ 2) * ∑ e, (load x e - load xs e) ^ 2) :=
        mul_le_mul_of_nonneg_left cs hμ.le
    _ = (∑ e, w e ^ 2) * (μ * ∑ e, (load x e - load xs e) ^ 2) := by ring
    _ ≤ (∑ e, w e ^ 2) * gap := mul_le_mul_of_nonneg_left part1 hw
