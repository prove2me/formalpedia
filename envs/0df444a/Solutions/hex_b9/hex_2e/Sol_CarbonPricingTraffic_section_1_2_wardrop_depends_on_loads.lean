-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_wardrop_depends_on_loads
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:47:34.648036+00:00
-- url     : https://prove2.me/submissions/33760971-1565-4d37-880d-a4dfe079cdbb

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_29.hex_ed.Thm_CarbonPricingTraffic_lemma_3_1

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (x y : N.Flow)
    (hx : x ∈ N.feasible) (hy : y ∈ N.feasible)
    (hxy : ∀ e, ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip =
      ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), y ip) :
    let load : N.Flow → E → ℝ := fun z e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), z ip
    (∀ h : E → ℝ → ℝ,
      N.IsWardrop (fun z ip => ∑ e ∈ Finset.univ.filter (uses ip), h e (load z e)) x ↔
        N.IsWardrop (fun z ip => ∑ e ∈ Finset.univ.filter (uses ip), h e (load z e)) y) ∧
    ∀ t : E → ℝ → ℝ,
      {θ : E → ℝ | N.IsWardrop
          (fun z ip => ∑ e ∈ Finset.univ.filter (uses ip), (t e (load z e) + θ e)) x} =
        {θ : E → ℝ | N.IsWardrop
          (fun z ip => ∑ e ∈ Finset.univ.filter (uses ip), (t e (load z e) + θ e)) y} := by
  intro load
  have swap : ∀ (H : E → ℝ) (v : N.Flow),
      ∑ ip, (∑ e ∈ Finset.univ.filter (uses ip), H e) * v ip =
        ∑ e, H e * ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), v ip := by
    intro H v
    simp_rw [Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun ip _ => ?_
    split_ifs <;> simp
  have hl : load x = load y := funext hxy
  have main : ∀ h : E → ℝ → ℝ,
      N.IsWardrop (fun z ip => ∑ e ∈ Finset.univ.filter (uses ip), h e (load z e)) x ↔
        N.IsWardrop (fun z ip => ∑ e ∈ Finset.univ.filter (uses ip), h e (load z e)) y := by
    intro h
    rw [lemma_3_1 N _ x hx, lemma_3_1 N _ y hy]
    have vi : ∀ z w : N.Flow,
        ∑ ip, (∑ e ∈ Finset.univ.filter (uses ip), h e (load z e)) * (w ip - z ip) =
          ∑ e, h e (load z e) * (load w e - load z e) := by
      intro z w
      rw [swap (fun e => h e (load z e)) (fun ip => w ip - z ip)]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_sub_distrib]
    constructor
    · intro H w hw
      have := H w hw
      rw [vi] at this ⊢
      rw [← hl]; exact this
    · intro H w hw
      have := H w hw
      rw [vi] at this ⊢
      rw [hl]; exact this
  refine ⟨main, fun t => ?_⟩
  ext θ
  exact main (fun e z => t e z + θ e)
