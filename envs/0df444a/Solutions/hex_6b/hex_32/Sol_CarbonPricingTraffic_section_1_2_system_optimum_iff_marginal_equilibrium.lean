-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_system_optimum_iff_marginal_equilibrium
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:30:04.317952+00:00
-- url     : https://prove2.me/submissions/b6558b07-9309-45b8-afa5-293ac733f2e1

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_ce.hex_89.Thm_CarbonPricingTraffic_section_1_2_marginal_cost_tolls
import Theorems.hex_29.hex_ed.Thm_CarbonPricingTraffic_lemma_3_1

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (t t' : E → ℝ → ℝ)
    (ht : ∀ e z, HasDerivAt (t e) (t' e z) z)
    (hconv : ∀ e, ConvexOn ℝ (Set.Ici 0) fun z => z * t e z) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), t e (load x e)
    let mc : N.Flow → N.Flow := fun x ip =>
      ∑ e ∈ Finset.univ.filter (uses ip), (t e (load x e) + load x e * t' e (load x e))
    ∀ x ∈ N.feasible,
      ((∀ y ∈ N.feasible, ∑ ip, τ x ip * x ip ≤ ∑ ip, τ y ip * y ip) ↔ N.IsWardrop mc x) := by
  intro load τ mc x hx
  have hexch : ∀ (f : E → ℝ) (w : N.Flow), ∑ ip, (∑ e ∈ Finset.univ.filter (uses ip), f e) * w ip =
      ∑ e, f e * load w e := by
    intro f w
    simp only [Finset.sum_mul, Finset.sum_filter, load, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun ip _ => ?_
    split_ifs <;> simp
  have hT : ∀ y : N.Flow, ∑ ip, τ y ip * y ip = ∑ e, load y e * t e (load y e) := by
    intro y
    rw [hexch (fun e => t e (load y e)) y]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hload0 : ∀ y ∈ N.feasible, ∀ e, 0 ≤ load y e :=
    fun y hy e => Finset.sum_nonneg fun ip _ => hy.1 ip
  constructor
  · intro hopt
    have h := (CarbonPricingTraffic.section_1_2_marginal_cost_tolls N uses t t' ht x hx hopt).1
    refine ⟨hx, fun i p q hp => ?_⟩
    have h2 := h.2 i p q hp
    have hmc : ∀ ip, mc x ip = τ x ip +
        ∑ e ∈ Finset.univ.filter (uses ip), load x e * t' e (load x e) := by
      intro ip
      show ∑ e ∈ Finset.univ.filter (uses ip), (t e (load x e) + load x e * t' e (load x e)) = _
      rw [Finset.sum_add_distrib]
    rw [hmc, hmc]
    exact h2
  · intro hw y hy
    have hvi := (CarbonPricingTraffic.lemma_3_1 N mc x hx).1 hw y hy
    -- the variational inequality in edge form
    have hmcx : ∀ ip, mc x ip = ∑ e ∈ Finset.univ.filter (uses ip),
        (t e (load x e) + load x e * t' e (load x e)) := fun ip => rfl
    simp only [hmcx] at hvi
    rw [hexch (fun e => t e (load x e) + load x e * t' e (load x e))
      (fun ip => y ip - x ip)] at hvi
    have hlin : ∀ e, load (fun ip => y ip - x ip) e = load y e - load x e := by
      intro e
      show ∑ ip ∈ _, (y ip - x ip) = _
      rw [Finset.sum_sub_distrib]
    simp only [hlin] at hvi
    -- tangent-line inequality for each edge
    have htan : ∀ e, load x e * t e (load x e) +
        (t e (load x e) + load x e * t' e (load x e)) * (load y e - load x e) ≤
        load y e * t e (load y e) := by
      intro e
      set a := load x e
      set b := load y e
      have ha : a ∈ Set.Ici (0 : ℝ) := hload0 x hx e
      have hb : b ∈ Set.Ici (0 : ℝ) := hload0 y hy e
      have hd : HasDerivAt (fun z => z * t e z) (t e a + a * t' e a) a := by
        have h1 : HasDerivAt (fun z : ℝ => z * t e z) (1 * t e a + a * t' e a) a :=
          (hasDerivAt_id' a).mul (ht e a)
        rw [one_mul] at h1
        exact h1
      rcases lt_trichotomy a b with hab | hab | hab
      · have := (hconv e).le_slope_of_hasDerivAt ha hb hab hd
        rw [slope_def_field] at this
        rw [le_div_iff₀ (by linarith)] at this
        linarith
      · rw [hab, sub_self, mul_zero, add_zero]
      · have := (hconv e).slope_le_of_hasDerivAt hb ha hab hd
        rw [slope_def_field] at this
        rw [div_le_iff₀ (by linarith)] at this
        linarith
    rw [hT x, hT y]
    have hsum := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => htan e
    rw [Finset.sum_add_distrib] at hsum
    linarith
