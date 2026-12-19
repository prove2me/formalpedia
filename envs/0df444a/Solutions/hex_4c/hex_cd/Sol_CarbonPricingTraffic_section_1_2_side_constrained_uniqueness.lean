-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_side_constrained_uniqueness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:10:46.329767+00:00
-- url     : https://prove2.me/submissions/94e84ab1-5879-4f4c-9a20-202bc628d081

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (C : E → ℝ) :
    let load : N.Flow → E → ℝ := fun z e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), z ip
    let SCE : (N.Flow → N.Flow) → N.Flow → Prop := fun c x => x ∈ N.feasible ∧
      (∀ e, load x e ≤ C e) ∧
      ∀ y ∈ N.feasible, (∀ e, load y e ≤ C e) → ∑ ip, c x ip * x ip ≤ ∑ ip, c x ip * y ip
    (∀ c : N.Flow → N.Flow,
      (∀ x ∈ N.feasible, ∀ y ∈ N.feasible, x ≠ y → 0 < ∑ ip, (c x ip - c y ip) * (x ip - y ip)) →
      ∀ x y, SCE c x → SCE c y → x = y) ∧
    ∀ h : E → ℝ → ℝ, (∀ e, StrictMono (h e)) →
      ∀ x y, SCE (fun z ip => ∑ e ∈ Finset.univ.filter (uses ip), h e (load z e)) x →
        SCE (fun z ip => ∑ e ∈ Finset.univ.filter (uses ip), h e (load z e)) y →
        ∀ e, load x e = load y e := by
  intro load SCE
  -- two solutions give a nonpositive monotonicity pairing
  have pair : ∀ (c : N.Flow → N.Flow) (x y : N.Flow), SCE c x → SCE c y →
      ∑ ip, (c x ip - c y ip) * (x ip - y ip) ≤ 0 := by
    intro c x y hx hy
    have a := hx.2.2 y hy.1 hy.2.1
    have b := hy.2.2 x hx.1 hx.2.1
    have e : ∑ ip, (c x ip - c y ip) * (x ip - y ip) =
        (∑ ip, c x ip * x ip - ∑ ip, c x ip * y ip) +
          (∑ ip, c y ip * y ip - ∑ ip, c y ip * x ip) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ip _ => ?_
      ring
    rw [e]; linarith
  refine ⟨fun c hc x y hx hy => ?_, fun h hh x y hx hy => ?_⟩
  · by_contra hne
    have := hc x hx.1 y hy.1 hne
    linarith [pair c x y hx hy]
  · have swap : ∀ (H : E → ℝ) (v : N.Flow),
        ∑ ip, (∑ e ∈ Finset.univ.filter (uses ip), H e) * v ip =
          ∑ e, H e * ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), v ip := by
      intro H v
      simp_rw [Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun ip _ => ?_
      split_ifs <;> simp
    have P := pair (fun z ip => ∑ e ∈ Finset.univ.filter (uses ip), h e (load z e)) x y hx hy
    have e : ∑ ip, ((∑ e ∈ Finset.univ.filter (uses ip), h e (load x e)) -
        (∑ e ∈ Finset.univ.filter (uses ip), h e (load y e))) * (x ip - y ip) =
        ∑ e, (h e (load x e) - h e (load y e)) * (load x e - load y e) := by
      simp_rw [← Finset.sum_sub_distrib]
      rw [swap (fun e => h e (load x e) - h e (load y e)) (fun ip => x ip - y ip)]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_sub_distrib]
    rw [e] at P
    have nn : ∀ e, 0 ≤ (h e (load x e) - h e (load y e)) * (load x e - load y e) := by
      intro e
      rcases le_total (load x e) (load y e) with hl | hl
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [(hh e).monotone hl]) (by linarith)
      · exact mul_nonneg (by linarith [(hh e).monotone hl]) (by linarith)
    have z : ∀ e, (h e (load x e) - h e (load y e)) * (load x e - load y e) = 0 := by
      intro e
      have hs := Finset.sum_eq_zero_iff_of_nonneg (fun e _ => nn e) |>.1
        (le_antisymm P (Finset.sum_nonneg fun e _ => nn e))
      exact hs e (Finset.mem_univ e)
    intro e
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · have h1 := (hh e) hl
      have : 0 < (h e (load x e) - h e (load y e)) * (load x e - load y e) :=
        mul_pos_of_neg_of_neg (by linarith) (by linarith)
      linarith [z e]
    · have h1 := (hh e) hl
      have : 0 < (h e (load x e) - h e (load y e)) * (load x e - load y e) :=
        mul_pos (by linarith) (by linarith)
      linarith [z e]
