-- Prove2me | solution 1 for Romero2026Rel.lemma_polynomials
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:24:08.96684+00:00
-- url     : https://prove2.me/submissions/2e5158de-e981-48f9-86aa-7807c9da1f4a

import Definitions.hex_54.hex_13.Def_Romero2026Rel_Defs
import Mathlib
namespace Romero2026Rel

open Set Filter Topology

theorem _root_.solution (P : Finset (Polynomial ℝ)) (hP : P.Nonempty) :
    ∃ f ∈ P, ∀ g ∈ P, ∃ δ > (0 : ℝ), ∀ x ∈ Ioo (1 - δ) 1, g.eval x ≤ f.eval x := by
  classical
  have sign : ∀ h : Polynomial ℝ, (∀ᶠ x in nhdsWithin (1:ℝ) (Set.Iio 1), 0 ≤ h.eval x) ∨ (∀ᶠ x in nhdsWithin (1:ℝ) (Set.Iio 1), h.eval x ≤ 0) := by
    intro h
    by_cases h0 : h = 0
    · left; simp [h0]
    obtain ⟨q, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd h h0 1
    have hq1 : q.eval 1 ≠ 0 := by
      intro e; apply hnd; exact Polynomial.dvd_iff_isRoot.2 e
    set k := Polynomial.rootMultiplicity 1 h
    have hev : ∀ x, h.eval x = (x - 1) ^ k * q.eval x := by
      intro x; conv_lhs => rw [hq]
      simp
    have hlt : ∀ᶠ x in nhdsWithin (1:ℝ) (Set.Iio 1), x < 1 := self_mem_nhdsWithin
    rcases lt_or_gt_of_ne hq1 with hneg | hpos
    · have hc : ∀ᶠ x in nhdsWithin (1:ℝ) (Set.Iio 1), q.eval x < 0 :=
        nhdsWithin_le_nhds (q.continuous.continuousAt.eventually (gt_mem_nhds hneg))
      rcases Nat.even_or_odd k with he | ho
      · right; filter_upwards [hc, hlt] with x h1 h2; rw [hev]
        exact mul_nonpos_of_nonneg_of_nonpos (he.pow_nonneg _) h1.le
      · left; filter_upwards [hc, hlt] with x h1 h2; rw [hev]
        exact mul_nonneg_of_nonpos_of_nonpos (ho.pow_nonpos (by linarith)) h1.le
    · have hc : ∀ᶠ x in nhdsWithin (1:ℝ) (Set.Iio 1), 0 < q.eval x :=
        nhdsWithin_le_nhds (q.continuous.continuousAt.eventually (lt_mem_nhds hpos))
      rcases Nat.even_or_odd k with he | ho
      · left; filter_upwards [hc, hlt] with x h1 h2; rw [hev]
        exact mul_nonneg (he.pow_nonneg _) h1.le
      · right; filter_upwards [hc, hlt] with x h1 h2; rw [hev]
        exact mul_nonpos_of_nonpos_of_nonneg (ho.pow_nonpos (by linarith)) h1.le
  have main : ∃ f ∈ P, ∀ g ∈ P, ∀ᶠ x in nhdsWithin (1:ℝ) (Set.Iio 1), g.eval x ≤ f.eval x := by
    induction P using Finset.induction_on with
    | empty => simp at hP
    | insert a s ha ih =>
      rcases s.eq_empty_or_nonempty with hs | hs
      · subst hs
        refine ⟨a, by simp, fun g hg => ?_⟩
        simp at hg; subst hg; exact Filter.Eventually.of_forall fun _ => le_rfl
      obtain ⟨f, hf, hfg⟩ := ih hs
      rcases sign (f - a) with h1 | h1
      · refine ⟨f, Finset.mem_insert_of_mem hf, fun g hg => ?_⟩
        rcases Finset.mem_insert.1 hg with rfl | hg
        · filter_upwards [h1] with x hx; simp at hx; linarith
        · exact hfg g hg
      · refine ⟨a, Finset.mem_insert_self _ _, fun g hg => ?_⟩
        rcases Finset.mem_insert.1 hg with rfl | hg
        · exact Filter.Eventually.of_forall fun _ => le_rfl
        · filter_upwards [hfg g hg, h1] with x hx hy; simp at hy; linarith
  obtain ⟨f, hf, hfg⟩ := main
  refine ⟨f, hf, fun g hg => ?_⟩
  obtain ⟨l, hl, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 (hfg g hg)
  refine ⟨1 - l, by simp at hl; linarith, fun x hx => ?_⟩
  have : x ∈ Set.Ioo l 1 := ⟨by have := hx.1; linarith, hx.2⟩
  exact hsub this

end Romero2026Rel

