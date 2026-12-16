-- Prove2me | solution 1 for Romero2026Rel.thm_main
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:25:45.862321+00:00
-- url     : https://prove2.me/submissions/7517e3b7-4db6-401f-b0d2-0aee3c4f3609

import Definitions.hex_54.hex_13.Def_Romero2026Rel_Defs
import Mathlib
namespace Romero2026Rel

open Set Filter Topology

theorem _root_.solution (n m : ℕ) (Ω : SimpleGraph (Fin n) → Finset (Finset (Sym2 (Fin n))))
    (hne : (ConnClass n m).Nonempty) :
    (∃ G, LocallyMostRelNearOne n m Ω G) ∧ (∃ G, LocallyMostRelNearZero n m Ω G) := by
  classical
  have key0 : ∀ (V : Type) (S : Finset (Finset (Sym2 V))) (G : SimpleGraph V), ∃ q : Polynomial ℝ, ∀ p : ℝ, relΩ S G p = q.eval p := by
    intro V S G
    refine ⟨∑ k ∈ Finset.range (S.card + 1), Polynomial.C (ck S G k : ℝ) * (1 - Polynomial.X) ^ k * Polynomial.X ^ (S.card - k), fun p => ?_⟩
    have key : relΩ S G p = ∑ k ∈ Finset.range (S.card + 1), (ck S G k : ℝ) * (1 - p) ^ k * p ^ (S.card - k) := by
      unfold relΩ ck
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (S.card + 1)) (fun A hA => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.1 hA))))]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [← Finset.powersetCard_eq_filter, ← Finset.sum_filter]
      rw [Finset.sum_congr rfl (g := fun _ => (1-p)^k * p^(S.card-k)), Finset.sum_const, nsmul_eq_mul, mul_assoc]
      intro A hA
      rw [(Finset.mem_powersetCard.1 (Finset.mem_filter.1 hA).1).2]
    rw [key, Polynomial.eval_finset_sum]
    simp
  have key : ∀ (S : Finset (Finset (Sym2 (Fin n)))) (G : SimpleGraph (Fin n)), ∃ q : Polynomial ℝ, ∀ p : ℝ, relΩ S G p = q.eval p := fun S G => key0 (Fin n) S G
  choose Q hQ using key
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
  have gen : ∀ (T : Finset (SimpleGraph (Fin n))) (F : SimpleGraph (Fin n) → Polynomial ℝ), T.Nonempty → ∃ f ∈ T, ∀ g ∈ T, ∀ᶠ x in nhdsWithin (1:ℝ) (Set.Iio 1), (F g).eval x ≤ (F f).eval x := by
    intro T F
    induction T using Finset.induction_on with
    | empty => intro hT; simp at hT
    | insert a s ha ih =>
      intro hT
      rcases s.eq_empty_or_nonempty with hs | hs
      · subst hs
        refine ⟨a, by simp, fun g hg => ?_⟩
        simp at hg; subst hg; exact Filter.Eventually.of_forall fun _ => le_rfl
      obtain ⟨f, hf, hfg⟩ := ih hs
      rcases sign (F f - F a) with h1 | h1
      · refine ⟨f, Finset.mem_insert_of_mem hf, fun g hg => ?_⟩
        rcases Finset.mem_insert.1 hg with rfl | hg
        · filter_upwards [h1] with x hx; simp at hx; linarith
        · exact hfg g hg
      · refine ⟨a, Finset.mem_insert_self _ _, fun g hg => ?_⟩
        rcases Finset.mem_insert.1 hg with rfl | hg
        · exact Filter.Eventually.of_forall fun _ => le_rfl
        · filter_upwards [hfg g hg, h1] with x hx hy; simp at hy; linarith
  set T := (ConnClass n m).toFinite.toFinset with hTdef
  have memT : ∀ G, G ∈ T ↔ G ∈ ConnClass n m := fun G => Set.Finite.mem_toFinset _
  have hT : T.Nonempty := by
    obtain ⟨G, hG⟩ := hne; exact ⟨G, (memT G).2 hG⟩
  have conv : ∀ {f g : Polynomial ℝ}, (∀ᶠ x in nhdsWithin (1:ℝ) (Set.Iio 1), g.eval x ≤ f.eval x) → ∃ δ > (0:ℝ), ∀ x ∈ Set.Ioo (1 - δ) 1, g.eval x ≤ f.eval x := by
    intro f g h
    obtain ⟨l, hl, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 h
    refine ⟨1 - l, by simp at hl; linarith, fun x hx => hsub ⟨by have := hx.1; linarith, hx.2⟩⟩
  constructor
  · obtain ⟨G, hG, hmax⟩ := gen T (fun H => Q (Ω H) H) hT
    refine ⟨G, (memT G).1 hG, fun H hH => ?_⟩
    obtain ⟨δ, hδ, h⟩ := conv (hmax H ((memT H).2 hH))
    refine ⟨δ, hδ, fun p hp => ?_⟩
    rw [hQ, hQ]; exact h p hp
  · obtain ⟨G, hG, hmax⟩ := gen T (fun H => (Q (Ω H) H).comp (1 - Polynomial.X)) hT
    refine ⟨G, (memT G).1 hG, fun H hH => ?_⟩
    obtain ⟨δ, hδ, h⟩ := conv (hmax H ((memT H).2 hH))
    refine ⟨δ, hδ, fun p hp => ?_⟩
    have := h (1 - p) ⟨by linarith [hp.2], by linarith [hp.1]⟩
    simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, sub_sub_cancel] at this
    rw [hQ, hQ]; exact this

end Romero2026Rel

