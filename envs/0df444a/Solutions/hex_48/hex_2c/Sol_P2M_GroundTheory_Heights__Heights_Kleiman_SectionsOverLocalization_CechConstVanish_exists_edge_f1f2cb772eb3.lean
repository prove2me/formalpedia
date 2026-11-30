-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_exists_edge_f1f2cb772eb3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:40:42.591099+00:00
-- url     : https://prove2.me/submissions/a4f55265-d8ea-4ea5-a364-fcc2961a2239

import Mathlib
import Definitions.hex_2a.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ConstVanishHypSegment
import Definitions.hex_98.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechConstVanish
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (Cell faceSign)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechConstVanish
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
  {V : Type} [AddCommGroup V]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechConstVanish
theorem _root_.solution (J : Cell K ι 1) : ∃ (a : ∀ k, ι k) (k : K) (u v : ι k) (h : u < v),
    (∀ l, a l ∈ J.1 l) ∧ u ∈ J.1 k ∧ v ∈ J.1 k ∧ J = edge a k u v h.ne := by
  rcases J with ⟨I, hne, hs⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (f := fun l => (I l).card - 1) (by rw [hs]; exact one_ne_zero)
  have hk1 : (I k).card - 1 ≤ 1 := hs ▸ Finset.single_le_sum (f := fun l => (I l).card - 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have hk2 : (I k).card = 2 := by omega
  have ha : ∀ l, (hne l).choose ∈ I l := fun l => (hne l).choose_spec
  have hl1 : ∀ l, l ≠ k → I l = {(hne l).choose} := by
    intro l hl
    have h2 := Finset.sum_le_sum_of_subset (f := fun l => (I l).card - 1) (Finset.subset_univ {k, l})
    rw [Finset.sum_pair (Ne.symm hl), hs] at h2
    have hc : (I l).card = 1 := by have := (hne l).card_pos; omega
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨ha l, fun y hy => Finset.card_le_one.mp hc.le y hy _ (ha l)⟩
  obtain ⟨p, q, hpq, hpq'⟩ := Finset.card_eq_two.mp hk2
  rcases lt_or_gt_of_ne hpq with h | h
  · refine ⟨fun l => (hne l).choose, k, p, q, h, ha, by simp [hpq'], by simp [hpq'],
      Subtype.ext (funext fun l => ?_)⟩
    show I l = Function.update (fun l => ({(hne l).choose} : Finset (ι l))) k {p, q} l
    by_cases hl : l = k
    · subst hl; rw [Function.update_self, hpq']
    · rw [Function.update_of_ne hl]; exact hl1 l hl
  · refine ⟨fun l => (hne l).choose, k, q, p, h, ha, by simp [hpq'], by simp [hpq'],
      Subtype.ext (funext fun l => ?_)⟩
    show I l = Function.update (fun l => ({(hne l).choose} : Finset (ι l))) k {q, p} l
    by_cases hl : l = k
    · subst hl; rw [Function.update_self, hpq', Finset.pair_comm]
    · rw [Function.update_of_ne hl]; exact hl1 l hl
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechConstVanish
