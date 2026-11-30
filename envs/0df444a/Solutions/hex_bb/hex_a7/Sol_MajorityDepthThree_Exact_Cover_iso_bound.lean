-- Prove2me | solution 1 for MajorityDepthThree.Exact.Cover.iso_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:19:22.591502+00:00
-- url     : https://prove2.me/submissions/fcda03e1-8ecb-4438-ab8d-31b85b40cf3d

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction
import Theorems.hex_56.hex_56.Thm_MajorityDepthThree_Exact_Cover_residual_transversals
import Theorems.hex_2e.hex_39.Thm_MajorityDepthThree_Exact_Cover_restriction_cover_bound

set_option autoImplicit false

namespace MajorityDepthThree.Exact.ENGBIso

theorem engbi_q_pos : 0 < q := by
  unfold q p
  have : 0 < Real.sqrt (3 / 2) := Real.sqrt_pos.mpr (by norm_num)
  positivity

theorem engbi_q_le_one : q ≤ 1 := by
  unfold q p
  have h : (1 : ℝ) ≤ Real.sqrt (3 / 2) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  rw [div_le_one (by linarith)]
  exact h

theorem engbi_mem_trans {α : Type} [DecidableEq α] (V S : Finset α) (F : CNF α) :
    S ∈ transversals V F ↔ S ⊆ V ∧ ∀ c ∈ F, c.Holds S := by
  unfold transversals
  simp [Finset.mem_filter, Finset.mem_powerset]

theorem engbi_restrict_eq {α : Type} [DecidableEq α] {W : Finset α} (G : CNF α)
    (hm : Monotone G) (ρ : Restriction W) (hext : ρ.extra = ∅)
    (h : ∀ c ∈ G, Disjoint c.1 ρ.support) : restrictCNF G ρ = G := by
  classical
  unfold restrictCNF
  rw [hext, Finset.union_empty]
  ext c
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨d, ⟨hd, _, _⟩, rfl⟩
    have h1 : d.1 \ ρ.support = d.1 := Finset.sdiff_eq_self_of_disjoint (h d hd)
    have h2 : d.2 = ∅ := hm d hd
    rw [h1, h2, Finset.empty_sdiff]
    rw [← h2]
    exact hd
  · intro hc
    refine ⟨c, ⟨hc, ?_, ?_⟩, ?_⟩
    · exact Finset.disjoint_of_subset_right Finset.subset_union_left (h c hc)
    · rw [hm c hc]; exact Finset.disjoint_empty_left _
    · have h1 : c.1 \ ρ.support = c.1 := Finset.sdiff_eq_self_of_disjoint (h c hc)
      have h2 : c.2 = ∅ := hm c hc
      rw [h1, h2, Finset.empty_sdiff, ← h2]

theorem engbi_sdiff_mem {α : Type} [DecidableEq α] (W D S : Finset α) (G : CNF α)
    (hm : Monotone G) (hS : S ∈ transversals W G) (hD : ∀ c ∈ G, Disjoint c.1 D) :
    S \ D ∈ transversals (W \ D) G := by
  rw [engbi_mem_trans] at hS ⊢
  refine ⟨Finset.sdiff_subset_sdiff hS.1 (subset_refl _), ?_⟩
  intro c hc
  rcases hS.2 c hc with h | h
  · left
    obtain ⟨y, hy⟩ := h
    rw [Finset.mem_inter] at hy
    refine ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hy.1, ?_⟩, hy.2⟩⟩
    exact Finset.disjoint_left.mp (hD c hc) hy.2
  · rw [hm c hc] at h
    simp at h

theorem engbi_step {α : Type} [DecidableEq α] (W : Finset α) (G : CNF α)
    (hv : ValidCNF W G) (hm : Monotone G) (x : α) (hx : x ∈ W)
    (hiso : ∀ c ∈ G, x ∉ c.1) (w : ℝ)
    (hb : coverValue (transversals (W \ {x}) G) r q ≤ w * p ^ (W \ {x}).card) :
    coverValue (transversals W G) r q ≤ isoFactor * w * p ^ W.card := by
  classical
  let ρ0 : Restriction W :=
    { pos := ∅, neg := {x}, pos_sub := Finset.empty_subset _,
      neg_sub := Finset.singleton_subset_iff.mpr hx,
      disjoint := Finset.disjoint_empty_left _, extra := ∅,
      extra_valid := by intro c hc; simp at hc }
  let ρ1 : Restriction W :=
    { pos := {x}, neg := ∅, pos_sub := Finset.singleton_subset_iff.mpr hx,
      neg_sub := Finset.empty_subset _,
      disjoint := Finset.disjoint_empty_right _, extra := ∅,
      extra_valid := by intro c hc; simp at hc }
  have hs0 : ρ0.support = {x} := by simp [Restriction.support, ρ0]
  have hs1 : ρ1.support = {x} := by simp [Restriction.support, ρ1]
  have hdisj : ∀ c ∈ G, Disjoint c.1 ({x} : Finset α) := by
    intro c hc
    exact Finset.disjoint_singleton_right.mpr (hiso c hc)
  have hr0 : restrictCNF G ρ0 = G :=
    engbi_restrict_eq G hm ρ0 rfl (by rw [hs0]; exact hdisj)
  have hr1 : restrictCNF G ρ1 = G :=
    engbi_restrict_eq G hm ρ1 rfl (by rw [hs1]; exact hdisj)
  have hcompat0 : ∀ S ∈ transversals W G, Compatible (transversals W G) ρ0 S := by
    intro S hS
    refine ⟨Finset.empty_subset _, ?_⟩
    rw [Cover.residual_transversals W G hv ρ0, hr0, hs0]
    exact engbi_sdiff_mem W {x} S G hm hS hdisj
  have hcompat1 : ∀ S ∈ transversals W G, x ∈ S → Compatible (transversals W G) ρ1 S := by
    intro S hS hxS
    refine ⟨Finset.singleton_subset_iff.mpr hxS, ?_⟩
    rw [Cover.residual_transversals W G hv ρ1, hr1, hs1]
    exact engbi_sdiff_mem W {x} S G hm hS hdisj
  have hq := engbi_q_pos
  have hq1 := engbi_q_le_one
  have key := Cover.restriction_cover_bound W G hv ![ρ0, ρ1] ![1, 1 - q] ![w, w]
    (by intro i; fin_cases i <;> simp <;> linarith)
    (by
      intro S hS
      by_cases hxS : x ∈ S
      · have hfilt : Finset.univ.filter
            (fun i => Compatible (transversals W G) (![ρ0, ρ1] i) S) = Finset.univ := by
          apply Finset.filter_true_of_mem
          intro i _
          fin_cases i
          · exact hcompat0 S hS
          · exact hcompat1 S hS hxS
        rw [hfilt, Fin.sum_univ_two]
        have h0 : (S ∩ ρ0.neg).card = 1 := by
          simp [ρ0, Finset.inter_singleton_of_mem hxS]
        have h1 : (S ∩ ρ1.neg).card = 0 := by simp [ρ1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [h0, h1]
        simp
      · have hmem : (0 : Fin 2) ∈ Finset.univ.filter
            (fun i => Compatible (transversals W G) (![ρ0, ρ1] i) S) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hcompat0 S hS
        have hnn : ∀ i ∈ Finset.univ.filter
            (fun i => Compatible (transversals W G) (![ρ0, ρ1] i) S),
            0 ≤ (![(1 : ℝ), 1 - q] i) * q ^ (S ∩ (![ρ0, ρ1] i).neg).card := by
          intro i _
          fin_cases i <;> simp <;> positivity
        refine le_trans ?_ (Finset.single_le_sum hnn hmem)
        have h0 : (S ∩ ρ0.neg).card = 0 := by
          simp [ρ0, Finset.inter_singleton_of_notMem hxS]
        simp only [Matrix.cons_val_zero]
        rw [h0]
        simp)
    (by
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · show coverValue (transversals (W \ ρ0.support) (restrictCNF G ρ0)) r q ≤
          w * p ^ (W \ ρ0.support).card
        rw [hr0, hs0]; exact hb
      · show coverValue (transversals (W \ ρ1.support) (restrictCNF G ρ1)) r q ≤
          w * p ^ (W \ ρ1.support).card
        rw [hr1, hs1]; exact hb)
  refine key.trans (le_of_eq ?_)
  rw [Fin.sum_univ_two]
  show (1 * w * (1 / 2 : ℝ) ^ ρ0.pos.card * q ^ ρ0.neg.card +
      (1 - q) * w * (1 / 2 : ℝ) ^ ρ1.pos.card * q ^ ρ1.neg.card) * p ^ W.card = _
  have a0 : ρ0.pos.card = 0 := rfl
  have a1 : ρ0.neg.card = 1 := by simp [ρ0]
  have a2 : ρ1.pos.card = 1 := by simp [ρ1]
  have a3 : ρ1.neg.card = 0 := rfl
  simp only [a0, a1, a2, a3]
  unfold isoFactor
  ring

end MajorityDepthThree.Exact.ENGBIso

open MajorityDepthThree.Exact MajorityDepthThree.Exact.ENGBIso

theorem solution {α : Type} [DecidableEq α] (V I : Finset α) (G : CNF α)
    (hv : ValidCNF V G) (hm : Monotone G) (hI : I ⊆ V) (hiso : ∀ c ∈ G, Disjoint c.1 I)
    (ω : ℝ) (hω : 0 ≤ ω)
    (hb : coverValue (transversals (V \ I) G) r q ≤ ω * p ^ (V \ I).card) :
    coverValue (transversals V G) r q ≤ isoFactor ^ I.card * ω * p ^ V.card := by
  induction I using Finset.induction_on generalizing V with
  | empty => simpa using hb
  | @insert x I' hxI ih =>
    have hxV : x ∈ V := hI (Finset.mem_insert_self _ _)
    have hI' : I' ⊆ V \ {x} := by
      intro y hy
      refine Finset.mem_sdiff.mpr ⟨hI (Finset.mem_insert_of_mem hy), ?_⟩
      rw [Finset.mem_singleton]
      rintro rfl
      exact hxI hy
    have hv' : ValidCNF (V \ {x}) G := by
      intro c hc
      obtain ⟨h1, h2, h3⟩ := hv c hc
      refine ⟨?_, ?_, h3⟩
      · intro y hy
        refine Finset.mem_sdiff.mpr ⟨h1 hy, ?_⟩
        rw [Finset.mem_singleton]
        rintro rfl
        exact Finset.disjoint_left.mp (hiso c hc) hy (Finset.mem_insert_self _ _)
      · rw [hm c hc]; exact Finset.empty_subset _
    have hiso' : ∀ c ∈ G, Disjoint c.1 I' := by
      intro c hc
      exact Finset.disjoint_of_subset_right (Finset.subset_insert _ _) (hiso c hc)
    have hset : (V \ ({x} : Finset α)) \ I' = V \ (insert x I') := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]
      tauto
    have h1 := ih (V \ {x}) hv' hI' hiso' (by rw [hset]; exact hb)
    have hxiso : ∀ c ∈ G, x ∉ c.1 := by
      intro c hc hxc
      exact Finset.disjoint_left.mp (hiso c hc) hxc (Finset.mem_insert_self _ _)
    have h2 := engbi_step V G hv hm x hxV hxiso (isoFactor ^ I'.card * ω) h1
    rw [Finset.card_insert_of_notMem hxI, pow_succ]
    calc coverValue (transversals V G) r q ≤ isoFactor * (isoFactor ^ I'.card * ω) * p ^ V.card := h2
      _ = isoFactor ^ I'.card * isoFactor * ω * p ^ V.card := by ring
