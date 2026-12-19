-- Prove2me | solution 1 for MixedPB.proportionality_axioms_upward_closed
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:06:28.022492+00:00
-- url     : https://prove2.me/submissions/b049ce51-464a-4af8-b0ca-b1efbcaaf4f4

import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction

set_option autoImplicit false

namespace MixedPB.UpwardLemma
open MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma costSet_mono (I : Instance n P) {S T : Finset P} (h : S ⊆ T) :
    costSet I S ≤ costSet I T :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun p _ _ => (I.cost_pos p).le

lemma sat_mono (I : Instance n P) (i : Fin n) {S T : Finset P} (h : S ⊆ T) :
    costSatisfaction I i S ≤ costSatisfaction I i T :=
  costSet_mono I (Finset.inter_subset_inter h le_rfl)

/-- Adding projects of `Q ∩ A_i` outside `S` raises the satisfaction by their cost. -/
lemma sat_add (I : Instance n P) (i : Fin n) {S T R : Finset P} (hST : S ⊆ T)
    (hR : R ⊆ T ∩ I.approvals i) (hdisj : Disjoint R S) :
    costSatisfaction I i S + costSet I R ≤ costSatisfaction I i T := by
  unfold costSatisfaction
  have hd : Disjoint (S ∩ I.approvals i) R :=
    Finset.disjoint_of_subset_left Finset.inter_subset_left hdisj.symm
  have : costSet I (S ∩ I.approvals i) + costSet I R = costSet I (S ∩ I.approvals i ∪ R) := by
    unfold costSet; rw [Finset.sum_union hd]
  rw [this]
  exact costSet_mono I (Finset.union_subset (Finset.inter_subset_inter hST le_rfl) hR)

lemma subset_approvals (I : Instance n P) {α : ℝ} {N' : Finset (Fin n)} {T : Finset P}
    (h : IsCohesive I α N' T) {i : Fin n} (hi : i ∈ N') : T ⊆ I.approvals i := by
  intro p hp
  have := h.2.1 hp
  simp only [commonApproved, Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact this i hi

end MixedPB.UpwardLemma

open MixedPB MixedPB.UpwardLemma in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (Pstar Q : Finset P) (hPQ : Pstar ⊆ Q) :
    (EJRPlus I α Pstar → EJRPlus I α Q) ∧
    (∀ k : ℕ, EJRPlusK I α k Pstar → EJRPlusK I α k Q) ∧
    (∀ G : GeneralSatisfaction I, StrongEJRPlus I G α Pstar → StrongEJRPlus I G α Q) ∧
    (EJR I α Pstar → EJR I α Q) ∧
    (EJR1 I α Pstar → EJR1 I α Q) ∧
    (∀ k : ℕ, EJRk I α k Pstar → EJRk I α k Q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- EJR+ up to any project
    intro h N' hN p hp
    have hp' : p ∈ commonApproved I N' \ Pstar :=
      Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hp).1, fun h => (Finset.mem_sdiff.1 hp).2 (hPQ h)⟩
    obtain ⟨i, hi, hlt⟩ := h N' hN p hp'
    exact ⟨i, hi, hlt.trans_le (by linarith [sat_mono I i hPQ])⟩
  · -- EJR+ up to any k projects
    intro k h N' hN R hR hcard
    have hR' : R ⊆ commonApproved I N' \ Pstar := fun x hx =>
      Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 (hR hx)).1,
        fun h => (Finset.mem_sdiff.1 (hR hx)).2 (hPQ h)⟩
    obtain ⟨i, hi, hlt⟩ := h N' hN R hR' hcard
    exact ⟨i, hi, hlt.trans_le (by linarith [sat_mono I i hPQ])⟩
  · -- Strong EJR+ up to any project
    intro G h p hp N' hN
    obtain ⟨i, hi, hlt⟩ := h p (fun h => hp (hPQ h)) N' hN
    refine ⟨i, hi, hlt.trans_le ?_⟩
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.inter_subset_inter (Finset.insert_subset_insert p hPQ) le_rfl
    · intro q _ _
      unfold strongEJRTerm
      have := G.positive q; have := G.positive p
      have := I.cost_pos q; have := I.cost_pos p
      positivity
  · -- EJR
    intro h N' T hc
    rcases h N' T hc with hT | ⟨i, hi, hle⟩
    · exact Or.inl (hT.trans hPQ)
    · exact Or.inr ⟨i, hi, hle.trans (sat_mono I i hPQ)⟩
  · -- EJR up to one project
    intro h N' T hc
    rcases h N' T hc with hT | ⟨i, hi, p, hp, hlt⟩
    · exact Or.inl (hT.trans hPQ)
    · have hTA := subset_approvals I hc hi
      obtain ⟨hpA, hpP⟩ := Finset.mem_sdiff.1 hp
      by_cases hpQ : p ∈ Q
      · -- p was already added: satisfaction alone beats c(T)
        have hsat : costSatisfaction I i Pstar + I.cost p ≤ costSatisfaction I i Q := by
          have := sat_add I i hPQ (R := {p})
            (Finset.singleton_subset_iff.2 (Finset.mem_inter.2 ⟨hpQ, hpA⟩))
            (Finset.disjoint_singleton_left.2 hpP)
          simpa [costSet] using this
        by_cases hTQ : T ⊆ Q
        · exact Or.inl hTQ
        · obtain ⟨t, htT, htQ⟩ := Finset.not_subset.1 hTQ
          exact Or.inr ⟨i, hi, t, Finset.mem_sdiff.2 ⟨hTA htT, htQ⟩,
            by linarith [I.cost_pos t]⟩
      · exact Or.inr ⟨i, hi, p, Finset.mem_sdiff.2 ⟨hpA, hpQ⟩,
          hlt.trans_le (by linarith [sat_mono I i hPQ])⟩
  · -- EJR up to k projects
    intro k h N' T hc
    rcases h N' T hc with hcard | ⟨i, hi, R, hR, hRk, hlt⟩
    · left
      have : (T ∩ Pstar).card ≤ (T ∩ Q).card :=
        Finset.card_le_card (Finset.inter_subset_inter le_rfl hPQ)
      have : ((T ∩ Pstar).card : ℤ) ≤ (T ∩ Q).card := by exact_mod_cast this
      linarith
    · right
      refine ⟨i, hi, R \ Q, ?_, (Finset.card_le_card Finset.sdiff_subset).trans hRk, ?_⟩
      · intro x hx
        obtain ⟨hxR, hxQ⟩ := Finset.mem_sdiff.1 hx
        exact Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 (hR hxR)).1, hxQ⟩
      · have hsplit : costSet I (R \ Q) + costSet I (R ∩ Q) = costSet I R := by
          unfold costSet
          rw [← Finset.sum_union (Finset.disjoint_sdiff_inter R Q), Finset.sdiff_union_inter]
        have hsat : costSatisfaction I i Pstar + costSet I (R ∩ Q) ≤ costSatisfaction I i Q := by
          apply sat_add I i hPQ
          · intro x hx
            obtain ⟨hxR, hxQ⟩ := Finset.mem_inter.1 hx
            exact Finset.mem_inter.2 ⟨hxQ, (Finset.mem_sdiff.1 (hR hxR)).1⟩
          · rw [Finset.disjoint_left]
            intro x hx hxP
            exact (Finset.mem_sdiff.1 (hR (Finset.mem_inter.1 hx).1)).2 hxP
        linarith
