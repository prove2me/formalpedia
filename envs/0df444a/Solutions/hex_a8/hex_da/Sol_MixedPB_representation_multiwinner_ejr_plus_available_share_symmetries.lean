-- Prove2me | solution 1 for MixedPB.representation_multiwinner_ejr_plus_available_share_symmetries
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:39:29.493494+00:00
-- url     : https://prove2.me/submissions/dc8fafb5-6064-4506-b5f6-5c1bdfb48770

import Definitions.hex_ba.hex_4c.Def_MixedPB_Representation
import Definitions.hex_b7.hex_c3.Def_MixedPB_Multiwinner
import Definitions.hex_e1.hex_b2.Def_MixedPB_AvailableShare

set_option autoImplicit false

open MixedPB

namespace RepSym

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

section anon
variable (I I' : Instance n P) (τ : Fin n ≃ Fin n)
  (happ : ∀ i, I'.approvals i = I.approvals (τ i))
include happ

lemma rv_anon (S : Finset P) :
    (representedVoters I' S).map τ.toEmbedding = representedVoters I S := by
  ext j
  obtain ⟨i, rfl⟩ := τ.surjective j
  simp [representedVoters, happ]

lemma rf_anon (S : Finset P) : representedFraction I' S = representedFraction I S := by
  unfold representedFraction
  rw [← rv_anon I I' τ happ, Finset.card_map]

lemma common (N' : Finset (Fin n)) :
    commonApproved I' N' = commonApproved I (N'.map τ.toEmbedding) := by
  ext p
  simp only [commonApproved, Finset.mem_filter, Finset.mem_univ, true_and, happ]
  constructor
  · intro h j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
    exact h i hi
  · intro h i hi
    exact h (τ i) (Finset.mem_map_of_mem _ hi)

lemma mw_anon (hcost : I'.cost = I.cost) (hbud : I'.budget = I.budget) (α : ℝ) (T : Finset P)
    (h : MultiwinnerEJRPlus I α T) : MultiwinnerEJRPlus I' α T := by
  intro N' hN' p hp
  rw [common I I' τ happ] at hp
  obtain ⟨j, hj, hle⟩ := h (N'.map τ.toEmbedding) (by simpa using hN') p hp
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
  refine ⟨i, hi, ?_⟩
  have hcs : costSatisfaction I' i T = costSatisfaction I (τ i) T := by
    unfold costSatisfaction costSet; rw [happ, hcost]
  rw [Finset.card_map] at hle
  rw [hbud, hcs]; exact hle

end anon

section neutral
variable (I I' : Instance n P) (σ : P ≃ P)
  (happ : ∀ i, I'.approvals i = (I.approvals i).map σ.toEmbedding)
include happ

lemma rv_neutral (S : Finset P) :
    representedVoters I' (S.map σ.toEmbedding) = representedVoters I S := by
  ext i
  simp only [representedVoters, Finset.mem_filter, Finset.mem_univ, true_and, happ,
    ← Finset.map_inter, Finset.map_nonempty]

lemma rf_neutral (S : Finset P) :
    representedFraction I' (S.map σ.toEmbedding) = representedFraction I S := by
  unfold representedFraction; rw [rv_neutral I I' σ happ]

lemma ncommon (N' : Finset (Fin n)) :
    commonApproved I' N' = (commonApproved I N').map σ.toEmbedding := by
  ext q
  obtain ⟨r, rfl⟩ := σ.surjective q
  simp [commonApproved, happ]

lemma mw_neutral (hcost : ∀ p, I'.cost (σ p) = I.cost p) (hbud : I'.budget = I.budget)
    (α : ℝ) (T : Finset P) (h : MultiwinnerEJRPlus I α T) :
    MultiwinnerEJRPlus I' α (T.map σ.toEmbedding) := by
  intro N' hN' q hq
  rw [ncommon I I' σ happ, ← Finset.map_sdiff] at hq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 hq
  obtain ⟨i, hi, hle⟩ := h N' hN' p hp
  refine ⟨i, hi, ?_⟩
  have hcs : costSatisfaction I' i (T.map σ.toEmbedding) = costSatisfaction I i T := by
    unfold costSatisfaction costSet
    rw [happ, ← Finset.map_inter, Finset.sum_map]
    exact Finset.sum_congr rfl fun p _ => hcost p
  rw [hbud, hcs]; exact hle

end neutral

end RepSym

open RepSym in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] :
    (∀ (I I' : Instance n P) (τ : Fin n ≃ Fin n),
      (∀ i, I'.approvals i = I.approvals (τ i)) →
      (∀ S, representedFraction I' S = representedFraction I S) ∧
      (I'.cost = I.cost → I'.budget = I.budget → ∀ (α : ℝ) (T : Finset P),
        MultiwinnerEJRPlus I α T → MultiwinnerEJRPlus I' α T)) ∧
    (∀ (I I' : Instance n P) (σ : P ≃ P),
      (∀ i, I'.approvals i = (I.approvals i).map σ.toEmbedding) →
      (∀ S, representedFraction I' (S.map σ.toEmbedding) = representedFraction I S) ∧
      ((∀ p, I'.cost (σ p) = I.cost p) → I'.budget = I.budget →
        (∀ (B α : ℝ) (pre : Finset P),
          AvailableShare I' B (pre.map σ.toEmbedding) α ↔ AvailableShare I B pre α) ∧
        ∀ (α : ℝ) (T : Finset P),
          MultiwinnerEJRPlus I α T → MultiwinnerEJRPlus I' α (T.map σ.toEmbedding))) ∧
    (∀ (I I' : Instance n P) (s : ℝ), 0 < s → I'.approvals = I.approvals →
      (∀ p, I'.cost p = s * I.cost p) → I'.budget = s * I.budget →
      (∀ S, representedFraction I' S = representedFraction I S) ∧
      ∀ (B α : ℝ) (pre : Finset P), AvailableShare I' (s * B) pre α ↔ AvailableShare I B pre α) := by
  refine ⟨fun I I' τ happ => ⟨rf_anon I I' τ happ, fun hcost hbud => mw_anon I I' τ happ hcost hbud⟩,
    fun I I' σ happ => ⟨rf_neutral I I' σ happ, fun hcost hbud => ⟨fun B α pre => ?_,
      mw_neutral I I' σ happ hcost hbud⟩⟩,
    fun I I' s hs happ hcost hbud => ⟨fun S => ?_, fun B α pre => ?_⟩⟩
  · have hc : costSet I' (pre.map σ.toEmbedding) = costSet I pre := by
      unfold costSet; rw [Finset.sum_map]; exact Finset.sum_congr rfl fun p _ => hcost p
    unfold AvailableShare; rw [hc, hbud]
  · unfold representedFraction representedVoters; rw [happ]
  · have hc : costSet I' pre = s * costSet I pre := by
      unfold costSet; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => hcost p
    unfold AvailableShare
    rw [hc, hbud, ← mul_sub, mul_div_mul_left _ _ hs.ne']
