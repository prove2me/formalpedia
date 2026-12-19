-- Prove2me | solution 1 for MixedPB.preallocation_and_ejr_plus_anonymous
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:56:07.3668+00:00
-- url     : https://prove2.me/submissions/f806bbf8-3c7a-4186-ae16-05c18814620b

import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus

set_option autoImplicit false

open MixedPB

namespace PreAnon

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma bp (I : Instance n P) (τ : Fin n ≃ Fin n) (α : ℝ) (b : Fin n → ℝ) :
    BudgetProfile I α (fun i => b (τ i)) ↔ BudgetProfile I α b := by
  unfold BudgetProfile
  rw [Equiv.sum_comp τ b]
  constructor
  · rintro ⟨h0, h1⟩; exact ⟨fun j => by simpa using h0 (τ.symm j), h1⟩
  · rintro ⟨h0, h1⟩; exact ⟨fun i => h0 (τ i), h1⟩

lemma me (τ : Fin n ≃ Fin n) (π b : Fin n → ℝ) (L : ℝ) :
    IsMinimumEndowment (fun i => π (τ i)) (fun i => b (τ i)) L ↔ IsMinimumEndowment π b L := by
  unfold IsMinimumEndowment
  constructor
  · rintro ⟨h0, i, hi⟩
    exact ⟨fun j => by simpa using h0 (τ.symm j), τ i, hi⟩
  · rintro ⟨h0, j, hj⟩
    exact ⟨fun i => h0 (τ i), τ.symm j, by simpa using hj⟩

lemma reb_fwd (I : Instance n P) (τ : Fin n ≃ Fin n) (α : ℝ) (π b : Fin n → ℝ)
    (h : IsRebalanced I α π b) :
    IsRebalanced I α (fun i => π (τ i)) (fun i => b (τ i)) := by
  obtain ⟨hb, L, hL, hmax⟩ := h
  refine ⟨(bp I τ α b).2 hb, L, (me τ π b L).2 hL, fun b' L' hb' hL' => ?_⟩
  have e : (fun i => (fun j => b' (τ.symm j)) (τ i)) = b' := by funext i; simp
  apply hmax (fun j => b' (τ.symm j)) L'
  · rw [← bp I τ α, e]; exact hb'
  · rw [← me τ π _ L', e]; exact hL'

section
variable (I I' : Instance n P) (τ : Fin n ≃ Fin n)
  (happ : ∀ i, I'.approvals i = I.approvals (τ i)) (hcost : I'.cost = I.cost)
include happ hcost

lemma supp_card (p : P) : (supporters I' p).card = (supporters I p).card := by
  unfold supporters
  simp only [happ]
  rw [Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp τ (fun j => if p ∈ I.approvals j then 1 else 0)

lemma pv (μ : P → ℝ) (p : P) : projectValue I' μ p = projectValue I μ p := by
  unfold projectValue; rw [supp_card I I' τ happ hcost, hcost]

lemma thr (μ : P → ℝ) (B : ℝ) (P₀ : Finset P) (v : ℝ) :
    IsThresholdValue I' μ B P₀ v ↔ IsThresholdValue I μ B P₀ v := by
  have hc : ∀ S, costSet I' S = costSet I S := fun S => by unfold costSet; rw [hcost]
  have hu : ∀ p, upperContour I' μ P₀ p = upperContour I μ P₀ p := fun p => by
    unfold upperContour; simp only [pv I I' τ happ hcost]
  have he : ∀ p, ThresholdEligible I' μ B P₀ p ↔ ThresholdEligible I μ B P₀ p := fun p => by
    unfold ThresholdEligible; rw [hu, hc, hcost]
  unfold IsThresholdValue
  simp only [he, pv I I' τ happ hcost]

lemma pay (μ : P → ℝ) (P₀ : Finset P) (v : ℝ) (i : Fin n) :
    valueBasedPayment I' μ P₀ v i = valueBasedPayment I μ P₀ v (τ i) := by
  unfold valueBasedPayment
  rw [happ]
  simp only [pv I I' τ happ hcost]

lemma ejr_fwd (hbud : I'.budget = I.budget) (α : ℝ) (T : Finset P) (h : EJRPlus I α T) :
    EJRPlus I' α T := by
  intro N' hN' p hp
  have hp' : p ∈ commonApproved I (N'.map τ.toEmbedding) \ T := by
    simp only [commonApproved, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_map, Equiv.coe_toEmbedding, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂] at hp ⊢
    exact ⟨fun i hi => by rw [← happ]; exact hp.1 i hi, hp.2⟩
  obtain ⟨j, hj, hlt⟩ := h (N'.map τ.toEmbedding) (by simpa using hN') p hp'
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
  refine ⟨i, hi, ?_⟩
  rw [Finset.card_map] at hlt
  have hcs : costSatisfaction I' i T = costSatisfaction I (τ i) T := by
    unfold costSatisfaction costSet; rw [happ, hcost]
  rw [hbud, hcs, hcost]
  exact hlt

end

end PreAnon

open PreAnon in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (τ : Fin n ≃ Fin n)
    (happ : ∀ i, I'.approvals i = I.approvals (τ i)) (hcost : I'.cost = I.cost)
    (hbud : I'.budget = I.budget) (μ : P → ℝ) (B_MES : ℝ) (P₀ T : Finset P) :
    (∀ (α : ℝ) (π b : Fin n → ℝ),
      IsRebalanced I α (fun i => π (τ i)) (fun i => b (τ i)) ↔ IsRebalanced I α π b) ∧
    (∀ v, IsThresholdValue I' μ B_MES P₀ v ↔ IsThresholdValue I μ B_MES P₀ v) ∧
    (∀ v i, valueBasedPayment I' μ P₀ v i = valueBasedPayment I μ P₀ v (τ i)) ∧
    (∀ α, EJRPlus I' α T ↔ EJRPlus I α T) := by
  have happ' : ∀ i, I.approvals i = I'.approvals (τ.symm i) := by
    intro i; rw [happ, Equiv.apply_symm_apply]
  refine ⟨fun α π b => ⟨fun h => ?_, reb_fwd I τ α π b⟩, thr I I' τ happ hcost μ B_MES P₀,
    pay I I' τ happ hcost μ P₀, fun α => ⟨ejr_fwd I' I τ.symm happ' hcost.symm hbud.symm α T,
      ejr_fwd I I' τ happ hcost hbud α T⟩⟩
  have := reb_fwd I τ.symm α _ _ h
  simpa using this
