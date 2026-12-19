-- Prove2me | solution 1 for MixedPB.value_based_payments_neutral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:15:00.619777+00:00
-- url     : https://prove2.me/submissions/7027536c-6fd1-43f3-839a-c60b0bf923a7

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

open MixedPB

namespace PreNeutral

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

section
variable (I I' : Instance n P) (σ : P ≃ P)
  (happ : ∀ i, I'.approvals i = (I.approvals i).map σ.toEmbedding)
  (hcost : ∀ p, I'.cost (σ p) = I.cost p) (μ μ' : P → ℝ) (hμ : ∀ p, μ' (σ p) = μ p)
include happ hcost hμ

omit hcost hμ in
lemma supp (p : P) : supporters I' (σ p) = supporters I p := by
  unfold supporters; simp [happ]

lemma pv (p : P) : projectValue I' μ' (σ p) = projectValue I μ p := by
  unfold projectValue; rw [supp I I' σ happ, hcost, hμ]

lemma upper (P₀ : Finset P) (p : P) :
    upperContour I' μ' (P₀.map σ.toEmbedding) (σ p) =
      (upperContour I μ P₀ p).map σ.toEmbedding := by
  ext q
  obtain ⟨r, rfl⟩ := σ.surjective q
  simp [upperContour, pv I I' σ happ hcost μ μ' hμ]

omit hμ in
lemma cs (S : Finset P) : costSet I' (S.map σ.toEmbedding) = costSet I S := by
  unfold costSet; rw [Finset.sum_map]; exact Finset.sum_congr rfl fun p _ => hcost p

lemma elig (B : ℝ) (P₀ : Finset P) (p : P) :
    ThresholdEligible I' μ' B (P₀.map σ.toEmbedding) (σ p) ↔ ThresholdEligible I μ B P₀ p := by
  unfold ThresholdEligible
  rw [upper I I' σ happ hcost μ μ' hμ, cs I I' σ happ hcost, hcost]
  simp

lemma thr (B : ℝ) (P₀ : Finset P) (v : ℝ) :
    IsThresholdValue I' μ' B (P₀.map σ.toEmbedding) v ↔ IsThresholdValue I μ B P₀ v := by
  have hex : (∃ q, ThresholdEligible I' μ' B (P₀.map σ.toEmbedding) q) ↔
      ∃ p, ThresholdEligible I μ B P₀ p := by
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨r, rfl⟩ := σ.surjective q
      exact ⟨r, (elig I I' σ happ hcost μ μ' hμ B P₀ r).1 hq⟩
    · rintro ⟨p, hp⟩
      exact ⟨σ p, (elig I I' σ happ hcost μ μ' hμ B P₀ p).2 hp⟩
  have hex2 : (∃ q, ThresholdEligible I' μ' B (P₀.map σ.toEmbedding) q ∧
        projectValue I' μ' q = v) ↔
      ∃ p, ThresholdEligible I μ B P₀ p ∧ projectValue I μ p = v := by
    constructor
    · rintro ⟨q, hq, hv⟩
      obtain ⟨r, rfl⟩ := σ.surjective q
      exact ⟨r, (elig I I' σ happ hcost μ μ' hμ B P₀ r).1 hq,
        by rw [← pv I I' σ happ hcost μ μ' hμ]; exact hv⟩
    · rintro ⟨p, hp, hv⟩
      exact ⟨σ p, (elig I I' σ happ hcost μ μ' hμ B P₀ p).2 hp,
        by rw [pv I I' σ happ hcost μ μ' hμ]; exact hv⟩
  have hall : (∀ q, ThresholdEligible I' μ' B (P₀.map σ.toEmbedding) q →
        projectValue I' μ' q ≤ v) ↔
      ∀ p, ThresholdEligible I μ B P₀ p → projectValue I μ p ≤ v := by
    constructor
    · intro h p hp
      have := h (σ p) ((elig I I' σ happ hcost μ μ' hμ B P₀ p).2 hp)
      rwa [pv I I' σ happ hcost μ μ' hμ] at this
    · intro h q hq
      obtain ⟨r, rfl⟩ := σ.surjective q
      rw [pv I I' σ happ hcost μ μ' hμ]
      exact h r ((elig I I' σ happ hcost μ μ' hμ B P₀ r).1 hq)
  unfold IsThresholdValue
  rw [hex, hex2, hall]

lemma pay (P₀ : Finset P) (v : ℝ) (i : Fin n) :
    valueBasedPayment I' μ' (P₀.map σ.toEmbedding) v i = valueBasedPayment I μ P₀ v i := by
  unfold valueBasedPayment
  rw [happ, ← Finset.map_inter, Finset.sum_map]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Equiv.coe_toEmbedding]
  rw [hμ, pv I I' σ happ hcost μ μ' hμ]

end

end PreNeutral

open PreNeutral in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (σ : P ≃ P)
    (happ : ∀ i, I'.approvals i = (I.approvals i).map σ.toEmbedding)
    (hcost : ∀ p, I'.cost (σ p) = I.cost p) (μ μ' : P → ℝ) (hμ : ∀ p, μ' (σ p) = μ p)
    (B_MES : ℝ) (P₀ : Finset P) :
    (∀ p, projectValue I' μ' (σ p) = projectValue I μ p) ∧
    (∀ v, IsThresholdValue I' μ' B_MES (P₀.map σ.toEmbedding) v ↔
      IsThresholdValue I μ B_MES P₀ v) ∧
    (∀ v i, valueBasedPayment I' μ' (P₀.map σ.toEmbedding) v i = valueBasedPayment I μ P₀ v i) ∧
    (∀ (π : Fin n → ℝ) (v : ℝ), IsValueBasedPayment I' μ' B_MES (P₀.map σ.toEmbedding) π v ↔
      IsValueBasedPayment I μ B_MES P₀ π v) := by
  refine ⟨pv I I' σ happ hcost μ μ' hμ, thr I I' σ happ hcost μ μ' hμ B_MES P₀,
    pay I I' σ happ hcost μ μ' hμ P₀, fun π v => ?_⟩
  have hpos : PositiveSatisfaction I' μ' ↔ PositiveSatisfaction I μ := by
    unfold PositiveSatisfaction
    constructor
    · intro h p; rw [← hμ]; exact h (σ p)
    · intro h q; obtain ⟨r, rfl⟩ := σ.surjective q; rw [hμ]; exact h r
  have hfun : valueBasedPayment I' μ' (P₀.map σ.toEmbedding) v = valueBasedPayment I μ P₀ v :=
    funext (pay I I' σ happ hcost μ μ' hμ P₀ v)
  unfold IsValueBasedPayment
  rw [hpos, thr I I' σ happ hcost μ μ' hμ B_MES P₀, hfun]
