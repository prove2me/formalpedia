-- Prove2me | solution 1 for MixedPB.mes_neutral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:09:33.344043+00:00
-- url     : https://prove2.me/submissions/f689788d-495b-4606-a634-ead2360027aa

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

open MixedPB

namespace MESNeutral

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

def tr (σ : P ≃ P) (x : MESState n P) : MESState n P := ⟨x.chosen.map σ.toEmbedding, x.remaining⟩

lemma mem_map (σ : P ≃ P) (S : Finset P) (p : P) : σ p ∈ S.map σ.toEmbedding ↔ p ∈ S := by
  simp

section
variable (I I' : Instance n P) (σ : P ≃ P)
  (happ : ∀ i, I'.approvals i = (I.approvals i).map σ.toEmbedding)
  (hcost : ∀ p, I'.cost (σ p) = I.cost p) (μ μ' : P → ℝ) (hμ : ∀ p, μ' (σ p) = μ p)
include happ hcost hμ

lemma supp (p : P) : supporters I' (σ p) = supporters I p := by
  unfold supporters; simp [happ]

lemma funds (x : MESState n P) (p : P) :
    SupporterFunds I' (tr σ x) (σ p) = SupporterFunds I x p := by
  unfold SupporterFunds tr; rw [supp I I' σ happ hcost μ μ' hμ]

lemma purch (x : MESState n P) (p : P) :
    MESPurchasable I' (tr σ x) (σ p) ↔ MESPurchasable I x p := by
  unfold MESPurchasable
  rw [funds I I' σ happ hcost μ μ' hμ, hcost]
  unfold tr; simp only [mem_map σ]

lemma rate (x : MESState n P) (p : P) (ρ : ℝ) :
    MESRate I' μ' (tr σ x) (σ p) ρ ↔ MESRate I μ x p ρ := by
  unfold MESRate tr
  simp only [supp I I' σ happ hcost μ μ' hμ, hμ, hcost]

lemma least (x : MESState n P) (p : P) (ρ : ℝ) :
    IsLeastMESRate I' μ' (tr σ x) (σ p) ρ ↔ IsLeastMESRate I μ x p ρ := by
  unfold IsLeastMESRate
  simp only [rate I I' σ happ hcost μ μ' hμ]

lemma selects (x : MESState n P) (p : P) (ρ : ℝ) :
    MESSelects I μ x p ρ → MESSelects I' μ' (tr σ x) (σ p) ρ := by
  rintro ⟨h0, h1, h2⟩
  refine ⟨(purch I I' σ happ hcost μ μ' hμ x p).2 h0, (least I I' σ happ hcost μ μ' hμ x p ρ).2 h1,
    fun q τ hq hτ => ?_⟩
  have e : q = σ (σ.symm q) := by simp
  rw [e] at hq hτ
  exact h2 _ τ ((purch I I' σ happ hcost μ μ' hμ x _).1 hq)
    ((least I I' σ happ hcost μ μ' hμ x _ τ).1 hτ)

lemma next (x : MESState n P) (p : P) (ρ : ℝ) :
    mesNext I' μ' (tr σ x) (σ p) ρ = tr σ (mesNext I μ x p ρ) := by
  unfold mesNext tr
  simp only [supp I I' σ happ hcost μ μ' hμ, hμ, MESState.mk.injEq, Finset.map_insert,
    Equiv.coe_toEmbedding, and_true]

lemma terminal (x : MESState n P) : MESTerminal I x → MESTerminal I' (tr σ x) := by
  intro h q hq
  have e : q = σ (σ.symm q) := by simp
  rw [e] at hq ⊢
  rw [funds I I' σ happ hcost μ μ' hμ, hcost]
  refine h _ ?_
  unfold tr at hq; rwa [mem_map σ] at hq

lemma run_fwd (x y : MESState n P) (h : MESRun I μ x y) : MESRun I' μ' (tr σ x) (tr σ y) := by
  induction h with
  | refl x => exact MESRun.refl _
  | step x t u p ρ hsel ht _ ih =>
      exact MESRun.step _ _ _ (σ p) ρ (selects I I' σ happ hcost μ μ' hμ x p ρ hsel)
        (by rw [ht, next I I' σ happ hcost μ μ' hμ]) ih

end

end MESNeutral

open MESNeutral in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (σ : P ≃ P)
    (happ : ∀ i, I'.approvals i = (I.approvals i).map σ.toEmbedding)
    (hcost : ∀ p, I'.cost (σ p) = I.cost p) (μ μ' : P → ℝ) (hμ : ∀ p, μ' (σ p) = μ p)
    (P₀ : Finset P) (b : Fin n → ℝ) (T : Finset P) (h : IsMESOutcome I μ P₀ b T) :
    IsMESOutcome I' μ' (P₀.map σ.toEmbedding) b (T.map σ.toEmbedding) := by
  obtain ⟨x, hx, hT, hc⟩ := h
  refine ⟨tr σ x, run_fwd I I' σ happ hcost μ μ' hμ _ _ hx,
    terminal I I' σ happ hcost μ μ' hμ x hT, ?_⟩
  unfold tr; rw [hc]
