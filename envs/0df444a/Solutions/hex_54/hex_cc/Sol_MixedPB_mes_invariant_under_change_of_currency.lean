-- Prove2me | solution 1 for MixedPB.mes_invariant_under_change_of_currency
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:44:14.778956+00:00
-- url     : https://prove2.me/submissions/4d5ec9a4-f1a5-4a81-874f-19423e34520d

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

open MixedPB

namespace MESCurrency

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

def sc (s : ℝ) (x : MESState n P) : MESState n P := ⟨x.chosen, fun i => s * x.remaining i⟩

lemma sc_sc (s t : ℝ) (x : MESState n P) : sc t (sc s x) = sc (t * s) x := by
  unfold sc; simp [mul_assoc]

lemma sc_one (x : MESState n P) : sc 1 x = x := by
  unfold sc; simp

section
variable (I I' : Instance n P) (s : ℝ) (hs : 0 < s) (happ : I'.approvals = I.approvals)
  (hcost : ∀ p, I'.cost p = s * I.cost p) (μ : P → ℝ)
include hs happ hcost

lemma supp (p : P) : supporters I' p = supporters I p := by
  unfold supporters; rw [happ]

lemma funds (x : MESState n P) (p : P) :
    SupporterFunds I' (sc s x) p = s * SupporterFunds I x p := by
  unfold SupporterFunds sc
  rw [supp I I' s hs happ hcost, Finset.mul_sum]

lemma purch (x : MESState n P) (p : P) :
    MESPurchasable I' (sc s x) p ↔ MESPurchasable I x p := by
  unfold MESPurchasable
  rw [funds I I' s hs happ hcost, hcost, mul_le_mul_iff_of_pos_left hs]
  rfl

lemma rate (x : MESState n P) (p : P) (ρ : ℝ) :
    MESRate I' (fun q => s * μ q) (sc s x) p ρ ↔ MESRate I μ x p ρ := by
  unfold MESRate sc
  have h : ∀ i, min (s * x.remaining i) (ρ * (s * μ p)) = s * min (x.remaining i) (ρ * μ p) := by
    intro i
    rw [show ρ * (s * μ p) = s * (ρ * μ p) by ring, mul_min_of_nonneg _ _ hs.le]
  simp only [h, supp I I' s hs happ hcost, ← Finset.mul_sum, hcost,
    mul_right_inj' hs.ne']

lemma least (x : MESState n P) (p : P) (ρ : ℝ) :
    IsLeastMESRate I' (fun q => s * μ q) (sc s x) p ρ ↔ IsLeastMESRate I μ x p ρ := by
  unfold IsLeastMESRate
  simp only [rate I I' s hs happ hcost μ]

lemma selects (x : MESState n P) (p : P) (ρ : ℝ) :
    MESSelects I' (fun q => s * μ q) (sc s x) p ρ ↔ MESSelects I μ x p ρ := by
  unfold MESSelects
  simp only [purch I I' s hs happ hcost, least I I' s hs happ hcost μ]

lemma next (x : MESState n P) (p : P) (ρ : ℝ) :
    mesNext I' (fun q => s * μ q) (sc s x) p ρ = sc s (mesNext I μ x p ρ) := by
  unfold mesNext sc
  simp only [supp I I' s hs happ hcost, MESState.mk.injEq, true_and]
  funext i
  split_ifs
  · rw [show ρ * (s * μ p) = s * (ρ * μ p) by ring, ← mul_min_of_nonneg _ _ hs.le, mul_sub]
  · rfl

lemma terminal (x : MESState n P) : MESTerminal I' (sc s x) ↔ MESTerminal I x := by
  unfold MESTerminal
  simp only [funds I I' s hs happ hcost, hcost, mul_lt_mul_iff_of_pos_left hs]
  rfl

lemma run_fwd (x y : MESState n P) (h : MESRun I μ x y) :
    MESRun I' (fun q => s * μ q) (sc s x) (sc s y) := by
  induction h with
  | refl x => exact MESRun.refl _
  | step x t u p ρ hsel ht _ ih =>
      exact MESRun.step _ _ _ p ρ ((selects I I' s hs happ hcost μ x p ρ).2 hsel)
        (by rw [ht, next I I' s hs happ hcost μ]) ih

end

end MESCurrency

open MESCurrency in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (s : ℝ) (hs : 0 < s) (happ : I'.approvals = I.approvals)
    (hcost : ∀ p, I'.cost p = s * I.cost p) (P₀ : Finset P) (b : Fin n → ℝ) (T : Finset P) :
    (∀ μ : P → ℝ, IsMESOutcome I' (fun q => s * μ q) P₀ (fun i => s * b i) T ↔
      IsMESOutcome I μ P₀ b T) ∧
    (IsCostMESOutcome I' P₀ (fun i => s * b i) T ↔ IsCostMESOutcome I P₀ b T) := by
  have hs' : 0 < s⁻¹ := inv_pos.2 hs
  have hcost' : ∀ p, I.cost p = s⁻¹ * I'.cost p := by
    intro p; rw [hcost]; field_simp
  have hinv : s⁻¹ * s = 1 := inv_mul_cancel₀ hs.ne'
  have key : ∀ μ : P → ℝ, IsMESOutcome I' (fun q => s * μ q) P₀ (fun i => s * b i) T ↔
      IsMESOutcome I μ P₀ b T := by
    intro μ
    unfold IsMESOutcome
    constructor
    · rintro ⟨x, hx, hT, hc⟩
      have h1 := run_fwd I' I s⁻¹ hs' happ.symm hcost' (fun q => s * μ q) _ _ hx
      have hμ : (fun q => s⁻¹ * (fun q => s * μ q) q) = μ := by
        funext q; simp only; rw [← mul_assoc, hinv, one_mul]
      have h0 : sc s⁻¹ (⟨P₀, fun i => s * b i⟩ : MESState n P) = ⟨P₀, b⟩ := by
        unfold sc; simp only [MESState.mk.injEq, true_and]; funext i
        rw [← mul_assoc, hinv, one_mul]
      rw [hμ, h0] at h1
      refine ⟨sc s⁻¹ x, h1, ?_, hc⟩
      exact (terminal I' I s⁻¹ hs' happ.symm hcost' x).2 hT
    · rintro ⟨x, hx, hT, hc⟩
      refine ⟨sc s x, run_fwd I I' s hs happ hcost μ _ _ hx, ?_, hc⟩
      exact (terminal I I' s hs happ hcost x).2 hT
  refine ⟨key, ?_⟩
  unfold IsCostMESOutcome
  have : I'.cost = fun q => s * I.cost q := funext hcost
  rw [this]
  exact key I.cost
