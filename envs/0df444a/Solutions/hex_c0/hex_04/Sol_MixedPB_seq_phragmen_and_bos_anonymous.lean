-- Prove2me | solution 1 for MixedPB.seq_phragmen_and_bos_anonymous
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:58:52.609846+00:00
-- url     : https://prove2.me/submissions/f8335b95-bf26-489d-bc8c-4ed010469dbd

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
import Definitions.hex_67.hex_e2.Def_MixedPB_BOS

set_option autoImplicit false

open MixedPB

namespace PhragBOSAnon

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

section
variable (I I' : Instance n P) (τ : Fin n ≃ Fin n)
  (happ : ∀ i, I'.approvals i = I.approvals (τ i)) (hcost : I'.cost = I.cost)
include happ hcost

lemma mem_supp (p : P) (i : Fin n) : i ∈ supporters I' p ↔ τ i ∈ supporters I p := by
  unfold supporters; simp [happ]

lemma sum_supp (p : P) (g : Fin n → ℝ) :
    ∑ i ∈ supporters I' p, g (τ i) = ∑ j ∈ supporters I p, g j := by
  unfold supporters
  rw [Finset.sum_filter, Finset.sum_filter]
  simp only [happ]
  exact Equiv.sum_comp τ (fun j => if p ∈ I.approvals j then g j else 0)

lemma supp_empty (p : P) : supporters I' p = ∅ ↔ supporters I p = ∅ := by
  constructor
  · intro h; rw [Finset.eq_empty_iff_forall_notMem] at h ⊢
    intro j hj; exact h (τ.symm j) ((mem_supp I I' τ happ hcost p _).2 (by simpa using hj))
  · intro h; rw [Finset.eq_empty_iff_forall_notMem] at h ⊢
    intro i hi; exact h (τ i) ((mem_supp I I' τ happ hcost p i).1 hi)

lemma cs (S : Finset P) : costSet I' S = costSet I S := by
  unfold costSet; rw [hcost]

lemma aff (B : ℝ) (S : Finset P) (p : P) : AffordableAt I' B S p ↔ AffordableAt I B S p := by
  unfold AffordableAt; rw [cs I I' τ happ hcost, hcost]

lemma exh (B : ℝ) (S : Finset P) : ExhaustiveAt I' B S ↔ ExhaustiveAt I B S := by
  unfold ExhaustiveAt; rw [cs I I' τ happ hcost, hcost]

lemma earned (ℓ : Fin n → ℝ) (p : P) (t : ℝ) :
    phragmenEarned I' (fun i => ℓ (τ i)) p t = phragmenEarned I ℓ p t := by
  unfold phragmenEarned
  exact sum_supp I I' τ happ hcost p (fun j => max 0 (t - ℓ j))

lemma update (ℓ : Fin n → ℝ) (p : P) (t : ℝ) :
    phragmenUpdate I' (fun i => ℓ (τ i)) p t = fun i => phragmenUpdate I ℓ p t (τ i) := by
  unfold phragmenUpdate
  funext i
  simp only [mem_supp I I' τ happ hcost]

lemma phrag_fwd (B : ℝ) (ℓ : Fin n → ℝ) (S : Finset P) (ℓf : Fin n → ℝ) (T : Finset P)
    (h : SeqPhragmenRun I B ℓ S ℓf T) :
    SeqPhragmenRun I' B (fun i => ℓ (τ i)) S (fun i => ℓf (τ i)) T := by
  induction h with
  | stop ℓ S hstop =>
      refine SeqPhragmenRun.stop _ S ?_
      rcases hstop with h | h
      · exact Or.inl ((exh I I' τ happ hcost B S).2 h)
      · right; intro q hq
        exact (supp_empty I I' τ happ hcost q).2 (h q ((aff I I' τ happ hcost B S q).1 hq))
  | step ℓ S ℓf T p t haff ht hmin _ ih =>
      refine SeqPhragmenRun.step _ S _ T p t ((aff I I' τ happ hcost B S p).2 haff) ?_ ?_ ?_
      · rw [earned I I' τ happ hcost, ht, hcost]
      · intro q hq u hu
        rw [earned I I' τ happ hcost, hcost]
        exact hmin q ((aff I I' τ happ hcost B S q).1 hq) u hu
      · rw [update I I' τ happ hcost]; exact ih

lemma bosaff (b : Fin n → ℝ) (p : P) (α ρ : ℝ) :
    BOSAffordable I' (fun i => b (τ i)) p α ρ ↔ BOSAffordable I b p α ρ := by
  unfold BOSAffordable
  rw [sum_supp I I' τ happ hcost p (fun j => min (b j) (α * ρ * I'.cost p)), hcost]

lemma bosupd (b : Fin n → ℝ) (p : P) (ρ : ℝ) :
    bosUpdate I' (fun i => b (τ i)) p ρ = fun i => bosUpdate I b p ρ (τ i) := by
  unfold bosUpdate
  funext i
  simp only [mem_supp I I' τ happ hcost, hcost]

lemma bos_fwd (B : ℝ) (b : Fin n → ℝ) (S : Finset P) (bf : Fin n → ℝ) (T : Finset P)
    (h : BOSRun I B b S bf T) :
    BOSRun I' B (fun i => b (τ i)) S (fun i => bf (τ i)) T := by
  induction h with
  | stop b S hstop =>
      refine BOSRun.stop _ S ?_
      rcases hstop with h | h
      · exact Or.inl ((exh I I' τ happ hcost B S).2 h)
      · right; intro q hq i hi
        exact h q ((aff I I' τ happ hcost B S q).1 hq) (τ i)
          ((mem_supp I I' τ happ hcost q i).1 hi)
  | step b S bf T p α ρ haff hbos hmin _ ih =>
      refine BOSRun.step _ S _ T p α ρ ((aff I I' τ happ hcost B S p).2 haff)
        ((bosaff I I' τ happ hcost b p α ρ).2 hbos) ?_ ?_
      · intro q α' ρ' hq hb
        exact hmin q α' ρ' ((aff I I' τ happ hcost B S q).1 hq)
          ((bosaff I I' τ happ hcost b q α' ρ').1 hb)
      · rw [bosupd I I' τ happ hcost]; exact ih

end

end PhragBOSAnon

open PhragBOSAnon in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (τ : Fin n ≃ Fin n)
    (happ : ∀ i, I'.approvals i = I.approvals (τ i)) (hcost : I'.cost = I.cost)
    (B : ℝ) (P₀ T : Finset P) :
    (∀ π : Fin n → ℝ, IsSeqPhragmenOutcome I' B (fun i => π (τ i)) P₀ T ↔
      IsSeqPhragmenOutcome I B π P₀ T) ∧
    (∀ b : Fin n → ℝ, IsBOSOutcome I' B (fun i => b (τ i)) P₀ T ↔ IsBOSOutcome I B b P₀ T) := by
  have happ' : ∀ i, I.approvals i = I'.approvals (τ.symm i) := by
    intro i; rw [happ, Equiv.apply_symm_apply]
  have hf : ∀ f : Fin n → ℝ, (fun i => (fun i => f (τ i)) (τ.symm i)) = f := by
    intro f; funext i; simp
  refine ⟨fun π => ⟨fun ⟨ℓf, h⟩ => ?_, fun ⟨ℓf, h⟩ =>
      ⟨_, phrag_fwd I I' τ happ hcost B π P₀ ℓf T h⟩⟩,
    fun b => ⟨fun ⟨bf, h⟩ => ?_, fun ⟨bf, h⟩ => ⟨_, bos_fwd I I' τ happ hcost B b P₀ bf T h⟩⟩⟩
  · have := phrag_fwd I' I τ.symm happ' hcost.symm B _ P₀ ℓf T h
    rw [hf] at this
    exact ⟨_, this⟩
  · have := bos_fwd I' I τ.symm happ' hcost.symm B _ P₀ bf T h
    rw [hf] at this
    exact ⟨_, this⟩
