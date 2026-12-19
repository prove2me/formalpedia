-- Prove2me | solution 1 for MixedPB.efficiency_ejr_variants_and_original_phragmen_anonymous
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:21:19.121294+00:00
-- url     : https://prove2.me/submissions/7a9df1db-cd08-4790-8870-c6752e10e62e

import Definitions.hex_70.hex_76.Def_MixedPB_Efficiency
import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_5e.hex_0a.Def_MixedPB_SeqPhragmenOriginal

set_option autoImplicit false

open MixedPB

namespace AxAnon

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

section
variable (I I' : Instance n P) (τ : Fin n ≃ Fin n)
  (happ : ∀ i, I'.approvals i = I.approvals (τ i)) (hcost : I'.cost = I.cost)
include happ hcost

omit hcost in
lemma mem_supp (p : P) (i : Fin n) : i ∈ supporters I' p ↔ τ i ∈ supporters I p := by
  unfold supporters; simp [happ]

omit hcost in
lemma sum_supp (p : P) (g : Fin n → ℝ) :
    ∑ i ∈ supporters I' p, g (τ i) = ∑ j ∈ supporters I p, g j := by
  unfold supporters
  rw [Finset.sum_filter, Finset.sum_filter]
  simp only [happ]
  exact Equiv.sum_comp τ (fun j => if p ∈ I.approvals j then g j else 0)

omit hcost in
lemma supp_empty (p : P) : supporters I' p = ∅ ↔ supporters I p = ∅ := by
  constructor
  · intro h; rw [Finset.eq_empty_iff_forall_notMem] at h ⊢
    intro j hj; exact h (τ.symm j) ((mem_supp I I' τ happ p _).2 (by simpa using hj))
  · intro h; rw [Finset.eq_empty_iff_forall_notMem] at h ⊢
    intro i hi; exact h (τ i) ((mem_supp I I' τ happ p i).1 hi)

omit happ in
lemma cs (S : Finset P) : costSet I' S = costSet I S := by
  unfold costSet; rw [hcost]

lemma csat (i : Fin n) (S : Finset P) :
    costSatisfaction I' i S = costSatisfaction I (τ i) S := by
  unfold costSatisfaction; rw [happ, cs I I' hcost]

lemma welf (S : Finset P) : welfare I' S = welfare I S := by
  unfold welfare
  simp only [csat I I' τ happ hcost]
  exact Equiv.sum_comp τ (fun j => costSatisfaction I j S)

omit hcost in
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

lemma coh (hbud : I'.budget = I.budget) (α : ℝ) (N' : Finset (Fin n)) (T : Finset P) :
    IsCohesive I' α N' T ↔ IsCohesive I α (N'.map τ.toEmbedding) T := by
  unfold IsCohesive
  rw [common I I' τ happ, cs I I' hcost, hbud, Finset.card_map, Finset.map_nonempty]

lemma eff (B : ℝ) (T : Finset P) : EfficientUpToOne I' B T ↔ EfficientUpToOne I B T := by
  unfold EfficientUpToOne FeasibleAt
  simp only [cs I I' hcost, welf I I' τ happ hcost]

lemma ejrk_plus_fwd (hbud : I'.budget = I.budget) (α : ℝ) (k : ℕ) (T : Finset P)
    (h : EJRPlusK I α k T) : EJRPlusK I' α k T := by
  intro N' hN' Q hQ hk
  rw [common I I' τ happ] at hQ
  obtain ⟨j, hj, hlt⟩ := h (N'.map τ.toEmbedding) (by simpa using hN') Q hQ hk
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
  refine ⟨i, hi, ?_⟩
  rw [Finset.card_map] at hlt
  rw [hbud, csat I I' τ happ hcost, cs I I' hcost]; exact hlt

lemma ejr_fwd (hbud : I'.budget = I.budget) (α : ℝ) (Ps : Finset P) (h : EJR I α Ps) :
    EJR I' α Ps := by
  intro N' T hc
  rw [coh I I' τ happ hcost hbud] at hc
  rcases h _ T hc with h1 | ⟨j, hj, hle⟩
  · exact Or.inl h1
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
    exact Or.inr ⟨i, hi, by rw [cs I I' hcost, csat I I' τ happ hcost]; exact hle⟩

lemma ejr1_fwd (hbud : I'.budget = I.budget) (α : ℝ) (Ps : Finset P) (h : EJR1 I α Ps) :
    EJR1 I' α Ps := by
  intro N' T hc
  rw [coh I I' τ happ hcost hbud] at hc
  rcases h _ T hc with h1 | ⟨j, hj, p, hp, hlt⟩
  · exact Or.inl h1
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
    refine Or.inr ⟨i, hi, p, by rw [happ]; exact hp, ?_⟩
    rw [cs I I' hcost, csat I I' τ happ hcost, hcost]; exact hlt

lemma ejrk_fwd (hbud : I'.budget = I.budget) (α : ℝ) (k : ℕ) (Ps : Finset P)
    (h : EJRk I α k Ps) : EJRk I' α k Ps := by
  intro N' T hc
  rw [coh I I' τ happ hcost hbud] at hc
  rcases h _ T hc with h1 | ⟨j, hj, Q, hQ, hk, hlt⟩
  · exact Or.inl h1
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
    refine Or.inr ⟨i, hi, Q, by rw [happ]; exact hQ, hk, ?_⟩
    rw [cs I I' hcost, cs I I' hcost, csat I I' τ happ hcost]; exact hlt

lemma aff (B : ℝ) (S : Finset P) (p : P) : AffordableAt I' B S p ↔ AffordableAt I B S p := by
  unfold AffordableAt; rw [cs I I' hcost, hcost]

lemma exh (B : ℝ) (S : Finset P) : ExhaustiveAt I' B S ↔ ExhaustiveAt I B S := by
  unfold ExhaustiveAt; rw [cs I I' hcost, hcost]

omit hcost in
lemma earned (ℓ : Fin n → ℝ) (p : P) (t : ℝ) :
    phragmenEarnedOrig I' (fun i => ℓ (τ i)) p t = phragmenEarnedOrig I ℓ p t := by
  unfold phragmenEarnedOrig
  exact sum_supp I I' τ happ p (fun j => t - ℓ j)

omit hcost in
lemma update (ℓ : Fin n → ℝ) (p : P) (t : ℝ) :
    phragmenUpdateOrig I' (fun i => ℓ (τ i)) p t = fun i => phragmenUpdateOrig I ℓ p t (τ i) := by
  unfold phragmenUpdateOrig
  funext i
  simp only [mem_supp I I' τ happ]

lemma orig_fwd (B : ℝ) (ℓ : Fin n → ℝ) (S : Finset P) (ℓf : Fin n → ℝ) (T : Finset P)
    (h : SeqPhragmenOrigRun I B ℓ S ℓf T) :
    SeqPhragmenOrigRun I' B (fun i => ℓ (τ i)) S (fun i => ℓf (τ i)) T := by
  induction h with
  | stop ℓ S hstop =>
      refine SeqPhragmenOrigRun.stop _ S ?_
      rcases hstop with h | h
      · exact Or.inl ((exh I I' τ happ hcost B S).2 h)
      · right; intro q hq
        exact (supp_empty I I' τ happ q).2 (h q ((aff I I' τ happ hcost B S q).1 hq))
  | step ℓ S ℓf T p t haff ht hmin _ ih =>
      refine SeqPhragmenOrigRun.step _ S _ T p t ((aff I I' τ happ hcost B S p).2 haff)
        ?_ ?_ ?_
      · rw [earned I I' τ happ, ht, hcost]
      · intro q hq u hu
        rw [earned I I' τ happ, hcost]
        exact hmin q ((aff I I' τ happ hcost B S q).1 hq) u hu
      · rw [update I I' τ happ]; exact ih

end

end AxAnon

open AxAnon in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (τ : Fin n ≃ Fin n)
    (happ : ∀ i, I'.approvals i = I.approvals (τ i)) (hcost : I'.cost = I.cost)
    (T : Finset P) :
    (∀ B : ℝ, EfficientUpToOne I' B T ↔ EfficientUpToOne I B T) ∧
    (∀ (B : ℝ) (ℓ ℓf : Fin n → ℝ) (P₀ : Finset P), SeqPhragmenOrigRun I B ℓ P₀ ℓf T →
      SeqPhragmenOrigRun I' B (fun i => ℓ (τ i)) P₀ (fun i => ℓf (τ i)) T) ∧
    (I'.budget = I.budget → ∀ (α : ℝ) (k : ℕ),
      (EJRPlusK I α k T → EJRPlusK I' α k T) ∧
      (EJR I α T → EJR I' α T) ∧
      (EJR1 I α T → EJR1 I' α T) ∧
      (EJRk I α k T → EJRk I' α k T)) :=
  ⟨fun B => eff I I' τ happ hcost B T,
    fun B ℓ ℓf P₀ h => orig_fwd I I' τ happ hcost B ℓ P₀ ℓf T h,
    fun hbud α k => ⟨ejrk_plus_fwd I I' τ happ hcost hbud α k T,
      ejr_fwd I I' τ happ hcost hbud α T, ejr1_fwd I I' τ happ hcost hbud α T,
      ejrk_fwd I I' τ happ hcost hbud α k T⟩⟩
