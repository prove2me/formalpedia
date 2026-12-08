-- Prove2me | solution 1 for FactoredSpaceModels.soundness_events
-- status  : ACCEPTED   (prove)
-- author  : @holgerdell
-- created : 2026-12-08T15:19:06.934095+00:00
-- url     : https://prove2.me/submissions/65d37396-3c0d-49ab-9da6-0646d4785ddf

import Theorems.hex_ff.hex_c9.Thm_FactoredSpaceModels_history_isLeast
import Definitions.hex_ef.hex_d0.Def_FactoredSpaceModels_Probability

open Classical Finset BigOperators FactoredSpaceModels

variable {I : Type*} [Fintype I] [DecidableEq I] {Ω : FactoredSpace I}

private theorem history_generates {α : Type*} (X : Ω → α) (C : Set Ω) :
    Generates (ℋ X C) X C := (history_isLeast X C).1

omit [Fintype I] in
private theorem merge_mem (J : Finset I) (a b : Ω) {i : I} (hi : i ∈ J) :
    merge J a b i = a i := by simp [merge, hi]

omit [Fintype I] in
private theorem merge_eq_of_agree {J : Finset I} {a b : Ω}
    (h : ∀ i ∈ J, a i = b i) : merge J a b = b := by
  funext i
  by_cases hi : i ∈ J <;> simp [merge, hi, h]

private theorem outerMeasure_eq_sum_filter {α : Type*} [Fintype α] (P : PMF α) (S : Set α) :
    P.toOuterMeasure S = ∑ x ∈ Finset.univ.filter (· ∈ S), P x := by
  simp [PMF.toOuterMeasure_apply_fintype, Finset.sum_filter, Set.indicator_apply]

private noncomputable def GeneratesEvent (J : Finset I) (A C : Set Ω) : Prop :=
  Generates J (fun ω => (decide (ω ∈ A) : Bool)) C

omit [Fintype I] in
private theorem generates_event_iff (J : Finset I) (A C : Set Ω)
    (hJ : Disintegrates J C) :
    GeneratesEvent J A C ↔
    ∀ ω₁ ω₂, ω₁ ∈ C → ω₂ ∈ C → (merge J ω₁ ω₂ ∈ A ↔ ω₁ ∈ A) := by
  unfold GeneratesEvent Generates OnlyDependsOn
  constructor
  · intro ⟨_, hOnly⟩ ω₁ ω₂ h₁ h₂
    have hAgree : ∀ i ∈ J, (merge J ω₁ ω₂) i = ω₁ i := fun i hi => merge_mem J ω₁ ω₂ hi
    have := hOnly (merge J ω₁ ω₂) ω₁ (hJ ω₁ ω₂ h₁ h₂) h₁ hAgree
    rwa [decide_eq_decide] at this
  · intro h
    refine ⟨hJ, fun ω₁ ω₂ h₁ h₂ hAgree => ?_⟩
    have hmerge_eq : merge J ω₁ ω₂ = ω₂ := merge_eq_of_agree hAgree
    have hiff := h ω₁ ω₂ h₁ h₂
    rw [hmerge_eq] at hiff
    rw [decide_eq_decide]; exact hiff.symm
-- Key: merge J ω₁ ω₂ = merge (univ\J) ω₂ ω₁

private lemma merge_compl_eq (J : Finset I) (ω₁ ω₂ : Ω) :
    merge J ω₁ ω₂ = merge (Finset.univ \ J) ω₂ ω₁ := by
  ext i
  by_cases hi : i ∈ J
  · simp [merge, hi, Finset.mem_sdiff, Finset.mem_univ]
  · simp [merge, hi, Finset.mem_sdiff, Finset.mem_univ]

-- Key: P(merge J ω₁ ω₂) · P(merge (univ\J) ω₁ ω₂) = P(ω₁) · P(ω₂) when P factorizes

private lemma factorizes_merge_prod {Pᵢ : ∀ i : I, PMF (Ω.Factor i)} (J : Finset I)
    (ω₁ ω₂ : Ω) :
    (∏ i, Pᵢ i (merge J ω₁ ω₂ i)) * (∏ i, Pᵢ i (merge (Finset.univ \ J) ω₁ ω₂ i)) =
    (∏ i, Pᵢ i (ω₁ i)) * (∏ i, Pᵢ i (ω₂ i)) := by
  have : (∏ i, Pᵢ i (merge J ω₁ ω₂ i)) * (∏ i, Pᵢ i (merge (Finset.univ \ J) ω₁ ω₂ i)) =
      ∏ i, (Pᵢ i (merge J ω₁ ω₂ i) * Pᵢ i (merge (Finset.univ \ J) ω₁ ω₂ i)) :=
    (Finset.prod_mul_distrib).symm
  rw [this]
  have : (∏ i, Pᵢ i (ω₁ i)) * (∏ i, Pᵢ i (ω₂ i)) =
      ∏ i, (Pᵢ i (ω₁ i) * Pᵢ i (ω₂ i)) :=
    (Finset.prod_mul_distrib).symm
  rw [this]
  apply Finset.prod_congr rfl; intro i _
  by_cases hi : i ∈ J
  · simp [merge, hi, Finset.mem_sdiff, Finset.mem_univ]
  · simp [merge, hi, Finset.mem_sdiff, Finset.mem_univ, mul_comm]

variable [∀ i, Fintype (Ω.Factor i)]

theorem solution (A B C : Set Ω)
    (h : ℋₑ A C ∩ ℋₑ B C = ∅) :
    ∀ P : PMF Ω, Factorizes P → CondIndepEvents P A B C := by
  intro P hP
  classical
  let Pᵢ := marginal P
  have hPᵢ : ∀ ω : Ω, P ω = ∏ i, Pᵢ i (ω i) := hP
  set J := ℋₑ A C
  have hJdis := (history_generates (fun ω => (decide (ω ∈ A) : Bool)) C).1
  -- ℋₑ B C ⊆ univ \ J
  have hB_sub : ℋₑ B C ⊆ Finset.univ \ J := fun i hi => by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hiA
    have : i ∈ (∅ : Finset I) := h ▸ Finset.mem_inter.mpr ⟨hiA, hi⟩
    simp at this
  -- univ\J disintegrates C: merge (univ\J) ω₁ ω₂ = merge J ω₂ ω₁ ∈ C
  have hJcdis : Disintegrates (Finset.univ \ J) C := fun ω₁ ω₂ h₁ h₂ => by
    rw [merge_compl_eq J ω₂ ω₁ |>.symm]; exact hJdis ω₂ ω₁ h₂ h₁
  -- fiber property of A
  have hA_fib : ∀ ω₁ ω₂ : Ω, ω₁ ∈ C → ω₂ ∈ C → (merge J ω₁ ω₂ ∈ A ↔ ω₁ ∈ A) :=
    (generates_event_iff J A C hJdis).mp (history_generates _ C)
  -- fiber property of B: since ℋₑ B C ⊆ univ\J, univ\J generates B given C
  have hB_fib : ∀ ω₁ ω₂ : Ω, ω₁ ∈ C → ω₂ ∈ C →
      (merge (Finset.univ \ J) ω₁ ω₂ ∈ B ↔ ω₁ ∈ B) := by
    apply (generates_event_iff _ B C hJcdis).mp
    exact ⟨hJcdis, fun ω₁ ω₂ h₁ h₂ hagree =>
      (history_generates (fun ω => (decide (ω ∈ B) : Bool)) C).2 ω₁ ω₂ h₁ h₂
        (fun i hi => hagree i (hB_sub hi))⟩
  simp only [CondIndepEvents, outerMeasure_eq_sum_filter]
  simp_rw [hPᵢ]
  -- Expand products into double sums, then apply bijection
  -- (∑ A∩C, P) * (∑ B∩C, P) = ∑_{(A∩C)×(B∩C)}, P⊗P = ∑_{(A∩B∩C)×C}, P⊗P = (∑ A∩B∩C, P) * (∑ C, P)
  have expand_prod : ∀ (s t : Finset Ω) (f g : Ω → ENNReal),
      (∑ ω ∈ s, f ω) * (∑ ω ∈ t, g ω) = ∑ p ∈ s ×ˢ t, f p.1 * g p.2 := by
    intro s t f g
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← Finset.sum_product']
  rw [expand_prod, expand_prod]
  -- Now apply bijection (ω₁, ω₂) ↦ (merge J ω₁ ω₂, merge (univ\J) ω₁ ω₂)
  -- Inverse: (ω₃, ω₄) ↦ (merge J ω₃ ω₄, merge J ω₄ ω₃)
  apply Finset.sum_nbij' (fun p => (merge J p.1 p.2, merge (Finset.univ \ J) p.1 p.2))
                          (fun p => (merge J p.1 p.2, merge J p.2 p.1))
  · -- Forward map lands in (A∩B∩C) × C
    intro ⟨ω₁, ω₂⟩ hmem
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
               Set.mem_inter_iff] at hmem ⊢
    obtain ⟨⟨hω₁A, hω₁C⟩, ⟨hω₂B, hω₂C⟩⟩ := hmem
    exact ⟨⟨⟨(hA_fib ω₁ ω₂ hω₁C hω₂C).mpr hω₁A,
              merge_compl_eq J ω₁ ω₂ ▸ (hB_fib ω₂ ω₁ hω₂C hω₁C).mpr hω₂B⟩,
             hJdis ω₁ ω₂ hω₁C hω₂C⟩,
           hJcdis ω₁ ω₂ hω₁C hω₂C⟩
  · -- Inverse map lands in (A∩C) × (B∩C)
    intro ⟨ω₃, ω₄⟩ hmem
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
               Set.mem_inter_iff] at hmem ⊢
    obtain ⟨⟨⟨hω₃A, hω₃B⟩, hω₃C⟩, hω₄C⟩ := hmem
    exact ⟨⟨(hA_fib ω₃ ω₄ hω₃C hω₄C).mpr hω₃A, hJdis ω₃ ω₄ hω₃C hω₄C⟩,
           ⟨merge_compl_eq J ω₄ ω₃ ▸ (hB_fib ω₃ ω₄ hω₃C hω₄C).mpr hω₃B,
            hJdis ω₄ ω₃ hω₄C hω₃C⟩⟩
  · -- left_inv: forward ∘ inverse = id
    intro ⟨ω₃, ω₄⟩ _
    simp only [Prod.mk.injEq]
    constructor <;> { ext i; by_cases hi : i ∈ J <;> simp [merge, hi, Finset.mem_sdiff, Finset.mem_univ] }
  · -- right_inv: inverse ∘ forward = id
    intro ⟨ω₁, ω₂⟩ _
    simp only [Prod.mk.injEq]
    constructor <;> { ext i; by_cases hi : i ∈ J <;> simp [merge, hi, Finset.mem_sdiff, Finset.mem_univ] }
  · -- Summand preserved: ∏ f (merge J ω₁ ω₂) · ∏ f (merge (univ\J) ω₁ ω₂) = ∏ f ω₁ · ∏ f ω₂
    intro ⟨ω₁, ω₂⟩ _
    exact (factorizes_merge_prod J ω₁ ω₂).symm

-- ---------------------------------------------------------------------------
-- § Cohistory (Definition C.11)
