-- Prove2me | solution 1 for IntersubjGPT.proposition_S_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:36:13.19587+00:00
-- url     : https://prove2.me/submissions/6400812a-a0b0-4b94-a263-0ff67df975ab

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem
import Definitions.hex_23.hex_57.Def_IntersubjGPT_EVM

open IntersubjGPT

section EVMlemmas

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}

/-- Finite sums of affine functions are affine. -/
private lemma s11_isAffineOn_sum {ι : Type*} (F : Finset ι) (f : ι → S → ℝ)
    (h : ∀ i ∈ F, IsAffineOn S (f i)) : IsAffineOn S (∑ i ∈ F, f i) := by
  intro s t r θ h0 h1 hr
  simp only [Finset.sum_apply]
  rw [Finset.sum_congr rfl (fun i hi => h i hi s t r θ h0 h1 hr), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]

variable {X : Type*} [MeasurableSpace X]

private lemma s11_evm_empty {D : Set X → S → ℝ} (hD : IsEVM (effects S) 1 (gptEval S) D) : D ∅ = 0 := by
  funext s
  have h := hD.2.2.2 (fun _ => ∅) (fun _ => MeasurableSet.empty)
    (fun i j _ => by simp [Function.onFun]) s
  simp only [gptEval, Set.iUnion_empty] at h
  have hs : Summable (fun _ : ℕ => D ∅ s) := h.summable
  rw [summable_const_iff] at hs
  simpa using hs

private lemma s11_evm_union {D : Set X → S → ℝ} (hD : IsEVM (effects S) 1 (gptEval S) D) {P Q : Set X}
    (hP : MeasurableSet P) (hQ : MeasurableSet Q) (hPQ : Disjoint P Q) :
    D (P ∪ Q) = D P + D Q := by
  classical
  funext s
  let U : ℕ → Set X := fun n => if n = 0 then P else if n = 1 then Q else ∅
  have hU : ∀ n, MeasurableSet (U n) := by
    intro n; simp only [U]; split_ifs
    · exact hP
    · exact hQ
    · exact MeasurableSet.empty
  have hdisj : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    simp only [Function.onFun, U]
    split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> subst_vars <;>
      first | exact absurd rfl hij | exact hPQ | exact hPQ.symm | simp
  have hunion : (⋃ n, U n) = P ∪ Q := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_union, U]
    constructor
    · rintro ⟨n, hn⟩
      split_ifs at hn with h1 h2
      · exact Or.inl hn
      · exact Or.inr hn
      · exact absurd hn (Set.notMem_empty x)
    · rintro (h | h)
      · exact ⟨0, by simp [h]⟩
      · exact ⟨1, by simp [h]⟩
  have h1 := hD.2.2.2 U hU hdisj s
  rw [hunion] at h1
  have h2 : HasSum (fun n => gptEval S s (D (U n))) (∑ n ∈ ({0, 1} : Finset ℕ), gptEval S s (D (U n))) := by
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    have hn0 : n ≠ 0 := fun h => hn (by simp [h])
    have hn1 : n ≠ 1 := fun h => hn (by simp [h])
    simp only [gptEval, U, hn0, hn1, if_false, s11_evm_empty hD, Pi.zero_apply]
  have := h1.unique h2
  simp only [gptEval] at this
  rw [this, Finset.sum_pair (by norm_num)]
  simp [U]

end EVMlemmas

open Classical in
/-- The pushforward of an EVM along a measurable map is an EVM. -/
private lemma s11_push_evm {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E)
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (B : Set X → S → ℝ)
    (hB : B ∈ EVMs (effects S) 1 (gptEval S) X) (f : X → Y) (hf : Measurable f) :
    (fun W : Set Y => if MeasurableSet W then B (f ⁻¹' W) else 0) ∈
      EVMs (effects S) 1 (gptEval S) Y := by
  classical
  obtain ⟨hB1, _, hB3, hB4⟩ := hB
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro W hW
    simp only [if_pos hW]
    exact hB1 _ (hf hW)
  · intro W hW
    simp only [if_neg hW]
  · simp only [MeasurableSet.univ, if_true, Set.preimage_univ]
    exact hB3
  · intro U hU hdisj s
    have hsum := hB4 (fun n => f ⁻¹' U n) (fun n => hf (hU n))
      (fun i j hij => Disjoint.preimage f (hdisj hij)) s
    have e1 : (fun n => gptEval S s (if MeasurableSet (U n) then B (f ⁻¹' U n) else 0)) =
        fun n => gptEval S s (B (f ⁻¹' U n)) := by
      funext n; rw [if_pos (hU n)]
    rw [e1]
    beta_reduce
    rw [if_pos (MeasurableSet.iUnion hU), Set.preimage_iUnion]
    exact hsum



/-- Monotonicity of an EVM on measurable sets. -/
private lemma s11_evm_mono {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    {X : Type*} [MeasurableSpace X] {D : Set X → S → ℝ}
    (hD : IsEVM (effects S) 1 (gptEval S) D) {P Q : Set X} (hP : MeasurableSet P)
    (hQ : MeasurableSet Q) (hPQ : P ⊆ Q) : D P ≤ D Q := by
  have e : Q = P ∪ (Q \ P) := (Set.union_diff_cancel hPQ).symm
  rw [e, s11_evm_union hD hP (hQ.diff hP) Set.disjoint_sdiff_right]
  exact le_add_of_nonneg_right (hD.1 _ (hQ.diff hP)).2.1

open Classical in
/-- Splicing two EVMs on `X × X` along a measurable set `V₀` in the second factor. -/
private lemma s11_splice_evm {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    {X : Type*} [MeasurableSpace X] (D Δ : Set (X × X) → S → ℝ)
    (hD : IsEVM (effects S) 1 (gptEval S) D) (hΔ : IsEVM (effects S) 1 (gptEval S) Δ)
    (V₀ : Set X) (hV₀ : MeasurableSet V₀)
    (h1 : D (Set.univ ×ˢ V₀) + Δ (Set.univ ×ˢ V₀ᶜ) = 1) :
    (fun U : Set X => if MeasurableSet U then D (U ×ˢ V₀) + Δ (U ×ˢ V₀ᶜ) else 0) ∈
      EVMs (effects S) 1 (gptEval S) X := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U hU
    simp only [if_pos hU]
    have hD1 := hD.1 _ (hU.prod hV₀)
    have hΔ1 := hΔ.1 _ (hU.prod hV₀.compl)
    refine ⟨?_, ?_, ?_⟩
    · intro s t r θ h0 h1 hr
      simp only [Pi.add_apply]
      rw [hD1.1 s t r θ h0 h1 hr, hΔ1.1 s t r θ h0 h1 hr]
      ring
    · exact add_nonneg hD1.2.1 hΔ1.2.1
    · rw [← h1]
      exact add_le_add
        (s11_evm_mono hD (hU.prod hV₀) (MeasurableSet.univ.prod hV₀)
          (Set.prod_mono (Set.subset_univ _) le_rfl))
        (s11_evm_mono hΔ (hU.prod hV₀.compl) (MeasurableSet.univ.prod hV₀.compl)
          (Set.prod_mono (Set.subset_univ _) le_rfl))
  · intro U hU
    simp only [if_neg hU]
  · simp only [MeasurableSet.univ, if_true]
    exact h1
  · intro U hU hdisj s
    have hA := hD.2.2.2 (fun n => U n ×ˢ V₀) (fun n => (hU n).prod hV₀)
      (fun i j hij => Set.disjoint_prod.mpr (Or.inl (hdisj hij))) s
    have hB := hΔ.2.2.2 (fun n => U n ×ˢ V₀ᶜ) (fun n => (hU n).prod hV₀.compl)
      (fun i j hij => Set.disjoint_prod.mpr (Or.inl (hdisj hij))) s
    rw [← Set.iUnion_prod_const] at hA hB
    simp only [gptEval] at hA hB ⊢
    rw [if_pos (MeasurableSet.iUnion hU)]
    have e : (fun n => (if MeasurableSet (U n) then D (U n ×ˢ V₀) + Δ (U n ×ˢ V₀ᶜ) else 0) s) =
        fun n => D (U n ×ˢ V₀) s + Δ (U n ×ˢ V₀ᶜ) s := by
      funext n; rw [if_pos (hU n)]; rfl
    rw [e]
    exact hA.add hB

theorem solution {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (Sys : GPTSystem E)
    {X : Type*} [MeasurableSpace X] (A : Set X → Sys.S → ℝ)
    (hA : A ∈ Set.extremePoints ℝ (EVMs (effects Sys.S) 1 (gptEval Sys.S) X)) :
    IsIntersubjectiveEVM (effects Sys.S) 1 (gptEval Sys.S) A := by
  classical
  have hAevm : A ∈ EVMs (effects Sys.S) 1 (gptEval Sys.S) X := hA.1
  intro D hD U₁ U₂ hU₁ hU₂
  obtain ⟨hDevm, hD1, hD2⟩ := hD
  -- the canonical self-joint measurement `Δ(W) = A({x | (x, x) ∈ W})`
  let dg : X → X × X := fun x => (x, x)
  have hdg : Measurable dg := measurable_id.prodMk measurable_id
  let Δ : Set (X × X) → Sys.S → ℝ := fun W => if MeasurableSet W then A (dg ⁻¹' W) else 0
  have hΔ : Δ ∈ EVMs (effects Sys.S) 1 (gptEval Sys.S) (X × X) :=
    s11_push_evm Sys.S A hAevm dg hdg
  have hΔW : ∀ W, MeasurableSet W → Δ W = A (dg ⁻¹' W) := fun W hW => if_pos hW
  have hΔ1 : ∀ U, MeasurableSet U → Δ (U ×ˢ Set.univ) = A U := by
    intro U hU
    rw [hΔW _ (hU.prod MeasurableSet.univ)]
    congr 1; ext x; simp [dg]
  have hΔ2 : ∀ V, MeasurableSet V → Δ (Set.univ ×ˢ V) = A V := by
    intro V hV
    rw [hΔW _ (MeasurableSet.univ.prod hV)]
    congr 1; ext x; simp [dg]
  -- split along `V₀ = U₂ᶜ`
  set V₀ := U₂ᶜ with hV₀def
  have hV₀ : MeasurableSet V₀ := hU₂.compl
  have hsum : ∀ (F : Set (X × X) → Sys.S → ℝ), IsEVM (effects Sys.S) 1 (gptEval Sys.S) F →
      ∀ U, MeasurableSet U → F (U ×ˢ V₀) + F (U ×ˢ V₀ᶜ) = F (U ×ˢ Set.univ) := by
    intro F hF U hU
    rw [← s11_evm_union hF (hU.prod hV₀) (hU.prod hV₀.compl)
      (Set.disjoint_prod.mpr (Or.inr disjoint_compl_right)), ← Set.prod_union,
      Set.union_compl_self]
  have hcol : ∀ (F : Set (X × X) → Sys.S → ℝ), IsEVM (effects Sys.S) 1 (gptEval Sys.S) F →
      ∀ V, MeasurableSet V → F (Set.univ ×ˢ V) = A V → F (Set.univ ×ˢ Vᶜ) = A Vᶜ →
        F (Set.univ ×ˢ V) + F (Set.univ ×ˢ Vᶜ) = 1 := by
    intro F _ V hV h1 h2
    rw [h1, h2, ← s11_evm_union hAevm hV hV.compl disjoint_compl_right, Set.union_compl_self]
    exact hAevm.2.2.1
  let A₁ : Set X → Sys.S → ℝ := fun U =>
    if MeasurableSet U then D (U ×ˢ V₀) + Δ (U ×ˢ V₀ᶜ) else 0
  let A₂ : Set X → Sys.S → ℝ := fun U =>
    if MeasurableSet U then Δ (U ×ˢ V₀) + D (U ×ˢ V₀ᶜ) else 0
  have hA₁ : A₁ ∈ EVMs (effects Sys.S) 1 (gptEval Sys.S) X := by
    refine s11_splice_evm D Δ hDevm hΔ V₀ hV₀ ?_
    rw [hD2 V₀ hV₀, hΔ2 V₀ᶜ hV₀.compl, ← s11_evm_union hAevm hV₀ hV₀.compl disjoint_compl_right,
      Set.union_compl_self]
    exact hAevm.2.2.1
  have hA₂ : A₂ ∈ EVMs (effects Sys.S) 1 (gptEval Sys.S) X := by
    refine s11_splice_evm Δ D hΔ hDevm V₀ hV₀ ?_
    rw [hΔ2 V₀ hV₀, hD2 V₀ᶜ hV₀.compl, ← s11_evm_union hAevm hV₀ hV₀.compl disjoint_compl_right,
      Set.union_compl_self]
    exact hAevm.2.2.1
  have hseg : A ∈ openSegment ℝ A₁ A₂ := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext U
    by_cases hU : MeasurableSet U
    · simp only [Pi.add_apply, Pi.smul_apply, A₁, A₂, if_pos hU]
      have e1 := hsum D hDevm U hU
      have e2 := hsum Δ hΔ U hU
      rw [hD1 U hU] at e1
      rw [hΔ1 U hU] at e2
      rw [← smul_add,
        show D (U ×ˢ V₀) + Δ (U ×ˢ V₀ᶜ) + (Δ (U ×ˢ V₀) + D (U ×ˢ V₀ᶜ)) =
          (D (U ×ˢ V₀) + D (U ×ˢ V₀ᶜ)) + (Δ (U ×ˢ V₀) + Δ (U ×ˢ V₀ᶜ)) by abel, e1, e2]
      rw [← two_smul ℝ (A U), smul_smul]
      norm_num
    · simp only [Pi.add_apply, Pi.smul_apply, A₁, A₂, if_neg hU, smul_zero, add_zero]
      exact (hAevm.2.1 U hU).symm
  have hEq : A₁ = A := hA.2 hA₁ hA₂ hseg
  have h := congrFun hEq U₁
  simp only [A₁, if_pos hU₁] at h
  have e1 := hsum D hDevm U₁ hU₁
  rw [hD1 U₁ hU₁, ← h] at e1
  have key : D (U₁ ×ˢ V₀ᶜ) = Δ (U₁ ×ˢ V₀ᶜ) := add_left_cancel e1
  rw [hV₀def, compl_compl] at key
  have hpre : dg ⁻¹' (U₁ ×ˢ U₂) = U₁ ∩ U₂ := by ext x; simp [dg]
  rw [key, hΔW _ (hU₁.prod hU₂), hpre]
