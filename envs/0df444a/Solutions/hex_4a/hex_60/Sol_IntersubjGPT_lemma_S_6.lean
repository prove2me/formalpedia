-- Prove2me | solution 1 for IntersubjGPT.lemma_S_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:29:45.41963+00:00
-- url     : https://prove2.me/submissions/be7aeb96-406d-4203-9479-d6ca2a63cd9c

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem
import Definitions.hex_23.hex_57.Def_IntersubjGPT_EVM

open IntersubjGPT

universe u

section EVMlemmas

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}

/-- Finite sums of affine functions are affine. -/
private lemma s6_isAffineOn_sum {ι : Type*} (F : Finset ι) (f : ι → S → ℝ)
    (h : ∀ i ∈ F, IsAffineOn S (f i)) : IsAffineOn S (∑ i ∈ F, f i) := by
  intro s t r θ h0 h1 hr
  simp only [Finset.sum_apply]
  rw [Finset.sum_congr rfl (fun i hi => h i hi s t r θ h0 h1 hr), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]

variable {X : Type*} [MeasurableSpace X]

private lemma s6_evm_empty {D : Set X → S → ℝ} (hD : IsEVM (effects S) 1 (gptEval S) D) : D ∅ = 0 := by
  funext s
  have h := hD.2.2.2 (fun _ => ∅) (fun _ => MeasurableSet.empty)
    (fun i j _ => by simp [Function.onFun]) s
  simp only [gptEval, Set.iUnion_empty] at h
  have hs : Summable (fun _ : ℕ => D ∅ s) := h.summable
  rw [summable_const_iff] at hs
  simpa using hs

private lemma s6_evm_union {D : Set X → S → ℝ} (hD : IsEVM (effects S) 1 (gptEval S) D) {P Q : Set X}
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
    simp only [gptEval, U, hn0, hn1, if_false, s6_evm_empty hD, Pi.zero_apply]
  have := h1.unique h2
  simp only [gptEval] at this
  rw [this, Finset.sum_pair (by norm_num)]
  simp [U]

end EVMlemmas

open Classical in
/-- The pushforward of an EVM along a measurable map is an EVM. -/
private lemma s6_push_evm {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E)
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


private lemma s6_sum_ulift {M : Type*} [AddCommMonoid M] (f : ULift.{u} Bool → M) :
    ∑ y, f y = f ⟨true⟩ + f ⟨false⟩ := by
  rw [← Equiv.ulift.symm.sum_comp]; simp

private lemma s6_isAffineOn_sub {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    {f g : S → ℝ} (hf : IsAffineOn S f) (hg : IsAffineOn S g) : IsAffineOn S (f - g) := by
  intro s t r θ h0 h1 hr
  simp only [Pi.sub_apply]
  rw [hf s t r θ h0 h1 hr, hg s t r θ h0 h1 hr]
  ring

private lemma s6_isAffineOn_one {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E} :
    IsAffineOn S (1 : S → ℝ) := by
  intro s t r θ _ _ _
  simp

/-- (⇐): if every `A(U)` is sharp, every coarse-graining of `A` is intersubjective. -/
private lemma s6_backward {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    {X : Type*} [MeasurableSpace X] (A : Set X → S → ℝ)
    (hsh : ∀ U, MeasurableSet U → IsSharpEffect (effects S) 1 (A U))
    {Y : Type*} [MeasurableSpace Y] (B : Set Y → S → ℝ) (hB : B ∈ EVMs (effects S) 1 (gptEval S) Y)
    (hcg : IsCoarseGrainingEVM A B) : IsIntersubjectiveEVM (effects S) 1 (gptEval S) B := by
  obtain ⟨π, hπ, hπB⟩ := hcg
  have hBsharp : ∀ W, MeasurableSet W → ∀ b ∈ effects S, b ≤ B W → b ≤ 1 - B W → b ≤ 0 := by
    intro W hW b hb h1 h2
    have := hsh (π ⁻¹' W) (hπ hW) 0 1 (by decide) b hb
    rw [hπB W hW] at this
    have h := this (by simpa using h1) (by simpa using h2)
    simpa using h
  intro D hD W₁ W₂ hW₁ hW₂
  obtain ⟨hDevm, hD1, hD2⟩ := hD
  have hDeff := hDevm.1
  -- disjoint rectangles carry no weight
  have hdis : ∀ P Q, MeasurableSet P → MeasurableSet Q → Disjoint P Q → D (P ×ˢ Q) = 0 := by
    intro P Q hP hQ hPQ
    have he := hDeff _ (hP.prod hQ)
    have hle1 : D (P ×ˢ Q) ≤ B P := by
      rw [← hD1 P hP]
      have : P ×ˢ (Set.univ : Set Y) = P ×ˢ Q ∪ P ×ˢ Qᶜ := by
        rw [← Set.prod_union, Set.union_compl_self]
      rw [this, s6_evm_union hDevm (hP.prod hQ) (hP.prod hQ.compl)
        (Set.disjoint_prod.mpr (Or.inr disjoint_compl_right))]
      exact le_add_of_nonneg_right (hDeff _ (hP.prod hQ.compl)).2.1
    have hle2 : D (P ×ˢ Q) ≤ 1 - B P := by
      have h1 : D (P ×ˢ Q) ≤ B Q := by
        rw [← hD2 Q hQ]
        have : (Set.univ : Set Y) ×ˢ Q = P ×ˢ Q ∪ Pᶜ ×ˢ Q := by
          rw [← Set.union_prod, Set.union_compl_self]
        rw [this, s6_evm_union hDevm (hP.prod hQ) (hP.compl.prod hQ)
          (Set.disjoint_prod.mpr (Or.inl disjoint_compl_right))]
        exact le_add_of_nonneg_right (hDeff _ (hP.compl.prod hQ)).2.1
      have h2 : B P + B Q ≤ 1 := by
        rw [← s6_evm_union hB hP hQ hPQ]; exact (hB.1 _ (hP.union hQ)).2.2
      have h3 : B Q ≤ 1 - B P := le_sub_iff_add_le.mpr (by rwa [add_comm])
      exact h1.trans h3
    exact le_antisymm (hBsharp P hP _ he hle1 hle2) he.2.1
  have e1 : W₁ ×ˢ W₂ = (W₁ ∩ W₂) ×ˢ W₂ ∪ (W₁ \ W₂) ×ˢ W₂ := by
    rw [← Set.union_prod, Set.inter_union_diff]
  have hd1 : Disjoint ((W₁ ∩ W₂) ×ˢ W₂) ((W₁ \ W₂) ×ˢ W₂) :=
    Set.disjoint_prod.mpr (Or.inl (Set.disjoint_sdiff_inter.symm))
  rw [e1, s6_evm_union hDevm ((hW₁.inter hW₂).prod hW₂) ((hW₁.diff hW₂).prod hW₂) hd1,
    hdis (W₁ \ W₂) W₂ (hW₁.diff hW₂) hW₂ Set.disjoint_sdiff_left, add_zero]
  have e2 : (W₁ ∩ W₂) ×ˢ (Set.univ : Set Y) = (W₁ ∩ W₂) ×ˢ W₂ ∪ (W₁ ∩ W₂) ×ˢ W₂ᶜ := by
    rw [← Set.prod_union, Set.union_compl_self]
  have hd2 : Disjoint ((W₁ ∩ W₂) ×ˢ W₂) ((W₁ ∩ W₂) ×ˢ W₂ᶜ) :=
    Set.disjoint_prod.mpr (Or.inr disjoint_compl_right)
  have h3 := hD1 (W₁ ∩ W₂) (hW₁.inter hW₂)
  rw [e2, s6_evm_union hDevm ((hW₁.inter hW₂).prod hW₂) ((hW₁.inter hW₂).prod hW₂.compl) hd2,
    hdis (W₁ ∩ W₂) W₂ᶜ (hW₁.inter hW₂) hW₂.compl
      (Set.disjoint_compl_right_iff_subset.mpr Set.inter_subset_right), add_zero] at h3
  exact h3

/-- (⇒): complete intersubjectivity forces every effect below `A(U)` and `1 - A(U)` to vanish. -/
private lemma s6_forward {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    {X : Type u} [MeasurableSpace X] (A : Set X → S → ℝ)
    (hA : A ∈ EVMs (effects S) 1 (gptEval S) X)
    (hCIS : IsCompletelyIntersubjectiveEVM (effects S) 1 (gptEval S) A)
    (U : Set X) (hU : MeasurableSet U) (b : S → ℝ) (hb : b ∈ effects S) (h1 : b ≤ A U)
    (h2 : b ≤ 1 - A U) : b = 0 := by
  classical
  have hYYmeas : ∀ W : Set (ULift.{u} Bool × ULift.{u} Bool), MeasurableSet W :=
    fun W => W.to_countable.measurableSet
  let π : X → ULift.{u} Bool := fun x => ULift.up (decide (x ∈ U))
  have hπ : Measurable π := measurable_to_countable' fun y => by
    rcases y with ⟨y⟩
    cases y
    · have : π ⁻¹' {ULift.up false} = Uᶜ := by ext x; simp [π]
      rw [this]; exact hU.compl
    · have : π ⁻¹' {ULift.up true} = U := by ext x; simp [π]
      rw [this]; exact hU
  let B : Set (ULift.{u} Bool) → S → ℝ := fun W => if MeasurableSet W then A (π ⁻¹' W) else 0
  have hB : B ∈ EVMs (effects S) 1 (gptEval S) (ULift.{u} Bool) := s6_push_evm S A hA π hπ
  have hcg : IsCoarseGrainingEVM A B := ⟨π, hπ, fun W hW => (if_pos hW).symm⟩
  have hIS := hCIS (ULift.{u} Bool) B hB hcg
  -- values of `A`
  have hAempty : A ∅ = 0 := s6_evm_empty hA
  have hAcompl : A Uᶜ = 1 - A U := by
    have h := s6_evm_union hA hU hU.compl disjoint_compl_right
    rw [Set.union_compl_self, hA.2.2.1] at h
    rw [h]; abel
  have hBval : ∀ W : Set (ULift.{u} Bool), B W =
      (if ULift.up true ∈ W then A U else 0) + (if ULift.up false ∈ W then 1 - A U else 0) := by
    intro W
    have hW : MeasurableSet W := W.to_countable.measurableSet
    simp only [B, if_pos hW]
    by_cases ht : ULift.up true ∈ W <;> by_cases hf : ULift.up false ∈ W
    · have : π ⁻¹' W = Set.univ := by
        ext x; by_cases hx : x ∈ U <;> simp [π, hx, ht, hf]
      rw [this, hA.2.2.1, if_pos ht, if_pos hf]; abel
    · have : π ⁻¹' W = U := by
        ext x; by_cases hx : x ∈ U <;> simp [π, hx, ht, hf]
      rw [this, if_pos ht, if_neg hf, add_zero]
    · have : π ⁻¹' W = Uᶜ := by
        ext x; by_cases hx : x ∈ U <;> simp [π, hx, ht, hf]
      rw [this, hAcompl, if_neg ht, if_pos hf, zero_add]
    · have : π ⁻¹' W = ∅ := by
        ext x; by_cases hx : x ∈ U <;> simp [π, hx, ht, hf]
      rw [this, hAempty, if_neg ht, if_neg hf, add_zero]
  -- the joint measurement with off-diagonal weight `b`
  let d : ULift.{u} Bool × ULift.{u} Bool → S → ℝ := fun q =>
    if q.1.down then (if q.2.down then A U - b else b) else (if q.2.down then b else 1 - A U - b)
  have hAU := hA.1 U hU
  have hd : ∀ q, d q ∈ effects S := by
    rintro ⟨⟨q1⟩, ⟨q2⟩⟩
    cases q1 <;> cases q2 <;> simp only [d, Bool.false_eq_true, if_true, if_false]
    · refine ⟨s6_isAffineOn_sub (s6_isAffineOn_sub s6_isAffineOn_one hAU.1) hb.1, ?_, ?_⟩
      · exact sub_nonneg.mpr h2
      · intro r
        have := hAU.2.1 r
        have := hb.2.1 r
        simp only [Pi.sub_apply, Pi.one_apply, Pi.zero_apply] at *
        linarith
    · exact hb
    · exact hb
    · refine ⟨s6_isAffineOn_sub hAU.1 hb.1, sub_nonneg.mpr h1, ?_⟩
      intro r
      have := hAU.2.2 r
      have := hb.2.1 r
      simp only [Pi.sub_apply, Pi.one_apply, Pi.zero_apply] at *
      linarith
  have hdsum : ∑ q, d q = 1 := by
    rw [Fintype.sum_prod_type, s6_sum_ulift, s6_sum_ulift, s6_sum_ulift]
    simp only [d, Bool.false_eq_true, if_true, if_false]
    abel
  let D : Set (ULift.{u} Bool × ULift.{u} Bool) → S → ℝ := fun W =>
    ∑ q ∈ Finset.univ.filter (· ∈ W), d q
  have hDval : ∀ W, D W = ∑ q, if q ∈ W then d q else 0 := by
    intro W; simp only [D, Finset.sum_filter]
  have hD : D ∈ JMevm (effects S) 1 (gptEval S) B B := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro W _
      refine ⟨s6_isAffineOn_sum _ _ fun q _ => (hd q).1, ?_, ?_⟩
      · exact Finset.sum_nonneg fun q _ => (hd q).2.1
      · calc D W ≤ ∑ q, d q :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun q _ _ => (hd q).2.1
          _ = 1 := hdsum
    · intro W hW; exact absurd (hYYmeas W) hW
    · simp only [D, Set.mem_univ, Finset.filter_true_of_mem, Finset.mem_univ, implies_true]
      exact hdsum
    · intro V _ hdisj s
      simp only [gptEval, hDval, Finset.sum_apply]
      have key : ∀ q, HasSum (fun n => (if q ∈ V n then d q else 0) s)
          ((if q ∈ ⋃ n, V n then d q else 0) s) := by
        intro q
        by_cases hq : q ∈ ⋃ n, V n
        · obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp hq
          have : (fun n => (if q ∈ V n then d q else 0) s) =
              fun n => if n = n₀ then d q s else 0 := by
            funext n
            by_cases hn : n = n₀
            · subst hn; simp [hn₀]
            · have : q ∉ V n := fun h => Set.disjoint_left.mp (hdisj hn) h hn₀
              simp [this, hn]
          rw [this, if_pos hq]
          exact hasSum_ite_eq n₀ (d q s)
        · have : ∀ n, q ∉ V n := fun n h => hq (Set.mem_iUnion.mpr ⟨n, h⟩)
          simp only [this, if_false, hq, Pi.zero_apply]
          exact hasSum_zero
      exact hasSum_sum fun q _ => key q
    · intro W _
      rw [hDval, hBval, Fintype.sum_prod_type, s6_sum_ulift, s6_sum_ulift, s6_sum_ulift]
      simp only [Set.mem_prod, Set.mem_univ, and_true, d, Bool.false_eq_true, if_true, if_false]
      by_cases ht : ULift.up true ∈ W <;> by_cases hf : ULift.up false ∈ W <;>
        simp only [ht, hf, if_true, if_false] <;> abel
    · intro W _
      rw [hDval, hBval, Fintype.sum_prod_type, s6_sum_ulift, s6_sum_ulift, s6_sum_ulift]
      simp only [Set.mem_prod, Set.mem_univ, true_and, d, Bool.false_eq_true, if_true, if_false]
      by_cases ht : ULift.up true ∈ W <;> by_cases hf : ULift.up false ∈ W <;>
        simp only [ht, hf, if_true, if_false] <;> abel
  have h := hIS D hD {ULift.up true} {ULift.up false} (Set.to_countable _).measurableSet
    (Set.to_countable _).measurableSet
  rw [hDval, hBval, Fintype.sum_prod_type, s6_sum_ulift, s6_sum_ulift, s6_sum_ulift] at h
  simp [d] at h
  exact h

theorem solution {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (Sys : GPTSystem E)
    {X : Type*} [MeasurableSpace X] (A : Set X → Sys.S → ℝ)
    (hA : A ∈ EVMs (effects Sys.S) 1 (gptEval Sys.S) X) :
    IsCompletelyIntersubjectiveEVM (effects Sys.S) 1 (gptEval Sys.S) A ↔
      ∀ U, MeasurableSet U → IsSharpEffect (effects Sys.S) 1 (A U) := by
  constructor
  · intro hCIS U hU i j hij b hb hbi hbj
    rw [sub_self, zero_smul]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] at hbi hbj
      exact (s6_forward A hA hCIS U hU b hb hbi hbj).le
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] at hbi hbj
      exact (s6_forward A hA hCIS U hU b hb hbj hbi).le
    · exact absurd rfl hij
  · intro hsh Y _ B hB hcg
    exact s6_backward A hsh B hB hcg
