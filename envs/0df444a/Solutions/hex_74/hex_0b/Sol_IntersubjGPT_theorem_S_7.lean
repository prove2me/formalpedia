-- Prove2me | solution 1 for IntersubjGPT.theorem_S_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:32:56.531235+00:00
-- url     : https://prove2.me/submissions/cfc3f22a-be69-4bdb-a822-8f8d75a5bfdd

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_3e.hex_1b.Def_IntersubjGPT_Quantum
import Definitions.hex_23.hex_57.Def_IntersubjGPT_EVM

open IntersubjGPT
open scoped InnerProductSpace

universe u

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A positive operator `T` with `Re⟨T x, x⟩ = 0` kills `x` (via `T = √T √T`). -/
private lemma s7_pos_apply_eq_zero {T : H →L[ℂ] H} (hT : 0 ≤ T) {x : H}
    (hx : RCLike.re ⟪T x, x⟫_ℂ = 0) : T x = 0 := by
  set R := CFC.sqrt T with hRdef
  have hRR : R * R = T := CFC.sqrt_mul_sqrt_self T hT
  have hR : IsSelfAdjoint R := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg T)
  have h1 : ⟪T x, x⟫_ℂ = ⟪R x, R x⟫_ℂ := by
    rw [← hRR, ContinuousLinearMap.mul_apply]
    exact hR.isSymmetric (R x) x
  have h2 : R x = 0 := by
    rw [h1, inner_self_eq_norm_sq] at hx
    simpa using hx
  rw [← hRR, ContinuousLinearMap.mul_apply, h2, map_zero]

/-- `0 ≤ b ≤ a` implies `ker a ⊆ ker b`. -/
private lemma s7_ker_le {a b : H →L[ℂ] H} (hb : 0 ≤ b) (hba : b ≤ a) :
    LinearMap.ker (a : H →ₗ[ℂ] H) ≤ LinearMap.ker (b : H →ₗ[ℂ] H) := by
  intro x hx
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
  apply s7_pos_apply_eq_zero hb
  have h1 : 0 ≤ RCLike.re ⟪b x, x⟫_ℂ :=
    ((ContinuousLinearMap.nonneg_iff_isPositive b).mp hb).re_inner_nonneg_left x
  have h2 : 0 ≤ RCLike.re ⟪(a - b) x, x⟫_ℂ :=
    ((ContinuousLinearMap.le_def b a).mp hba).re_inner_nonneg_left x
  simp only [ContinuousLinearMap.sub_apply, hx, zero_sub, inner_neg_left, map_neg] at h2
  linarith


/-- Cauchy–Schwarz inequality for the positive form `(u, z) ↦ ⟨a u, z⟩`. -/
private lemma s7_cs {a : H →L[ℂ] H} (ha : 0 ≤ a) (u z : H) :
    ‖⟪a u, z⟫_ℂ‖ ^ 2 ≤ RCLike.re ⟪a u, u⟫_ℂ * RCLike.re ⟪a z, z⟫_ℂ := by
  set R := CFC.sqrt a with hRdef
  have hRR : R * R = a := CFC.sqrt_mul_sqrt_self a ha
  have hR : IsSelfAdjoint R := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg a)
  have e1 : ∀ y y' : H, ⟪a y, y'⟫_ℂ = ⟪R y, R y'⟫_ℂ := by
    intro y y'
    rw [← hRR, ContinuousLinearMap.mul_apply]
    exact hR.isSymmetric (R y) y'
  rw [e1 u z, e1 u u, e1 z z, inner_self_eq_norm_sq, inner_self_eq_norm_sq]
  have h := norm_inner_le_norm (𝕜 := ℂ) (R u) (R z)
  have h0 : 0 ≤ ‖⟪R u, R z⟫_ℂ‖ := norm_nonneg _
  calc ‖⟪R u, R z⟫_ℂ‖ ^ 2 ≤ (‖R u‖ * ‖R z‖) ^ 2 := by gcongr
    _ = ‖R u‖ ^ 2 * ‖R z‖ ^ 2 := by ring


/-- For `0 ≤ a ≤ 1`, the operator `a - a²` is positive. -/
private lemma s7_sub_sq_nonneg {a : H →L[ℂ] H} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : 0 ≤ a - a * a := by
  have hapos := (ContinuousLinearMap.nonneg_iff_isPositive a).mp ha0
  have hsa : IsSelfAdjoint a := IsSelfAdjoint.of_nonneg ha0
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  have hsym : (a - a * a : H →L[ℂ] H).IsSymmetric := by
    have hsq : IsSelfAdjoint (a * a) := by simpa [pow_two] using hsa.pow 2
    have h2 : IsSelfAdjoint (a - a * a) := hsa.sub hsq
    exact h2.isSymmetric
  refine ⟨hsym, fun z => ?_⟩
  show 0 ≤ RCLike.re ⟪(a - a * a) z, z⟫_ℂ
  have e1 : ⟪(a * a) z, z⟫_ℂ = ⟪a z, a z⟫_ℂ := by
    rw [ContinuousLinearMap.mul_apply]
    exact hsa.isSymmetric (a z) z
  rw [ContinuousLinearMap.sub_apply, inner_sub_left, map_sub, e1, inner_self_eq_norm_sq]
  -- `‖a z‖² ≤ Re⟨a z, z⟩` by Cauchy–Schwarz and `a ≤ 1`
  have hcs := s7_cs ha0 z (a z)
  have hle : RCLike.re ⟪a (a z), a z⟫_ℂ ≤ ‖a z‖ ^ 2 := by
    have h1 := ((ContinuousLinearMap.le_def a 1).mp ha1).re_inner_nonneg_left (a z)
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left,
      map_sub, inner_self_eq_norm_sq] at h1
    linarith
  have hz0 : 0 ≤ RCLike.re ⟪a z, z⟫_ℂ := hapos.re_inner_nonneg_left z
  have hn : ‖⟪a z, a z⟫_ℂ‖ = ‖a z‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  rw [hn] at hcs
  -- `‖a z‖⁴ ≤ Re⟨a z, z⟩ ‖a z‖²`
  have h4 : (‖a z‖ ^ 2) ^ 2 ≤ RCLike.re ⟪a z, z⟫_ℂ * ‖a z‖ ^ 2 := by
    calc (‖a z‖ ^ 2) ^ 2 ≤ RCLike.re ⟪a z, z⟫_ℂ * RCLike.re ⟪a (a z), a z⟫_ℂ := hcs
      _ ≤ RCLike.re ⟪a z, z⟫_ℂ * ‖a z‖ ^ 2 := by gcongr
  by_cases hz : ‖a z‖ ^ 2 = 0
  · rw [hz]; linarith
  · have hpos : 0 < ‖a z‖ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hz)
    have : ‖a z‖ ^ 2 ≤ RCLike.re ⟪a z, z⟫_ℂ := by
      by_contra hcon
      push_neg at hcon
      have := mul_lt_mul_of_pos_right hcon hpos
      nlinarith
    linarith

end General

section EVMq

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open Classical in
/-- The pushforward of an EVM along a measurable map is an EVM. -/
private lemma s7_push_evm {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (B : Set X → H →L[ℂ] H) (hB : B ∈ EVMs (qEffects H) 1 (qEval H) X) (f : X → Y)
    (hf : Measurable f) :
    (fun W : Set Y => if MeasurableSet W then B (f ⁻¹' W) else 0) ∈
      EVMs (qEffects H) 1 (qEval H) Y := by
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
    have e1 : (fun n => qEval H s (if MeasurableSet (U n) then B (f ⁻¹' U n) else 0)) =
        fun n => qEval H s (B (f ⁻¹' U n)) := by
      funext n; rw [if_pos (hU n)]
    rw [e1]
    beta_reduce
    rw [if_pos (MeasurableSet.iUnion hU), Set.preimage_iUnion]
    exact hsum

private lemma s7_qEval_re (T : H →L[ℂ] H) (ψ : H) :
    qEval H ψ T = RCLike.re ⟪T ψ, ψ⟫_ℂ := by
  simp only [qEval]
  rw [← inner_conj_symm, RCLike.conj_re]

variable {X : Type*} [MeasurableSpace X]

private lemma s7_evm_empty {D : Set X → H →L[ℂ] H} (hD : IsEVM (qEffects H) 1 (qEval H) D) :
    D ∅ = 0 := by
  have h0 : ∀ ψ, qEval H ψ (D ∅) = 0 := by
    intro ψ
    have h := hD.2.2.2 (fun _ => ∅) (fun _ => MeasurableSet.empty)
      (fun i j _ => by simp [Function.onFun]) ψ
    simp only [Set.iUnion_empty] at h
    have hs : Summable (fun _ : ℕ => qEval H ψ (D ∅)) := h.summable
    rw [summable_const_iff] at hs
    exact hs
  have hpos : 0 ≤ D ∅ := (hD.1 ∅ MeasurableSet.empty).1
  refine ContinuousLinearMap.ext fun ψ => ?_
  rw [ContinuousLinearMap.zero_apply]
  apply s7_pos_apply_eq_zero hpos
  rw [← s7_qEval_re]
  exact h0 ψ

private lemma s7_evm_union {D : Set X → H →L[ℂ] H} (hD : IsEVM (qEffects H) 1 (qEval H) D)
    {P Q : Set X} (hP : MeasurableSet P) (hQ : MeasurableSet Q) (hPQ : Disjoint P Q) :
    D (P ∪ Q) = D P + D Q := by
  classical
  have hq : ∀ ψ, qEval H ψ (D (P ∪ Q)) = qEval H ψ (D P) + qEval H ψ (D Q) := by
    intro ψ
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
    have h1 := hD.2.2.2 U hU hdisj ψ
    rw [hunion] at h1
    have h2 : HasSum (fun n => qEval H ψ (D (U n)))
        (∑ n ∈ ({0, 1} : Finset ℕ), qEval H ψ (D (U n))) := by
      refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
      have hn0 : n ≠ 0 := fun h => hn (by simp [h])
      have hn1 : n ≠ 1 := fun h => hn (by simp [h])
      simp only [U, hn0, hn1, if_false, s7_evm_empty hD]
      simp [qEval]
    rw [h1.unique h2, Finset.sum_pair (by norm_num)]
    simp [U]
  -- a symmetric operator with vanishing quadratic form is zero
  have hsa : ∀ W, MeasurableSet W → IsSelfAdjoint (D W) := fun W hW =>
    IsSelfAdjoint.of_nonneg (hD.1 W hW).1
  set T : H →L[ℂ] H := D (P ∪ Q) - (D P + D Q) with hT
  have hTsa : IsSelfAdjoint T := (hsa _ (hP.union hQ)).sub ((hsa P hP).add (hsa Q hQ))
  have hTs : (T : H →ₗ[ℂ] H).IsSymmetric := hTsa.isSymmetric
  have hT0 : (T : H →ₗ[ℂ] H) = 0 := by
    rw [← hTs.inner_map_self_eq_zero]
    intro ψ
    rw [← hTs.coe_re_inner_apply_self]
    have := hq ψ
    rw [s7_qEval_re, s7_qEval_re, s7_qEval_re] at this
    simp only [ContinuousLinearMap.coe_coe, hT, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply, inner_sub_left, inner_add_left, map_sub, map_add]
    rw [this]
    simp
  have : T = 0 := by
    ext ψ
    have := congrArg (fun L : H →ₗ[ℂ] H => L ψ) hT0
    simpa using this
  rw [hT, sub_eq_zero] at this
  exact this

end EVMq

private lemma s7_sum_ulift {M : Type*} [AddCommMonoid M] (f : ULift.{u} Bool → M) :
    ∑ y, f y = f ⟨true⟩ + f ⟨false⟩ := by
  rw [← Equiv.ulift.symm.sum_comp]; simp

/-- An effect below a projection `p` and below `1 - p` vanishes. -/
private lemma s7_proj_sharp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {p b : H →L[ℂ] H} (hp : p * p = p) (hb0 : 0 ≤ b) (hbp : b ≤ p)
    (hbq : b ≤ 1 - p) : b = 0 := by
  have hk1 := s7_ker_le hb0 hbp
  have hk2 := s7_ker_le hb0 hbq
  refine ContinuousLinearMap.ext fun z => ?_
  have hz : z = p z + (1 - p) z := by
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]; abel
  have h1 : p z ∈ LinearMap.ker ((1 - p : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply, ← ContinuousLinearMap.mul_apply, hp, sub_self]
  have h2 : (1 - p) z ∈ LinearMap.ker ((p : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply, map_sub, ← ContinuousLinearMap.mul_apply, hp, sub_self]
  have e1 := hk2 h1
  have e2 := hk1 h2
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at e1 e2
  rw [hz, map_add, e1, e2, add_zero, ContinuousLinearMap.zero_apply]

/-- (⇒): a projection-valued EVM is completely intersubjective. -/
private lemma s7_backward {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {X : Type*} [MeasurableSpace X] (A : Set X → H →L[ℂ] H)
    (hproj : ∀ U, MeasurableSet U → IsStarProjection (A U))
    {Y : Type*} [MeasurableSpace Y] (B : Set Y → H →L[ℂ] H)
    (hB : B ∈ EVMs (qEffects H) 1 (qEval H) Y)
    (hcg : IsCoarseGrainingEVM A B) : IsIntersubjectiveEVM (qEffects H) 1 (qEval H) B := by
  obtain ⟨π, hπ, hπB⟩ := hcg
  have hBproj : ∀ W, MeasurableSet W → B W * B W = B W := by
    intro W hW
    rw [← hπB W hW]
    exact (hproj _ (hπ hW)).isIdempotentElem
  intro D hD W₁ W₂ hW₁ hW₂
  obtain ⟨hDevm, hD1, hD2⟩ := hD
  have hDeff := hDevm.1
  have hdis : ∀ P Q, MeasurableSet P → MeasurableSet Q → Disjoint P Q → D (P ×ˢ Q) = 0 := by
    intro P Q hP hQ hPQ
    have he := hDeff _ (hP.prod hQ)
    have hle1 : D (P ×ˢ Q) ≤ B P := by
      rw [← hD1 P hP]
      have : P ×ˢ (Set.univ : Set Y) = P ×ˢ Q ∪ P ×ˢ Qᶜ := by
        rw [← Set.prod_union, Set.union_compl_self]
      rw [this, s7_evm_union hDevm (hP.prod hQ) (hP.prod hQ.compl)
        (Set.disjoint_prod.mpr (Or.inr disjoint_compl_right))]
      exact le_add_of_nonneg_right (hDeff _ (hP.prod hQ.compl)).1
    have hle2 : D (P ×ˢ Q) ≤ 1 - B P := by
      have h1 : D (P ×ˢ Q) ≤ B Q := by
        rw [← hD2 Q hQ]
        have : (Set.univ : Set Y) ×ˢ Q = P ×ˢ Q ∪ Pᶜ ×ˢ Q := by
          rw [← Set.union_prod, Set.union_compl_self]
        rw [this, s7_evm_union hDevm (hP.prod hQ) (hP.compl.prod hQ)
          (Set.disjoint_prod.mpr (Or.inl disjoint_compl_right))]
        exact le_add_of_nonneg_right (hDeff _ (hP.compl.prod hQ)).1
      have h2 : B P + B Q ≤ 1 := by
        rw [← s7_evm_union hB hP hQ hPQ]; exact (hB.1 _ (hP.union hQ)).2
      have h3 : B Q ≤ 1 - B P := le_sub_iff_add_le.mpr (by rwa [add_comm])
      exact h1.trans h3
    exact s7_proj_sharp (hBproj P hP) he.1 hle1 hle2
  have e1 : W₁ ×ˢ W₂ = (W₁ ∩ W₂) ×ˢ W₂ ∪ (W₁ \ W₂) ×ˢ W₂ := by
    rw [← Set.union_prod, Set.inter_union_diff]
  have hd1 : Disjoint ((W₁ ∩ W₂) ×ˢ W₂) ((W₁ \ W₂) ×ˢ W₂) :=
    Set.disjoint_prod.mpr (Or.inl (Set.disjoint_sdiff_inter.symm))
  rw [e1, s7_evm_union hDevm ((hW₁.inter hW₂).prod hW₂) ((hW₁.diff hW₂).prod hW₂) hd1,
    hdis (W₁ \ W₂) W₂ (hW₁.diff hW₂) hW₂ Set.disjoint_sdiff_left, add_zero]
  have e2 : (W₁ ∩ W₂) ×ˢ (Set.univ : Set Y) = (W₁ ∩ W₂) ×ˢ W₂ ∪ (W₁ ∩ W₂) ×ˢ W₂ᶜ := by
    rw [← Set.prod_union, Set.union_compl_self]
  have hd2 : Disjoint ((W₁ ∩ W₂) ×ˢ W₂) ((W₁ ∩ W₂) ×ˢ W₂ᶜ) :=
    Set.disjoint_prod.mpr (Or.inr disjoint_compl_right)
  have h3 := hD1 (W₁ ∩ W₂) (hW₁.inter hW₂)
  rw [e2, s7_evm_union hDevm ((hW₁.inter hW₂).prod hW₂) ((hW₁.inter hW₂).prod hW₂.compl) hd2,
    hdis (W₁ ∩ W₂) W₂ᶜ (hW₁.inter hW₂) hW₂.compl
      (Set.disjoint_compl_right_iff_subset.mpr Set.inter_subset_right), add_zero] at h3
  exact h3

/-- (⇐): complete intersubjectivity forces every effect below `A(U)` and `1 - A(U)` to vanish. -/
private lemma s7_forward {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {X : Type u} [MeasurableSpace X] (A : Set X → H →L[ℂ] H)
    (hA : A ∈ EVMs (qEffects H) 1 (qEval H) X)
    (hCIS : IsCompletelyIntersubjectiveEVM (qEffects H) 1 (qEval H) A)
    (U : Set X) (hU : MeasurableSet U) (b : H →L[ℂ] H) (hb : b ∈ qEffects H) (h1 : b ≤ A U)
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
  let B : Set (ULift.{u} Bool) → H →L[ℂ] H := fun W =>
    if MeasurableSet W then A (π ⁻¹' W) else 0
  have hB : B ∈ EVMs (qEffects H) 1 (qEval H) (ULift.{u} Bool) := s7_push_evm A hA π hπ
  have hcg : IsCoarseGrainingEVM A B := ⟨π, hπ, fun W hW => (if_pos hW).symm⟩
  have hIS := hCIS (ULift.{u} Bool) B hB hcg
  have hAempty : A ∅ = 0 := s7_evm_empty hA
  have hAcompl : A Uᶜ = 1 - A U := by
    have h := s7_evm_union hA hU hU.compl disjoint_compl_right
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
  let d : ULift.{u} Bool × ULift.{u} Bool → H →L[ℂ] H := fun q =>
    if q.1.down then (if q.2.down then A U - b else b) else (if q.2.down then b else 1 - A U - b)
  have hAU := hA.1 U hU
  have hd : ∀ q, d q ∈ qEffects H := by
    rintro ⟨⟨q1⟩, ⟨q2⟩⟩
    cases q1 <;> cases q2 <;> simp only [d, Bool.false_eq_true, if_true, if_false]
    · refine ⟨sub_nonneg.mpr h2, ?_⟩
      calc 1 - A U - b ≤ 1 - A U := sub_le_self _ hb.1
        _ ≤ 1 := sub_le_self _ hAU.1
    · exact hb
    · exact hb
    · exact ⟨sub_nonneg.mpr h1, (sub_le_self _ hb.1).trans hAU.2⟩
  have hdsum : ∑ q, d q = 1 := by
    rw [Fintype.sum_prod_type, s7_sum_ulift, s7_sum_ulift, s7_sum_ulift]
    simp only [d, Bool.false_eq_true, if_true, if_false]
    abel
  let D : Set (ULift.{u} Bool × ULift.{u} Bool) → H →L[ℂ] H := fun W =>
    ∑ q ∈ Finset.univ.filter (· ∈ W), d q
  have hDval : ∀ W, D W = ∑ q, if q ∈ W then d q else 0 := by
    intro W; simp only [D, Finset.sum_filter]
  have hD : D ∈ JMevm (qEffects H) 1 (qEval H) B B := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro W _
      refine ⟨Finset.sum_nonneg fun q _ => (hd q).1, ?_⟩
      calc D W ≤ ∑ q, d q :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun q _ _ => (hd q).1
        _ = 1 := hdsum
    · intro W hW; exact absurd (hYYmeas W) hW
    · simp only [D, Set.mem_univ, Finset.filter_true_of_mem, Finset.mem_univ, implies_true]
      exact hdsum
    · intro V _ hdisj s
      have hev : ∀ W, qEval H s (D W) = ∑ q, if q ∈ W then qEval H s (d q) else 0 := by
        intro W
        rw [hDval]
        simp only [qEval, ContinuousLinearMap.sum_apply, inner_sum, map_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs <;> simp
      simp only [hev]
      have key : ∀ q, HasSum (fun n => if q ∈ V n then qEval H s (d q) else 0)
          (if q ∈ ⋃ n, V n then qEval H s (d q) else 0) := by
        intro q
        by_cases hq : q ∈ ⋃ n, V n
        · obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp hq
          have : (fun n => if q ∈ V n then qEval H s (d q) else 0) =
              fun n => if n = n₀ then qEval H s (d q) else 0 := by
            funext n
            by_cases hn : n = n₀
            · subst hn; simp [hn₀]
            · have : q ∉ V n := fun h => Set.disjoint_left.mp (hdisj hn) h hn₀
              simp [this, hn]
          rw [this, if_pos hq]
          exact hasSum_ite_eq n₀ _
        · have : ∀ n, q ∉ V n := fun n h => hq (Set.mem_iUnion.mpr ⟨n, h⟩)
          simp only [this, if_false, hq]
          exact hasSum_zero
      exact hasSum_sum fun q _ => key q
    · intro W _
      rw [hDval, hBval, Fintype.sum_prod_type, s7_sum_ulift, s7_sum_ulift, s7_sum_ulift]
      simp only [Set.mem_prod, Set.mem_univ, and_true, d, Bool.false_eq_true, if_true, if_false]
      by_cases ht : ULift.up true ∈ W <;> by_cases hf : ULift.up false ∈ W <;>
        simp only [ht, hf, if_true, if_false] <;> abel
    · intro W _
      rw [hDval, hBval, Fintype.sum_prod_type, s7_sum_ulift, s7_sum_ulift, s7_sum_ulift]
      simp only [Set.mem_prod, Set.mem_univ, true_and, d, Bool.false_eq_true, if_true, if_false]
      by_cases ht : ULift.up true ∈ W <;> by_cases hf : ULift.up false ∈ W <;>
        simp only [ht, hf, if_true, if_false] <;> abel
  have h := hIS D hD {ULift.up true} {ULift.up false} (Set.to_countable _).measurableSet
    (Set.to_countable _).measurableSet
  rw [hDval, hBval, Fintype.sum_prod_type, s7_sum_ulift, s7_sum_ulift, s7_sum_ulift] at h
  simp [d] at h
  exact h

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {X : Type*} [MeasurableSpace X] (A : Set X → H →L[ℂ] H)
    (hA : A ∈ EVMs (qEffects H) 1 (qEval H) X) :
    (∀ U, MeasurableSet U → IsStarProjection (A U)) ↔
      IsCompletelyIntersubjectiveEVM (qEffects H) 1 (qEval H) A := by
  constructor
  · intro hproj Y _ B hB hcg
    exact s7_backward A hproj B hB hcg
  · intro hCIS U hU
    set a := A U with ha
    have hAU := hA.1 U hU
    have hsa : IsSelfAdjoint a := IsSelfAdjoint.of_nonneg hAU.1
    have hb0 : 0 ≤ a - a * a := s7_sub_sq_nonneg hAU.1 hAU.2
    have hba : a - a * a ≤ a := by
      rw [sub_le_self_iff]
      have := star_mul_self_nonneg a
      rwa [hsa.star_eq] at this
    have hb1 : a - a * a ≤ 1 - a := by
      rw [← sub_nonneg]
      have e : 1 - a - (a - a * a) = star (1 - a) * (1 - a) := by
        rw [((IsSelfAdjoint.one (R := H →L[ℂ] H)).sub hsa).star_eq]
        noncomm_ring
      rw [e]
      exact star_mul_self_nonneg _
    have hz := s7_forward A hA hCIS U hU (a - a * a) ⟨hb0, hba.trans hAU.2⟩ hba hb1
    rw [sub_eq_zero] at hz
    exact ⟨hz.symm, hsa⟩
