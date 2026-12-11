-- Prove2me | solution 1 for DRE.softSixteen
-- status  : ACCEPTED   (prove)
-- author  : @Marshall
-- created : 2026-12-11T16:30:53.481155+00:00
-- url     : https://prove2.me/submissions/e7e06a0c-1bf0-4f31-a508-6f1c8c1bca0e

import Mathlib
/-! Mission collaborators: Marshall Ball, Vladimir Podolskii, and Morgan Prior.
This file includes the construction leading to PolynomialPrivate.perfect_psm_16. -/
set_option linter.all false

-- Source: PsmLean/PolynomialPrivate/RagavanStep.lean
section
/-! # One-sided quadratic steps for the PIR dependency

Over the binary field, degree at most d means membership in the span of
square-free monomials on sets of at most d variables. -/
namespace PolynomialPrivate.Ragavan
open Finset
open scoped BigOperators
noncomputable section

abbrev F := ZMod 2
abbrev Poly (I : Type) := (I → F) → F
def mon {I : Type} (s : Finset I) : Poly I := fun x => ∏ i ∈ s, x i
def low (I : Type) (d : ℕ) : Submodule F (Poly I) :=
  Submodule.span F {p | ∃ s : Finset I, s.card ≤ d ∧ p = mon s}
def LowDegree {I : Type} (d : ℕ) (p : Poly I) : Prop := p ∈ low I d

theorem mon_low {I : Type} (s : Finset I) {d : ℕ} (h : s.card ≤ d) :
    LowDegree d (mon s) := Submodule.subset_span ⟨s,h,rfl⟩

def OneStep (t cap : ℕ) : Prop :=
  ∃ G : (Fin t → Fin t → F) → F, ∀ y : Fin t → Fin t → F,
    LowDegree cap (fun x => G (fun i j => y i j + x i*x j) + ∏ i, x i)

theorem binary_indicator (a b : F) : a + (1 + b) = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> decide

/-- The equality indicator on a prescribed subset has degree at most its size. -/
private theorem point_low {I : Type} (s : Finset I) (a : I → F) :
    LowDegree s.card (fun x => ∏ i ∈ s, (x i + (1 + a i))) := by
  classical
  let c (t : Finset I) : F := ∏ i ∈ s \ t, (1 + a i)
  have rep : (fun (x : I → F) => ∏ i ∈ s, (x i + (1 + a i))) =
      ∑ t ∈ s.powerset, c t • mon t := by
    funext x
    simp [Finset.prod_add, c, mon, Finset.sum_apply, mul_comm]
  rw [rep]
  exact Submodule.sum_mem _ (fun t ht => Submodule.smul_mem _ _ (mon_low t
    (card_le_card (mem_powerset.mp ht))))

/-- A function reading only the coordinates in s has degree at most |s|. -/
theorem of_depends {I : Type} (s : Finset I) {d : ℕ} (hs : s.card ≤ d)
    (p : Poly I) (h : ∀ x y, (∀ i ∈ s, x i = y i) → p x = p y) : LowDegree d p := by
  classical
  let lift (a : s → F) (i : I) : F := if hi : i ∈ s then a ⟨i,hi⟩ else 0
  let atom (a : s → F) : Poly I := fun x => ∏ i ∈ s, (x i + (1 + lift a i))
  have eval (a : s → F) (x : I → F) :
      atom a x = if a = (fun i : s => x i) then 1 else 0 := by
    by_cases he : a = (fun i : s => x i)
    · subst a
      simp (config := {contextual := true}) [atom, binary_indicator, lift]
    · obtain ⟨i, hi⟩ : ∃ i : s, a i ≠ x i := by simpa [funext_iff] using he
      simp only [if_neg he, atom]
      exact prod_eq_zero i.property (by simp [binary_indicator, lift, i.property, Ne.symm hi])
  have rep : p = ∑ a : s → F, p (lift a) • atom a := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eval, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact h _ _ (fun i hi => by simp [lift,hi])
  have inc : low I s.card ≤ low I d := by
    apply Submodule.span_mono
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨t,ht.trans hs,rfl⟩
  rw [rep]
  exact Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _ (inc (point_low s (lift a))))

end
end PolynomialPrivate.Ragavan

end

-- Source: PsmLean/PolynomialPrivate/BooleanDegree.lean
section
/-! Calculus for squarefree binary degree. The final lemma allows an incoming
truth table to depend on previous random rows, provided the readout is linear
in that table. -/
namespace PolynomialPrivate.BooleanDegree
open Ragavan Finset
noncomputable section

theorem weaken {I : Type} {a b : ℕ} {p : Ragavan.Poly I} (hp : LowDegree a p) (hab : a ≤ b) :
    LowDegree b p := by
  have inc : low I a ≤ low I b := by
    apply Submodule.span_mono
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨s,hs.trans hab,rfl⟩
  exact inc hp

theorem const {I : Type} (b : ℕ) (c : F) : LowDegree b (fun _ : I → F => c) :=
  of_depends ∅ (by simp) _ (by simp)

theorem coord {I : Type} (i : I) : LowDegree 1 (fun x : I → F => x i) := by
  exact of_depends {i} (by simp) _ fun x y h => h i (by simp)

theorem mul {I : Type} {a b : ℕ} {p q : Ragavan.Poly I} (hp : LowDegree a p) (hq : LowDegree b q) :
    LowDegree (a+b) (p*q) := by
  classical
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨s,hs,rfl⟩ := hp
    induction hq using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨t,ht,rfl⟩ := hq
      apply of_depends (s ∪ t) ((card_union_le s t).trans (Nat.add_le_add hs ht))
      intro x y h
      exact congrArg₂ (· * ·)
        (prod_congr rfl (fun i hi => h i (mem_union_left t hi)))
        (prod_congr rfl (fun i hi => h i (mem_union_right s hi)))
    | zero => simpa only [LowDegree,mul_zero] using (low I (a+b)).zero_mem
    | add f g _ _ hf hg => simpa [LowDegree,mul_add] using (low I (a+b)).add_mem hf hg
    | smul c f _ hf => simpa [LowDegree,mul_smul_comm] using (low I (a+b)).smul_mem c hf
  | zero => simpa only [LowDegree,zero_mul] using (low I (a+b)).zero_mem
  | add f g _ _ hf hg => simpa [LowDegree,add_mul] using (low I (a+b)).add_mem hf hg
  | smul c f _ hf => simpa [LowDegree,smul_mul_assoc] using (low I (a+b)).smul_mem c hf

theorem substs {I J : Type} {d e : ℕ} {p : Ragavan.Poly J} (hp : LowDegree d p)
    (u : J → Ragavan.Poly I) (hu : ∀ j, LowDegree e (u j)) :
    LowDegree (d*e) (fun x => p (fun j => u j x)) := by
  classical
  induction hp using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨s,hs,rfl⟩ := hf
    have H (t : Finset J) : LowDegree (t.card*e) (∏ j ∈ t, u j) := by
      induction t using Finset.induction_on with
      | empty => rw [card_empty,zero_mul,prod_empty]; exact const 0 1
      | insert i t hi ih =>
        rw [card_insert_of_notMem hi,prod_insert hi,Nat.succ_mul,add_comm]
        exact mul (hu i) ih
    convert weaken (H s) (Nat.mul_le_mul_right _ hs) using 1
    funext x; simp [mon,Finset.prod_apply]
  | zero => exact (low _ _).zero_mem
  | add f g _ _ hf hg => exact (low _ _).add_mem hf hg
  | smul c f _ hf => exact (low _ _).smul_mem c hf

/-- Apply a readout linear in a bounded-degree incoming table and polynomial
in the fresh tape. Degrees from earlier and fresh rows add. -/
theorem linear_read {I X : Type} [Fintype X] {V : Submodule F (X → F)}
    {a b : ℕ} (S : (I → F) → V) (read : V →ₗ[F] Ragavan.Poly I)
    (hs : ∀ x, LowDegree a (fun r => (S r).val x))
    (hr : ∀ v, LowDegree b (read v)) : LowDegree (a+b) (fun r => read (S r) r) := by
  classical
  let π := V.subtype.leftInverse
  let atom (x : X) : V := π (Pi.single x 1)
  have expan (v : V) : (∑ x, v.val x • atom x) = v := by
    calc _ = π (∑ x, v.val x • Pi.single x 1) := by simp [atom]
         _ = π v.val := by congr 1; ext x; simp [Pi.single_apply]
         _ = v := V.subtype.leftInverse_apply_of_inj V.ker_subtype v
  have rep : (fun r => read (S r) r) = ∑ x, (fun r => (S r).val x) * read (atom x) := by
    funext r
    conv_lhs => rw [← expan (S r),map_sum]
    simp
  rw [rep]
  exact Submodule.sum_mem _ fun x _ => mul (hs x) (hr (atom x))

end
end PolynomialPrivate.BooleanDegree

end

-- Source: PsmLean/PolynomialPrivate/Surplus.lean
section
/-! Error-tolerant product of binary vectors. One extra homogeneous coordinate
per vector allows a genuinely multilinear readout on the entire ambient space. -/
namespace PolynomialPrivate.Surplus
noncomputable section
open Finset Classical
abbrev F := ZMod 2
abbrev Row (a : ℕ) := Fin (a+1) → F
abbrev Form (a b : ℕ) := MultilinearMap F (fun _ : Fin b => Row a) F

def augment {a : ℕ} (s : Fin a → F) : Row a := Fin.cons 1 s

private def evaluate {a b : ℕ} (L : Form a b) (xs : ℕ → Fin a → F) : F :=
  L (fun j => augment (xs j))

private lemma bit_cases (x : F) : x = 0 ∨ x = 1 := by
  fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl

private def errors {α : Type} [DecidableEq α] (b : ℕ) (xs : ℕ → α) (s : α) : ℕ :=
  ∑ i ∈ range b, if xs i = s then 0 else 1

private lemma errors_prefix {α : Type} [DecidableEq α] (xs : ℕ → α) (s : α) {p b : ℕ}
    (h : p ≤ b) : errors p xs s ≤ errors b xs s :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (by intros; omega)

private lemma errors_map {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β)
    (b : ℕ) (xs : ℕ → α) (s : α) : errors b (f ∘ xs) (f s) ≤ errors b xs s := by
  apply sum_le_sum
  intro i _
  by_cases h : xs i = s <;> simp [h,Function.comp_apply] <;> (split <;> omega)

private def ones (n : ℕ) (v : ℕ → F) : ℕ := ∑ i ∈ range n, if v i = 1 then 1 else 0

/-- Vote at time j uses 2j-1 inputs, with an initial zero at time zero. -/
private def vote : ℕ → (ℕ → F) → F
  | 0, _ => 0
  | j+1, v => if j < ones (2*j+1) v then 1 else 0

private lemma vote_correct (j : ℕ) (v : ℕ → F) (s : F)
    (h : errors (2*j+1) v s ≤ j) : vote (j+1) v = s := by
  rcases bit_cases s with rfl | rfl
  · have he : ones (2*j+1) v = errors (2*j+1) v 0 := by
      apply sum_congr rfl
      intro i _
      rcases bit_cases (v i) with hv | hv <;> simp [hv]
    simp [vote,he,Nat.not_lt_of_ge h]
  · have he : ones (2*j+1) v + errors (2*j+1) v 1 = 2*j+1 := by
      unfold ones errors
      rw [← sum_add_distrib]
      calc _ = ∑ _i ∈ range (2*j+1), 1 := by
                apply sum_congr rfl; intro i _; split <;> simp_all
           _ = _ := by simp
    simp [vote,show j < ones (2*j+1) v by omega]

private def delta (j : ℕ) (v : ℕ → F) := vote (j+1) v - vote j v

private lemma delta_support (j : ℕ) (v : ℕ → F) (s : F) (h : delta j v ≠ 0) :
    j ≤ errors (2*j+1) v s := by
  cases j with
  | zero => omega
  | succ j =>
    by_contra! hc
    have small := errors_prefix v s (show 2*j+1 ≤ 2*(j+1)+1 by omega)
    exact h (by rw [delta,vote_correct _ _ s (by omega),vote_correct _ _ s (by omega),sub_self])

private lemma vote_congr (j : ℕ) (u v : ℕ → F)
    (h : ∀ i < 2*j-1, u i = v i) : vote j u = vote j v := by
  cases j with
  | zero => rfl
  | succ j =>
    have he : ones (2*j+1) u = ones (2*j+1) v := by
      apply sum_congr rfl; intro i hi; rw [h i (by have := mem_range.mp hi; omega)]
    simp [vote,he]

private lemma delta_congr (j : ℕ) (u v : ℕ → F) (h : ∀ i < 2*j+1, u i = v i) :
    delta j u = delta j v := by
  rw [delta,delta,vote_congr (j+1) u v (fun i hi => h i (by omega)),
    vote_congr j u v (fun i hi => h i (by omega))]

private lemma sum_delta (e : ℕ) (v : ℕ → F) :
    (∑ j ∈ range (e+1), delta j v) = vote (e+1) v := by
  induction e with
  | zero => rw [sum_range_one,delta]; simp only [vote,sub_zero]
  | succ e ih => rw [sum_range_succ,ih,delta]; abel

/-- On augmented vectors, arbitrary functions of one bit per copy have a
multilinear representation, by expanding in binary point indicators. -/
private def testLinear {a : ℕ} (k : Fin a) (b : F) : Row a →ₗ[F] F :=
  if b = 1 then LinearMap.proj k.succ else (LinearMap.proj 0 : Row a →ₗ[F] F) - LinearMap.proj k.succ

private theorem test_eval {a : ℕ} (k : Fin a) (b : F) (s : Fin a → F) :
    testLinear k b (augment s) = if b = s k then 1 else 0 := by
  rcases bit_cases b with rfl | rfl <;> rcases bit_cases (s k) with h | h <;>
    simp [testLinear,augment,h]

private def tableForm {a p : ℕ} (k : Fin a) (g : (Fin p → F) → F) : Form a p :=
  ∑ t, g t • (MultilinearMap.mkPiAlgebra F (Fin p) F).compLinearMap
    (fun i => testLinear k (t i))

private theorem table_eval {a p : ℕ} (k : Fin a) (g : (Fin p → F) → F) (xs : ℕ → Fin a → F) :
    evaluate (tableForm k g) xs = g (fun i => xs i k) := by
  simp only [evaluate,tableForm,MultilinearMap.sum_apply,MultilinearMap.smul_apply,
    MultilinearMap.compLinearMap_apply,MultilinearMap.mkPiAlgebra_apply,test_eval,smul_eq_mul]
  rw [sum_eq_single (fun i : Fin p => xs i k)]
  · simp
  · intro t _ ht
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ht
    apply mul_eq_zero_of_right
    exact prod_eq_zero (mem_univ i) (by simp [hi])
  · simp

private def dropHead {a : ℕ} : Row (a+1) →ₗ[F] Row a :=
  LinearMap.pi (fun k => LinearMap.proj (Fin.cases 0 (fun i => i.succ.succ) k))

private lemma dropHead_augment {a : ℕ} (s : Fin (a+1) → F) :
    dropHead (augment s) = augment (Fin.tail s) := by
  funext k
  refine Fin.cases ?_ (fun i => ?_) k <;> rfl

private def splice {a p q b : ℕ} (h : p+q=b) (L : Form (a+1) p) (R : Form a q) :
    Form (a+1) b :=
  let R' := R.compLinearMap (fun _ => dropHead)
  let B := (TensorProduct.lid F F).toLinearMap.compMultilinearMap (L.domCoprod R')
  B.domDomCongr (finSumFinEquiv.trans (finCongr h))

private lemma splice_eval {a p q b : ℕ} (h : p+q=b) (L : Form (a+1) p) (R : Form a q)
    (xs : ℕ → Fin (a+1) → F) :
    evaluate (splice h L R) xs = evaluate L xs * evaluate R (fun i => Fin.tail (xs (p+i))) := by
  subst b
  change L (fun i => augment (xs i)) *
    R (fun i => dropHead (augment (xs (p+i.val)))) = _
  simp only [dropHead_augment,evaluate]

private def zeroExtend {p : ℕ} (t : Fin p → F) (i : ℕ) : F :=
  if h : i < p then t ⟨i,h⟩ else 0

private def switch (a j : ℕ) : Form (a+1) (2*j+1) :=
  tableForm 0 (fun t => delta j (zeroExtend t))

private lemma switch_eval (a j : ℕ) (xs : ℕ → Fin (a+1) → F) :
    evaluate (switch a j) xs = delta j (fun i => xs i 0) := by
  rw [switch,table_eval]
  apply delta_congr
  intro i hi
  simp [zeroExtend,hi]

private theorem form_exists (a e b : ℕ) (hab : a+2*e ≤ b) :
    ∃ L : Form a b, ∀ (s : Fin a → F) (xs : ℕ → Fin a → F),
      errors b xs s ≤ e → evaluate L xs = ∏ i, s i := by
  induction a generalizing e b with
  | zero =>
    refine ⟨(MultilinearMap.mkPiAlgebra F (Fin b) F).compLinearMap (fun _ => LinearMap.proj 0), ?_⟩
    intro s xs _
    simp [evaluate,augment]
  | succ a ih =>
    let p (j : ℕ) := 2*j+1
    have hp (j : Fin (e+1)) : p j ≤ b := by dsimp [p]; omega
    have hbudget (j : Fin (e+1)) : a+2*(e-j.val) ≤ b-p j := by dsimp [p]; omega
    choose R hR using fun j : Fin (e+1) => ih (e-j.val) (b-p j) (hbudget j)
    let term (j : Fin (e+1)) : Form (a+1) b :=
      splice (Nat.add_sub_of_le (hp j)) (switch a j) (R j)
    refine ⟨∑ j, term j, ?_⟩
    intro s xs herr
    let v : ℕ → F := fun i => xs i 0
    have hm (j : ℕ) : errors j v (s 0) ≤ errors j xs s := errors_map (fun t : Fin (a+1) → F => t 0) j xs s
    have hz : vote (e+1) v = s 0 :=
      vote_correct _ _ _ ((hm _).trans ((errors_prefix xs s (by omega)).trans herr))
    have eval_term (j : Fin (e+1)) :
        evaluate (term j) xs = delta j v * ∏ i, Fin.tail s i := by
      change evaluate (splice _ (switch a j) (R j)) xs = _
      rw [splice_eval,switch_eval]
      change delta j v * _ = _
      by_cases hv : delta j v = 0
      · simp [hv]
      apply congrArg (delta j v * ·)
      apply hR
      have cnt := (delta_support _ _ (s 0) hv).trans (hm _)
      have htot : errors b xs s =
          errors (p j) xs s + errors (b-p j) (fun i => xs (p j+i)) s := by
        rw [← Nat.add_sub_of_le (hp j)] at herr ⊢
        simp only [Nat.add_sub_cancel_left]
        exact sum_range_add _ _ _
      have htail := errors_map Fin.tail (b-p j) (fun i => xs (p j+i)) s
      change errors (b-p j) (fun i => Fin.tail (xs (p j+i))) (Fin.tail s) ≤ _
      apply htail.trans
      change j.val ≤ errors (p j) xs s at cnt
      omega
    change (∑ j, term j) (fun i => augment (xs i)) = _
    rw [MultilinearMap.sum_apply]
    change (∑ j, evaluate (term j) xs) = _
    simp_rw [eval_term]
    rw [← sum_mul,Fin.sum_univ_eq_sum_range (fun j => delta j v), sum_delta,hz,Fin.prod_univ_succ]
    rfl


/-- A vector-valued corruption costs one error even if it changes several entries. -/
theorem correct_form (a e b : ℕ) (hab : a+2*e ≤ b) :
    ∃ L : Form a b, ∀ (s : Fin a → F) (xs : Fin b → Fin a → F),
      (univ.filter (fun j => xs j ≠ s)).card ≤ e →
      L (fun j => augment (xs j)) = ∏ i, s i := by
  obtain ⟨L,h⟩ := form_exists a e b hab
  refine ⟨L,fun s xs hs => ?_⟩
  let z (i : ℕ) := if hi : i < b then xs ⟨i,hi⟩ else s
  have ze (i : Fin b) : z i = xs i := by simp [z]
  have cnt : errors b z s ≤ e := by
    unfold errors
    rw [← Fin.sum_univ_eq_sum_range (fun i => if z i = s then 0 else 1)]
    simp only [ze]
    calc _ = ∑ i : Fin b, if xs i ≠ s then 1 else 0 := by
                apply sum_congr rfl; intro i _; by_cases hi : xs i = s <;> simp [hi]
         _ ≤ e := by simpa only [sum_boole,Nat.cast_id] using hs
  simpa only [evaluate,ze] using h s z cnt

/-- The polarization coefficient required by the reversible-row decoder. -/
theorem offset_form (a e b : ℕ) (hab : a+2*e ≤ b) :
    ∃ L : Form a b, ∀ (s : Fin a → F) (S : Finset (Fin b)), S.card ≤ e →
      ∀ offs : Fin b → Fin a → F,
        L (fun j => if j ∈ S then (Fin.cons 0 (offs j) : Row a) else augment s) =
          if S = ∅ then ∏ i, s i else 0 := by
  obtain ⟨L,robust⟩ := correct_form a e b hab
  refine ⟨L,fun s S hS offs => ?_⟩
  let m (j : Fin b) := augment (s + offs j)
  let base (_ : Fin b) := augment s
  have expand : (fun j => if j ∈ S then (Fin.cons 0 (offs j) : Row a) else augment s) =
      S.piecewise (m+base) base := by
    funext j k
    by_cases hj : j ∈ S
    · simp only [hj,if_true,Finset.piecewise_eq_of_mem,Pi.add_apply,m,base,augment]
      refine Fin.cases ?_ (fun i => ?_) k
      · simp [CharTwo.add_self_eq_zero]
      · simp [add_right_comm,CharTwo.add_self_eq_zero]
    · simp [hj,base]
  rw [expand,L.map_piecewise_add]
  have constant (U : Finset (Fin b)) (hU : U ∈ S.powerset) :
      L (U.piecewise m base) = ∏ i, s i := by
    let x (j : Fin b) := if j ∈ U then s + offs j else s
    have eqv : U.piecewise m base = fun j => augment (x j) := by
      funext j; by_cases hj : j ∈ U <;> simp [hj,x,m,base]
    rw [eqv]
    apply robust
    apply le_trans (card_le_card (t := U) ?_) ((card_le_card (mem_powerset.mp hU)).trans hS)
    intro j hj
    by_contra hmem
    simpa [x,hmem] using (mem_filter.mp hj).2
  rw [sum_congr rfl constant, sum_const,card_powerset]
  by_cases he : S = ∅
  · simp [he]
  · have hn : 0 < S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [if_neg he,hk,pow_succ, mul_comm, mul_nsmul, two_nsmul,CharTwo.add_self_eq_zero,smul_zero]

end
end PolynomialPrivate.Surplus

end

-- Source: PsmLean/PolynomialPrivate/ReversibleRows.lean
section
/-! # Reversible binary query rows

A diagonal entry stores a singleton and an off-diagonal entry stores a
directed pair. At a fixed address, the row transformation is a permutation,
and each row of its inverse reads only one input bit. The public readout
for a mixed monomial uses a surplus-majority form on its columns.
-/

namespace PolynomialPrivate.ReversibleRows
open Finset Ragavan
noncomputable section

abbrev Row (n : ℕ) := Fin n → Fin n → F

def forward {n : ℕ} (x : Fin n → F) (u : Row n) : Row n := fun i j =>
  if i = j then x i + u i i else u i j + u i i * (x j + u j j)

def inverse {n : ℕ} (x : Fin n → F) (v : Row n) : Row n := fun i j =>
  if i = j then x i + v i i else v i j + (x i + v i i) * v j j

def perm {n : ℕ} (x : Fin n → F) : Equiv.Perm (Row n) where
  toFun := forward x
  invFun := inverse x
  left_inv u := by
    funext i j
    by_cases h : i = j
    · subst j; simp [inverse,forward,← add_assoc,CharTwo.add_self_eq_zero]
    · simp [inverse,forward,h,← add_assoc,CharTwo.add_self_eq_zero]
      rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  right_inv v := by
    funext i j
    by_cases h : i = j
    · subst j; simp [inverse,forward,← add_assoc,CharTwo.add_self_eq_zero]
    · simp [inverse,forward,h,← add_assoc,CharTwo.add_self_eq_zero]
      rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]

/-- Sender `i` can supply its entire inverse row from its own bit. -/
theorem inverse_local {n : ℕ} (x x' : Fin n → F) (v : Row n) (i : Fin n)
    (h : x i = x' i) : inverse x v i = inverse x' v i := by
  funext j; simp [inverse,h]

theorem row_bits (n : ℕ) : Fintype.card (Row n) = 2^(n*n) := by
  simp [Row,F,← pow_mul]

abbrev Form (a b : ℕ) :=
  MultilinearMap F (fun _ : Fin b => Fin (a+1) → F) F

def OffsetLaw {a b : ℕ} (L : Form a b) (e : ℕ) : Prop :=
  ∀ (s : Fin a → F) (S : Finset (Fin b)), S.card ≤ e → ∀ offs : Fin b → Fin a → F,
    L (fun j => if j ∈ S then Fin.cons 0 (offs j) else Fin.cons 1 s) =
      if S = ∅ then ∏ i, s i else 0

def columns {a b n : ℕ} (α : Fin a → Fin n) (β : Fin b → Fin n) (v : Row n) :
    Fin b → Fin (a+1) → F := fun j => Fin.cons (v (β j) (β j)) (fun i => v (α i) (β j))

private theorem columns_forward {a b n : ℕ} (α : Fin a → Fin n) (β : Fin b → Fin n)
    (disj : ∀ i j, α i ≠ β j) (u : Row n) (x : Fin n → F) :
    columns α β (forward x u) = (fun j => Fin.cons 0 (fun i => u (α i) (β j))) +
      fun j => (x (β j) + u (β j) (β j)) • Fin.cons (1:F) (fun i => u (α i) (α i)) := by
  funext j k
  refine Fin.cases ?_ (fun i => ?_) k
  · simp [columns,forward]
  · simp [columns,forward,disj,mul_comm]

/-- Expansion at a fixed raw tape. The nonvanishing error terms involve at
most `d` physical input bits. No independence among the offsets is needed. -/
theorem mixed_residual {a b n d e : ℕ} (α : Fin a → Fin n) (β : Fin b → Fin n)
    (disj : ∀ i j, α i ≠ β j) (hbe : b ≤ d+e+1)
    (L : Form a b) (hL : OffsetLaw L e) (u : Row n) :
    LowDegree d (fun x => (∏ i, u (α i) (α i)) * (∏ j, (x (β j) + u (β j) (β j))) +
      L (columns α β (forward x u))) := by
  classical
  let s := fun i => u (α i) (α i)
  let off := fun j i => u (α i) (β j)
  let y := fun (x : Fin n → F) j => x (β j) + u (β j) (β j)
  let weight (S : Finset (Fin b)) : F :=
    L (fun j => if j ∈ S then Fin.cons 0 (off j) else Fin.cons 1 s)
  let term (S : Finset (Fin b)) : Ragavan.Poly (Fin n) := fun x =>
    (∏ j ∈ Sᶜ, y x j) * weight S
  have expand (x : Fin n → F) : L (columns α β (forward x u)) = ∑ S, term S x := by
    rw [columns_forward α β disj, L.map_add_univ]
    apply sum_congr rfl
    intro S _
    have eqv : S.piecewise (fun j => Fin.cons 0 (off j)) (fun j => y x j • Fin.cons 1 s) =
        fun j => (if j ∈ Sᶜ then y x j else 1) •
          (if j ∈ S then Fin.cons 0 (off j) else Fin.cons 1 s) := by
      funext j
      by_cases hj : j ∈ S <;> simp [Finset.piecewise,hj]
    change L (S.piecewise (fun j => Fin.cons 0 (off j)) (fun j => y x j • Fin.cons 1 s)) = _
    rw [eqv,L.map_smul_univ,Fintype.prod_ite_mem,smul_eq_mul]
  have emptyTerm (x : Fin n → F) : term ∅ x = (∏ i, s i) * ∏ j, y x j := by
    have hw : weight ∅ = ∏ i, s i := by simpa [weight] using hL s ∅ (by simp) off
    simp [term,hw,mul_comm]
  have splitOff (x : Fin n → F) := sum_erase_add (univ : Finset (Finset (Fin b)))
    (fun S => term S x) (mem_univ ∅)
  have eqp : (fun x => (∏ i, u (α i) (α i)) * (∏ j, (x (β j) + u (β j) (β j))) +
      L (columns α β (forward x u))) = ∑ S ∈ univ.erase ∅, term S := by
    funext x
    rw [expand,← splitOff,emptyTerm]
    change (∏ i, s i) * (∏ j, y x j) + _ = _
    rw [Finset.sum_apply,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  rw [eqp]
  apply Submodule.sum_mem
  intro S hS
  have hn := (mem_erase.mp hS).1
  by_cases hs : S.card ≤ e
  · have hw : weight S = 0 := by simpa [weight,hn] using hL s S hs off
    rw [show term S = 0 by funext x; simp [term,hw]]
    exact (low (Fin n) d).zero_mem
  · refine of_depends (Sᶜ.image β) (card_image_le.trans ?_) _ ?_
    · rw [card_compl,Fintype.card_fin]; omega
    · intro x x' h
      apply congrArg (· * _)
      exact prod_congr rfl fun j hj => by simp [y,h _ (mem_image_of_mem β hj)]

def RowDegree {n : ℕ} (m : ℕ) (D : Row n → F) : Prop :=
  LowDegree m (fun v : (Fin n × Fin n) → F => D (fun i j => v (i,j)))

private def entry {a b n : ℕ} (α : Fin a → Fin n) (β : Fin b → Fin n) (j : Fin b) :
    Fin (a+1) → Fin n × Fin n := Fin.cons (β j,β j) (fun i => (α i,β j))

/-- One multilinear factor per column bounds the degree in public row
symbols by the number of columns, irrespective of the column height. -/
theorem columns_degree {a b n m : ℕ} (α : Fin a → Fin n) (β : Fin b → Fin n)
    (hb : b ≤ m) (L : Form a b) : RowDegree m (fun v => L (columns α β v)) := by
  classical
  let E (k : Fin (a+1)) : Fin (a+1) → F := Pi.single k 1
  let term (c : Fin b → Fin (a+1)) : Ragavan.Poly (Fin n × Fin n) := fun v =>
    (∏ j, v (entry α β j (c j))) * L (fun j => E (c j))
  have column (v : (Fin n × Fin n) → F) :
      columns α β (fun i j => v (i,j)) =
        fun j => ∑ k, v (entry α β j k) • E k := by
    funext j k
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,E,Pi.single_apply]
    simp only [mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,if_true]
    refine Fin.cases ?_ (fun i => ?_) k <;> rfl
  have rep : (fun v : (Fin n × Fin n) → F => L (columns α β (fun i j => v (i,j)))) =
      ∑ c, term c := by
    funext v
    rw [column,L.map_sum,Finset.sum_apply]
    exact sum_congr rfl fun c _ => L.map_smul_univ _ _
  unfold RowDegree
  rw [rep]
  apply Submodule.sum_mem
  intro c _
  let ix := fun j => entry α β j (c j)
  apply of_depends (univ.image ix) (card_image_le.trans (by simpa using hb))
  intro v v' h
  change (∏ j, v (ix j)) * _ = (∏ j, v' (ix j)) * _
  exact congrArg (· * _) (prod_congr rfl (fun j hj => h _ (mem_image_of_mem ix hj)))

def OffsetForms : Prop := ∀ a e b : ℕ, a+2*e ≤ b → ∃ L : Form a b, OffsetLaw L e

private theorem indexed_prod {n : ℕ} (S : Finset (Fin n)) (g : Fin n → F) :
    (∏ i, g (S.orderEmbOfFin rfl i)) = ∏ j ∈ S, g j := by
  calc _ = ∏ j ∈ univ.map (S.orderEmbOfFin rfl).toEmbedding, g j := (Finset.prod_map ..).symm
       _ = _ := by rw [S.map_orderEmbOfFin_univ rfl]

private def mixed {n : ℕ} (A T : Finset (Fin n)) (u : Row n) : Ragavan.Poly (Fin n) :=
  fun x => (∏ i ∈ A, u i i) * ∏ j ∈ T, (x j + u j j)

private theorem mixed_readout (forms : OffsetForms) {n d m : ℕ}
    (A T : Finset (Fin n)) (disj : Disjoint A T) (hm : A.card+T.card ≤ m)
    (hd : m ≤ 2*d+2) : ∃ D : Row n → F, RowDegree m D ∧
    ∀ u, LowDegree d (fun x => mixed A T u x + D (forward x u)) := by
  classical
  by_cases ht : T.card ≤ d
  · refine ⟨0, (low _ m).zero_mem, fun u => of_depends T ht _ ?_⟩
    intro x x' h
    simp only [Pi.zero_apply,add_zero,mixed]
    exact congrArg (_ * ·) (prod_congr rfl fun i hi => by rw [h i hi])
  by_cases ha : A = ∅
  · subst A
    let D : Row n → F := fun v => ∏ j ∈ T, v j j
    refine ⟨D,of_depends (T.image (fun j => (j,j))) (card_image_le.trans (by simpa using hm)) _ ?_,
      fun u => ?_⟩
    · intro v v' h
      exact prod_congr rfl fun j hj => h _ (mem_image_of_mem _ hj)
    · have hz : (fun x => mixed ∅ T u x + D (forward x u)) = 0 := by
        funext x; simp [mixed,D,forward,CharTwo.add_self_eq_zero]
      rw [hz]; exact (low _ d).zero_mem
  let α := A.orderEmbOfFin rfl
  let β := T.orderEmbOfFin rfl
  have hj (i : Fin A.card) (j : Fin T.card) : α i ≠ β j := by
    have ha := A.orderEmbOfFin_mem rfl i
    have hb := T.orderEmbOfFin_mem rfl j
    exact fun h => disjoint_left.mp disj ha (h ▸ hb)
  obtain ⟨L,hL⟩ := forms A.card (T.card-d-1) T.card (by omega)
  refine ⟨fun v => L (columns α β v), columns_degree α β (by omega) L, fun u => ?_⟩
  have h := mixed_residual α β hj (d := d) (by omega : T.card ≤ d+(T.card-d-1)+1) L hL u
  have he (x : Fin n → F) : mixed A T u x = (∏ i, u (α i) (α i)) *
      (∏ j, (x (β j) + u (β j) (β j))) := by
    unfold mixed
    rw [← indexed_prod A (fun i => u i i), ← indexed_prod T (fun j => x j + u j j)]
  simpa only [he] using h

private theorem monomial_readout (forms : OffsetForms) {n d m : ℕ}
    (S : Finset (Fin n)) (hm : S.card ≤ m) (hd : m ≤ 2*d+2) :
    ∃ D : Row n → F, RowDegree m D ∧
    ∀ u, LowDegree d (fun x => mon S x + D (forward x u)) := by
  classical
  have part (A : S.powerset) := mixed_readout forms A.val (S \ A.val)
    sdiff_disjoint.symm (by
      have he := card_sdiff_add_card_eq_card (mem_powerset.mp A.property)
      omega : A.val.card + (S \ A.val).card ≤ m) hd
  choose D hdeg herr using part
  refine ⟨∑ A, D A, ?_, fun u => ?_⟩
  · have he : (fun v : (Fin n × Fin n) → F => (∑ A, D A) (fun i j => v (i,j))) =
        ∑ A, (fun v : (Fin n × Fin n) → F => D A (fun i j => v (i,j))) := by
      funext v; simp only [Finset.sum_apply]
    unfold RowDegree; rw [he]; exact Submodule.sum_mem _ (fun A _ => hdeg A)
  have hsum (x : Fin n → F) : mon S x = ∑ A : S.powerset, mixed A.val (S \ A.val) u x := by
    unfold mon
    conv_lhs => enter [2,i]; rw [show x i = u i i + (x i + u i i) by
      rw [add_left_comm,CharTwo.add_self_eq_zero,add_zero]]
    rw [prod_add,← S.powerset.sum_attach]
    rfl
  have he : (fun x => mon S x + (∑ A, D A) (forward x u)) =
      ∑ A : S.powerset, (fun x => mixed A.val (S \ A.val) u x + D A (forward x u)) := by
    funext x; simp only [Finset.sum_apply,hsum,sum_add_distrib]
  rw [he]; exact Submodule.sum_mem _ (fun A _ => herr A u)

/-- General degree halving, assuming the finite surplus interpolation forms.
The readout also has the stated degree in the physical public row symbols. -/
theorem readout_of_forms (forms : OffsetForms) {n d m : ℕ} (hd : m ≤ 2*d+2)
    (p : Ragavan.Poly (Fin n)) (hp : LowDegree m p) :
    ∃ D : Row n → F, RowDegree m D ∧
      ∀ u, LowDegree d (fun x => p x + D (forward x u)) := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨S,hS,rfl⟩ := hp
    exact monomial_readout forms S hS hd
  | zero =>
    exact ⟨0,(low _ m).zero_mem,fun _ => by
      simp only [Pi.zero_apply,add_zero]; exact (low _ d).zero_mem⟩
  | add p q hp hq ihp ihq =>
    obtain ⟨D,hD,hrD⟩ := ihp
    obtain ⟨E,hE,hrE⟩ := ihq
    refine ⟨D+E,(low _ m).add_mem hD hE,fun u => ?_⟩
    unfold LowDegree
    convert (low _ d).add_mem (hrD u) (hrE u) using 1
    funext x; simp only [Pi.add_apply]; ring
  | smul c p hp ih =>
    obtain ⟨D,hD,hr⟩ := ih
    refine ⟨c • D,(low _ m).smul_mem c hD,fun u => ?_⟩
    unfold LowDegree
    convert (low _ d).smul_mem c (hr u) using 1
    funext x; simp [mul_add]

/-- A single linear choice works for every incoming table at a given cap.
This matters when the coefficients themselves depend on earlier tape rows. -/
theorem linear_readout_of_forms (forms : OffsetForms) {n d m : ℕ} (hd : m ≤ 2*d+2) :
    ∃ D : (low (Fin n) m) →ₗ[F] (Row n → F), ∀ p, RowDegree m (D p) ∧
      ∀ u, LowDegree d (fun x => p.val x + D p (forward x u)) := by
  let V := low (Fin n) m
  let good : Submodule F (V × (Row n → F)) := {
    carrier := {z | RowDegree m z.2 ∧ ∀ u, LowDegree d (fun x => z.1.val x + z.2 (forward x u))}
    zero_mem' := ⟨(low _ m).zero_mem, fun _ => by
      change LowDegree d (fun _ => (0:F)+0)
      simp only [add_zero]; exact (low _ d).zero_mem⟩
    add_mem' := by
      rintro ⟨p,D⟩ ⟨q,E⟩ ⟨hD,hrD⟩ ⟨hE,hrE⟩
      refine ⟨(low _ m).add_mem hD hE,fun u => ?_⟩
      unfold LowDegree
      convert (low _ d).add_mem (hrD u) (hrE u) using 1
      funext x
      change p.val x + q.val x + (D _ + E _) = (p.val x + D _) + (q.val x + E _)
      ring
    smul_mem' := by
      rintro c ⟨p,D⟩ ⟨hD,hrD⟩
      refine ⟨(low _ m).smul_mem c hD,fun u => ?_⟩
      unfold LowDegree
      convert (low _ d).smul_mem c (hrD u) using 1
      funext x
      change c * p.val x + c * D _ = c * (p.val x + D _)
      ring }
  let fst : good →ₗ[F] V := (LinearMap.fst F V (Row n → F)).comp good.subtype
  have hs : Function.Surjective fst := by
    intro p
    obtain ⟨D,hD⟩ := readout_of_forms forms hd p.val p.property
    exact ⟨⟨(p,D),hD⟩,rfl⟩
  obtain ⟨lift,hl⟩ := fst.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  refine ⟨(LinearMap.snd F V (Row n → F)).comp (good.subtype.comp lift), fun p => ?_⟩
  have hh : (lift p).val.1 = p := LinearMap.congr_fun hl p
  exact ⟨(lift p).property.1, fun u => by
    change LowDegree d (fun x => p.val x + (lift p).val.2 (forward x u))
    simpa only [hh] using (lift p).property.2 u⟩

theorem offsetForms : OffsetForms := Surplus.offset_form

/-- The unconditional degree-halving step for a physical binary query row. -/
theorem linear_readout {n d m : ℕ} (hd : m ≤ 2*d+2) :
    ∃ D : (low (Fin n) m) →ₗ[F] (Row n → F), ∀ p, RowDegree m (D p) ∧
      ∀ u, LowDegree d (fun x => p.val x + D p (forward x u)) :=
  linear_readout_of_forms offsetForms hd

end
end PolynomialPrivate.ReversibleRows

end

-- Source: PsmLean/PolynomialPrivate/ReversiblePath.lean
section
/-! The same path serves an arbitrary incoming binary polynomial at its public
degree cap. One row is shifted for each selected edge. Earlier raw rows
determine the residual table on which that edge's readout operates. -/
namespace PolynomialPrivate.ReversiblePath
open Finset Ragavan ReversibleRows
noncomputable section

abbrev Tape (n k : ℕ) := Fin k → Row n
abbrev Input (n : ℕ) := Fin n → F

def shift {n k : ℕ} (x : Input n) (i : Fin k) : Equiv.Perm (Tape n k) :=
  Equiv.piCongrRight (fun j => if j = i then perm x else Equiv.refl _)

@[simp] theorem shift_at {n k : ℕ} (x : Input n) (i : Fin k) (u : Tape n k) :
    shift x i u i = forward x (u i) := by simp [shift,perm]

theorem shift_other {n k : ℕ} (x : Input n) (i j : Fin k) (h : j ≠ i) (u : Tape n k) :
    shift x i u j = u j := by simp [shift,h]

private theorem shift_tail {n k : ℕ} (x : Input n) (i : Fin k) (u : Tape n (k+1)) :
    Fin.tail (shift x i.succ u) = shift x i (Fin.tail u) := by
  funext j
  by_cases h : j = i
  · subst j; simp [Fin.tail]
  · simp [Fin.tail,shift, h]

/-- In addition to exact telescoping, the degree guarantee permits incoming
table coefficients of degree h and arbitrary affine substitutions for all
row bits. This allows the same theorem to be applied recursively. -/
structure Program (n m k : ℕ) where
  read : low (Fin n) m → Fin (k+1) → Tape n (k+1) → F
  parity : ∀ p x t, ∑ i, read p i (shift x i t) = p.val x
  candidate : ∀ {I : Type} {h : ℕ} (p : (I → F) → low (Fin n) m)
    (u : (I → F) → Tape n (k+1)), (∀ z, LowDegree h (fun r => (p r).val z)) →
    (∀ j a b, LowDegree 1 (fun r => u r j a b)) → ∀ z i,
    LowDegree (h+4*m) (fun r => read (p r) i (shift z i (u r)))

private lemma forward_degree {n : ℕ} {I : Type} (v : (I → F) → Row n)
    (hv : ∀ i j, LowDegree 1 (fun r => v r i j)) (z : Input n) (i j : Fin n) :
    LowDegree 2 (fun r => forward z (v r) i j) := by
  by_cases eq : i = j
  · subst j
    simp only [forward,↓reduceIte]
    exact BooleanDegree.weaken ((low _ 1).add_mem (BooleanDegree.const 1 (z i)) (hv i i))
      (by decide)
  · simp only [forward,if_neg eq]
    have hy : LowDegree 1 (fun r => z j + v r j j) :=
      (low I 1).add_mem (BooleanDegree.const (I := I) 1 (z j)) (hv j j)
    have hm := BooleanDegree.mul (hv i i) hy
    exact (low I 2).add_mem (BooleanDegree.weaken (hv i j) (by decide : 1 ≤ 2)) hm

private lemma answer_degree {n m : ℕ} {I : Type} {h : ℕ}
    (D : low (Fin n) m →ₗ[F] (Row n → F)) (hD : ∀ p, RowDegree m (D p))
    (p : (I → F) → low (Fin n) m) (hp : ∀ z, LowDegree h (fun r => (p r).val z))
    (v : (I → F) → Row n) (hv : ∀ i j, LowDegree 1 (fun r => v r i j))
    (z : Input n) : LowDegree (h+2*m) (fun r => D (p r) (forward z (v r))) := by
  let read := LinearMap.pi (fun r => (LinearMap.proj (forward z (v r))).comp D)
  have hb (g : low (Fin n) m) : LowDegree (m*2) (read g) :=
    BooleanDegree.substs (hD g) (fun ij r => forward z (v r) ij.1 ij.2)
      (fun ij => forward_degree v hv z ij.1 ij.2)
  change LowDegree (h+2*m) (fun r => read (p r) r)
  simpa only [Nat.mul_comm m 2] using BooleanDegree.linear_read p read hp hb

private lemma degree_zero_const {n : ℕ} (p : low (Fin n) 0) (x : Input n) :
    p.val x = p.val 0 := by
  obtain ⟨p,hp⟩ := p
  change p x = p 0
  induction hp using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨s,hs,rfl⟩ := hf
    have h : s = ∅ := card_eq_zero.mp (by omega)
    simp [h, mon]
  | zero => rfl
  | add f g _ _ hf hg => exact congrArg₂ (· + ·) hf hg
  | smul c f _ hf => exact congrArg (c • ·) hf

private theorem construct (n k m : ℕ) (hcap : m+1 < 2^(k+1)) : Nonempty (Program n m k) := by
  induction k generalizing m with
  | zero =>
    have h : m = 0 := by norm_num at hcap; omega
    subst m
    refine ⟨⟨fun p _ _ => p.val 0, fun p x _ => ?_, ?_⟩⟩
    · simpa using (degree_zero_const p x).symm
    · intro I h p t hp _ _ _
      simpa using hp 0
  | succ k ih =>
    let d := (m-1)/2
    have hd : m ≤ 2*d+2 := by dsimp [d]; omega
    have hcap' : d+1 < 2^(k+1) := by
      rw [pow_succ] at hcap
      have hpow := Nat.one_le_pow (k+1) 2 (by decide)
      have htwo : 2 ≤ 2^(k+1) := by rw [pow_succ]; have := Nat.one_le_pow k 2 (by decide); omega
      dsimp [d]; omega
    obtain ⟨R⟩ := ih d hcap'
    obtain ⟨D,hD⟩ := linear_readout (n := n) hd
    let residual (g : low (Fin n) m) (v : Row n) : low (Fin n) d :=
      ⟨fun z => g.val z + D g (forward z v), (hD g).2 v⟩
    let read (g : low (Fin n) m) (i : Fin (k+1+1)) (t : Tape n (k+1+1)) :=
      Fin.cases (motive := fun _ => F) (D g (t 0)) (fun j => R.read (residual g (t 0)) j (Fin.tail t)) i
    refine ⟨⟨read, ?_, ?_⟩⟩
    · intro g x t
      rw [Fin.sum_univ_succ]
      simp only [read,Fin.cases_zero,Fin.cases_succ,shift_at,shift_tail,
        shift_other x _ 0 (Ne.symm (Fin.succ_ne_zero _)),R.parity]
      change D g _ + (g.val x + D g _) = _
      rw [add_left_comm,CharTwo.add_self_eq_zero,add_zero]
    · intro I h p t hp ht z i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [read,Fin.cases_zero,shift_at]
        exact BooleanDegree.weaken (answer_degree D (fun g => (hD g).1) p hp
          (fun r => t r 0) (ht 0) z) (by omega)
      · simp only [read,Fin.cases_succ,shift_tail,shift_other z _ 0 (Ne.symm (Fin.succ_ne_zero _))]
        have hr (x : Input n) :
            LowDegree (h+2*m) (fun r => (residual (p r) (t r 0)).val x) :=
          (low _ _).add_mem (BooleanDegree.weaken (hp x) (by omega))
            (answer_degree D (fun g => (hD g).1) p hp (fun r => t r 0) (ht 0) x)
        exact BooleanDegree.weaken (R.candidate _ (fun r => Fin.tail (t r)) hr
          (fun l a b => ht l.succ a b) z j) (by dsimp [d]; omega)

/-- There are floor(log₂(m+1)) nonterminal rows and one terminal answer. -/
def build (n m : ℕ) : Program n m (m+1).log2 :=
  (construct n _ m (Nat.lt_log2_self (n := m+1))).some

/-- Choose an even number of edges for a signed cycle. At most one further
degree-zero step is used. Its answer is covered by the same telescoping law. -/
def depth (m : ℕ) := (m+1).log2 / 2 * 2 + 1
abbrev edges (m : ℕ) := depth m + 1

theorem edge_bounds (m : ℕ) :
    2 ≤ edges m ∧ Even (edges m) ∧ 2^(edges m) ≤ 4*(m+1) := by
  have h : edges m ≤ (m+1).log2 + 2 := by unfold edges depth; omega
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h
  rw [pow_add 2 (m+1).log2 2] at hpow
  have hlog := Nat.log2_self_le (n := m+1) (by omega)
  refine ⟨by unfold edges depth; omega, ⟨(m+1).log2/2+1,by unfold edges depth; omega⟩,?_⟩
  calc _ ≤ 2^(m+1).log2 * 4 := hpow
       _ ≤ (m+1)*4 := Nat.mul_le_mul_right _ hlog
       _ = _ := Nat.mul_comm ..

def evenProgram (n m : ℕ) : Program n m (depth m) :=
  (construct n _ m ((Nat.lt_log2_self (n := m+1)).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold depth; omega)))).some

/-- Degree in all physical row bits jointly, at every fixed candidate. -/
theorem candidate_degree {n m : ℕ} (p : low (Fin n) m) (z : Input n)
    (i : Fin ((m+1).log2+1)) :
    LowDegree (4*m) (fun r : (Fin ((m+1).log2+1) × Fin n × Fin n) → F =>
      (build n m).read p i (shift z i (fun j a b => r (j,a,b)))) := by
  simpa using (build n m).candidate (h := 0) (fun _ => p) (fun r j a b => r (j,a,b))
    (fun x => BooleanDegree.const 0 (p.val x)) (fun j a b => BooleanDegree.coord (j,a,b)) z i

end
end PolynomialPrivate.ReversiblePath

end

-- Source: PsmLean/PolynomialPrivate/Channel.lean
section
/-! # Parity separation for the cycle channel

The coordinates of a sign vector are bits, with `false` encoding the sign +1.
All sums below are over the complete cube, with no computational uniformity
requirements. The final normalization converts these sums to conditional means. -/
namespace PolynomialPrivate.Channel
noncomputable section
open Finset
open scoped BigOperators

def sign (b : Bool) : ℝ := if b then -1 else 1

variable {m : ℕ}
abbrev Cube (m : ℕ) := Fin m → Bool

def parity (x : Cube m) : ℝ := ∏ i, sign (x i)
def weighted (w : Fin m → ℝ) (x : Cube m) : ℝ := ∑ i, w i * sign (x i)

private theorem sign_cases (b : Bool) : sign b = 1 ∨ sign b = -1 := by cases b <;> simp [sign]
private theorem parity_cases (x : Cube m) : parity x = 1 ∨ parity x = -1 := by
  have h : ∀ s : Finset (Fin m), (∏ i ∈ s, sign (x i)) = 1 ∨ (∏ i ∈ s, sign (x i)) = -1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      rcases ih with h | h <;> rcases sign_cases (x a) with h' | h' <;> simp [h, h']
  exact h univ

/-- Every signed moment is nonnegative, by expanding one factor at a time.
The auxiliary exponent vector accounts for the occurrences of each coordinate. -/
theorem parity_moment_nonneg (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (d : ℕ) :
    0 ≤ ∑ x : Cube m, parity x * weighted w x ^ d := by
  classical
  let chi (e : Fin m → ℕ) (x : Cube m) := ∏ i, sign (x i) ^ e i
  have aux : ∀ d (e : Fin m → ℕ), 0 ≤ ∑ x : Cube m, chi e x * weighted w x ^ d := by
    intro k
    induction k with
    | zero =>
      intro e
      simp only [pow_zero, mul_one, chi]
      rw [← Fintype.prod_sum (fun (i : Fin m) (b : Bool) ↦ sign b ^ e i)]
      apply Finset.prod_nonneg
      intro i _
      rw [Fintype.sum_bool]
      rcases Nat.even_or_odd (e i) with he | he
      · simp [sign, he.neg_one_pow]
      · simp [sign, he.neg_one_pow]
    | succ d ih =>
      intro e
      have hchi (x : Cube m) (j : Fin m) :
          chi (fun i ↦ e i + if i = j then 1 else 0) x = chi e x * sign (x j) := by
        simp only [chi, pow_add, Finset.prod_mul_distrib]
        congr 1
        convert Finset.prod_ite_eq' (M := ℝ) univ j (fun i ↦ sign (x i)) using 1 <;> simp
      calc
        0 ≤ ∑ j : Fin m, w j * ∑ x : Cube m,
            chi (fun i ↦ e i + if i = j then 1 else 0) x * weighted w x ^ d :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (ih _)
        _ = ∑ x : Cube m, chi e x * weighted w x ^ (d + 1) := by
          simp_rw [Finset.mul_sum, hchi]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro x _
          rw [pow_succ, weighted, Finset.mul_sum]
          simp_rw [← mul_assoc, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
  simpa [chi, parity] using aux d (fun _ ↦ 1)

theorem weighted_abs_le (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (x : Cube m) : |weighted w x| ≤ 1 := by
  calc
    _ ≤ ∑ i, |w i * sign (x i)| := Finset.abs_sum_le_sum_abs _ _
    _ = 1 := by
      have e (i : Fin m) : |sign (x i)| = 1 := by rcases sign_cases (x i) with h|h <;> simp [h]
      simpa only [abs_mul, abs_of_nonneg (hw _), e, mul_one] using hsum

/-- For negative parity and even cycle length, both signs occur. -/
private theorem mixed (heven : Even m) (x : Cube m) (hx : parity x = -1) :
    (∃ i, x i = true) ∧ (∃ i, x i = false) := by
  constructor <;> by_contra! h
  · have hf (i : Fin m) : x i = false := by simpa using h i
    norm_num [parity, hf, sign] at hx
  · have ht (i : Fin m) : x i = true := by simpa using h i
    norm_num [parity, ht, sign, heven.neg_one_pow] at hx

private theorem weight_abs_of_mixed (w : Fin m → ℝ) (hmin : ∀ i, 1 / (2 * (m : ℝ)) ≤ w i)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (x : Cube m)
    (hmix : (∃ i, x i = true) ∧ (∃ i, x i = false)) :
    |weighted w x| ≤ 1 - 1 / (m : ℝ) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hmix
  have bound (j : Fin m) (t : ℝ) (heq : ∀ i, 0 ≤ w i + t * (w i * sign (x i)))
      (hj : t * sign (x j) = 1) : 1 / (m : ℝ) ≤ 1 + t * weighted w x := by
    have h := Finset.single_le_sum (f := fun i ↦ w i + t * (w i * sign (x i)))
      (fun i _ ↦ heq i) (mem_univ j)
    rw [Finset.sum_add_distrib, hsum, ← Finset.mul_sum] at h
    change _ ≤ 1 + t * weighted w x at h
    have : t * (w j * sign (x j)) = w j := by calc
      _ = w j * (t * sign (x j)) := by ring
      _ = w j := by rw [hj, mul_one]
    rw [this] at h
    have hh := hmin j
    rw [div_mul_eq_div_div, div_right_comm] at hh
    linarith
  have hn := bound a (-1) (by
    intro i; rcases sign_cases (x i) with h|h <;> rw [h] <;> linarith [hw i]) (by simp [ha, sign])
  have hp := bound b 1 (by
    intro i; rcases sign_cases (x i) with h|h <;> rw [h] <;> linarith [hw i]) (by simp [hb, sign])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- At degree `2m²` the unnormalized difference is at least one half. -/
theorem parity_high_moment (hm : 2 ≤ m) (heven : Even m) (w : Fin m → ℝ)
    (hmin : ∀ i, 1 / (2 * (m : ℝ)) ≤ w i) (hsum : ∑ i, w i = 1) :
    1 / 2 ≤ ∑ x : Cube m, parity x * weighted w x ^ (m * (2 * m)) := by
  classical
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hw (i : Fin m) : 0 ≤ w i := le_trans (by positivity) (hmin i)
  have shrink : (1 - 1 / (m : ℝ)) ^ m ≤ 1 / 2 := by
    calc
      _ ≤ Real.exp (-1) := Real.one_sub_div_pow_le_exp_neg (by linarith)
      _ ≤ _ := by
        rw [Real.exp_neg, ← one_div]
        apply one_div_le_one_div_of_le (by norm_num)
        linarith [Real.add_one_le_exp 1]
  have small (x : Cube m) (hx : parity x = -1) :
      weighted w x ^ (m * (2 * m)) ≤ (1 / 2 : ℝ) ^ (2 * m) := by
    have h := weight_abs_of_mixed _ hmin hw hsum _ (mixed heven x hx)
    calc
      _ ≤ |weighted w x| ^ (m * (2*m)) := by rw [pow_abs]; exact le_abs_self _
      _ = (|weighted w x| ^ m) ^ (2*m) := pow_mul _ _ _
      _ ≤ (1/2 : ℝ) ^ (2*m) := by gcongr; exact (pow_le_pow_left₀ (abs_nonneg _) h _).trans shrink
  have point (x : Cube m) :
      (if x = (fun _ ↦ false) then (1 : ℝ) else 0) - (1/2 : ℝ) ^ (2*m) ≤
        parity x * weighted w x ^ (m * (2*m)) := by
    by_cases hx : x = (fun _ ↦ false)
    · subst x
      simp [parity, weighted, sign, hsum]
    · rw [if_neg hx]
      rcases parity_cases x with he|he
      · rw [he, one_mul]
        have hpow : 0 ≤ weighted w x ^ (m * (2*m)) := by
          rw [show m * (2*m) = (m*m)*2 by ring, pow_mul]
          positivity
        linarith [show 0 ≤ (1/2 : ℝ) ^ (2*m) by positivity]
      · rw [he, neg_one_mul]; linarith [small x he]
  have whole := Finset.sum_le_sum (s := univ) (fun x _ ↦ point x)
  simp only [sum_sub_distrib, sum_ite_eq', mem_univ, if_true, sum_const,
    card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat] at whole
  have powCancel : (2:ℝ)^m * (1/2 : ℝ)^(2*m) = (1/2 : ℝ)^m := by
    rw [show 2*m = m+m by omega, pow_add, ← mul_assoc, ← mul_pow]
    norm_num
  have half : (1/2 : ℝ)^m ≤ 1/2 := by
    have hh := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) 
      (by norm_num : (1/2:ℝ) ≤ 1) (show 1 ≤ m by omega)
    simpa using hh
  rw [powCancel] at whole
  linarith

/-- Uniform binary-input information integrand, in nats. Lean's total
logarithm gives the continuous value to each product `0 * log 0`. -/
def info (z : ℝ) : ℝ :=
  ((1-z) * Real.log (1-z) + (1+z) * Real.log (1+z)) / 2

private theorem info_continuous : Continuous info := by
  exact (((Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).add
    (Real.continuous_mul_log.comp (continuous_const.add continuous_id))).div_const 2)

private lemma one_side_series {z : ℝ} (hz : |z| < 1) :
    HasSum (fun j : ℕ ↦ z^(j+2) / (((j:ℝ)+1)*((j:ℝ)+2)))
      ((1-z)*Real.log (1-z) + z) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one hz
  have ht := (hasSum_nat_add_iff' 1).mpr h
  have hh := (h.mul_left z).sub ht
  convert! hh using 1
  · ext j
    push_cast
    simp only [pow_succ]
    field_simp
    ring
  · simp
    ring

private def coeff (j : ℕ) : ℝ :=
  (1+(-1:ℝ)^(j+2))/(2*((j:ℝ)+1)*((j:ℝ)+2))

private theorem coeff_nonneg (j : ℕ) : 0 ≤ coeff j := by
  rcases Nat.even_or_odd (j+2) with h|h
  · simp only [coeff, h.neg_one_pow]; positivity
  · simp [coeff, h.neg_one_pow]

private theorem info_series {z : ℝ} (hz : |z| < 1) :
    HasSum (fun j ↦ coeff j * z^(j+2)) (info z) := by
  have h := ((one_side_series hz).add
    (one_side_series (z := -z) (by simpa using hz))).mul_left (1/2)
  convert! h using 1
  · ext j
    rw [show -z = (-1:ℝ)*z by ring, mul_pow]
    unfold coeff
    field_simp
  · simp [info]
    ring

private theorem info_ge_moment (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (j : ℕ) :
    coeff j * (∑ x : Cube m, parity x * weighted w x^(j+2)) ≤
      ∑ x : Cube m, parity x * info (weighted w x) := by
  let A : ℝ → ℝ := fun t ↦ (coeff j * t^(j+2)) * (∑ x : Cube m, parity x * weighted w x^(j+2))
  let B : ℝ → ℝ := fun t ↦ ∑ x : Cube m, parity x * info (t * weighted w x)
  have hab : Set.Ioo (0:ℝ) 1 ⊆ {t | A t ≤ B t} := by
    intro t ht
    have hserie (x : Cube m) : |t * weighted w x| < 1 := by
      rw [abs_mul, abs_of_pos ht.1]
      calc
        _ ≤ t * 1 := mul_le_mul_of_nonneg_left (weighted_abs_le _ hw hsum x) ht.1.le
        _ < 1 := by simpa using ht.2
    let term (k : ℕ) : ℝ := (coeff k * t^(k+2)) * ∑ x : Cube m, parity x * weighted w x^(k+2)
    have hterm : HasSum term (B t) := by
      have h := hasSum_sum (s := (univ : Finset (Cube m)))
        (fun x _ ↦ (info_series (hserie x)).mul_left (parity x))
      apply h.congr_fun
      intro k
      unfold term
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [mul_pow]
      ring
    have hnonneg (k : ℕ) : 0 ≤ term k := mul_nonneg
      (mul_nonneg (coeff_nonneg k) (pow_nonneg ht.1.le _)) (parity_moment_nonneg _ hw _)
    change term j ≤ B t
    simpa only [Finset.sum_singleton] using
      sum_le_hasSum ({j} : Finset ℕ) (fun k _ ↦ hnonneg k) hterm
  have ha : Continuous A := by dsimp [A]; fun_prop
  have hb : Continuous B := by
    apply continuous_finsetSum
    intro x _
    exact continuous_const.mul (info_continuous.comp (continuous_id.mul continuous_const))
  have hmem : (1:ℝ) ∈ closure (Set.Ioo (0:ℝ) 1) := by
    rw [closure_Ioo (by norm_num)]
    exact ⟨by norm_num, le_rfl⟩
  have bound := closure_minimal hab (isClosed_le ha hb) hmem
  change A 1 ≤ B 1 at bound
  simpa [A,B] using bound

/-- Per-class mutual information in bits: the likelihood ratios of the two
binary channel inputs relative to the uniform output are `1 ± weighted w x`.
For a nonempty cube each parity class has size `2^(m-1)`. -/
def classInformation (w : Fin m → ℝ) (b : Bool) : ℝ :=
  (2 / ((2:ℝ)^m * Real.log 2)) *
    ∑ x : Cube m, if parity x = sign b then info (weighted w x) else 0

/-- The information separation in §2.2, with a concrete absolute constant. -/
theorem information_gap (hm : 2 ≤ m) (heven : Even m) (w : Fin m → ℝ)
    (hmin : ∀ i, 1 / (2 * (m : ℝ)) ≤ w i) (hsum : ∑ i, w i = 1) :
    1 / (4 * Real.log 2 * (2:ℝ)^m * (m:ℝ)^4) ≤
      classInformation w false - classInformation w true := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hw (i : Fin m) : 0 ≤ w i := le_trans (by positivity) (hmin i)
  let j := m*(2*m)-2
  have hj : j+2 = m*(2*m) := Nat.sub_add_cancel (by nlinarith)
  have hc : coeff j = 1/(((j:ℝ)+1)*((j:ℝ)+2)) := by
    have even : Even (j+2) := ⟨m*m, by rw [hj]; ring⟩
    unfold coeff
    rw [even.neg_one_pow]
    field_simp
    ring
  have h := (mul_le_mul_of_nonneg_left (parity_high_moment hm heven w hmin hsum)
    (coeff_nonneg j)).trans (by simpa only [hj] using info_ge_moment w hw hsum j)
  have hgap : classInformation w false - classInformation w true =
      (2 / ((2:ℝ)^m * Real.log 2)) * ∑ x : Cube m, parity x * info (weighted w x) := by
    unfold classInformation
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rcases parity_cases x with hh|hh <;> norm_num [hh,sign]
  rw [hgap]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
  have hcast : (j:ℝ)+2 = (m:ℝ)*(2*m) := by exact_mod_cast hj
  rw [hc]
  have hp : 0 < (m:ℝ) := by linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : 0 < (2:ℝ)^m := by positivity
  field_simp
  nlinarith [sq_nonneg ((m:ℝ)*(2*m)), hcast]

end
end PolynomialPrivate.Channel

end

-- Source: PsmLean/PolynomialPrivate/Cycle.lean
section
/-! # The two-to-one cycle-labeling map

For an `(n + 1)`-edge cycle we store the first `n` edges as a vector and the
closing edge as one more bit. Boolean addition below is exclusive OR. -/
namespace PolynomialPrivate.Cycle

def pathDiff {n : ℕ} (v : Fin (n + 1) → Bool) (i : Fin n) : Bool :=
  xor (v i.castSucc) (v i.succ)

def tracePath : {n : ℕ} → Bool → (Fin n → Bool) → (Fin (n + 1) → Bool)
  | 0, b, _ => fun _ ↦ b
  | n+1, b, e => Fin.cons b (tracePath (n := n) (xor b (e 0)) (Fin.tail e))

@[simp] theorem trace_zero {n : ℕ} (b : Bool) (e : Fin n → Bool) : tracePath b e 0 = b := by
  cases n <;> simp [tracePath]

theorem pathDiff_trace {n : ℕ} (b : Bool) (e : Fin n → Bool) :
    pathDiff (tracePath b e) = e := by
  induction n generalizing b with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · simp [pathDiff,tracePath]
    · simpa [pathDiff,tracePath,Fin.tail] using congrFun (ih (xor b (e 0)) (Fin.tail e)) i

theorem trace_pathDiff {n : ℕ} (v : Fin (n + 1) → Bool) : tracePath (v 0) (pathDiff v) = v := by
  induction n with
  | zero =>
    funext i
    have : i = 0 := Fin.ext (by omega)
    subst i
    rfl
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · simp
    · have diff_tail : Fin.tail (pathDiff v) = pathDiff (Fin.tail v) := by
        funext u
        rfl
      simp only [tracePath, Fin.cons_succ, diff_tail]
      simpa [pathDiff,Fin.tail] using congrFun (ih (Fin.tail v)) i

/-- A uniformly random labeling gives a uniform vector of open-path
differences and an independent fair initial label. -/
def pathEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) where
  toFun v := (v 0, pathDiff v)
  invFun p := tracePath p.1 p.2
  left_inv := trace_pathDiff
  right_inv := by rintro ⟨b,e⟩; simp [pathDiff_trace]

/-- Parity of the vector of open-path differences. -/
def xorAll : {n : ℕ} → (Fin n → Bool) → Bool
  | 0, _ => false
  | n+1, e => xor (e 0) (xorAll (n := n) (Fin.tail e))

theorem closing_diff {n : ℕ} (v : Fin (n + 1) → Bool) :
    xor (v 0) (v (Fin.last n)) = xorAll (pathDiff v) := by
  induction n with
  | zero => simp [xorAll]
  | succ n ih =>
    have h := ih (Fin.tail v)
    change xor (v 0) (v (Fin.last n).succ) =
      xor (xor (v 0) (v (0 : Fin (n + 1)).succ)) (xorAll (pathDiff (Fin.tail v)))
    rw [← h]
    simp [Fin.tail, ← Bool.xor_assoc]

/-- A prescribed set of edge discrepancies is achievable if and only if its
closing bit gives even total parity. In the achievable case, choosing the
initial vertex identifies the fiber bijectively with one fair bit. -/
def cycleFiberEquiv {n : ℕ} (e : Fin n → Bool) :
    {v : Fin (n + 1) → Bool // pathDiff v = e ∧ xor (v 0) (v (Fin.last n)) = xorAll e} ≃ Bool where
  toFun v := v.1 0
  invFun b := ⟨tracePath b e, pathDiff_trace b e, by rw [closing_diff, pathDiff_trace]⟩
  left_inv v := by apply Subtype.ext; simpa only [← v.property.1] using trace_pathDiff v.1
  right_inv b := trace_zero b e

theorem cycleFiber_card {n : ℕ} (e : Fin n → Bool) :
    Fintype.card {v : Fin (n + 1) → Bool // pathDiff v = e ∧ xor (v 0) (v (Fin.last n)) =
      xorAll e} = 2 := by
  simpa using Fintype.card_congr (cycleFiberEquiv e)

open PolynomialPrivate.Channel

private theorem sign_xor (b c : Bool) : sign (xor b c) = sign b * sign c := by
  cases b <;> cases c <;> norm_num [sign]

private theorem sign_inj : Function.Injective sign := by
  intro b c h; cases b <;> cases c <;> norm_num [sign] at *

private theorem sign_xorAll {n : ℕ} (x : Cube n) : sign (xorAll x) = parity x := by
  induction n with
  | zero => simp [xorAll,sign,parity]
  | succ n ih =>
    rw [xorAll,sign_xor,ih,show parity x = _ from Fin.prod_univ_succ _]
    rfl

/-- Edges in path order, with the closing edge last, including each prescribed
answer bit in the discrepancy. -/
def signedEdges {n : ℕ} (a v : Cube (n + 1)) (i : Fin (n + 1)) : Bool :=
  xor ((Fin.snoc (α := fun _ ↦ Bool) (pathDiff v) (xor (v 0) (v (Fin.last n)))) i) (a i)

private theorem parity_xor {n : ℕ} (a b : Cube n) :
    parity (fun i ↦ xor (a i) (b i)) = parity a * parity b := by
  simp only [parity, sign_xor, Finset.prod_mul_distrib]

private theorem same_parity_last {n : ℕ} (a x : Cube (n + 1)) (hx : parity x = parity a) :
    xor (x (Fin.last n)) (a (Fin.last n)) =
      xorAll (fun i : Fin n ↦ xor (x i.castSucc) (a i.castSucc)) := by
  apply sign_inj
  rw [sign_xorAll,parity_xor,sign_xor]
  have hh := congrArg (fun y ↦ y * parity a) hx
  have sqpar : parity a * parity a = 1 := by
    unfold parity
    rw [← Finset.prod_mul_distrib]
    have (i : Fin (n + 1)) : sign (a i) * sign (a i) = 1 := by cases a i <;> norm_num [sign]
    simp [this]
  change parity x * parity a = parity a * parity a at hh
  rw [sqpar] at hh
  unfold parity at hh ⊢
  rw [Fin.prod_univ_castSucc,Fin.prod_univ_castSucc] at hh
  rcases Bool.eq_false_or_eq_true (x (Fin.last n)) with h|h <;>
    rcases Bool.eq_false_or_eq_true (a (Fin.last n)) with h'|h' <;>
    simp [h,h',sign] at hh ⊢ <;> linarith

/-- Each label vector of the prescribed parity has exactly two preimages,
regardless of the PIR answer string. -/
def signedFiberEquiv {n : ℕ} (a x : Cube (n + 1)) (hx : parity x = parity a) :
    {v : Cube (n + 1) // signedEdges a v = x} ≃ Bool where
  toFun v := v.1 0
  invFun b := by
    let e : Cube n := fun i ↦ xor (x i.castSucc) (a i.castSucc)
    refine ⟨tracePath b e, ?_⟩
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [signedEdges,Fin.snoc_last,closing_diff,pathDiff_trace]
      rw [← same_parity_last a x hx]
      simp
    · simp [signedEdges,Fin.snoc_castSucc,pathDiff_trace,e]
  left_inv v := by
    apply Subtype.ext
    have hd (i : Fin n) := congrFun v.property i.castSucc
    simp only [signedEdges,Fin.snoc_castSucc] at hd
    have ht : (fun i : Fin n ↦ xor (x i.castSucc) (a i.castSucc)) = pathDiff v.1 := by
      funext i
      rw [← hd i]
      simp
    change tracePath (v.1 0) _ = v.1
    rw [ht,trace_pathDiff]
  right_inv b := trace_zero b _

theorem signedEdges_parity {n : ℕ} (a v : Cube (n + 1)) : parity (signedEdges a v) = parity a := by
  unfold signedEdges
  rw [parity_xor]
  have he : parity (Fin.snoc (α := fun _ ↦ Bool) (pathDiff v)
      (xor (v 0) (v (Fin.last n)))) = 1 := by
    rw [closing_diff,parity,Fin.prod_univ_castSucc]
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    rw [← show sign (xorAll (pathDiff v)) = ∏ i, sign (pathDiff v i) from sign_xorAll _]
    cases xorAll (pathDiff v) <;> norm_num [sign]
  rw [he,one_mul]

theorem signedFiber_card {n : ℕ} (a x : Cube (n + 1)) :
    Fintype.card {v : Cube (n + 1) // signedEdges a v = x} =
      if parity x = parity a then 2 else 0 := by
  classical
  split
  · exact (Fintype.card_congr (signedFiberEquiv a x ‹_›)).trans Fintype.card_bool
  · apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun v ↦ ‹parity x ≠ parity a› (v.property ▸ signedEdges_parity a v.1)⟩

end PolynomialPrivate.Cycle

end

-- Source: PsmLean/PolynomialPrivate/ChannelLaw.lean
section
/-! # Binary-input Shannon information of a parity class

The sample space is the full cube. Points outside the designated parity class
have probability zero. `ratio` is the likelihood ratio relative to the output
law for a fair input bit. -/
namespace PolynomialPrivate.Channel
open Finset
noncomputable section

variable {m : ℕ}
private theorem square_sign (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]

private theorem sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> simp [sign]

private theorem square_parity (x : Cube m) : parity x * parity x = 1 := by
  simp [parity, ← Finset.prod_mul_distrib, square_sign]

private theorem parity_sum_zero (hm : 0 < m) : ∑ x : Cube m, parity x = 0 := by
  unfold parity
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) ↦ sign b)]
  simp [sign, Nat.ne_of_gt hm]

/-- Uniform probability on the specified parity class, written on the full cube. -/
def baseMass (a : Bool) (x : Cube m) : ℝ :=
  if parity x = sign a then 2 / (2:ℝ)^m else 0

theorem baseMass_nonneg (a : Bool) (x : Cube m) : 0 ≤ baseMass a x := by
  unfold baseMass; split <;> positivity

private theorem baseMass_formula (a : Bool) (x : Cube m) :
    baseMass a x = (1 + sign a * parity x) / (2:ℝ)^m := by
  have h := square_parity x
  rcases mul_self_eq_one_iff.mp h with hh|hh <;> cases a <;> norm_num [baseMass,sign,hh]

theorem baseMass_sum (hm : 0 < m) (a : Bool) : ∑ x : Cube m, baseMass a x = 1 := by
  simp_rw [baseMass_formula]
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, parity_sum_zero hm]
  simp

def flip (m : ℕ) : Cube m ≃ Cube m where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := by funext i; exact Bool.not_not _
  right_inv x := by funext i; exact Bool.not_not _

private theorem parity_flip (he : Even m) (x : Cube m) : parity (flip m x) = parity x := by
  simp only [parity,flip,Equiv.coe_fn_mk,sign_not, ← neg_one_mul (sign _), Finset.prod_mul_distrib]
  simp [he.neg_one_pow]

private theorem weighted_flip (w : Fin m → ℝ) (x : Cube m) :
    weighted w (flip m x) = -weighted w x := by
  simp [weighted,flip,sign_not,Finset.sum_neg_distrib]

private theorem baseMass_flip (he : Even m) (a : Bool) (x : Cube m) :
    baseMass a (flip m x) = baseMass a x := by rw [baseMass,parity_flip he,baseMass]

/-- Likelihood ratio of the specified binary input against fair-input output. -/
def ratio (w : Fin m → ℝ) (b : Bool) (x : Cube m) : ℝ := 1 + sign b * weighted w x

private theorem ratio_flip (w : Fin m → ℝ) (b : Bool) (x : Cube m) :
    ratio w b (flip m x) = ratio w (!b) x := by rw [ratio, weighted_flip, ratio, sign_not]; ring

theorem ratio_nonneg (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (b : Bool) (x : Cube m) : 0 ≤ ratio w b x := by
  have hh := abs_le.mp (weighted_abs_le _ hw hsum x)
  cases b <;> simp [ratio,sign] <;> linarith [hh.1, hh.2]

theorem fair_input_ratio (w : Fin m → ℝ) (x : Cube m) :
    (ratio w false x + ratio w true x)/2 = 1 := by simp [ratio,sign]; ring

private theorem flip_sum (w : Fin m → ℝ) (he : Even m) (a b : Bool) (g : ℝ → ℝ) :
    (∑ x : Cube m, baseMass a x * g (ratio w (!b) x)) =
      ∑ x : Cube m, baseMass a x * g (ratio w b x) := by
  simpa only [baseMass_flip he, ratio_flip] using
    (flip m).sum_comp (fun x ↦ baseMass a x * g (ratio w b x))

/-- Each fixed input has a normalized output law on the requested parity class. -/
theorem conditionalMass_sum (hm : 0 < m) (he : Even m) (w : Fin m → ℝ) (a b : Bool) :
    ∑ x : Cube m, baseMass a x * ratio w b x = 1 := by
  have h := flip_sum w he a false id
  simp only [Bool.not_false,id_eq] at h
  have h2 : (∑ x : Cube m, baseMass a x * ratio w false x) +
      (∑ x : Cube m, baseMass a x * ratio w true x) = 2 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ x : Cube m, (2:ℝ) * baseMass a x := by
        apply Finset.sum_congr rfl
        intro x _
        rw [← mul_add]
        have hh : ratio w false x + ratio w true x = 2 := by linarith [fair_input_ratio w x]
        rw [hh, mul_comm]
      _ = _ := by rw [← Finset.mul_sum, baseMass_sum hm, mul_one]
  cases b <;> linarith

/-- Expected log likelihood in bits, for the fixed input `b`. Averaging these
two expectations is the Shannon mutual information of a fair binary input. -/
def meanDensity (w : Fin m → ℝ) (a b : Bool) : ℝ :=
  (∑ x : Cube m, baseMass a x * (ratio w b x * Real.log (ratio w b x))) / Real.log 2

theorem fixed_input_information (he : Even m) (w : Fin m → ℝ) (a b : Bool) :
    meanDensity w a b = classInformation w a := by
  have h := flip_sum w he a false (fun z ↦ z * Real.log z)
  simp only [Bool.not_false] at h
  have h2 : meanDensity w a false + meanDensity w a true = 2 * classInformation w a := by
    unfold meanDensity classInformation
    rw [← add_div, ← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    unfold baseMass
    split <;> simp [ratio, sign, info]
    simp only [sub_eq_add_neg]
    ring
  have h' : meanDensity w a true = meanDensity w a false := by unfold meanDensity; rw [h]
  cases b <;> linarith

/-- A fair binary input carries between zero and one bit of mutual information. -/
theorem classInformation_mem_Icc (hm : 0 < m) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (s : Bool) : classInformation w s ∈ Set.Icc 0 1 := by
  have logpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpoint (x : Cube m) : info (weighted w x) ∈ Set.Icc 0 (Real.log 2) := by
    obtain ⟨hlo,hhi⟩ := abs_le.mp (weighted_abs_le w hw hsum x)
    have h1 : 0 ≤ 1-weighted w x := by linarith
    have h2 : 0 ≤ 1+weighted w x := by linarith
    have upper (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 2) : y * Real.log y ≤ y * Real.log 2 := by
      rcases hy.eq_or_lt with h|h
      · simp [← h]
      · exact mul_le_mul_of_nonneg_left (Real.log_le_log h hy') hy
    unfold info
    constructor
    · linarith [Real.self_sub_one_le_mul_log h1, Real.self_sub_one_le_mul_log h2]
    · linarith [upper _ h1 (by linarith), upper _ h2 (by linarith)]
  have repr : classInformation w s =
      (∑ x : Cube m, baseMass s x * info (weighted w x)) / Real.log 2 := by
    rw [classInformation,Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    unfold baseMass
    split <;> ring
  rw [repr]
  constructor
  · exact div_nonneg (sum_nonneg (fun x _ ↦
      mul_nonneg (baseMass_nonneg s x) (hpoint x).1)) logpos.le
  · apply (div_le_iff₀ logpos).mpr
    calc
      _ ≤ ∑ x : Cube m, baseMass s x * Real.log 2 :=
        sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpoint x).2 (baseMass_nonneg s x)
      _ = _ := by rw [← Finset.sum_mul,baseMass_sum hm]

end
end PolynomialPrivate.Channel

end

-- Source: PsmLean/PolynomialPrivate/Slot.lean
section
/-! # The concealed-edge sampler (Sections 2.1 and 4)

A slot uses a shifted uniform query table and uniformly random vertex labels.
Overwriting one label enforces the selected edge instruction. Drawing that
label as well uses one redundant fair bit and leaves the communication bound
unchanged. All expectation identities hold for arbitrary transcript tests. -/
namespace PolynomialPrivate.Slot
noncomputable section
open Finset
open scoped BigOperators

variable {m : ℕ}
abbrev Labels (m : ℕ) := Fin m → Bool

def next (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem next_ne (hm : 2 ≤ m) (i : Fin m) : next i ≠ i := by
  intro h
  have he := congrArg Fin.val h
  change (i.val + 1) % m = i.val at he
  by_cases hk : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt hk] at he
    omega
  · rw [show i.val + 1 = m by omega, Nat.mod_self] at he
    omega

def edge (a : Bool) (i : Fin m) (w : Labels m) : Bool :=
  ((w i).xor (w (next i))).xor a

def flip (i : Fin m) (w : Labels m) : Labels m := Function.update w i (!(w i))

theorem flip_flip (i : Fin m) (w : Labels m) : flip i (flip i w) = w := by
  funext j
  by_cases h : j = i <;> simp [flip, h, Function.update_of_ne]

def flipEquiv (i : Fin m) : Equiv.Perm (Labels m) :=
  ⟨flip i, flip i, flip_flip i, flip_flip i⟩

theorem edge_flip (hm : 2 ≤ m) (a : Bool) (i : Fin m) (w : Labels m) :
    edge a i (flip i w) = !(edge a i w) := by
  simp only [edge, flip, Function.update_self, Function.update_of_ne (next_ne hm i)]
  cases w i <;> cases w (next i) <;> cases a <;> rfl

def forceEdge (a b : Bool) (i : Fin m) (w : Labels m) : Labels m :=
  if edge a i w = b then w else flip i w

theorem enforced (hm : 2 ≤ m) (a b : Bool) (i : Fin m) (w : Labels m) :
    edge a i (forceEdge a b i w) = b := by
  simp only [forceEdge]
  split <;> rename_i h
  · exact h
  · rw [edge_flip hm]
    cases e : edge a i w <;> cases b <;> simp_all

theorem force_density (hm : 2 ≤ m) (a b : Bool) (i : Fin m) (g : Labels m → ℝ) :
    (𝔼 w, g (forceEdge a b i w)) = 𝔼 w, if edge a i w = b then 2 * g w else 0 := by
  let good (w : Labels m) := if edge a i w = b then g w else 0
  have splitTerm (w : Labels m) : g (forceEdge a b i w) = good w + good (flip i w) := by
    simp only [good, forceEdge, edge_flip hm]
    cases edge a i w <;> cases b <;> simp
  have hinv : (𝔼 w, good (flip i w)) = 𝔼 w, good w :=
    Fintype.expect_equiv (flipEquiv i) _ _ (fun _ => rfl)
  simp_rw [splitTerm]
  rw [expect_add_distrib, hinv, ← expect_add_distrib]
  apply expect_congr rfl
  intro w _
  simp only [good]
  split <;> ring

/-- For selected edge i the public answer rule reads the original common tape.
The query-shift permutation moves the input dependence to the sent table. -/
def sample {Y : Type} (shift : Fin m → Equiv.Perm Y) (read : Fin m → Y → Bool)
    (b : Bool) (i : Fin m) (u : Y) (w : Labels m) : Y × Labels m :=
  (shift i u, forceEdge (read i u) b i w)

def answer {Y : Type} (shift : Fin m → Equiv.Perm Y) (read : Fin m → Y → Bool)
    (i : Fin m) (y : Y) := read i ((shift i).symm y)

/-- Exact fixed-edge likelihood identity after changing query variables. -/
theorem sample_density {Y : Type} [Fintype Y] (hm : 2 ≤ m)
    (shift : Fin m → Equiv.Perm Y) (read : Fin m → Y → Bool) (b : Bool) (i : Fin m)
    (g : Y × Labels m → ℝ) :
    (𝔼 u, 𝔼 w, g (sample shift read b i u w)) =
    𝔼 y, 𝔼 w, if edge (answer shift read i y) i w = b then 2 * g (y,w) else 0 := by
  apply Fintype.expect_equiv (shift i)
  intro u
  simpa [sample, answer] using force_density hm (read i u) b i (fun w => g (shift i u,w))

/-- Mixture over the selected edge with any mass function. -/
theorem channel_density {Y : Type} [Fintype Y] (hm : 2 ≤ m)
    (shift : Fin m → Equiv.Perm Y) (read : Fin m → Y → Bool)
    (π : Fin m → ℝ) (b : Bool) (g : Y × Labels m → ℝ) :
    (∑ i, π i * (𝔼 u, 𝔼 w, g (sample shift read b i u w))) =
    𝔼 y, 𝔼 w, (∑ i, if edge (answer shift read i y) i w = b then 2 * π i else 0) * g (y,w) := by
  simp_rw [sample_density hm, Finset.mul_expect, Finset.sum_mul]
  simp only [Finset.expect, NNRat.smul_def]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro y _
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro i _
  split <;> ring

/-- The source of the dyadic edge choice has one point per fair-bit tape. -/
abbrev edgeRange (m : ℕ) := 2 ^ Nat.clog 2 m

def chooseEdge (hm : 0 < m) (r : Fin (edgeRange m)) : Fin m :=
  ⟨r.val % m, Nat.mod_lt _ hm⟩

def frequency (hm : 0 < m) (i : Fin m) : ℝ :=
  ((univ.filter fun r : Fin (edgeRange m) => chooseEdge hm r = i).card : ℝ) / edgeRange m

theorem frequency_sum (hm : 0 < m) : ∑ i, frequency hm i = 1 := by
  simp only [frequency, ← sum_div, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise (f := chooseEdge hm)
    (s := univ) (t := univ) (by simp), card_univ, Fintype.card_fin]
  exact div_self (by positivity)

theorem frequency_lower (hm : 2 ≤ m) (i : Fin m) :
    1 / (2 * (m : ℝ)) ≤ frequency (by omega : 0 < m) i := by
  have hl := Nat.le_pow_clog (b := 2) (by decide) m
  have hr : edgeRange m ≤ 2*m := by
    have h := Nat.pow_pred_clog_lt_self (b := 2) (by decide) (x := m) (by omega)
    cases e : Nat.clog 2 m with
    | zero => simp [edgeRange, e]; omega
    | succ k => simp [e] at h; simp [edgeRange, e, pow_succ]; omega
  have hp : 0 < (univ.filter fun r : Fin (edgeRange m) =>
      chooseEdge (by omega : 0 < m) r = i).card := by
    apply card_pos.mpr
    exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hl⟩, by
      apply mem_filter.mpr
      exact ⟨mem_univ _, Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩⟩
  unfold frequency
  have hpos : 0 < (edgeRange m : ℝ) := by positivity
  calc
    _ ≤ 1 / (edgeRange m : ℝ) := div_le_div_of_nonneg_left (by norm_num) hpos (by exact_mod_cast hr)
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hp) hpos.le

end
end PolynomialPrivate.Slot

end

-- Source: PsmLean/PolynomialPrivate/SlotInformation.lean
section
/-! # Information density of the actual cycle slot

The answer table is arbitrary subject to the exact parity identity of the PIR
scheme at every query value. All bounds refer to the dyadic edge probabilities
obtained from the fixed-length fair-bit sampler. -/
namespace PolynomialPrivate.SlotInformation
open Finset PolynomialPrivate.Channel PolynomialPrivate.Cycle
open scoped BigOperators
noncomputable section

variable {m : ℕ}

/-- Discrepancy vector of the cyclic adjacency rule used by the sampler. -/
def discrepancies (a v : Cube m) (i : Fin m) : Bool := Slot.edge (a i) i v

theorem discrepancies_eq {n : ℕ} (a v : Cube (n + 1)) :
    discrepancies a v = signedEdges a v := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have hl : Slot.next (Fin.last n) = 0 := by
      apply Fin.ext
      simp [Slot.next, Fin.val_last]
    simp [discrepancies, Slot.edge, hl, signedEdges, Bool.xor_comm]
  · have hj : Slot.next j.castSucc = j.succ := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt (by change j.val + 1 < n + 1; omega)
    simp [discrepancies, Slot.edge, hj, signedEdges, pathDiff]

/-- Pushing a uniform cycle labeling through the discrepancy map gives exactly
the uniform law on the specified parity fiber. -/
theorem uniform_discrepancies (hm : 0 < m) (a : Cube m) (s : Bool) (ha : parity a = sign s)
    (g : Cube m → ℝ) :
    (𝔼 v, g (discrepancies a v)) = ∑ x, baseMass s x * g x := by
  cases m with
  | zero => omega
  | succ n =>
    classical
    simp_rw [discrepancies_eq]
    rw [Fintype.expect_eq_sum_div_card,
      ← Fintype.sum_fiberwise' (signedEdges a) g, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Finset.sum_const, Finset.card_univ, signedFiber_card, Fintype.card_fun,
      Fintype.card_fin,Fintype.card_bool, Nat.cast_pow,Nat.cast_ofNat, nsmul_eq_mul,ha]
    unfold baseMass
    split <;> simp
    ring

/-- The likelihood ratio from `Slot.channel_density`, expressed using its
publicly computable answer vector and the realized cycle labels. -/
def slotRatio {Y : Type*} (hm : 0 < m) (answer : Y → Cube m) (b : Bool)
    (t : Y × Cube m) : ℝ :=
  ratio (Slot.frequency hm) b (discrepancies (answer t.1) t.2)

theorem ratio_as_edges (w : Fin m → ℝ) (hsum : ∑ i, w i = 1) (b : Bool) (x : Cube m) :
    ratio w b x = ∑ i, if x i = b then 2*w i else 0 := by
  unfold ratio weighted
  rw [← hsum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases b <;> cases h : x i <;> simp [sign] <;> ring

theorem slotRatio_eq {Y : Type*} (hm : 0 < m) (answer : Y → Cube m) (b : Bool)
    (t : Y × Cube m) :
    slotRatio hm answer b t =
      ∑ i, if Slot.edge (answer t.1 i) i t.2 = b then 2 * Slot.frequency hm i else 0 :=
  ratio_as_edges _ (Slot.frequency_sum hm) _ _

private theorem product_expect {Y W : Type*} [Fintype Y] [Fintype W] (g : Y × W → ℝ) :
    (𝔼 t, g t) = 𝔼 y, 𝔼 w, g (y,w) := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod,
    Nat.cast_mul, ← Finset.sum_div]
  ring

/-- The exact finite hypotheses of the product-channel coding theorem. The
MI is indexed by the answer parity bit (`false` means positive sign parity). -/
theorem slot_statistics {Y : Type*} [Fintype Y] [Nonempty Y] (hm : 2 ≤ m) (he : Even m)
    (answer : Y → Cube m) (s : Bool) (ha : ∀ y, parity (answer y) = sign s) :
    let z := slotRatio (by omega : 0 < m) answer
    let I := classInformation (Slot.frequency (by omega : 0 < m)) s
    (∀ b t, 0 ≤ z b t) ∧ (∀ b, (𝔼 t, z b t) = 1) ∧
    (∀ t, (z false t + z true t) / 2 = 1) ∧
    (∀ b t, 0 < z b t → Real.logb 2 (z b t) ∈ Set.Icc (Real.logb 2 (1/(m:ℝ))) 1) ∧
    (∀ b, (𝔼 t, z b t * Real.logb 2 (z b t)) = I) := by
  let w := Slot.frequency (by omega : 0 < m)
  have hsum : ∑ i, w i = 1 := Slot.frequency_sum _
  have hmin := Slot.frequency_lower hm
  have hw (i) : 0 ≤ w i := le_trans (by positivity) (hmin i)
  dsimp only
  refine ⟨fun b t ↦ ratio_nonneg w hw hsum b _, ?_, fun t ↦ fair_input_ratio w _, ?_, ?_⟩
  · intro b
    rw [product_expect]
    have hy (y : Y) : (𝔼 v : Cube m, slotRatio (by omega) answer b (y,v)) = 1 :=
      (uniform_discrepancies (by omega) _ _ (ha y) (ratio w b)).trans
        (conditionalMass_sum (by omega) he _ _ _)
    simp_rw [hy]; simp
  · intro b t hp
    let x := discrepancies (answer t.1) t.2
    change 0 < ratio w b x at hp
    change Real.logb 2 (ratio w b x) ∈ _
    have hmax := abs_le.mp (weighted_abs_le w hw hsum x)
    have hupper : ratio w b x ≤ 2 := by
      cases b <;> simp [ratio,sign] <;> linarith [hmax.1,hmax.2]
    have hex : ∃ i, x i = b := by
      by_contra! hn
      rw [ratio_as_edges w hsum] at hp
      simp [hn] at hp
    obtain ⟨i,hi⟩ := hex
    have h := Finset.single_le_sum (s := univ) (f := fun j ↦ if x j = b then 2*w j else 0)
      (fun j _ ↦ by
        split
        · exact mul_nonneg (by norm_num) (hw j)
        · rfl) (mem_univ i)
    rw [← ratio_as_edges w hsum, if_pos hi] at h
    have hl : 1/(m:ℝ) ≤ ratio w b x := by
      have hh := hmin i
      change 1/(2*(m:ℝ)) ≤ w i at hh
      rw [div_mul_eq_div_div,div_right_comm] at hh; linarith
    refine ⟨Real.logb_le_logb_of_le (by norm_num) (by positivity) hl, ?_⟩
    simpa [Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)] using
      Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hp hupper
  · intro b
    rw [product_expect]
    have hy (y : Y) :
        (𝔼 v : Cube m, slotRatio (by omega) answer b (y,v) *
          Real.logb 2 (slotRatio (by omega) answer b (y,v))) = classInformation w s := by
      have h := uniform_discrepancies (by omega) _ _ (ha y)
        (fun x ↦ ratio w b x * Real.logb 2 (ratio w b x))
      refine h.trans (Eq.trans ?_ (fixed_input_information he w s b))
      unfold meanDensity Real.logb
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x _
      ring
    simp_rw [hy]; simp [w]

end
end PolynomialPrivate.SlotInformation

end

-- Source: PsmLean/DRE/Masking.lean
section
/-!
# Uniform outer masks for the two-mark DRE

The real seed is uniform on pairs of vectors with the prescribed sum on the
second vector. Translation is a bijection onto the output-specific transcript
fiber. The probability statement projects to the *full ordered pair* of vectors.
-/

namespace TwoMark

section
variable {I K : Type*} [Fintype I] [CommRing K]

/-- Pairs of state and correction vectors satisfying the decoder equation. -/
def OuterFiber (Q : (I → K) → K) (b : K) :=
  { t : (I → K) × (I → K) // ∑ i, t.2 i = Q t.1 - b }

noncomputable instance outerFiberFintype (Q : (I → K) → K) (b : K) [Fintype K] :
    Fintype (OuterFiber Q b) := by
  classical
  unfold OuterFiber
  infer_instance

instance outerFiberNonempty (Q : (I → K) → K) (b : K) [Nonempty I] :
    Nonempty (OuterFiber Q b) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty I›
  refine ⟨⟨(0, fun i => if i = i₀ then Q 0 - b else 0), ?_⟩⟩
  simp

/-- Deterministic full outer transcript for one fixed state and seed. -/
def outerView (Q : (I → K) → K) (grad : (I → K) → I → K)
    (z : I → K) (r : OuterFiber Q 0) : (I → K) × (I → K) :=
  (r.val.1 + z, r.val.2 + fun i => grad r.val.1 i * z i)

/-- The sum of the components of the correction vector is the needed correction. -/
theorem outerView_mem (Q : (I → K) → K) (grad : (I → K) → I → K) (z : I → K) (b : K)
    (h : ∀ a, Q (a + z) = b + Q a + ∑ i, grad a i * z i)
    (r : OuterFiber Q 0) :
    ∑ i, (outerView Q grad z r).2 i = Q (outerView Q grad z r).1 - b := by
  simp only [outerView, Pi.add_apply, Finset.sum_add_distrib, r.property, sub_zero, h]
  abel

/-- Derandomizing the simulator and the encoding gives an explicit bijection. -/
def outerEquiv (Q : (I → K) → K) (grad : (I → K) → I → K) (z : I → K) (b : K)
    (h : ∀ a, Q (a + z) = b + Q a + ∑ i, grad a i * z i) :
    OuterFiber Q 0 ≃ OuterFiber Q b where
  toFun r := ⟨outerView Q grad z r, outerView_mem Q grad z b h r⟩
  invFun t := ⟨(t.val.1 - z, t.val.2 - fun i => grad (t.val.1 - z) i * z i), by
    have hh := h (t.val.1 - z)
    rw [sub_add_cancel] at hh
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, t.property, sub_zero, hh]
    abel⟩
  left_inv r := by
    apply Subtype.ext
    simp [outerView]
  right_inv t := by
    apply Subtype.ext
    simp [outerView]

theorem outer_correct (Q : (I → K) → K) (grad : (I → K) → I → K) (z : I → K) (b : K)
    (h : ∀ a, Q (a + z) = b + Q a + ∑ i, grad a i * z i) (r : OuterFiber Q 0) :
    Q (outerView Q grad z r).1 - ∑ i, (outerView Q grad z r).2 i = b := by
  rw [outerView_mem Q grad z b h r]
  abel

/-- Uniform sampling and relabeling by a bijection commute. -/
theorem map_uniform_equiv {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) : (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext y
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e.symm y)]
  · simp [PMF.uniformOfFintype_apply, Fintype.card_congr e]
  · intro x _ hneq
    have hne : y ≠ e x := fun he => hneq (by simpa using congrArg e.symm he.symm)
    simp [hne]
  · simp

/-- The output-only simulator returns both visible vectors as ordinary vectors. -/
noncomputable def outerSimulator (Q : (I → K) → K) (b : K) [Nonempty I] [Fintype K] :
    PMF ((I → K) × (I → K)) :=
  (PMF.uniformOfFintype (OuterFiber Q b)).map (fun t : OuterFiber Q b => t.val)

/-- Exact equality of the real full outer transcript and the simulator distribution. -/
theorem outer_perfectPrivacy (Q : (I → K) → K) (grad : (I → K) → I → K)
    (z : I → K) (b : K) (h : ∀ a, Q (a + z) = b + Q a + ∑ i, grad a i * z i)
    [Nonempty I] [Fintype K] :
    (PMF.uniformOfFintype (OuterFiber Q 0)).map (outerView Q grad z) = outerSimulator Q b := by
  let e := outerEquiv Q grad z b h
  let π := fun t : OuterFiber Q b => t.val
  calc
    _ = ((PMF.uniformOfFintype (OuterFiber Q 0)).map e).map π :=
      (PMF.map_comp _ _ _).symm
    _ = _ := congrArg (PMF.map π) (map_uniform_equiv e)

end
end TwoMark

end

-- Source: PsmLean/PolynomialPrivate/Protocol.lean
section
/-! # Fair-bit PSMs and the reductions of Section 4

The number of transmitted bits, their owners, and the tape length are public.
An encoder for a position can inspect only its owner's bit and the shared tape.
All costs are worst-case lengths. The function, code and decoder may be nonuniform. -/

namespace PolynomialPrivate

abbrev Bits (n : ℕ) := Fin n → Bool

/-- One uniform tape point for each binary string of the specified length. -/
noncomputable def fair (r : ℕ) : PMF (Bits r) := PMF.uniformOfFintype _

structure Encoding (n : ℕ) where
  coins : ℕ
  width : ℕ
  owner : Fin width → Fin n
  label : Bits coins → Fin width → Bool → Bool
  decode : Bits width → Bool

def Encoding.encode {n : ℕ} (P : Encoding n) (x : Bits n) (r : Bits P.coins) : Bits P.width :=
  fun i => P.label r i (x (P.owner i))

structure Encoding.Perfect {n : ℕ} (P : Encoding n) (f : Bits n → Bool) where
  sim : Bool → PMF (Bits P.width)
  correct : ∀ x r, P.decode (P.encode x r) = f x
  privateLaw : ∀ x, (fair P.coins).map (P.encode x) = sim (f x)

/-- The uniform big-O version of the explicit exponent in Theorem 1.
The multiplier is common to all functions and lengths. -/
def PerfectPSMBound (d : ℕ) : Prop :=
  ∃ A : ℕ, ∀ n (f : Bits n → Bool), ∃ P : Encoding n,
    Nonempty (P.Perfect f) ∧ P.width ≤ A * (n + 2) ^ d ∧ P.coins ≤ A * (n + 2) ^ d

/-- Theorem 1's explicit target. This declaration states the target. -/
def TheoremOne : Prop := PerfectPSMBound 183

namespace Applications

/-- The complete projective garbling, including inactive choices, occupies
two bits per transmitted bit. The public decoder is specific to the function. -/
def labels {n : ℕ} (P : Encoding n) (r : Bits P.coins) : Fin P.width × Bool → Bool :=
  fun p => P.label r p.1 p.2

theorem garbling {n : ℕ} {P : Encoding n} {f : Bits n → Bool} (h : P.Perfect f) (x : Bits n) :
    let select := fun r (i : Fin P.width) => labels P r (i, x (P.owner i))
    (∀ r, P.decode (select r) = f x) ∧ (fair P.coins).map select = h.sim (f x) ∧
      Fintype.card (Fin P.width × Bool) = 2 * P.width := by
  exact ⟨h.correct x, h.privateLaw x, by simp [Nat.mul_comm]⟩

/-- Index zero is Alice's secret. The remaining bit positions can be grouped
among arbitrary senders by having each run its bit encoders. -/
def disclose {n : ℕ} (auth : Bits n → Bool) (x : Bits (n + 1)) :=
  x 0 && auth (fun i => x i.succ)

theorem cds {n : ℕ} {auth : Bits n → Bool} {P : Encoding (n + 1)}
    (h : P.Perfect (disclose auth)) (x : Bits n) (s : Bool) :
    (auth x = true → ∀ r, P.decode (P.encode (Fin.cons s x) r) = s) ∧
    (auth x = false → (fair P.coins).map (P.encode (Fin.cons s x)) = h.sim false) := by
  constructor
  · intro ha r
    simpa [disclose, ha] using h.correct (Fin.cons s x) r
  · intro ha
    simpa [disclose, ha] using h.privateLaw (Fin.cons s x)

/-- Polynomial disclosure follows with exactly the original two resource
bounds evaluated at the input length including the secret. -/
theorem cds_of_psm_bound {d : ℕ} (h : PerfectPSMBound d) :
    ∃ A : ℕ, ∀ n (auth : Bits n → Bool), ∃ P : Encoding (n + 1),
      P.width ≤ A * (n + 3) ^ d ∧ P.coins ≤ A * (n + 3) ^ d ∧
      ∃ Q : PMF (Bits P.width), ∀ x s,
        (auth x = true → ∀ r, P.decode (P.encode (Fin.cons s x) r) = s) ∧
        (auth x = false → (fair P.coins).map (P.encode (Fin.cons s x)) = Q) := by
  obtain ⟨A,hA⟩ := h
  refine ⟨A, fun n auth => ?_⟩
  obtain ⟨P,⟨hp⟩,hc,hr⟩ := hA (n + 1) (disclose auth)
  exact ⟨P,hc,hr,hp.sim false,cds hp⟩

end Applications
end PolynomialPrivate

end

-- Source: PsmLean/PolynomialPrivate/Oracle.lean
section
/-! # One-sided-step PIR interface from Ragavan, Theorem 7.17

A public read function receives uniformly masked monomial tables. The
nonterminal answer gets the earlier tables and its shifted table; we allow it
to ignore the later tables. A terminal answer ignores its own fresh dummy
table. This uniform format also accommodates the parity-padding zero answer.
The extra coordinates for ordered pairs duplicate square-free monomials; the
public read function may ignore them. -/
namespace PolynomialPrivate.Oracle
open Finset
open scoped BigOperators
abbrev Coord (n : ℕ) := Option (Fin n × Fin n)
abbrev Tables (n m : ℕ) := Fin m → Coord n → Bool

def monomial {n : ℕ} (x : Bits n) : Coord n → Bool
  | none => true
  | some (i,j) => x i && x j

def toggle {n m : ℕ} (x : Bits n) (i : Fin m) (u : Tables n m) : Tables n m := fun k j =>
  (u k j).xor (decide (k = i) && monomial x j)

def shift {n m : ℕ} (x : Bits n) (i : Fin m) : Equiv.Perm (Tables n m) :=
  let inv : Function.Involutive (toggle x i) := by
    intro u
    funext k j
    simp [toggle]
  ⟨toggle x i, toggle x i, inv, inv⟩

structure Queries (n m : ℕ) (f : Bits n → Bool) where
  read : Fin m → Tables n m → Bool
  parity : ∀ x y, Channel.parity (fun i => read i (toggle x i y)) = Channel.sign (!(f x))

/-- The external PIR premise in a natural-power form. The factor 10 absorbs
the ceiling and parity padding in m ≤ ceil(log base (8/7) n) + 8. -/
def RagavanPIR : Prop :=
  ∀ n, 0 < n → ∀ f : Bits n → Bool, ∃ m, 2 ≤ m ∧ Even m ∧
    (8/7 : ℝ)^m ≤ 10 * (n+2 : ℝ) ∧ Nonempty (Queries n m f)

theorem length_bound {n m : ℕ} (hn : 0 < n) (h : m ≤ ⌈Real.logb (8 / 7) n⌉₊ + 8) :
    (8/7 : ℝ)^m ≤ 10 * (n+2 : ℝ) := by
  have hb : 1 < (8/7 : ℝ) := by norm_num
  have hx : 0 < (n:ℝ) := by exact_mod_cast hn
  have hlog : 0 ≤ Real.logb (8/7) n := Real.logb_nonneg hb (by exact_mod_cast hn)
  have hcast : (m:ℝ) ≤ Real.logb (8/7) n + 9 := by
    have H : (m:ℝ) ≤ (⌈Real.logb (8 / 7) n⌉₊ : ℝ) + 8 := by exact_mod_cast h
    linarith [Nat.ceil_lt_add_one hlog]
  calc _ = (8/7:ℝ)^(m:ℝ) := (Real.rpow_natCast ..).symm
       _ ≤ (8/7:ℝ)^(Real.logb (8/7) n + 9) := Real.rpow_le_rpow_of_exponent_le hb.le hcast
       _ = (n:ℝ)*(8/7)^9 := by rw [Real.rpow_add (by norm_num),
                                  Real.rpow_logb (by norm_num) (by norm_num) hx]; norm_num
       _ ≤ _ := by nlinarith

end PolynomialPrivate.Oracle

end

-- Source: PsmLean/PolynomialPrivate/CodebookConcentration.lean
section
/-! # Likelihood tails of a product channel

This finite-space form of Hoeffding's inequality is specialized to the
likelihood ratios in Section 2.2. Uniform averages under the reference law are
weighted by the actual channel density. At an impossible transcript the value
of the information density can be set arbitrarily within the bounds.
-/
namespace PolynomialPrivate.Codebook
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

variable {T : Type*} [Fintype T] [Nonempty T]

/-- The moment generating function of a bounded statistic under a normalized
finite channel density, centered at its channel mean. -/
theorem finite_hoeffding_mgf (z X : T → ℝ) (hz : ∀ t, 0 ≤ z t)
    (hn : (𝔼 t, z t) = 1) {a b : ℝ} (hX : ∀ t, X t ∈ Set.Icc a b) (s : ℝ) :
    (𝔼 t, z t * Real.exp (s * (X t - 𝔼 u, z u * X u))) ≤
      Real.exp ((b-a)^2 * s^2 / 8) := by
  classical
  letI : MeasurableSpace T := ⊤
  letI : MeasurableSingletonClass T := ⟨fun _ => trivial⟩
  let p : PMF T := PMF.ofFintype (fun t => ENNReal.ofReal (z t / Fintype.card T)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg, ← Finset.sum_div, ← Fintype.expect_eq_sum_div_card, hn]
    · simp
    · exact fun t _ => div_nonneg (hz t) (by positivity))
  have evalp (t) : (p t).toReal = z t / Fintype.card T := by
    exact ENNReal.toReal_ofReal (div_nonneg (hz t) (by positivity))
  have integral_mean (F : T → ℝ) : (∫ t, F t ∂p.toMeasure) = 𝔼 t, z t * F t := by
    rw [p.integral_eq_sum, Fintype.expect_eq_sum_div_card, sum_div]
    apply sum_congr rfl
    intro t _
    rw [evalp, smul_eq_mul]
    ring
  have h := hasSubgaussianMGF_of_mem_Icc (μ := p.toMeasure) (X := X)
    (Measurable.of_discrete.aemeasurable) (ae_of_all _ hX)
  have hs := h.mgf_le s
  simp only [mgf, integral_mean, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat,
    coe_nnnorm, Real.norm_eq_abs, div_pow, sq_abs] at hs
  convert hs using 1
  congr 1
  ring

omit [Nonempty T] in
/-- Uniform averaging factorizes over the slots of a finite product. -/
theorem product_average {I : Type*} [Fintype I] [DecidableEq I] (F : I → T → ℝ) :
    (𝔼 t : I → T, ∏ i, F i (t i)) = ∏ i, 𝔼 u, F i u := by
  simp only [Fintype.expect_eq_sum_div_card, prod_div_distrib, prod_const, card_univ,
    Fintype.card_fun, Nat.cast_pow, Fintype.prod_sum]

/-- Upper tail under a product of normalized finite densities. -/
theorem upper_tail_sum {L : ℕ} (hL : 0 < L) (z X : Fin L → T → ℝ)
    (hz : ∀ i t, 0 ≤ z i t) (hn : ∀ i, (𝔼 t, z i t) = 1)
    {a b μ d : ℝ} (hw : a < b) (hd : 0 ≤ d)
    (hX : ∀ i t, X i t ∈ Set.Icc a b) (hm : ∀ i, (𝔼 t, z i t * X i t) = μ) :
    (𝔼 t : Fin L → T, if L * (μ + d) ≤ ∑ i, X i (t i) then ∏ i, z i (t i) else 0) ≤
      Real.exp (-(2 * L * d^2) / (b-a)^2) := by
  classical
  let s : ℝ := 4*d / (b-a)^2
  have hs : 0 ≤ s := by dsimp [s]; positivity
  let F := fun (i : Fin L) (t : T) => z i t * Real.exp (s * (X i t - μ))
  have hmg (i : Fin L) : (𝔼 t, F i t) ≤ Real.exp ((b-a)^2*s^2/8) := by
    simpa only [F, hm] using finite_hoeffding_mgf (z i) (X i) (hz i) (hn i) (hX i) s
  have pointwise (t : Fin L → T) :
      (if L * (μ+d) ≤ ∑ i, X i (t i) then ∏ i, z i (t i) else 0) * Real.exp (s*(L*d)) ≤
      ∏ i, F i (t i) := by
    simp only [F, prod_mul_distrib, ← Real.exp_sum]
    split_ifs with h
    · apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => hz i (t i))
      apply Real.exp_le_exp.mpr
      rw [← mul_sum, sum_sub_distrib]
      apply mul_le_mul_of_nonneg_left _ hs
      simpa [mul_add] using (show ↑L*d ≤ (∑ i, X i (t i)) - ↑L*μ by linarith [h])
    · simp only [zero_mul]
      exact mul_nonneg (prod_nonneg fun i _ => hz i (t i)) (Real.exp_pos _).le
  have hh := expect_le_expect (s := univ) (fun t _ => pointwise t)
  rw [← expect_mul, product_average] at hh
  have hp : (∏ i, 𝔼 t, F i t) ≤ ∏ _i : Fin L, Real.exp ((b-a)^2*s^2/8) :=
    prod_le_prod (fun i _ => expect_nonneg fun t _ => mul_nonneg (hz i t) (Real.exp_pos _).le)
      (fun i _ => hmg i)
  have hfin := hh.trans hp
  rw [← Real.exp_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hfin
  apply (le_div_iff₀ (Real.exp_pos _)).2 at hfin
  refine hfin.trans_eq ?_
  rw [← Real.exp_sub]
  congr 1
  dsimp [s]
  field_simp [sub_ne_zero.mpr hw.ne']
  ring


/-- The two fixed-word likelihood bounds. Every positive slot density has
information density between `a` and `b`; zero likelihoods carry no mass.
With `d = Δ / 4` the right-hand side is the paper's Hoeffding bound. -/
theorem product_likelihood_tails {L : ℕ} (hL : 0 < L) (z : Fin L → T → ℝ)
    (hz : ∀ i t, 0 ≤ z i t) (hn : ∀ i, (𝔼 t, z i t) = 1)
    {a b μ d : ℝ} (hw : a < b) (hd : 0 ≤ d)
    (hlog : ∀ i t, 0 < z i t → Real.logb 2 (z i t) ∈ Set.Icc a b)
    (hm : ∀ i, (𝔼 t, z i t * Real.logb 2 (z i t)) = μ) :
    let Z := fun (t : Fin L → T) => ∏ i, z i (t i)
    let p := Real.exp (-(2 * L * d^2) / (b-a)^2)
    (𝔼 t, if (2:ℝ)^(L*(μ+d)) < Z t then Z t else 0) ≤ p ∧
    1 - p ≤ (𝔼 t, if (2:ℝ)^(L*(μ-d)) ≤ Z t then Z t else 0) := by
  classical
  dsimp only
  let X := fun i t => if z i t = 0 then a else Real.logb 2 (z i t)
  have hb (i t) : X i t ∈ Set.Icc a b := by
    dsimp [X]
    split_ifs with h
    · exact ⟨le_rfl, hw.le⟩
    · exact hlog i t ((hz i t).lt_of_ne (Ne.symm h))
  have hm' (i) : (𝔼 t, z i t * X i t) = μ := by
    rw [← hm i]
    apply expect_congr rfl
    intro t _
    by_cases h : z i t = 0 <;> simp [h, X]
  let Z := fun (t : Fin L → T) => ∏ i, z i (t i)
  have nZ (t) : 0 ≤ Z t := prod_nonneg (fun i _ => hz i (t i))
  have sumlog (t) (ht : 0 < Z t) : Real.logb 2 (Z t) = ∑ i, X i (t i) := by
    have hnz := prod_ne_zero_iff.mp (show (∏ i, z i (t i)) ≠ 0 from ht.ne')
    simp [Z, X, hnz, Real.logb_prod univ _ hnz]
  constructor
  · apply le_trans _ (upper_tail_sum hL z X hz hn hw hd hb hm')
    apply expect_le_expect
    intro t _
    change (if _ < Z t then Z t else 0) ≤ if _ then Z t else 0
    split_ifs with h h' h'
    · rfl
    · have hp : 0 < Z t := (Real.rpow_pos_of_pos (by norm_num) _).trans h
      have hlog' := (Real.lt_logb_iff_rpow_lt (by norm_num : (1:ℝ) < 2) hp).2 h
      rw [sumlog t hp] at hlog'
      exact (h' hlog'.le).elim
    · exact nZ t
    · rfl
  · have hb' (i t) : -X i t ∈ Set.Icc (-b) (-a) := ⟨neg_le_neg (hb i t).2, neg_le_neg (hb i t).1⟩
    have hmneg (i) : (𝔼 t, z i t * (-X i t)) = -μ := by
      simp only [mul_neg, expect_neg_distrib, hm']
    have h := upper_tail_sum hL z (fun i t => -X i t) hz hn (neg_lt_neg hw) hd hb' hmneg
    rw [show -a - -b = b-a by ring] at h
    have hnZ : (𝔼 t, Z t) = 1 := by
      simp only [Z, product_average, hn, prod_const_one]
    have hdiff : (𝔼 t, (Z t - (if (2:ℝ)^(L*(μ-d)) ≤ Z t then Z t else 0))) ≤
        (𝔼 t, if ↑L * (-μ + d) ≤ ∑ i, -X i (t i) then Z t else 0) := by
      apply expect_le_expect
      intro t _
      split_ifs with h1 h2 h2
      · simpa using nZ t
      · simp
      · simp
      · by_cases hp : Z t = 0
        · simp [hp]
        · have hp' := lt_of_le_of_ne (nZ t) (Ne.symm hp)
          have hlog' := (Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ) < 2) hp').2 (lt_of_not_ge h1)
          rw [sumlog t hp'] at hlog'
          rw [sum_neg_distrib] at h2
          exfalso
          apply h2
          linarith [hlog']
    rw [expect_sub_distrib, hnZ] at hdiff
    exact sub_le_comm.mp (hdiff.trans h)

end PolynomialPrivate.Codebook

end

-- Source: PsmLean/PolynomialPrivate/Sampling.lean
section
/-! # Likelihood identities for the realized product of fair-tape slots -/
namespace PolynomialPrivate.Sampling
noncomputable section
open Finset Oracle
open scoped BigOperators
variable {S T I : Type} [Fintype S] [Fintype T] [Fintype I]

def HasDensity (sample : S → T) (z : T → ℝ) : Prop :=
  ∀ g : T → ℝ, (𝔼 s, g (sample s)) = 𝔼 t, z t * g t

private theorem avg_sum {K : Type} [Fintype K] (F : K → I → ℝ) :
    (𝔼 k, ∑ i, F k i) = ∑ i, 𝔼 k, F k i := by
  simp only [Fintype.expect_eq_sum_div_card, ← sum_div]
  rw [sum_comm]

private def delta [DecidableEq T] (a b : T) : ℝ := if a = b then 1 else 0

omit [Fintype T] in
private theorem delta_pi [DecidableEq T] (x y : I → T) :
    delta x y = ∏ i, delta (x i) (y i) := by
  classical
  by_cases h : x = y
  · simp [h, delta]
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by simpa [funext_iff] using h
    rw [delta, if_neg h, prod_eq_zero (mem_univ i) (show delta (x i) (y i) = 0 by simp [delta, hi])]

/-- Independent samples multiply likelihoods even for tests that couple all slots. -/
theorem independent [DecidableEq I] [Nonempty S] [Nonempty T] (F : I → S → T) (z : I → T → ℝ)
    (h : ∀ i, HasDensity (F i) (z i)) :
    HasDensity (fun s : I → S => fun i => F i (s i)) (fun t => ∏ i, z i (t i)) := by
  classical
  let sample (s : I → S) := fun i => F i (s i)
  have single (t : I → T) :
      (𝔼 s, delta (sample s) t) = 𝔼 u, (∏ i, z i (u i)) * delta u t := by
    simp_rw [delta_pi (y := t)]
    simp only [sample, ← prod_mul_distrib]
    rw [Codebook.product_average (fun i s => delta (F i s) (t i)),
      Codebook.product_average (fun i u => z i u * delta u (t i))]
    exact prod_congr rfl fun i _ => h i (fun b => delta b (t i))
  intro g
  have expand (u : I → T) : (∑ t, delta u t * g t) = g u := by simp [delta]
  calc _ = 𝔼 s, ∑ t, delta (sample s) t * g t := by simp [expand, sample]
       _ = ∑ t, (𝔼 s, delta (sample s) t) * g t := by rw [avg_sum]; simp_rw [expect_mul]
       _ = ∑ t, (𝔼 u, ((∏ i, z i (u i)) * delta u t) * g t) := by
           simp_rw [single, expect_mul]
       _ = _ := by rw [← avg_sum]; simp_rw [mul_assoc, ← mul_sum, expand]

private theorem prod_expect {A B : Type} [Fintype A] [Fintype B] (g : A × B → ℝ) :
    (𝔼 x, g x) = 𝔼 a, 𝔼 b, g (a,b) := by
  exact (show (𝔼 x : A × B, g (x.1,x.2)) = _ by
    rw [← univ_product_univ, expect_product' _ _ (fun a b => g (a,b))])

variable {n m : ℕ} {f : Bits n → Bool}

abbrev Transcript (n m : ℕ) := Tables n m × Slot.Labels m
abbrev Seed (n m : ℕ) := Fin (Slot.edgeRange m) × Transcript n m

def rawSlot (q : Queries n m f) (hm : 0 < m) (x : Bits n) (b : Bool)
    (s : Seed n m) : Transcript n m :=
  Slot.sample (shift x) q.read b (Slot.chooseEdge hm s.1) s.2.1 s.2.2

def answers (q : Queries n m f) (x : Bits n) (y : Tables n m) (i : Fin m) : Bool :=
  q.read i (toggle x i y)

private theorem modulo_expect (hm : 0 < m) (F : Fin m → ℝ) :
    (𝔼 r, F (Slot.chooseEdge hm r)) = ∑ i, Slot.frequency hm i * F i := by
  classical
  rw [Fintype.expect_eq_sum_div_card, ← Fintype.sum_fiberwise' (Slot.chooseEdge hm) F, sum_div]
  apply sum_congr rfl
  intro i _
  simp [Slot.frequency, Fintype.card_subtype, div_mul_eq_mul_div, nsmul_eq_mul]

theorem rawSlot_density (q : Queries n m f) (hm : 2 ≤ m) (x : Bits n) (b : Bool) :
    HasDensity (rawSlot q (by omega) x b)
      (SlotInformation.slotRatio (by omega) (answers q x) b) := by
  classical
  intro g
  rw [prod_expect, prod_expect]
  change (𝔼 r, 𝔼 s : Transcript n m,
    g (Slot.sample (shift x) q.read b (Slot.chooseEdge _ r) s.1 s.2)) = _
  simp_rw [prod_expect (fun s : Transcript n m => g (Slot.sample _ _ _ _ s.1 s.2))]
  rw [modulo_expect (by omega : 0 < m)
    (fun i => 𝔼 u, 𝔼 w, g (Slot.sample (shift x) q.read b i u w)),
    Slot.channel_density hm]
  simp_rw [SlotInformation.slotRatio_eq]
  rfl

end
end PolynomialPrivate.Sampling

end

-- Source: PsmLean/PolynomialPrivate/Codebook.lean
section
/-!
# Common codebook and input-oblivious decoder

Section 2.3 of *Polynomial communication for private simultaneous messages and
constant-round multiparty computation* (2026-12-10). All averages are uniform
over finite types. Channel outputs are represented by likelihood ratios with
respect to the uniform reference measure on transcripts.
-/

namespace PolynomialPrivate.Codebook

open scoped BigOperators
open Finset

variable {Seed I V T X : Type*}

private theorem avg_prod [Fintype I] [Fintype V] (f : I → V → ℝ) :
    (𝔼 p : I × V, f p.1 p.2) = 𝔼 i, 𝔼 v, f i v := by
  rw [← univ_product_univ, expect_product']

/-- A uniformly chosen member of this finite family gives pairwise independent
uniform words at the indices of the list. -/
structure PairwiseBook [Fintype Seed] [Fintype V] (book : Seed → I → V) : Prop where
  marginal : ∀ (i : I) (f : V → ℝ), (𝔼 s, f (book s i)) = 𝔼 v, f v
  joint : ∀ (i j : I), i ≠ j → ∀ (f g : V → ℝ),
    (𝔼 s, f (book s i) * g (book s j)) = (𝔼 v, f v) * (𝔼 v, g v)

private theorem uniform_coordinate [DecidableEq I] [Fintype I] [Fintype V] [Nonempty V]
    (i : I) (f : V → ℝ) : (𝔼 s : I → V, f (s i)) = 𝔼 v, f v := by
  classical
  calc
    _ = 𝔼 p : V × ({j // j ≠ i} → V), f p.1 :=
      Fintype.expect_equiv (Equiv.funSplitAt i V) _ _ (fun _ => rfl)
    _ = _ := by rw [avg_prod (fun v _ => f v)]; simp

/-- With unrestricted public descriptions one can use full random lists, for
which the required moment identities hold without any coding assumption. -/
theorem fullBooks_pairwise [DecidableEq I] [Fintype I] [Fintype V] [Nonempty V] :
    PairwiseBook (fun (s : I → V) i => s i) := by
  classical
  refine ⟨uniform_coordinate, ?_⟩
  intro i j hij f g
  let j' : {k // k ≠ i} := ⟨j, hij.symm⟩
  calc
    _ = 𝔼 p : V × ({k // k ≠ i} → V), f p.1 * g (p.2 j') :=
      Fintype.expect_equiv (Equiv.funSplitAt i V) _ _ (fun _ => rfl)
    _ = _ := by
      rw [avg_prod (fun (v : V) (s : {k // k ≠ i} → V) => f v * g (s j'))]
      simp_rw [← mul_expect, uniform_coordinate, ← expect_mul]

/-! The affine family. Think of a word in `V` as a column. For binary word
coordinates take `V = Fin L → ZMod 2`, making this map exactly `B u + c`. -/

private theorem uniform_hom {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] (π : G →+ H) (surj : Function.Surjective π) (F : H → ℝ) :
    (𝔼 g, F (π g)) = 𝔼 h, F h := by
  have shift (h : H) : (𝔼 g, F (π g + h)) = 𝔼 g, F (π g) := by
    obtain ⟨a, rfl⟩ := surj h
    apply Fintype.expect_equiv (Equiv.addRight a)
    intro g
    simp
  calc
    _ = 𝔼 h, 𝔼 g, F (π g + h) := by simp only [shift, Fintype.expect_const]
    _ = 𝔼 g, 𝔼 h, F (π g + h) := expect_comm .. 
    _ = _ := by
      refine (expect_congr rfl (fun g _ => ?_)).trans (Fintype.expect_const _)
      exact Fintype.expect_equiv (Equiv.addLeft (π g)) _ _ (fun _ => rfl)

section Affine
variable {K : Type*} [Fintype K] [DecidableEq K] [AddCommGroup V]

/-- Affine evaluation on binary indices from a table of columns and an offset. -/
def affineEval (u : K → Bool) : ((K → V) × V) →+ V where
  toFun s := s.2 + ∑ j, if u j then s.1 j else 0
  map_zero' := by simp
  map_add' a b := by
    change a.2 + b.2 + (∑ j, if u j then a.1 j + b.1 j else 0) = _
    have hd (j : K) : (if u j then a.1 j + b.1 j else 0) =
        (if u j then a.1 j else 0) + (if u j then b.1 j else 0) := by split <;> simp
    simp_rw [hd, sum_add_distrib]
    abel

private theorem affine_spike (u : K → Bool) (j : K) (a b : V) :
    affineEval u (fun k => if k = j then a else 0, b) = b + if u j then a else 0 := by
  change b + ∑ k, (if u k then (if k = j then a else 0) else 0) = _
  congr 1
  rw [sum_eq_single j] <;> simp +contextual

/-- The uniform affine binary codebook has pairwise independent uniform words,
including for non-injective choices of its sampled matrix. -/
theorem affine_pairwise [Fintype V] :
    PairwiseBook (fun (s : (K → V) × V) (u : K → Bool) => affineEval u s) := by
  classical
  constructor
  · intro u f
    refine uniform_hom (affineEval (V := V) u) ?_ f
    intro b
    exact ⟨(0,b), by simp [affineEval]⟩
  · intro u v huv f g
    let π := (affineEval u (V := V)).prod (affineEval v)
    have hπ : Function.Surjective π := by
      obtain ⟨j, hj⟩ : ∃ j, u j ≠ v j := by
        by_contra! h
        exact huv (funext h)
      rintro ⟨a,b⟩
      cases hu : u j <;> cases hv : v j
      · exact (hj (hu.trans hv.symm)).elim
      · refine ⟨(fun k => if k = j then b - a else 0, a), ?_⟩
        apply Prod.ext <;> simp [π, affine_spike, hu, hv]
      · refine ⟨(fun k => if k = j then a - b else 0, b), ?_⟩
        apply Prod.ext <;> simp [π, affine_spike, hu, hv]
      · exact (hj (hu.trans hv.symm)).elim
    calc
      _ = 𝔼 p : V × V, f p.1 * g p.2 := uniform_hom π hπ (fun p => f p.1 * g p.2)
      _ = _ := (avg_prod (fun a b => f a * g b)).trans (Fintype.expect_mul_expect f g).symm

end Affine

section Covering
variable [Fintype Seed] [Fintype I] [Fintype V] [Nonempty Seed] [Nonempty I] [Nonempty V]
variable {book : Seed → I → V}

omit [Nonempty Seed] in
/-- Mean-square fluctuation of the empirical average from a pairwise uniform list. -/
theorem empirical_variance (hb : PairwiseBook book) (f : V → ℝ) :
    (𝔼 s, ((𝔼 i, f (book s i)) - 𝔼 v, f v) ^ 2) =
      (𝔼 v, (f v - 𝔼 w, f w) ^ 2) / Fintype.card I := by
  classical
  let g := fun v => f v - 𝔼 w, f w
  have hg : (𝔼 v, g v) = 0 := by simp [g, expect_sub_distrib]
  have hsq (s : Seed) :
      ((𝔼 i, f (book s i)) - 𝔼 v, f v) ^ 2 =
        𝔼 i, 𝔼 j, g (book s i) * g (book s j) := by
    rw [← Fintype.expect_mul_expect, ← sq]
    simp [g, expect_sub_distrib]
  simp_rw [hsq]
  rw [expect_comm]
  refine (expect_congr rfl (fun i _ => ?_)).trans (Fintype.expect_const _)
  rw [expect_comm, Fintype.expect_eq_sum_div_card]
  congr 1
  rw [sum_eq_single i]
  · exact hb.marginal i (fun v => g v * g v) |>.trans (by simp only [g, sq])
  · intro j _ hji
    rw [hb.joint i j hji.symm, hg, zero_mul]
  · simp

private theorem variance_le_second [Fintype T] [Nonempty T] (f : T → ℝ) :
    (𝔼 t, (f t - 𝔼 s, f s)^2) ≤ 𝔼 t, (f t)^2 := by
  let a := 𝔼 t, f t
  change (𝔼 t, (f t - a)^2) ≤ _
  have hex (t) : (f t - a)^2 = (f t)^2 - f t * (2*a) + a^2 := by ring
  simp_rw [hex]
  rw [expect_add_distrib, expect_sub_distrib, ← expect_mul, Fintype.expect_const]
  change (𝔼 t, (f t)^2) - a * (2*a) + a^2 ≤ _
  nlinarith [sq_nonneg a]

/-- Pointwise truncation estimate, before integration over transcripts. -/
theorem truncated_density_bound (hb : PairwiseBook book) (Z : V → ℝ)
    (hZ : ∀ v, 0 ≤ Z v) (hmean : (𝔼 v, Z v) = 1) {cut : ℝ} (hcut : 0 ≤ cut) :
    (𝔼 s, |(𝔼 i, Z (book s i)) - 1|) ≤
      Real.sqrt (cut / Fintype.card I) + 2 * 𝔼 v, if cut < Z v then Z v else 0 := by
  classical
  let f := fun v => if Z v ≤ cut then Z v else 0
  let d := fun v => if cut < Z v then Z v else 0
  have hsplit (v) : Z v = f v + d v := by simp [f, d]; split_ifs <;> grind
  have hd (v) : 0 ≤ d v := by dsimp [d]; split_ifs <;> first | exact hZ v | exact le_rfl
  have hsecond : (𝔼 v, (f v)^2) ≤ cut := by
    calc
      _ ≤ 𝔼 v, cut * Z v := by
        apply expect_le_expect
        intro v _
        dsimp [f]
        split_ifs with h
        · rw [sq]; exact mul_le_mul_of_nonneg_right h (hZ v)
        · simpa using mul_nonneg hcut (hZ v)
      _ = cut := by rw [← mul_expect, hmean, mul_one]
  let fluct := fun s => (𝔼 i, f (book s i)) - 𝔼 v, f v
  have hvar : (𝔼 s, (fluct s)^2) ≤ cut / Fintype.card I := by
    rw [show (𝔼 s, (fluct s)^2) = _ from empirical_variance hb f]
    exact div_le_div_of_nonneg_right ((variance_le_second f).trans hsecond) (by positivity)
  have hc : (𝔼 s, |fluct s|)^2 ≤ (𝔼 s, (fluct s)^2) := by
    simpa using expect_mul_sq_le_sq_mul_sq univ (fun s => |fluct s|) (fun _ => (1:ℝ))
  have hdev : (𝔼 s, |fluct s|) ≤ Real.sqrt (cut / Fintype.card I) :=
    Real.le_sqrt_of_sq_le (hc.trans hvar)
  have hdecomp : (𝔼 v, f v) + (𝔼 v, d v) = 1 := by
    rw [← expect_add_distrib]; simpa only [← hsplit] using hmean
  have htri (s : Seed) : |(𝔼 i, Z (book s i)) - 1| ≤
      |fluct s| + (𝔼 i, d (book s i)) + (𝔼 v, d v) := by
    have heq : (𝔼 i, Z (book s i)) - 1 =
        (fluct s + (𝔼 i, d (book s i))) - (𝔼 v, d v) := by
      simp_rw [hsplit, expect_add_distrib]
      dsimp [fluct]
      linarith
    rw [heq]
    calc
      _ ≤ |fluct s + (𝔼 i, d (book s i))| + |𝔼 v, d v| := abs_sub _ _
      _ ≤ _ := by
        grw [abs_add_le]
        rw [abs_of_nonneg (expect_nonneg fun i _ => hd (book s i)),
          abs_of_nonneg (expect_nonneg fun v _ => hd v)]
  calc
    _ ≤ _ := expect_le_expect (fun s _ => htri s)
    _ = (𝔼 s, |fluct s|) + (𝔼 v, d v) + (𝔼 v, d v) := by
      rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const,
        expect_comm _ _ (fun s i => d (book s i))]
      simp only [hb.marginal, Fintype.expect_const]
    _ ≤ Real.sqrt (cut / Fintype.card I) + (𝔼 v, d v) + (𝔼 v, d v) := by gcongr
    _ = _ := by dsimp only [d]; ring

/-- Expected total variation bound of §2.3. The upper-tail input is precisely
the integrated discarded likelihood mass. -/
theorem soft_covering [Fintype T] [Nonempty T] (hb : PairwiseBook book)
    (Z : V → T → ℝ) (hZ : ∀ v t, 0 ≤ Z v t)
    (hmean : ∀ t, (𝔼 v, Z v t) = 1) {cut tail : ℝ} (hcut : 0 ≤ cut)
    (htail : (𝔼 t, 𝔼 v, if cut < Z v t then Z v t else 0) ≤ tail) :
    (𝔼 s, (𝔼 t, |(𝔼 i, Z (book s i) t) - 1|) / 2) ≤
      tail + Real.sqrt (cut / Fintype.card I) / 2 := by
  rw [← expect_div, expect_comm]
  have h := expect_le_expect (s := (univ : Finset T)) (fun t _ =>
    truncated_density_bound hb (fun v => Z v t) (fun v => hZ v t) (hmean t) hcut)
  rw [expect_add_distrib, Fintype.expect_const, ← mul_expect] at h
  linarith

end Covering

section Decoding
variable [Fintype I] [Fintype T] [Nonempty I] [Nonempty T]

/-- The full mixture density for one fixed list. Repeated words keep their multiplicity. -/
noncomputable def mixture (list : I → V) (Z : V → T → ℝ) (t : T) : ℝ :=
  𝔼 i, Z (list i) t

/-- Total variation from the uniform reference for a density relative to it. -/
noncomputable def uniformTV (D : T → ℝ) : ℝ := (𝔼 t, |D t - 1|) / 2

/-- Probability mass of the acceptance region under a given density. -/
noncomputable def eventMass (D : T → ℝ) (E : Set T) : ℝ := by
  classical exact 𝔼 t, if t ∈ E then D t else 0

/-- The decoder uses the transcript alone, with the set of candidate one-inputs
and the entire codebook public. -/
def accept (f : X → Bool) (list : I → V) (Z : X → V → T → ℝ) (threshold : ℝ) : Set T :=
  {t | ∃ x i, f x = true ∧ threshold ≤ Z x (list i) t}

private theorem event_le_uniform_add_tv (D : T → ℝ) (E : Set T) (hD : (𝔼 t, D t) = 1) :
    eventMass D E ≤ eventMass (fun _ => 1) E + uniformTV D := by
  classical
  have h (t : T) : (if t ∈ E then D t else 0) - (if t ∈ E then (1:ℝ) else 0) ≤
      ((D t - 1) + |D t - 1|) / 2 := by
    split_ifs
    · linarith [le_abs_self (D t - 1)]
    · linarith [neg_le_abs (D t - 1)]
  have h' := expect_le_expect (s := univ) (fun t _ => h t)
  rw [expect_sub_distrib, ← expect_div, expect_add_distrib, expect_sub_distrib, hD,
    Fintype.expect_const] at h'
  unfold eventMass uniformTV
  linarith

omit [Nonempty I] [Nonempty T] in
/-- Markov's inequality summed over candidate inputs and indices. -/
theorem decoder_reference [Fintype X] (f : X → Bool) (list : I → V)
    (Z : X → V → T → ℝ) (hn : ∀ x v t, 0 ≤ Z x v t)
    (hnorm : ∀ x v, (𝔼 t, Z x v t) = 1) {threshold : ℝ} (hp : 0 < threshold) :
    eventMass (fun _ => 1) (accept f list Z threshold) ≤
      (Fintype.card X : ℝ) * Fintype.card I / threshold := by
  classical
  have h (t : T) : (if t ∈ accept f list Z threshold then (1:ℝ) else 0) * threshold ≤
      ∑ x, ∑ i, Z x (list i) t := by
    split_ifs with ht
    · obtain ⟨x, i, _, hx⟩ := ht
      simp only [one_mul]
      exact hx.trans ((single_le_sum (fun j _ => hn x (list j) t) (mem_univ i)).trans
        (single_le_sum (fun x _ => sum_nonneg (fun j _ => hn x (list j) t)) (mem_univ x)))
    · simpa using sum_nonneg (fun x (_ : x ∈ (univ : Finset X)) =>
        sum_nonneg (fun i (_ : i ∈ (univ : Finset I)) => hn x (list i) t))
  apply (le_div_iff₀ hp).2
  unfold eventMass
  rw [expect_mul]
  refine (expect_le_expect (fun t _ => h t)).trans_eq ?_
  simp_rw [expect_sum_comm, hnorm]
  simp

omit [Nonempty T] in
/-- Acceptance on a one-input, from the lower tail of its genuine-word likelihood. -/
theorem decoder_one (f : X → Bool) (list : I → V) (Z : X → V → T → ℝ)
    (hn : ∀ x v t, 0 ≤ Z x v t) {x : X} (hx : f x = true) {threshold p : ℝ}
    (htail : ∀ v, 1 - p ≤ eventMass (Z x v) {t | threshold ≤ Z x v t}) :
    1 - p ≤ eventMass (mixture list (Z x)) (accept f list Z threshold) := by
  classical
  let E := accept f list Z threshold
  have he (i : I) : 1 - p ≤ eventMass (Z x (list i)) E := by
    apply (htail (list i)).trans
    apply expect_le_expect
    intro t _
    by_cases h : threshold ≤ Z x (list i) t
    · have ht : t ∈ E := ⟨x, i, hx, h⟩
      simp [Set.mem_setOf_eq, h, ht]
    · simp only [Set.mem_setOf_eq, if_neg h]
      split_ifs <;> first | exact hn .. | exact le_rfl
  refine (le_expect univ_nonempty (fun i _ => he i)).trans_eq ?_
  unfold eventMass mixture
  rw [expect_comm]
  apply expect_congr rfl
  intro t _
  by_cases ht : t ∈ E <;> simp only [ht, if_true, if_false, expect_const_zero, E] at *

/-- False-positive probability on a zero-input, using its TV estimate and the
single public acceptance event. -/
theorem decoder_zero [Fintype X] (f : X → Bool) (list : I → V)
    (Z : X → V → T → ℝ) (hn : ∀ x v t, 0 ≤ Z x v t)
    (hnorm : ∀ x v, (𝔼 t, Z x v t) = 1) (x : X) {threshold : ℝ} (hp : 0 < threshold) :
    eventMass (mixture list (Z x)) (accept f list Z threshold) ≤
      (Fintype.card X : ℝ) * Fintype.card I / threshold + uniformTV (mixture list (Z x)) := by
  apply (event_le_uniform_add_tv _ _ ?_).trans
  · gcongr; exact decoder_reference f list Z hn hnorm hp
  · unfold mixture
    rw [expect_comm]
    simp only [hnorm, Fintype.expect_const]

end Decoding

/-- One deterministic list simultaneously covers every zero-input, with
the number of zero-inputs multiplying the per-input expected TV bound. -/
theorem common_codebook [Fintype I] [Fintype V] [Fintype T] [Fintype X]
    [Nonempty I] [Nonempty T] [Nonempty V] [Fintype Seed] [Nonempty Seed]
    {book : Seed → I → V} (hb : PairwiseBook book) (f : X → Bool) (Z : X → V → T → ℝ)
    (hZ : ∀ x v t, 0 ≤ Z x v t) (hmean : ∀ x, f x = false → ∀ t, (𝔼 v, Z x v t) = 1)
    {cut tail : ℝ} (hcut : 0 ≤ cut)
    (htail : ∀ x, f x = false → (𝔼 t, 𝔼 v, if cut < Z x v t then Z x v t else 0) ≤ tail) :
    ∃ s, ∀ x, f x = false → uniformTV (mixture (book s) (Z x)) ≤
      (Fintype.card {x // f x = false} : ℝ) *
        (tail + Real.sqrt (cut / Fintype.card I) / 2) := by
  classical
  let err := fun (s : Seed) (x : {x // f x = false}) => uniformTV (mixture (book s) (Z x))
  have h : (𝔼 s, ∑ x, err s x) ≤
      ∑ _x : {x // f x = false}, (tail + Real.sqrt (cut / Fintype.card I) / 2) := by
    rw [expect_sum_comm]
    exact sum_le_sum (fun x _ => soft_covering hb _ (hZ x) (hmean x x.2) hcut (htail x x.2))
  obtain ⟨s, _, hs⟩ := exists_le_of_expect_le univ_nonempty h
  refine ⟨s, fun x hx => ?_⟩
  have hx' := single_le_sum (s := univ) (f := err s)
    (fun j _ => show 0 ≤ (𝔼 t, |(mixture (book s) (Z j) t) - 1|) / 2 by positivity)
    (mem_univ (⟨x,hx⟩ : {x // f x = false}))
  exact hx'.trans (hs.trans_eq (by simp [mul_add]))

/-- The common public affine list and transcript-only decoder, with simultaneous
worst-input privacy and correctness bounds. The inputs are the upper and
lower likelihood tails of Sections 2.2–2.3. The thresholds are written on the
likelihood scale, so zero likelihood requires no logarithm convention. -/
theorem affine_common_decoder {k L : ℕ} [Fintype X] [Fintype T] [Nonempty T]
    (f : X → Bool) (Z : X → (Fin L → ZMod 2) → T → ℝ)
    (hn : ∀ x v t, 0 ≤ Z x v t) (norm : ∀ x v, (𝔼 t, Z x v t) = 1)
    (uniform : ∀ x, f x = false → ∀ t, (𝔼 v, Z x v t) = 1)
    {cut threshold p : ℝ} (hcut : 0 ≤ cut) (hthreshold : 0 < threshold)
    (upper : ∀ x, f x = false → (𝔼 t, 𝔼 v, if cut < Z x v t then Z x v t else 0) ≤ p)
    (lower : ∀ x, f x = true → ∀ v, 1 - p ≤ eventMass (Z x v) {t | threshold ≤ Z x v t}) :
    ∃ s : (Fin k → Fin L → ZMod 2) × (Fin L → ZMod 2),
      let list := fun (u : Fin k → Bool) => affineEval u s
      let E := accept f list Z threshold
      let δ := (Fintype.card {x // f x = false} : ℝ) * (p + Real.sqrt (cut / 2^k) / 2)
      (∀ x, f x = false → uniformTV (mixture list (Z x)) ≤ δ ∧
        eventMass (mixture list (Z x)) E ≤ (Fintype.card X : ℝ) * 2^k / threshold + δ) ∧
      (∀ x, f x = true → 1 - p ≤ eventMass (mixture list (Z x)) E) := by
  obtain ⟨s, hs⟩ := common_codebook (affine_pairwise (K := Fin k) (V := Fin L → ZMod 2))
    f Z hn uniform hcut upper
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat] at hs
  refine ⟨s, ?_, ?_⟩
  · intro x hx
    refine ⟨hs x hx, ?_⟩
    have h := decoder_zero f (fun (u : Fin k → Bool) => affineEval u s) Z hn norm x hthreshold
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
      Nat.cast_ofNat] at h
    exact h.trans (add_le_add_right (hs x hx) _)
  · intro x hx
    exact decoder_one f _ Z hn hx (lower x hx)

end PolynomialPrivate.Codebook

end

-- Source: PsmLean/PolynomialPrivate/ReversibleSlot.lean
section
/-! A signed-cycle slot built from a reversible path. Only the chosen row
is inverted. Every sender can produce a fixed part of that row. The selected
edge label uses the original tape and the public target polynomial. -/
namespace PolynomialPrivate.ReversibleSlot
open Ragavan ReversibleRows ReversiblePath Finset Channel
open scoped BigOperators
noncomputable section

def bit : Bool ≃ F where
  toFun b := if b then 1 else 0
  invFun z := decide (z ≠ 0)
  left_inv b := by cases b <;> decide
  right_inv z := by fin_cases z <;> rfl

theorem bit_xor (a b : Bool) : bit (a ^^ b) = bit a + bit b := by
  cases a <;> cases b <;> decide

def address {n : ℕ} (x : Bits n) : Input n := fun j => bit (x j)

abbrev Tables (n d : ℕ) := Tape n (edges d)
abbrev View (n d : ℕ) := Tables n d × Slot.Labels (edges d)
abbrev Seed (n d : ℕ) := Fin (Slot.edgeRange (edges d)) × View n d

variable {n d : ℕ}

def read (g : low (Fin n) d) (i : Fin (edges d)) (t : Tables n d) :=
  bit.symm ((evenProgram n d).read g i t)

def answers (g : low (Fin n) d) (x : Bits n) (t : Tables n d) (i : Fin (edges d)) :=
  read g i (shift (address x) i t)

private theorem sign_sum {b : ℕ} (u : Fin b → F) :
    parity (fun i => bit.symm (u i)) = sign (bit.symm (∑ i,u i)) := by
  have addSign (a b : F) : sign (bit.symm (a+b)) = sign (bit.symm a) * sign (bit.symm b) := by
    obtain ⟨a,rfl⟩ := bit.surjective a
    obtain ⟨b,rfl⟩ := bit.surjective b
    rw [← bit_xor]
    simp only [Equiv.symm_apply_apply]
    cases a <;> cases b <;> norm_num [sign]
  have H (s : Finset (Fin b)) :
      (∏ i ∈ s,sign (bit.symm (u i))) = sign (bit.symm (∑ i ∈ s,u i)) := by
    induction s using Finset.induction_on with
    | empty => simp [bit,sign]
    | insert i s hi ih => rw [prod_insert hi,sum_insert hi,ih,addSign]
  exact H _

theorem parity_answers (g : low (Fin n) d) (x : Bits n) (t : Tables n d) :
    parity (answers g x t) = sign (bit.symm (g.val (address x))) := by
  rw [← (evenProgram n d).parity g (address x) t]
  exact sign_sum _

/-- The joint transmitted row array, with the original query law at every edge. -/
def visible (x : Bits n) (i : Fin (edges d)) : Equiv.Perm (Tables n d) :=
  (shift (address x) i).symm

theorem visible_apply (x : Bits n) (i j : Fin (edges d)) (t : Tables n d) :
    visible x i t j = if j = i then inverse (address x) (t j) else t j := by
  by_cases h : j = i <;> simp [visible,shift,h,perm]

/-- Holding sender a's bit fixed preserves *every* coordinate assigned to a. -/
theorem visible_local {x y : Bits n} (a : Fin n) (h : x a = y a) (i j : Fin (edges d))
    (t : Tables n d) : visible x i t j a = visible y i t j a := by
  simp only [visible_apply]
  split
  · exact inverse_local _ _ _ a (congrArg bit h)
  · rfl

def sample (g : low (Fin n) d) (x : Bits n) (b : Bool) (r : Seed n d) : View n d :=
  let i := Slot.chooseEdge (Nat.zero_lt_succ _) r.1
  Slot.sample (visible x) (read g) b i r.2.1 r.2.2

/-- The physical finite experiment realizes precisely the likelihood ratios
used in the cycle codebook. The front row transform is a permutation for
each actual address and each fixed selected index. -/
theorem density (g : low (Fin n) d) (x : Bits n) (b : Bool) :
    Sampling.HasDensity (sample g x b) (SlotInformation.slotRatio (Nat.zero_lt_succ _)
      (answers g x) b) := by
  classical
  let m := edges d
  have hm : 2 ≤ m := (edge_bounds d).1
  have hp : 0 < m := Nat.zero_lt_succ _
  intro f
  let G (i : Fin m) := 𝔼 v : View n d, f (Slot.sample (visible x) (read g) b i v.1 v.2)
  have avg {A B : Type} [Fintype A] [Fintype B] (k : A × B → ℝ) :
      (𝔼 t, k t) = 𝔼 a, 𝔼 c, k (a,c) := by
    rw [← univ_product_univ,expect_product' _ _ (fun a c => k (a,c))]
  rw [avg]
  change (𝔼 j, G (Slot.chooseEdge hp j)) = _
  have freq : (𝔼 j, G (Slot.chooseEdge hp j)) = ∑ i, Slot.frequency hp i * G i := by
    rw [Fintype.expect_eq_sum_div_card, ← Fintype.sum_fiberwise' (Slot.chooseEdge hp) G, sum_div]
    apply sum_congr rfl; intro i _
    simp [Slot.frequency,Fintype.card_subtype,div_mul_eq_mul_div,nsmul_eq_mul]
  rw [freq,avg]
  have hg (i : Fin m) : G i =
      𝔼 t, 𝔼 w, f (Slot.sample (visible x) (read g) b i t w) := avg _
  simp_rw [hg]
  have hd := Slot.channel_density hm (visible x) (read g) (Slot.frequency hp) b f
  simp_rw [SlotInformation.slotRatio_eq]
  rw [hd]
  rfl

/-- Coordinates of every row and vertex label in a full array of slots. -/
abbrev Wires (n d L : ℕ) := Fin L × ((Fin (edges d) × Fin n × Fin n) ⊕ Fin (edges d))

def unpack {L : ℕ} (r : Wires n d L → F) (l : Fin L) : View n d :=
  (fun j a b => r (l,.inl (j,a,b)),fun i => bit.symm (r (l,.inr i)))

/-- Each candidate test, even a nonlinear likelihood threshold, reads just
one discrepancy bit per edge per slot. Its degree is bounded in the actual
row and label bits. -/
theorem test_degree {L : ℕ} (g : low (Fin n) d) (x : Bits n)
    (test : (Fin L × Fin (edges d) → F) → F) :
    LowDegree ((L*edges d)*max 1 (4*d)) (fun r : Wires n d L → F => test (fun li =>
      bit (SlotInformation.discrepancies (answers g x (unpack r li.1).1)
        (unpack r li.1).2 li.2))) := by
  have ht : LowDegree (L*edges d) test := of_depends univ (by simp) test
    (fun _ _ H => congrArg test (funext (fun i => H i (mem_univ _))))
  apply BooleanDegree.substs ht
  rintro ⟨l,i⟩
  have ha := (evenProgram n d).candidate (h := 0) (fun _ => g)
    (fun (r : Wires n d L → F) => (unpack r l).1)
    (fun z => BooleanDegree.const 0 (g.val z))
    (fun j a b => BooleanDegree.coord (l,Sum.inl (j,a,b))) (address x) i
  simp only [zero_add] at ha
  simp only [SlotInformation.discrepancies,Slot.edge,bit_xor,unpack,answers,read,Equiv.apply_symm_apply]
  refine (low _ _).add_mem ((low _ _).add_mem ?_ ?_) (BooleanDegree.weaken ha (le_max_right ..))
  · exact BooleanDegree.weaken (BooleanDegree.coord (l,Sum.inr i)) (le_max_left ..)
  · exact BooleanDegree.weaken (BooleanDegree.coord (l,Sum.inr (Slot.next i))) (le_max_left ..)

/-- Exactly the disjunction tried by an inner codebook decoder, with one
low-degree witness per candidate and listed word. -/
theorem accept_witnesses {L : ℕ} {K : Type} (g : low (Fin n) d)
    (authorize : Bits n → Bool) (book : K → Fin L → Bool) (threshold : ℝ) :
    ∃ J : Bits n → K → Ragavan.Poly (Wires n d L),
      (∀ x k, LowDegree ((L*edges d)*max 1 (4*d)) (J x k)) ∧
      ∀ r, (unpack r ∈ Codebook.accept authorize book (fun x v t =>
        ∏ l, SlotInformation.slotRatio (Nat.zero_lt_succ _) (answers g x) (v l) (t l))
        threshold) ↔ ∃ x k, J x k r ≠ 0 := by
  classical
  let test (x : Bits n) (k : K) (v : Fin L × Fin (edges d) → F) : F :=
    if authorize x = true ∧ threshold ≤ ∏ l, ratio (Slot.frequency (Nat.zero_lt_succ (depth d)))
      (book k l) (fun i => bit.symm (v (l,i))) then 1 else 0
  let J (x : Bits n) (k : K) (r : Wires n d L → F) :=
    test x k (fun li => bit (SlotInformation.discrepancies (answers g x (unpack r li.1).1)
      (unpack r li.1).2 li.2))
  refine ⟨J,fun x k => test_degree g x (test x k), fun r => ?_⟩
  simp only [Codebook.accept,Set.mem_setOf_eq,J,test,Equiv.symm_apply_apply,
    SlotInformation.slotRatio,ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not]

end
end PolynomialPrivate.ReversibleSlot

end

-- Source: PsmLean/PolynomialPrivate/Repair.lean
section
/-!
# Dyadic transcript repair (Section 3)

All masses here are **integer tape counts**. In an output fiber, a pruned law
has total count `D = 2^r`. The common law is stored with denominator `M*D`,
where `M` is the number of possible input guesses. The correction has the
original denominator `D`, so it can be sampled using the same number of fair
bits. We work with any finite uniform tape for the counting statements.
-/

namespace PolynomialPrivate.Repair

open Finset
open scoped BigOperators

variable {X R T : Type*} [Fintype X] [Fintype R] [Fintype T]

/-- A count under a uniform tape. -/
noncomputable def eventCount (v : R → T) (A : Finset T) : ℕ := by
  classical exact (univ.filter fun r => v r ∈ A).card

/-- A single public set of tapes to replace, shared by all the senders. -/
noncomputable def badTapes (v : X → R → T) (D : T → Bool) (f : X → Bool) : Finset R := by
  classical exact univ.biUnion fun x => univ.filter fun r => D (v x r) ≠ f x

omit [Fintype T] in
theorem mem_badTapes (v : X → R → T) (D : T → Bool) (f : X → Bool) (r : R) :
    r ∈ badTapes v D f ↔ ∃ x, D (v x r) ≠ f x := by
  classical simp [badTapes]

theorem badTapes_bound (v : X → R → T) (D : T → Bool) (f : X → Bool) (E : ℕ)
    (herr : ∀ x, eventCount (v x) (univ.filter fun t => D t ≠ f x) ≤ E) :
    (badTapes v D f).card ≤ Fintype.card X * E := by
  classical
  calc
    _ ≤ ∑ x : X, (univ.filter fun r => D (v x r) ≠ f x).card := card_biUnion_le
    _ ≤ ∑ _x : X, E := sum_le_sum fun x _ => by simpa [eventCount] using herr x
    _ = _ := by simp

omit [Fintype T] in
theorem exists_good_tape (v : X → R → T) (D : T → Bool) (f : X → Bool)
    (h : (badTapes v D f).card < Fintype.card R) : ∃ r, r ∉ badTapes v D f := by
  classical
  by_contra! hevery
  have hall : badTapes v D f = univ := eq_univ_of_forall hevery
  simp [hall] at h

noncomputable def pruneTape (bad : Finset R) (good r : R) : R := by
  classical exact if r ∈ bad then good else r

omit [Fintype T] in
theorem prune_correct (v : X → R → T) (D : T → Bool) (f : X → Bool)
    (good : R) (hg : good ∉ badTapes v D f) (x : X) (r : R) :
    D (v x (pruneTape (badTapes v D f) good r)) = f x := by
  classical
  have hok (s : R) (hs : s ∉ badTapes v D f) : D (v x s) = f x := by
    by_contra hh
    exact hs ((mem_badTapes v D f s).2 ⟨x, hh⟩)
  by_cases h : r ∈ badTapes v D f
  · simpa [pruneTape, h] using hok good hg
  · simpa [pruneTape, h] using hok r h

omit [Fintype T] in
/-- Coupling on the same tape costs at most the cardinality of the disagreement set. -/
theorem eventCount_change (v w : R → T) (bad : Finset R) (agree : ∀ r ∉ bad, v r = w r)
    (A : Finset T) : eventCount v A ≤ eventCount w A + bad.card := by
  classical
  change (univ.filter fun r => v r ∈ A).card ≤ (univ.filter fun r => w r ∈ A).card + _
  refine (card_le_card (t := (univ.filter fun r => w r ∈ A) ∪ bad) ?_).trans (card_union_le _ _)
  intro r h
  by_cases hr : r ∈ bad
  · exact mem_union_right _ hr
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, agree r hr ▸ (mem_filter.mp h).2⟩)

omit [Fintype T] in
/-- Pairwise event distance rises by at most twice the mass of the changed tapes. -/
theorem eventCount_pruned_pair (v w : R → T) (bad : Finset R) (good : R) (d : ℕ)
    (h : ∀ A, eventCount v A ≤ eventCount w A + d) (A : Finset T) :
    eventCount (v ∘ pruneTape bad good) A ≤
      eventCount (w ∘ pruneTape bad good) A + (d + 2 * bad.card) := by
  classical
  have h₁ := eventCount_change (v ∘ pruneTape bad good) v bad
    (fun r hr => by simp [pruneTape, hr]) A
  have h₂ := eventCount_change w (w ∘ pruneTape bad good) bad
    (fun r hr => by simp [pruneTape, hr]) A
  have h₃ := h A
  omega

/-- Histogram of a uniform finite tape. -/
noncomputable def hist (v : R → T) (t : T) : ℕ := by
  classical exact (univ.filter fun r => v r = t).card

omit [Fintype T] in
theorem sum_hist_on (v : R → T) (A : Finset T) :
    ∑ t ∈ A, hist v t = eventCount v A := by
  classical
  simpa [hist, eventCount] using (sum_card_fiberwise_eq_card_filter (s := (univ : Finset R))
    (t := A) (g := v))

theorem sum_hist (v : R → T) : ∑ t, hist v t = Fintype.card R := by
  classical simpa [eventCount] using sum_hist_on v univ

/-- The integer positive-part formula for the total variation bound follows by
testing the event on which the first histogram exceeds the second. -/
theorem sum_hist_excess_le (v w : R → T) (d : ℕ)
    (h : ∀ A, eventCount v A ≤ eventCount w A + d) :
    ∑ t, (hist v t - hist w t) ≤ d := by
  classical
  let A := univ.filter fun t => hist w t < hist v t
  have heq : ∑ t, (hist v t - hist w t) = ∑ t ∈ A, (hist v t - hist w t) := by
    symm
    apply sum_subset (subset_univ _)
    intro t _ ht
    have : ¬ hist w t < hist v t := by simpa [A] using ht
    omega
  have hcancel : (∑ t ∈ A, (hist v t - hist w t)) + ∑ t ∈ A, hist w t = ∑ t ∈ A, hist v t := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro t ht
    exact Nat.sub_add_cancel (Nat.le_of_lt ((mem_filter.mp ht).2))
  have hd := h A
  rw [← sum_hist_on, ← sum_hist_on] at hd
  omega

/-- On a nonempty output fiber, bound the total of its pointwise maximal histogram. -/
theorem envelope_bound (P : X → T → ℕ) (z : X) (D d : ℕ)
    (hmass : ∑ t, P z t = D) (hpair : ∀ x, ∑ t, (P x t - P z t) ≤ d) :
    ∑ t, univ.sup (fun x => P x t) ≤ D + (Fintype.card X - 1) * d := by
  classical
  let s := (univ : Finset X).erase z
  have hpoint (t : T) : univ.sup (fun x => P x t) ≤ P z t + ∑ x ∈ s, (P x t - P z t) := by
    refine Finset.sup_le fun x _ => ?_
    by_cases hx : x = z
    · subst x; omega
    · have hh := single_le_sum (f := fun y => P y t - P z t) (fun i _ => Nat.zero_le _)
          (show x ∈ s by simpa [s] using hx)
      omega
  calc
    _ ≤ ∑ t, (P z t + ∑ x ∈ s, (P x t - P z t)) := sum_le_sum fun t _ => hpoint t
    _ = D + ∑ x ∈ s, ∑ t, (P x t - P z t) := by rw [sum_add_distrib, sum_comm, hmass]
    _ ≤ D + ∑ _x ∈ s, d := Nat.add_le_add_left (sum_le_sum fun x _ => hpair x) _
    _ = _ := by simp [s]

/-- On each nonempty fiber, construct the common numerator `Q` and the
input-dependent correction histograms `S`. Here `accept` is the intended
decoder fiber. The inequality is the integer form of the paper's small-TV
condition. -/
theorem common_correction (P : X → T → ℕ) (z : X) (anchor : T) (accept : T → Prop)
    (D M d : ℕ) (hM : 0 < M) (hmass : ∀ x, ∑ t, P x t = D)
    (hpair : ∀ x, ∑ t, (P x t - P z t) ≤ d)
    (hsmall : (M - 1) * ((Fintype.card X - 1) * d) ≤ D)
    (ha : accept anchor) (hsupp : ∀ x t, ¬ accept t → P x t = 0) :
    ∃ (Q : T → ℕ) (S : X → T → ℕ),
      (∑ t, Q t = M * D) ∧ (∀ x, ∑ t, S x t = D) ∧
      (∀ x t, (M - 1) * P x t + S x t = Q t) ∧
      (∀ t, ¬ accept t → Q t = 0) ∧ (∀ x t, ¬ accept t → S x t = 0) := by
  classical
  let H (t : T) := univ.sup fun x => P x t
  let B (t : T) := (M - 1) * H t
  have hpred : M - 1 + 1 = M := by omega
  have htotal : (M - 1) * D + D = M * D := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, hpred]
  have hb : ∑ t, B t ≤ M * D := by
    calc
      _ = (M - 1) * ∑ t, H t := (mul_sum ..).symm
      _ ≤ (M - 1) * (D + (Fintype.card X - 1) * d) :=
        Nat.mul_le_mul_left _ (envelope_bound P z D d (hmass z) hpair)
      _ ≤ _ := by rw [Nat.mul_add]; omega
  let Q (t : T) := B t + if t = anchor then M * D - ∑ u, B u else 0
  let S (x : X) (t : T) := Q t - (M - 1) * P x t
  have hq : ∑ t, Q t = M * D := by simp [Q, sum_add_distrib]; omega
  have hp (x : X) (t : T) : (M - 1) * P x t ≤ Q t := by
    have hh : P x t ≤ H t := le_sup (f := fun y => P y t) (mem_univ x)
    exact (Nat.mul_le_mul_left _ hh).trans (Nat.le_add_right _ _)
  have heq (x : X) (t : T) : (M - 1) * P x t + S x t = Q t := Nat.add_sub_of_le (hp x t)
  have hs (x : X) : ∑ t, S x t = D := by
    have hsum := congrArg (fun g : T → ℕ => ∑ t, g t) (funext (heq x))
    change ∑ t, ((M - 1) * P x t + S x t) = ∑ t, Q t at hsum
    rw [sum_add_distrib, ← mul_sum, hmass x, hq] at hsum
    omega
  have hqs (t : T) (ht : ¬ accept t) : Q t = 0 := by
    have ht' : t ≠ anchor := fun h => ht (h ▸ ha)
    simp [Q, B, H, hsupp, ht, ht']
  exact ⟨Q, S, hq, hs, heq, hqs, fun x t ht => by simp [S, hqs t ht]⟩

/-- Any nonnegative integer histogram with the requisite total is exactly
samplable by a uniform tape of that cardinality. -/
theorem sample_histogram (S : T → ℕ) (h : ∑ t, S t = Fintype.card R) :
    ∃ sample : R → T, ∀ t, hist sample t = S t := by
  classical
  let e : R ≃ (Σ t, Fin (S t)) := Fintype.equivOfCardEq (by simpa using h.symm)
  refine ⟨fun r => (e r).1, fun t => ?_⟩
  rw [hist, card_filter]
  calc
    _ = ∑ s : (Σ u, Fin (S u)), if s.1 = t then 1 else 0 :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    _ = S t := by
      rw [Fintype.sum_sigma]
      have summand (u : T) : (∑ _i : Fin (S u), if u = t then 1 else 0) =
          if u = t then S u else 0 := by split_ifs <;> simp
      simp only [summand, sum_ite_eq', mem_univ, if_true]

/-- The guessing experiment uses independent tapes for the ordinary transcript
and the correction. The correction sampler receives only the guess. -/
noncomputable def hiddenGuess (ordinary correction : X → R → T) (x : X)
    (coins : X × R × R) : T := by
  classical exact if coins.1 = x then correction coins.1 coins.2.2 else ordinary x coins.2.1

omit [Fintype T] in
/-- Count the `M-1` wrong guesses and the one right guess in the actual product tape. -/
theorem hiddenGuess_hist (ordinary correction : X → R → T) (x : X) (t : T) :
    hist (hiddenGuess ordinary correction x) t = Fintype.card R *
      ((Fintype.card X - 1) * hist (ordinary x) t + hist (correction x) t) := by
  classical
  let count (g : X) := ∑ u : R, ∑ v : R,
    if hiddenGuess ordinary correction x (g, u, v) = t then 1 else 0
  have hsum : hist (hiddenGuess ordinary correction x) t = ∑ g, count g := by
    simp only [hist, card_filter, Fintype.sum_prod_type, count]
  have hit : count x = Fintype.card R * hist (correction x) t := by
    simp [count, hiddenGuess, hist, card_filter, -sum_boole]
  have miss (g : X) (hne : g ≠ x) : count g = Fintype.card R * hist (ordinary x) t := by
    simp [count, hiddenGuess, hne, hist, card_filter, -sum_boole, sum_ite_irrel, mul_sum]
  rw [hsum, ← sum_erase_add _ count (mem_univ x), hit]
  have hm : ∑ g ∈ univ.erase x, count g =
      ∑ _g ∈ univ.erase x, Fintype.card R * hist (ordinary x) t :=
    sum_congr rfl fun g hg => miss g (mem_erase.mp hg).1
  rw [hm]
  simp
  ring

omit [Fintype T] in
/-- From pruned histograms of all inputs to an actual hidden-guess target with
perfect decoding and exactly equal histogram on every output fiber. The guess
and both tapes are independent. With `X = Fin n → Bool` and
`R = Fin r → Bool`, the joint experiment uses `n+2r` shared fair bits. -/
theorem hiddenGuess_repair [Finite T] [Nonempty R] (v : X → R → T) (D : T → Bool) (f : X → Bool)
    (d : ℕ) (hok : ∀ x r, D (v x r) = f x)
    (hclose : ∀ x y, f x = f y → ∀ A, eventCount (v x) A ≤ eventCount (v y) A + d)
    (hsmall : (Fintype.card X - 1) * ((Fintype.card X - 1) * d) ≤ Fintype.card R) :
    ∃ correction : X → R → T,
      (∀ x coins, D (hiddenGuess v correction x coins) = f x) ∧
      (∀ x y, f x = f y → ∀ t, hist (hiddenGuess v correction x) t =
        hist (hiddenGuess v correction y) t) := by
  classical
  letI := Fintype.ofFinite T
  let fiber (b : Bool) := {x : X // f x = b}
  let outputs := Set.range f
  have construction (b : outputs) :
      ∃ (Q : T → ℕ) (sample : fiber b.val → R → T),
        (∀ x t, (Fintype.card X - 1) * hist (v x.val) t + hist (sample x) t = Q t) ∧
        (∀ x r, D (sample x r) = b.val) := by
    obtain ⟨x₀, h₀⟩ := b.property
    let z : fiber b := ⟨x₀, h₀⟩
    let P (x : fiber b) := hist (v x.val)
    let anchor := v x₀ (Classical.arbitrary R)
    have hsupp (x : fiber b) (t : T) (h : ¬ D t = b.val) : P x t = 0 := by
      have hne (r : R) : v x.val r ≠ t := fun hh => h (hh ▸ (hok x.val r).trans x.property)
      simp [P, hist, hne]
    have hcard : Fintype.card (fiber b) ≤ Fintype.card X := Fintype.card_subtype_le _
    have hs := (Nat.mul_le_mul_left (Fintype.card X - 1)
      (Nat.mul_le_mul_right d (Nat.sub_le_sub_right hcard 1))).trans hsmall
    have hM : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨x₀⟩
    obtain ⟨Q, S, _, hS, heq, _, hsupport⟩ := common_correction P z anchor (fun t => D t = b.val)
      (Fintype.card R) (Fintype.card X) d hM (fun x => sum_hist (v x.val))
      (fun x => sum_hist_excess_le _ _ d (hclose _ _ (x.property.trans z.property.symm))) hs
      ((hok _ _).trans h₀) hsupp
    choose sample hsample using fun x => sample_histogram (S x) (hS x)
    refine ⟨Q, sample, fun x t => by rw [hsample]; exact heq x t, fun x r => ?_⟩
    by_contra h
    have hz := (hsample x (sample x r)).trans (hsupport x _ h)
    have hp : 0 < hist (sample x) (sample x r) := card_pos.mpr ⟨r, by simp⟩
    omega
  choose Q sampler law correct using construction
  let out (x : X) : outputs := ⟨f x, x, rfl⟩
  let ix (x : X) : fiber (out x) := ⟨x, rfl⟩
  let correction (x : X) := sampler (out x) (ix x)
  have htarget (x : X) (t : T) : hist (hiddenGuess v correction x) t =
      Fintype.card R * Q (out x) t := by
    rw [hiddenGuess_hist]
    exact congrArg (Fintype.card R * ·) (law (out x) (ix x) t)
  refine ⟨correction, ?_, ?_⟩
  · rintro x ⟨g,u,r⟩
    by_cases h : g = x
    · subst g; simpa [hiddenGuess, correction] using correct (out x) (ix x) r
    · simpa [hiddenGuess, h] using hok x u
  · intro x y hxy t
    rw [htarget, htarget, show out x = out y from Subtype.ext hxy]

/-- Pruning and repair from uniform-tape error bounds, including construction
of a public replacement map. `E` bounds per-input error counts and `d` bounds
pairwise event-count discrepancies on each output fiber, before pruning. -/
theorem prune_and_repair [Nonempty R] (v : X → R → T) (D : T → Bool) (f : X → Bool)
    (E d : ℕ) (herr : ∀ x, eventCount (v x) (univ.filter fun t => D t ≠ f x) ≤ E)
    (hclose : ∀ x y, f x = f y → ∀ A, eventCount (v x) A ≤ eventCount (v y) A + d)
    (hgood : Fintype.card X * E < Fintype.card R)
    (hsmall : (Fintype.card X - 1) * ((Fintype.card X - 1) *
      (d + 2 * (Fintype.card X * E))) ≤ Fintype.card R) :
    ∃ (prune : R → R) (correction : X → R → T),
      let target := hiddenGuess (fun x => v x ∘ prune) correction
      (∀ x coins, D (target x coins) = f x) ∧
      (∀ x y, f x = f y → ∀ t, hist (target x) t = hist (target y) t) := by
  classical
  let bad := badTapes v D f
  have hb : bad.card ≤ Fintype.card X * E := badTapes_bound v D f E herr
  obtain ⟨good, hg⟩ := exists_good_tape v D f (hb.trans_lt hgood)
  refine ⟨pruneTape bad good, hiddenGuess_repair (fun x => v x ∘ pruneTape bad good) D f
    (d + 2 * (Fintype.card X * E)) (fun x r => prune_correct v D f good hg x r) ?_ hsmall⟩
  intro x y hxy A
  exact (eventCount_pruned_pair _ _ bad good d (hclose x y hxy) A).trans (by omega)

end PolynomialPrivate.Repair

end

-- Source: PsmLean/Overleaf/PrivacyLookup.lean
section
/-! ## A private table lookup at the sum of locally held addresses

One distinguished player sends a masked address and one table entry. Each of
the other `k` players sends a masked address and one difference table.
The case `k = 0` is the one-player protocol. -/

namespace Overleaf.Lookup

variable {A V : Type*} [AddCommGroup A] [AddCommGroup V]

abbrev Addresses (A : Type*) (k : ℕ) := A × (Fin k → A)
abbrev Tables (A V : Type*) (k : ℕ) := Fin k → A → V
abbrev Seed (A V : Type*) (k : ℕ) := Addresses A k × Tables A V k
abbrev View (A V : Type*) (k : ℕ) := Addresses A k × V × Tables A V k

def addressSum {k : ℕ} (y : Addresses A k) : A := y.1 + ∑ j, y.2 j

/-- Outgoing boundary after all remaining players have acted. -/
def lastTable {k : ℕ} (b : A → V) (a : Addresses A k) (z : A) : V :=
  b (z - addressSum a)

def firstTable (last : A → V) : {k : ℕ} → Tables A V k → A → V
  | 0, _ => last
  | _+1, masks => masks 0

/-- Local difference table, a permutation of its incoming boundary mask. -/
def difference (next : A → V) (c : A) : Equiv.Perm (A → V) where
  toFun prev z := next z - prev (z-c)
  invFun q z := next (z+c) - q (z+c)
  left_inv prev := by funext z; simp
  right_inv q := by funext z; simp

def messages (last : A → V) : {k : ℕ} → (Fin k → A) → Tables A V k → Tables A V k
  | 0, _, _ => Fin.elim0
  | _+1, c, m =>
    Fin.cons (difference (firstTable last (Fin.tail m)) (c 0) (m 0))
      (messages last (Fin.tail c) (Fin.tail m))

def recover (last : A → V) : {k : ℕ} → (Fin k → A) → Tables A V k → Tables A V k
  | 0, _, _ => Fin.elim0
  | _+1, c, q =>
    let tail := recover last (Fin.tail c) (Fin.tail q)
    Fin.cons ((difference (firstTable last tail) (c 0)).symm (q 0)) tail

theorem recover_messages (last : A → V) {k : ℕ} (c : Fin k → A) (m : Tables A V k) :
    recover last c (messages last c m) = m := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ k ih => simp [messages, recover, ih]

theorem messages_recover (last : A → V) {k : ℕ} (c : Fin k → A) (q : Tables A V k) :
    messages last c (recover last c q) = q := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ k ih => simp [messages, recover, ih]

def tableEquiv (last : A → V) {k : ℕ} (c : Fin k → A) : Equiv.Perm (Tables A V k) :=
  ⟨messages last c, recover last c, recover_messages last c, messages_recover last c⟩

/-- Each difference table only uses its own party's masked address. -/
theorem messages_local (last : A → V) {k : ℕ} (c c' : Fin k → A)
    (m : Tables A V k) (j : Fin k) (h : c j = c' j) :
    messages last c m j = messages last c' m j := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.cases ?_ (fun i => ?_) j h
    · intro h0
      simp [messages, h0]
    · intro hi
      exact ih (Fin.tail c) (Fin.tail c') (Fin.tail m) i hi

/-- Sum of published difference-table entries along the public address path. -/
def pathSum : {k : ℕ} → A → (Fin k → A) → Tables A V k → V
  | 0, _, _, _ => 0
  | _+1, s, c, q => q 0 (s + c 0) + pathSum (s + c 0) (Fin.tail c) (Fin.tail q)

theorem telescope (last : A → V) {k : ℕ} (s : A) (c : Fin k → A) (m : Tables A V k) :
    firstTable last m s + pathSum s c (messages last c m) = last (s + ∑ j, c j) := by
  induction k generalizing s with
  | zero => simp [firstTable, pathSum]
  | succ k ih =>
    simp only [firstTable, pathSum, messages, Fin.cons_zero, Fin.tail_cons,
      difference, Equiv.coe_fn_mk, add_sub_cancel_right]
    rw [← add_assoc, add_sub_cancel]
    change firstTable last (Fin.tail m) _ + _ = _
    rw [ih, Fin.sum_univ_succ, ← add_assoc]
    rfl

/-- The full transcript includes every published address and every table entry. -/
def real {k : ℕ} (b : A → V) (y : Addresses A k) (r : Seed A V k) : View A V k :=
  let c := y + r.1
  let last := lastTable b r.1
  (c, firstTable last r.2 c.1, messages last c.2 r.2)

/-- The distinguished player's two wire values. -/
def sendFirst {k : ℕ} (b : A → V) (y₀ : A) (r : Seed A V k) : A × V :=
  let c := y₀ + r.1.1
  (c, firstTable (lastTable b r.1) r.2 c)

/-- The address and difference table owned by another player. Only the
address at `j` is used in its table, so dummy addresses may fill the other slots. -/
def sendOther {k : ℕ} (b : A → V) (j : Fin k) (yⱼ : A) (r : Seed A V k) : A × (A → V) :=
  let c := yⱼ + r.1.2 j
  (c, messages (lastTable b r.1) (fun _ => c) r.2 j)

def assemble {k : ℕ} (first : A × V) (rest : Fin k → A × (A → V)) : View A V k :=
  ((first.1, fun j => (rest j).1), first.2, fun j => (rest j).2)

theorem decomposable {k : ℕ} (b : A → V) (y : Addresses A k) (r : Seed A V k) :
    assemble (sendFirst b y.1 r) (fun j => sendOther b j (y.2 j) r) = real b y r := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rfl
  · rfl
  · exact funext fun j => messages_local _ _ _ _ j rfl

def decode {k : ℕ} (t : View A V k) : V :=
  t.2.1 + pathSum t.1.1 t.1.2 t.2.2

theorem correct {k : ℕ} (b : A → V) (y : Addresses A k) (r : Seed A V k) :
    decode (real b y r) = b (addressSum y) := by
  unfold decode real
  rw [telescope]
  unfold lastTable addressSum
  congr 1
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]
  abel

/-- Simulator coins are independent public addresses and difference tables. -/
def simulate {k : ℕ} (v : V) (r : Seed A V k) : View A V k :=
  (r.1, v - pathSum r.1.1 r.1.2 r.2, r.2)

/-- Seed relabeling for each fixed secret table and input. -/
def seedEquiv {k : ℕ} (b : A → V) (y : Addresses A k) : Equiv.Perm (Seed A V k) :=
  Equiv.prodShear (Equiv.addLeft y) fun a =>
    tableEquiv (lastTable b a) ((y + a).2)

theorem transport {k : ℕ} (b : A → V) (y : Addresses A k) (r : Seed A V k) :
    real b y r = simulate (b (addressSum y)) (seedEquiv b y r) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rfl
  · exact eq_sub_of_add_eq (correct b y r)
  · rfl

open Classical in
/-- The exact joint message law depends only on the delivered entry. -/
theorem private_law [Fintype A] [Fintype V] {k : ℕ} (b : A → V) (y : Addresses A k) :
    (PMF.uniformOfFintype (Seed A V k)).map (real b y) =
      (PMF.uniformOfFintype (Seed A V k)).map (simulate (b (addressSum y))) := by
  have h : real b y = simulate (b (addressSum y)) ∘ seedEquiv b y := funext (transport b y)
  rw [h, ← PMF.map_comp, TwoMark.map_uniform_equiv]

open Classical in
omit [AddCommGroup A] [AddCommGroup V] in
theorem seed_card [Fintype A] [Fintype V] (k : ℕ) :
    Fintype.card (Seed A V k) =
      Fintype.card A ^ (k+1) * Fintype.card V ^ (Fintype.card A*k) := by
  simp [Seed, Addresses, Tables, Fintype.card_prod, pow_succ, ← pow_mul, mul_comm]

open Classical in
omit [AddCommGroup A] [AddCommGroup V] in
theorem view_card [Fintype A] [Fintype V] (k : ℕ) :
    Fintype.card (View A V k) =
      Fintype.card A ^ (k+1) * Fintype.card V ^ (Fintype.card A*k+1) := by
  simp [View, Addresses, Tables, Fintype.card_prod, pow_succ, ← pow_mul, mul_comm]

end Overleaf.Lookup

end

-- Source: PsmLean/PolynomialPrivate/RepairSelector.lean
section
/-!
# A perfect local implementation of one hidden-guess selector bit

This uses a sum-address private lookup in place of Section 3's matrix
branching program. With one distinguished sender and `k` further senders,
the address counts mismatches in a power-of-two modulus greater than `k+1`.
Its second coordinate carries the distinguished sender's ordinary bit.
The correction bit belongs to the original shared tape. Fresh, independent
masking bits hide the entire lookup transcript, including the addresses.
-/

namespace PolynomialPrivate.RepairSelector

open Overleaf.Lookup
open scoped BigOperators
noncomputable section

def width (k : ℕ) : ℕ := (k+1).log2 + 1
abbrev Address (k : ℕ) := ZMod (2 ^ width k) × ZMod 2

/-- True denotes a mismatch of the local guess. -/
def mismatch (e : Bool) : ℕ := if e then 1 else 0

def inputs {k : ℕ} (e₀ : Bool) (e : Fin k → Bool) (a : ZMod 2) : Addresses (Address k) k :=
  ((mismatch e₀, a), fun i => (mismatch (e i), 0))

def selectorTable {k : ℕ} (v : ZMod 2) (s : Address k) : ZMod 2 :=
  if s.1 = 0 then v else s.2

def selected {k : ℕ} (e₀ : Bool) (e : Fin k → Bool) (a v : ZMod 2) : ZMod 2 := by
  classical exact if e₀ = false ∧ ∀ i, e i = false then v else a

theorem selector_entry {k : ℕ} (e₀ : Bool) (e : Fin k → Bool) (a v : ZMod 2) :
    selectorTable v (addressSum (inputs e₀ e a)) = selected e₀ e a v := by
  classical
  let c := mismatch e₀ + ∑ i, mismatch (e i)
  have h1 (b : Bool) : mismatch b ≤ 1 := by cases b <;> decide
  have hsum : ∑ i, mismatch (e i) ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ => h1 _
  have hlt : c < 2 ^ width k := by
    have h := Nat.lt_log2_self (n := k+1)
    have h₀ := h1 e₀
    simp at hsum
    dsimp [c, width]
    omega
  have hz (b : Bool) : mismatch b = 0 ↔ b = false := by cases b <;> decide
  have hc : (c : ZMod (2 ^ width k)) = 0 ↔ e₀ = false ∧ ∀ i, e i = false := by
    rw [ZMod.natCast_eq_zero_iff]
    have hd : 2 ^ width k ∣ c ↔ c = 0 :=
      ⟨fun h => Nat.eq_zero_of_dvd_of_lt h hlt, fun h => h ▸ dvd_zero _⟩
    rw [hd]
    simp [c, Finset.sum_eq_zero_iff, hz]
  unfold selectorTable selected
  have hfst : (addressSum (inputs e₀ e a)).1 = (c : ZMod (2 ^ width k)) := by
    simp [addressSum, inputs, Prod.fst_sum, c]
  have hsnd : (addressSum (inputs e₀ e a)).2 = a := by
    simp [addressSum, inputs, Prod.snd_sum]
  rw [hfst, hsnd]
  simp [hc]

/-- The transcript is assembled from one message per sender. Only the first
sender needs `a`. All senders may use the shared value `v`. -/
def transcript {k : ℕ} (e₀ : Bool) (e : Fin k → Bool) (a v : ZMod 2)
    (r : Seed (Address k) (ZMod 2) k) : View (Address k) (ZMod 2) k :=
  assemble (sendFirst (selectorTable v) (mismatch e₀, a) r)
    (fun i => sendOther (selectorTable v) i (mismatch (e i), 0) r)

theorem transcript_eq_real {k : ℕ} (e₀ : Bool) (e : Fin k → Bool) (a v : ZMod 2)
    (r : Seed (Address k) (ZMod 2) k) :
    transcript e₀ e a v r = real (selectorTable v) (inputs e₀ e a) r :=
  decomposable (selectorTable v) (inputs e₀ e a) r

theorem selector_correct {k : ℕ} (e₀ : Bool) (e : Fin k → Bool) (a v : ZMod 2)
    (r : Seed (Address k) (ZMod 2) k) :
    decode (transcript e₀ e a v r) = selected e₀ e a v := by
  rw [transcript_eq_real, correct, selector_entry]

/-- Pointwise transport along a permutation of the entire fresh tape. The
simulator for one delivered bit works for every setting of the old tape. -/
theorem selector_transport {k : ℕ} (e₀ : Bool) (e : Fin k → Bool) (a v : ZMod 2) :
    ∃ p : Equiv.Perm (Seed (Address k) (ZMod 2) k), ∀ r,
      transcript e₀ e a v r = simulate (selected e₀ e a v) (p r) := by
  refine ⟨seedEquiv (selectorTable v) (inputs e₀ e a), fun r => ?_⟩
  rw [transcript_eq_real, transport, selector_entry]

theorem selector_private {k : ℕ} (e₀ : Bool) (e : Fin k → Bool) (a v : ZMod 2) :
    (PMF.uniformOfFintype (Seed (Address k) (ZMod 2) k)).map (transcript e₀ e a v) =
    (PMF.uniformOfFintype (Seed (Address k) (ZMod 2) k)).map (simulate (selected e₀ e a v)) := by
  obtain ⟨p, hp⟩ := selector_transport e₀ e a v
  rw [show transcript e₀ e a v = simulate (selected e₀ e a v) ∘ p from funext hp,
    ← PMF.map_comp, TwoMark.map_uniform_equiv]

def addressBits (k : ℕ) := width k + 1
def coinBits (k : ℕ) := addressBits k * (k+1) + (2 ^ addressBits k) * k

theorem card_address (k : ℕ) : Fintype.card (Address k) = 2 ^ addressBits k := by
  simp [Address, addressBits, pow_succ, ZMod.card]

/-- Exact sender communication widths and seed cardinality, hence no
non-dyadic sampling. The total message length is `coinBits k + 1`. -/
theorem selector_sizes (k : ℕ) :
    Fintype.card (Seed (Address k) (ZMod 2) k) = 2 ^ coinBits k ∧
    Fintype.card (Address k × ZMod 2) = 2 ^ (addressBits k + 1) ∧
    Fintype.card (Address k × (Address k → ZMod 2)) = 2 ^ (addressBits k + 2 ^ addressBits k) ∧
    (addressBits k + 1) + k * (addressBits k + 2 ^ addressBits k) = coinBits k + 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Seed, Addresses, Tables, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, ZMod.card, coinBits, addressBits, pow_succ, pow_add, pow_mul]
    simp only [Nat.mul_comm, Nat.mul_assoc]
  · simp [addressBits, pow_succ]
  · simp [addressBits, pow_add]
  · unfold coinBits; ring

/-- One selector costs quadratically many bits, including when `k=0`. -/
theorem selector_cost (k : ℕ) : coinBits k + 1 ≤ 8 * (k + 1)^2 := by
  have ha : addressBits k ≤ k + 3 := by
    unfold addressBits width
    have := Nat.log2_le_self (k+1)
    omega
  have hb : 2 ^ addressBits k ≤ 4 * (k+1) := by
    unfold addressBits width
    rw [pow_succ, pow_succ]
    have := Nat.log2_self_le (n := k+1) (by omega)
    omega
  calc
    _ ≤ (k+3) * (k+1) + (4 * (k+1)) * k + 1 :=
      Nat.add_le_add_right
        (Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_right _ hb)) _
    _ ≤ _ := by nlinarith

end
end PolynomialPrivate.RepairSelector

end

-- Source: PsmLean/PolynomialPrivate/RepairProtocol.lean
section
/-! # From a sufficiently accurate bitwise PSM to a perfect bitwise PSM

For each original output bit, its original owner supplies the ordinary bit
to the selector. All original senders contribute one local guess comparison
each. The designated owner may send both kinds of messages. Each component
is serialized independently to bits. The public decoder inverts each local
serialization, decodes the selected bits, then runs the original decoder.
-/

namespace PolynomialPrivate.RepairProtocol

open Overleaf.Lookup RepairSelector Repair
noncomputable section

abbrev OldTape (n r : ℕ) := Bits n × Bits r × Bits r
abbrev Fresh (n : ℕ) := Seed (Address n) (ZMod 2) n
abbrev Tape (n r c : ℕ) := OldTape n r × (Fin c → Fresh n)
abbrev First (n : ℕ) := Address n × ZMod 2
abbrev Other (n : ℕ) := Address n × (Address n → ZMod 2)

abbrev firstLen (n : ℕ) := addressBits n + 1
abbrev otherLen (n : ℕ) := addressBits n + 2 ^ addressBits n
abbrev Slot (n : ℕ) := Fin (firstLen n) ⊕ (Fin n × Fin (otherLen n))
abbrev Position (n c : ℕ) := Fin c × Slot n
abbrev messageLength (n c : ℕ) := c * (coinBits n + 1)
abbrev tapeLength (n r c : ℕ) := n + 2*r + c*coinBits n

def firstCode (n : ℕ) : First n ≃ Bits (firstLen n) :=
  Fintype.equivOfCardEq (by simpa only [Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool] using (selector_sizes n).2.1)
def otherCode (n : ℕ) : Other n ≃ Bits (otherLen n) :=
  Fintype.equivOfCardEq (by simpa only [Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool] using (selector_sizes n).2.2.1)
def bitCode : Bool ≃ ZMod 2 := Fintype.equivOfCardEq (by simp)

def positionCode (n c : ℕ) : Fin (messageLength n c) ≃ Position n c :=
  Fintype.equivOfCardEq (by
    simp only [Position, Slot, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
      messageLength, firstLen, otherLen, (selector_sizes n).2.2.2])
private theorem card_bits (s : ℕ) : Fintype.card (Bits s) = 2 ^ s := by simp [Bits]

private theorem card_old (n r : ℕ) : Fintype.card (OldTape n r) = 2 ^ n * (2 ^ r * 2 ^ r) := by
  rw [Fintype.card_prod, Fintype.card_prod, card_bits, card_bits]

private theorem card_fresh_vector (n c : ℕ) :
    Fintype.card (Fin c → Fresh n) = (2 ^ coinBits n)^c := by
  rw [Fintype.card_fun, Fintype.card_fin, show Fintype.card (Fresh n) = _ from (selector_sizes n).1]

def tapeCode (n r c : ℕ) : Bits (tapeLength n r c) ≃ Tape n r c :=
  Fintype.equivOfCardEq (by
    rw [card_bits, Fintype.card_prod, card_old, card_fresh_vector]
    unfold tapeLength
    rw [pow_add, pow_add, Nat.mul_comm c, Nat.mul_comm 2, pow_mul, pow_mul, pow_two])

def pack {n : ℕ} (v : View (Address n) (ZMod 2) n) : Slot n → Bool
  | .inl i => firstCode n (v.1.1, v.2.1) i
  | .inr (j,i) => otherCode n (v.1.2 j, v.2.2 j) i

def unpack {n : ℕ} (b : Slot n → Bool) : View (Address n) (ZMod 2) n :=
  assemble ((firstCode n).symm (fun i => b (.inl i)))
    (fun j => (otherCode n).symm (fun i => b (.inr (j,i))))

@[simp] theorem unpack_pack {n : ℕ} (v : View (Address n) (ZMod 2) n) :
    unpack (pack v) = v := by simp [unpack, pack, assemble]

variable {n : ℕ} (P : Encoding n)
    (prune : Bits P.coins → Bits P.coins) (corr : Bits n → Bits P.coins → Bits P.width)

def target (x : Bits n) : OldTape n P.coins → Bits P.width :=
  hiddenGuess (fun y => P.encode y ∘ prune) corr x

def localOwner : Position n P.width → Fin n
  | (j,.inl _) => P.owner j
  | (_,.inr (i,_)) => i

/-- Every bit here is a function of the tape and the single designated owner's input. -/
def localBit (s : Tape n P.coins P.width) : Position n P.width → Bool → Bool
  | (j,.inl i), b =>
    let v := bitCode (corr s.1.1 s.1.2.2 j)
    let a := bitCode (P.label (prune s.1.2.1) j b)
    firstCode n (sendFirst (selectorTable v) (0,a) (s.2 j)) i
  | (j,.inr (h,i)), b =>
    let v := bitCode (corr s.1.1 s.1.2.2 j)
    otherCode n (sendOther (selectorTable v) h (mismatch (decide (s.1.1 h ≠ b)),0) (s.2 j)) i

def view (x : Bits n) (s : Tape n P.coins P.width) (j : Fin P.width) :
    View (Address n) (ZMod 2) n :=
  transcript false (fun h => decide (s.1.1 h ≠ x h))
    (bitCode (P.encode x (prune s.1.2.1) j)) (bitCode (corr s.1.1 s.1.2.2 j)) (s.2 j)

theorem localBit_pack (x : Bits n) (s : Tape n P.coins P.width) (p : Position n P.width) :
    localBit P prune corr s p (x (localOwner P p)) = pack (view P prune corr x s p.1) p.2 := by
  rcases p with ⟨j,i|⟨h,i⟩⟩
  · change firstCode n (sendFirst _ (0,_) _) i = firstCode n (sendFirst _ (_,_) _) i
    simp [mismatch, Encoding.encode, localOwner]
  · rfl

theorem selected_target (x : Bits n) (s : OldTape n P.coins) (j : Fin P.width) :
    selected false (fun h => decide (s.1 h ≠ x h))
      (bitCode (P.encode x (prune s.2.1) j)) (bitCode (corr s.1 s.2.2 j)) =
      bitCode (target P prune corr x s j) := by
  by_cases h : s.1 = x
  · simp [selected, target, hiddenGuess, h]
  · have hh : ¬ ∀ i, s.1 i = x i := fun hp => h (funext hp)
    simp [selected, target, hiddenGuess, h, hh]

def repaired : Encoding n where
  width := messageLength n P.width
  coins := tapeLength n P.coins P.width
  owner i := localOwner P (positionCode n P.width i)
  label r i b := localBit P prune corr (tapeCode n P.coins P.width r) (positionCode n P.width i) b
  decode b := P.decode fun j => bitCode.symm (decode
    (unpack (fun i => b ((positionCode n P.width).symm (j,i)))))

theorem repaired_correct (x : Bits n) (r : Bits (tapeLength n P.coins P.width)) :
    (repaired P prune corr).decode ((repaired P prune corr).encode x r) =
      P.decode (target P prune corr x (tapeCode n P.coins P.width r).1) := by
  let s := tapeCode n P.coins P.width r
  apply congrArg P.decode
  funext j
  have hf (i : Slot n) :
      (repaired P prune corr).encode x ((tapeCode n P.coins P.width).symm s)
        ((positionCode n P.width).symm (j,i)) = pack (view P prune corr x s j) i := by
    simpa only [Encoding.encode, repaired, Equiv.apply_symm_apply] using
      localBit_pack P prune corr x s (j,i)
  have hr : (tapeCode n P.coins P.width).symm s = r :=
    (tapeCode n P.coins P.width).symm_apply_apply r
  simp only [hr] at hf
  rw [funext hf, unpack_pack]
  unfold view
  rw [selector_correct, selected_target, Equiv.symm_apply_apply]

/-- An equality of finite uniform-tape histograms can be realized by
a permutation preserving every resulting transcript. -/
theorem relabel {A B : Type*} [Fintype A] (u v : A → B)
    (h : ∀ b, hist u b = hist v b) : ∃ e : Equiv.Perm A, ∀ a, v (e a) = u a := by
  classical
  let E (b : B) : {a // u a = b} ≃ {a // v a = b} := Fintype.equivOfCardEq (by
    simpa only [Fintype.card_subtype, hist] using h b)
  exact ⟨Equiv.ofFiberEquiv E, Equiv.ofFiberEquiv_map E⟩

/-- Normalize all fresh lookup tapes with the original tapes held fixed. -/
private theorem normalize (x : Bits n) :
    ∃ e : Equiv.Perm (Tape n P.coins P.width), ∀ s,
      (e s).1 = s.1 ∧ ∀ j, view P prune corr x s j =
        simulate (bitCode (target P prune corr x s.1 j)) ((e s).2 j) := by
  have step (u : OldTape n P.coins) (j : Fin P.width) :=
    selector_transport false (fun h => decide (u.1 h ≠ x h))
      (bitCode (P.encode x (prune u.2.1) j)) (bitCode (corr u.1 u.2.2 j))
  choose p hp using step
  refine ⟨Equiv.prodCongrRight (fun u => Equiv.piCongrRight (p u)), fun s => ⟨rfl, fun j => ?_⟩⟩
  exact (hp s.1 j (s.2 j)).trans (by rw [selected_target]; rfl)

private theorem repaired_law (x y : Bits n)
    (hxy : ∀ t, hist (target P prune corr x) t = hist (target P prune corr y) t) :
    let P' := repaired P prune corr
    (fair P'.coins).map (P'.encode x) = (fair P'.coins).map (P'.encode y) := by
  obtain ⟨q,hq⟩ := relabel _ _ hxy
  obtain ⟨px,hx⟩ := normalize P prune corr x
  obtain ⟨py,hy⟩ := normalize P prune corr y
  let e := px.trans ((Equiv.prodCongr q (Equiv.refl _)).trans py.symm)
  have he (s : Tape n P.coins P.width) (j : Fin P.width) :
      view P prune corr x s j = view P prune corr y (e s) j := by
    rw [(hx s).2, (hy (e s)).2]
    have heq : py (e s) = (q ((px s).1), (px s).2) := py.apply_symm_apply _
    rw [show (e s).1 = q s.1 by rw [← (hy (e s)).1, heq, (hx s).1], hq, heq]
  let ec := tapeCode n P.coins P.width
  let eb := ec.trans (e.trans ec.symm)
  let P' := repaired P prune corr
  have hfunc : P'.encode x = P'.encode y ∘ eb := by
    funext r i
    let pos := positionCode n P.width i
    change localBit P prune corr (ec r) pos (x (localOwner P pos)) =
      localBit P prune corr (ec (eb r)) pos (y (localOwner P pos))
    rw [localBit_pack, localBit_pack, he]
    have ec_eq : ec (eb r) = e (ec r) := ec.apply_symm_apply _
    rw [ec_eq]
  change (PMF.uniformOfFintype _).map (P'.encode x) = _
  rw [hfunc]
  let F : Bits (tapeLength n P.coins P.width) → Bits (messageLength n P.width) := P'.encode y
  change (PMF.uniformOfFintype _).map (F ∘ eb) = (PMF.uniformOfFintype _).map F
  rw [← PMF.map_comp, TwoMark.map_uniform_equiv]

/-- Exactification with a polynomial-cost bitwise sender protocol. The input
premises are in counts per original tape, including all same-output events. -/
theorem exactify (f : Bits n → Bool) (E d : ℕ)
    (herr : ∀ x, eventCount (P.encode x) (Finset.univ.filter fun t => P.decode t ≠ f x) ≤ E)
    (hclose : ∀ x y, f x = f y → ∀ A,
      eventCount (P.encode x) A ≤ eventCount (P.encode y) A + d)
    (hgood : 2 ^ n * E < 2 ^ P.coins)
    (hsmall : (2 ^ n - 1) * ((2 ^ n - 1) * (d + 2 * (2 ^ n * E))) ≤ 2 ^ P.coins) :
    ∃ P' : Encoding n, Nonempty (P'.Perfect f) ∧
      P'.width = messageLength n P.width ∧ P'.coins = tapeLength n P.coins P.width := by
  classical
  obtain ⟨pr,co,correct,histEq⟩ := prune_and_repair P.encode P.decode f E d herr hclose
    (by simpa [Bits] using hgood) (by simpa [Bits] using hsmall)
  let P' := repaired P pr co
  let sim (b : Bool) : PMF (Bits P'.width) := if h : ∃ x, f x = b then
    (fair P'.coins).map (P'.encode h.choose) else PMF.pure (fun _ => false)
  refine ⟨P', ⟨⟨sim, fun x r => (repaired_correct P pr co x r).trans (correct x _),
    fun x => ?_⟩⟩, rfl, rfl⟩
  let hx : ∃ y, f y = f x := ⟨x,rfl⟩
  rw [show sim (f x) = (fair P'.coins).map (P'.encode hx.choose) by simp [sim, hx]]
  exact repaired_law P pr co x _ (histEq x _ hx.choose_spec.symm)

end
end PolynomialPrivate.RepairProtocol

end

-- Source: PsmLean/PolynomialPrivate/PrefixPSM.lean
section
/-! # Sending the prefix once in a hidden-guess PSM repair

The prefix and suffix use the *same* fair tape. On a guess hit the dealer's
correction uses this tape again. Each selected suffix bit uses the existing
private lookup protocol. All bits retain an explicit sender and the simulator
covers the concatenated physical messages. The selector cost is quadratic in
the party count per suffix bit, sufficient when the suffix is short.
-/
namespace PolynomialPrivate.PrefixPSM
open Repair RepairProtocol RepairSelector
noncomputable section

structure Layout (n r w : ℕ) where
  owner : Fin w → Fin n
  label : Bits r → Fin w → Bool → Bool

def Layout.run {n r w : ℕ} (L : Layout n r w) (x : Bits n) (u : Bits r) : Bits w :=
  fun j => L.label u j (x (L.owner j))

/-- A fixed-layout two-part transcript with a common tape. -/
structure Split (n r p s : ℕ) where
  front : Layout n r p
  suffix : Layout n r s
  decode : Bits p × Bits s → Bool

variable {n r p s : ℕ} (P : Split n r p s)
variable (correctAt : Bits n → Bits r → Bits s)

def selected (x : Bits n) (g : Bits n × Bits r) : Bits p × Bits s :=
  (P.front.run x g.2, if g.1 = x then correctAt g.1 g.2 else P.suffix.run x g.2)

private def suffixEnc : Encoding n :=
  ⟨r,s,P.suffix.owner,P.suffix.label,fun _ => false⟩

private abbrev Raw (n r s : ℕ) := (Bits n × Bits r) × (Fin s → Fresh n)

private def seedEquiv : Bits (n + r + s * coinBits n) ≃ Raw n r s :=
  Fintype.equivOfCardEq (by
    simp only [Bits, Raw, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_prod,
      show Fintype.card (Fresh n) = _ from (selector_sizes n).1, pow_add]
    rw [Nat.mul_comm s, pow_mul])

private def duplicate (u : Raw n r s) : Tape n r s := ((u.1.1, u.1.2, u.1.2), u.2)

private abbrev Pos (n p s : ℕ) := Fin p ⊕ Position n s

private def positions : Fin (p + messageLength n s) ≃ Pos n p s :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (positionCode n s))

private def owner : Pos n p s → Fin n
  | .inl j => P.front.owner j
  | .inr j => localOwner (suffixEnc P) j

private def label (u : Raw n r s) : Pos n p s → Bool → Bool
  | .inl j => P.front.label u.1.2 j
  | .inr j => localBit (suffixEnc P) id correctAt (duplicate u) j

private def protocol : Encoding n where
  coins := n + r + s * coinBits n
  width := p + messageLength n s
  owner j := owner P (positions j)
  label u j := label P correctAt (seedEquiv u) (positions j)
  decode z := P.decode (fun j => z (positions.symm (.inl j)), fun j =>
    bitCode.symm (Overleaf.Lookup.decode (unpack (fun i => z (positions.symm (.inr (j,i)))))))

private def selectedSlot (x : Bits n) (u : Raw n r s) (j : Fin s) :=
  view (suffixEnc P) id correctAt x (duplicate u) j

private theorem slot_correct (x : Bits n) (u : Raw n r s) (j : Fin s) :
    Overleaf.Lookup.decode (selectedSlot P correctAt x u j) =
      bitCode ((selected P correctAt x u.1).2 j) := by
  unfold selectedSlot view
  erw [selector_correct, selected_target (suffixEnc P) id correctAt x (duplicate u).1 j]
  by_cases h : u.1.1 = x <;> simp [target, hiddenGuess, selected, duplicate, h, suffixEnc,
    Encoding.encode, Layout.run]

private theorem encode_at_prefix (x : Bits n) (u : Bits (n + r + s * coinBits n)) (i : Fin p) :
    (protocol P correctAt).encode x u (positions.symm (.inl i)) =
      P.front.run x (seedEquiv u).1.2 i := by
  simp [protocol, Encoding.encode, owner, label, Layout.run]

private theorem encode_at_suffix (x : Bits n) (u : Bits (n + r + s * coinBits n)) (j : Position n s) :
    (protocol P correctAt).encode x u (positions.symm (.inr j)) =
      pack (selectedSlot P correctAt x (seedEquiv u) j.1) j.2 := by
  simp [protocol, Encoding.encode, owner, label, selectedSlot]
  exact localBit_pack (suffixEnc P) id correctAt x (duplicate (seedEquiv u)) j

private theorem decode_physical (x : Bits n) (u : Bits (n + r + s * coinBits n)) :
    (protocol P correctAt).decode ((protocol P correctAt).encode x u) =
      P.decode (selected P correctAt x (seedEquiv u).1) := by
  change P.decode (_,_) = _
  simp_rw [encode_at_prefix, encode_at_suffix]
  simp only [unpack_pack,slot_correct,Equiv.symm_apply_apply]
  rfl

private theorem normalized (x : Bits n) :
    ∃ e : Equiv.Perm (Raw n r s), ∀ u, (e u).1 = u.1 ∧ ∀ j,
      selectedSlot P correctAt x u j = Overleaf.Lookup.simulate
        (bitCode ((selected P correctAt x u.1).2 j)) ((e u).2 j) := by
  let choose (g : Bits n × Bits r) (j : Fin s) := selector_transport
    false (fun i => decide (g.1 i ≠ x i)) (bitCode (P.suffix.run x g.2 j))
    (bitCode (correctAt g.1 g.2 j))
  choose perm hp using choose
  refine ⟨Equiv.prodCongrRight fun g => Equiv.piCongrRight (perm g),fun u => ⟨rfl,fun j => ?_⟩⟩
  refine (hp u.1 j (u.2 j)).trans ?_
  congr 1
  by_cases h : u.1.1 = x
  · simp [RepairSelector.selected, selected, h]
  · have hh : ¬ ∀ i, u.1.1 i = x i := fun he => h (funext he)
    simp [RepairSelector.selected, selected, h, hh]

private theorem physical_law (x y : Bits n)
    (h : ∀ t, hist (selected P correctAt x) t = hist (selected P correctAt y) t) :
    let Q := protocol P correctAt
    (fair Q.coins).map (Q.encode x) = (fair Q.coins).map (Q.encode y) := by
  obtain ⟨q,hq⟩ := RepairProtocol.relabel _ _ h
  obtain ⟨a,ha⟩ := normalized P correctAt x
  obtain ⟨b,hb⟩ := normalized P correctAt y
  let e := a.trans ((Equiv.prodCongr q (Equiv.refl _)).trans b.symm)
  have ehead (u : Raw n r s) : (e u).1 = q u.1 := by
    rw [← (hb (e u)).1, show b (e u) = (q (a u).1,(a u).2) from b.apply_symm_apply _,(ha u).1]
  have etail (u : Raw n r s) : (b (e u)).2 = (a u).2 := by
    rw [show b (e u) = (q (a u).1,(a u).2) from b.apply_symm_apply _]
  let eb := seedEquiv.trans (e.trans seedEquiv.symm)
  let Q := protocol P correctAt
  have he (u : Bits (n+r+s*coinBits n)) : seedEquiv (eb u) = e (seedEquiv u) :=
    seedEquiv.apply_symm_apply _
  have same : Q.encode x = Q.encode y ∘ eb := by
    funext u i
    change Bits (n + r + s * coinBits n) at u
    change Fin (p + messageLength n s) at i
    obtain ⟨j,rfl⟩ := positions.symm.surjective i
    cases j with
    | inl j =>
      change (protocol P correctAt).encode x u _ = (protocol P correctAt).encode y (eb u) _
      rw [encode_at_prefix P correctAt x u j,encode_at_prefix P correctAt y (eb u) j]
      exact congrFun (congrArg Prod.fst (show selected P correctAt x (seedEquiv u).1 =
        selected P correctAt y (seedEquiv (eb u)).1 by rw [he,ehead,hq])) j
    | inr j =>
      change (protocol P correctAt).encode x u _ = (protocol P correctAt).encode y (eb u) _
      rw [encode_at_suffix P correctAt x u j,encode_at_suffix P correctAt y (eb u) j,he,(ha _).2,(hb _).2,ehead,hq,etail]
  change (PMF.uniformOfFintype _).map (Q.encode x) = (PMF.uniformOfFintype _).map (Q.encode y)
  rw [same]
  let f : Bits (n + r + s * coinBits n) → Bits (p + messageLength n s) := Q.encode y
  change (PMF.uniformOfFintype _).map (f ∘ eb) = (PMF.uniformOfFintype _).map f
  rw [← PMF.map_comp, TwoMark.map_uniform_equiv]

/-- Compile the joint histogram correction to an actual perfectly private,
bitwise local PSM. Prefix wires are sent once, and the same old tape is reused
on guess hits. -/
theorem realize (f : Bits n → Bool)
    (hc : ∀ x u, P.decode (selected P correctAt x u) = f x)
    (hp : ∀ x y, f x = f y → ∀ t,
      hist (selected P correctAt x) t = hist (selected P correctAt y) t) :
    ∃ Q : Encoding n, Nonempty (Q.Perfect f) ∧
      Q.width = p + s * (coinBits n + 1) ∧ Q.coins = n + r + s * coinBits n := by
  classical
  let Q := protocol P correctAt
  let sim (b : Bool) : PMF (Bits Q.width) := if h : ∃ x, f x = b then
    (fair Q.coins).map (Q.encode h.choose) else PMF.pure (fun _ => false)
  refine ⟨Q, ⟨⟨sim, fun x u => (decode_physical P correctAt x u).trans (hc x _), fun x => ?_⟩⟩,
    rfl, rfl⟩
  let hh : ∃ y, f y = f x := ⟨x,rfl⟩
  rw [show sim (f x) = (fair Q.coins).map (Q.encode hh.choose) by simp [sim,hh]]
  exact physical_law P correctAt x _ (hp x _ hh.choose_spec.symm)

end
end PolynomialPrivate.PrefixPSM

end

-- Source: PsmLean/PolynomialPrivate/PrefixOffsets.lean
section
/-! # A short public list of offsets for uniform-prefix repair

Hoeffding's additive bound needs a longer public list than the multiplicative
tail estimate in the manuscript. Its *index* still costs only
6n + ceil(log₂(p+2n+1)) + 1 bits, which is the resource being charged.
-/
namespace PolynomialPrivate.PrefixOffsets
open Finset
open scoped BigOperators
noncomputable section

/-- Choose a single list which simultaneously controls every test in a finite
family. The list samples are iid in the existence proof and may repeat. -/
theorem simultaneous {I T : Type*} [Fintype I] [Fintype T] [Nonempty T]
    {K : ℕ} (hK : 0 < K) (v : I → T → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hbound : ∀ i t, v i t ∈ Set.Icc 0 1) (hmean : ∀ i, (𝔼 t, v i t) ≤ τ / 2)
    (hunion : (Fintype.card I : ℝ) * Real.exp (-(2 * K * (τ / 2) ^ 2)) < 1) :
    ∃ c : Fin K → T, ∀ i, (∑ j, v i (c j)) < K * τ := by
  classical
  let fail (i : I) (c : Fin K → T) := if (K : ℝ) * τ ≤ ∑ j, v i (c j) then (1:ℝ) else 0
  have tail (i : I) : (𝔼 c, fail i c) ≤ Real.exp (-(2 * K * (τ / 2) ^ 2)) := by
    let μ := 𝔼 t, v i t
    have mg := Codebook.upper_tail_sum hK (fun _ _ => (1:ℝ)) (fun _ => v i)
      (fun _ _ => zero_le_one) (fun _ => by simp) (a := 0) (b := 1) (μ := μ)
      zero_lt_one (show 0 ≤ τ / 2 by positivity) (fun _ t => hbound i t) (fun _ => by simp [μ])
    refine le_trans (expect_le_expect (s := univ) (fun c _ => ?_)) (by simpa using mg)
    dsimp [fail]
    split_ifs with h h' h' <;> try norm_num
    exact False.elim (h' ((mul_le_mul_of_nonneg_left (show μ+τ / 2 ≤ τ by
      have := hmean i; dsimp [μ]; linarith) (Nat.cast_nonneg _)).trans h))
  have ht : (𝔼 c, ∑ i, fail i c) ≤ Fintype.card I * Real.exp (-(2 * K * (τ / 2) ^ 2)) := by
    rw [expect_sum_comm]
    exact (sum_le_sum (fun i _ => tail i)).trans_eq (by simp)
  obtain ⟨c,_,hc⟩ := exists_le_of_expect_le univ_nonempty ht
  refine ⟨c, fun i => ?_⟩
  by_contra! hh
  have hi := single_le_sum (s := univ) (f := fun i => fail i c)
    (fun i _ => by dsimp [fail]; split <;> norm_num) (mem_univ i)
  rw [show fail i c = 1 from if_pos hh] at hi
  linarith

def indexBits (n p : ℕ) := 6*n + 1 + Nat.clog 2 (p+2*n+1)
def tolerance (n : ℕ) : ℝ := ((2:ℝ)^(3*n))⁻¹

private theorem union_bound (n p : ℕ) :
    (2:ℝ)^(p+2*n) * Real.exp (-(2 * (2:ℝ)^(indexBits n p) * (tolerance n/2)^2)) < 1 := by
  let q := p+2*n
  have hc := Nat.le_pow_clog (b := 2) (by decide) (q+1)
  have hcr : (q:ℝ)+1 ≤ (2:ℝ)^Nat.clog 2 (q+1) := by exact_mod_cast hc
  have hK : 2 * (2:ℝ)^(indexBits n p) * (tolerance n/2)^2 = (2:ℝ)^Nat.clog 2 (q+1) := by
    unfold indexBits tolerance
    rw [show 6*n = 3*n*2 by omega, pow_add, pow_succ, pow_mul]
    change 2 * (((2:ℝ)^(3*n))^2 * 2 * 2^Nat.clog 2 (q+1)) * _ = _
    field_simp
  rw [hK, show (2:ℝ)^(p+2*n) = Real.exp ((q:ℝ)*Real.log 2) by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)], ← Real.exp_add,
    ← Real.exp_zero]
  apply Real.exp_lt_exp.mpr
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg q)]

def translate {p : ℕ} (z : Bits p) : Equiv.Perm (Bits p) where
  toFun c i := xor (z i) (c i)
  invFun c i := xor (z i) (c i)
  left_inv c := by funext i; simp
  right_inv c := by funext i; simp

/-- Simultaneously flatten the conditional total variation distances for
all input pairs and all translated prefix values. -/
theorem flatten {n p : ℕ} (distance : Bits n → Bits n → Bits p → ℝ)
    (hb : ∀ x y z, distance x y z ∈ Set.Icc 0 1)
    (hm : ∀ x y, (𝔼 z, distance x y z) ≤ tolerance n / 2) :
    ∃ C : Fin (2 ^ indexBits n p) → Bits p, ∀ x y z,
      (∑ j, distance x y (translate z (C j))) <
        (2:ℝ)^(indexBits n p) * tolerance n := by
  let test (i : Bits n × Bits n × Bits p) (c : Bits p) :=
    distance i.1 i.2.1 (translate i.2.2 c)
  have hv (i) : (𝔼 c, test i c) ≤ tolerance n / 2 := by
    calc
      _ = 𝔼 c, distance i.1 i.2.1 c :=
        Fintype.expect_equiv (translate i.2.2) _ _ (fun _ => rfl)
      _ ≤ _ := hm _ _
  have hcard : Fintype.card (Bits n × Bits n × Bits p) = 2 ^ (p+2*n) := by
    simp [Bits, pow_add, two_mul, Nat.mul_assoc, Nat.mul_comm]
  obtain ⟨C,hC⟩ := simultaneous (K := 2 ^ indexBits n p) (by positivity) test
    (τ := tolerance n) (by unfold tolerance; positivity) (fun i c => hb _ _ _) hv
    (by simpa [hcard] using union_bound n p)
  exact ⟨C,fun x y z => by simpa [test] using hC (x,y,z)⟩

end
end PolynomialPrivate.PrefixOffsets

end

-- Source: PsmLean/PolynomialPrivate/PrefixFallback.lean
section
/-! # Fallback on globally bad tapes, preserving each physical prefix wire -/
namespace PolynomialPrivate.PrefixPSM
open Finset Repair
noncomputable section

def pairWord {a b : ℕ} : Bits (a+b) ≃ Bits a × Bits b where
  toFun z := (fun i => z (finSumFinEquiv (.inl i)), fun j => z (finSumFinEquiv (.inr j)))
  invFun t i := Sum.elim t.1 t.2 (finSumFinEquiv.symm i)
  left_inv z := by
    funext i
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    cases i <;> simp
  right_inv t := by simp

def Layout.append {n r a b : ℕ} (A : Layout n r a) (B : Layout n r b) : Layout n r (a+b) where
  owner j := Sum.elim A.owner B.owner (finSumFinEquiv.symm j)
  label u j := Sum.elim (A.label u) (B.label u) (finSumFinEquiv.symm j)

@[simp] theorem append_run {n r a b : ℕ} (A : Layout n r a) (B : Layout n r b)
    (x : Bits n) (u : Bits r) :
    (A.append B).run x u = pairWord.symm (A.run x u, B.run x u) := by
  funext i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  cases j <;> simp [Layout.append, Layout.run,pairWord]

variable {n r p s : ℕ} (P : Split n r p s)

def joint (x : Bits n) (u : Bits r) := (P.front.run x u,P.suffix.run x u)

def bad (f : Bits n → Bool) := badTapes (joint P) P.decode f

private def tag (party : Fin n) (f : Bits n → Bool) : Layout n r 1 where
  owner _ := party
  label u _ _ := decide (u ∈ bad P f)

private def inputCopies (f : Bits n → Bool) : Layout n r n where
  owner i := i
  label u _ b := if u ∈ bad P f then b else false

private theorem tag_run (party : Fin n) (f : Bits n → Bool) (x : Bits n) (u : Bits r) :
    (tag P party f).run x u = fun _ => decide (u ∈ bad P f) := rfl

private theorem copies_run (f : Bits n → Bool) (x : Bits n) (u : Bits r) :
    (inputCopies P f).run x u = fun i => if u ∈ bad P f then x i else false := rfl

private def closedWord (t : Bits p × Bits s) : Bits p × Bits ((s+1)+n) :=
  (t.1, pairWord.symm (pairWord.symm (t.2, fun _ => false),fun _ => false))

/-- The dealer computes the tag offline. The ordinary suffix can be sent on
every tape. Each sender reveals its own input only under the bad-tape tag. -/
def fallback (party : Fin n) (f : Bits n → Bool) : Split n r p ((s+1)+n) where
  front := P.front
  suffix := (P.suffix.append (tag P party f)).append (inputCopies P f)
  decode t :=
    let outer := pairWord t.2
    let inner := pairWord outer.1
    if inner.2 0 then f outer.2 else P.decode (t.1,inner.1)

private theorem outside_bad (party : Fin n) (f : Bits n → Bool) (x : Bits n)
    (u : Bits r) (hu : u ∉ bad P f) :
    joint (fallback P party f) x u = closedWord (joint P x u) := by
  simp only [joint, fallback, closedWord, append_run, tag_run, copies_run, if_neg hu, decide_eq_false hu]

theorem fallback_correct (party : Fin n) (f : Bits n → Bool) (x : Bits n) (u : Bits r) :
    (fallback P party f).decode (joint (fallback P party f) x u) = f x := by
  by_cases h : u ∈ bad P f
  · simp [joint, fallback, tag_run, copies_run, h]
  · have hc : P.decode (joint P x u) = f x := by
      by_contra he; exact h ((mem_badTapes _ _ _ _).mpr ⟨x,he⟩)
    rw [outside_bad P party f x u h]
    simpa [fallback,closedWord,joint] using hc

private theorem image_event {A B C : Type*} [Fintype A] [Fintype B] [DecidableEq C]
    (v : A → B) (g : B → C) (S : Finset C) :
    eventCount (g ∘ v) S = eventCount v (univ.filter fun b => g b ∈ S) := by
  classical simp [eventCount]

/-- One global bad set gives (old variation + twice its mass) for the joint
prefix/suffix law. The prefix remains pointwise equal on every input and tape. -/
theorem fallback_close (party : Fin n) (f : Bits n → Bool) (E d : ℕ)
    (herr : ∀ x, eventCount (joint P x) (univ.filter fun t => P.decode t ≠ f x) ≤ E)
    (hpair : ∀ x y, f x = f y → ∀ A,
      eventCount (joint P x) A ≤ eventCount (joint P y) A + d)
    (x y : Bits n) (hxy : f x = f y) (A : Finset (Bits p × Bits ((s+1)+n))) :
    eventCount (joint (fallback P party f) x) A ≤
      eventCount (joint (fallback P party f) y) A + (d + 2*(2^n*E)) := by
  classical
  have hb : (bad P f).card ≤ 2^n*E := by
    simpa [bad,Bits] using badTapes_bound (joint P) P.decode f E herr
  have hx := eventCount_change (joint (fallback P party f) x) (closedWord ∘ joint P x)
    (bad P f) (fun u hu => outside_bad P party f x u hu) A
  have hy := eventCount_change (closedWord ∘ joint P y) (joint (fallback P party f) y)
    (bad P f) (fun u hu => (outside_bad P party f y u hu).symm) A
  rw [image_event] at hx hy
  have h := hpair x y hxy (univ.filter fun t => closedWord t ∈ A)
  omega

/-- The original 2^(-8n) accuracy implies the post-fallback target
2^(-3n-1) in integer arithmetic. -/
theorem budget {n N E d : ℕ} (hn : 0 < n)
    (hE : 2^(8*n)*E ≤ N) (hd : 2^(8*n)*d ≤ N) :
    2^(3*n+1)*(d + 2*(2^n*E)) ≤ N := by
  let M := max d E
  have hM : 2^(8*n)*M ≤ N := by rcases le_total d E with h | h <;> simp_all [M]
  have hcount : d + 2*(2^n*E) ≤ (1 + 2*2^n)*M := by
    rw [add_mul,one_mul,mul_assoc]
    exact Nat.add_le_add (le_max_left ..)
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (le_max_right ..)))
  have hscale : 2^(3*n+1)*(1+2*2^n) ≤ 2^(8*n) := by
    calc
      _ ≤ 2^(3*n+1) * (2^(n+2)) := by
        apply Nat.mul_le_mul_left
        simp only [pow_succ]
        have := Nat.two_pow_pos n
        omega
      _ = 2^((3*n+1)+(n+2)) := (pow_add ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.mul_le_mul_left _ hcount).trans (by
    rw [← Nat.mul_assoc]; exact (Nat.mul_le_mul_right _ hscale).trans hM)

end
end PolynomialPrivate.PrefixPSM

end

-- Source: PsmLean/PolynomialPrivate/ReversibleBatch.lean
section
/-! Independent reversible slots with a common codeword. Probe and matrix
coordinates form a uniform prefix. Changing their order or splitting off
the vertex labels never requires a second implementation of the protocol. -/
namespace PolynomialPrivate.ReversibleBatch
open ReversibleSlot ReversiblePath Ragavan Finset PrefixPSM
open scoped BigOperators
noncomputable section

abbrev Header (n d b : ℕ) := Bits b × Tables n d
abbrev Output (n d b : ℕ) := Header n d b × Slot.Labels (edges d)
abbrev Raw (n d b k L : ℕ) := Bits k × (Fin L → Bits b × Seed n d)

def front (n d b L : ℕ) := L*(b + edges d*n*n)
def suffix (d L : ℕ) := L * edges d
def random (n d b k L : ℕ) := k + L*(b + (Nat.clog 2 (edges d) + (edges d*n*n + edges d)))

variable {n d b k L : ℕ}

def one (g : Bits b → low (Fin n) d) (x : Bits n) (v : Bool)
    (r : Bits b × Seed n d) : Output n d b :=
  let y := sample (g r.1) x v r.2
  ((r.1,y.1),y.2)

def run (g : Bits b → low (Fin n) d) (book : Bits k → Fin L → Bool) (x : Bits n)
    (r : Raw n d b k L) (l : Fin L) := one g x (book r.1 l) (r.2 l)

theorem prod_expect {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    (𝔼 t, f t) = 𝔼 a, 𝔼 b, f (a,b) := by
  rw [← univ_product_univ,expect_product' _ _ (fun a b => f (a,b))]

def z (g : Bits b → low (Fin n) d) (x : Bits n) (v : Bool) : Output n d b → ℝ :=
  SlotInformation.slotRatio (Nat.zero_lt_succ _) (fun h => answers (g h.1) x h.2) v

theorem one_density (g : Bits b → low (Fin n) d) (x : Bits n) (v : Bool) :
    Sampling.HasDensity (one g x v) (z g x v) := by
  intro f
  rw [prod_expect,prod_expect,prod_expect]
  apply expect_congr rfl
  intro u _
  have h := density (g u) x v (fun a => f ((u,a.1),a.2))
  rw [prod_expect (fun t : View n d => SlotInformation.slotRatio _ (answers (g u) x) v t * f ((u,t.1),t.2))] at h
  exact h

theorem run_density (g : Bits b → low (Fin n) d) (book : Bits k → Fin L → Bool) (x : Bits n) :
    Sampling.HasDensity (run g book x) (fun t => 𝔼 u, ∏ l, z g x (book u l) (t l)) := by
  intro f
  rw [prod_expect]
  have per (u : Bits k) := Sampling.independent (fun l => one g x (book u l))
    (fun l => z g x (book u l)) (fun l => one_density g x (book u l) )
  calc _ = 𝔼 u : Bits k, 𝔼 t, (∏ l, z g x (book u l) (t l)) * f t :=
         expect_congr rfl fun u _ => per u f
       _ = _ := by rw [expect_comm]; simp only [expect_mul]

abbrev FrontPos (n d b L : ℕ) := Fin L × (Fin b ⊕ (Fin (edges d) × Fin n × Fin n))

def frontPos : Fin (front n d b L) ≃ FrontPos n d b L :=
  Fintype.equivOfCardEq (by simp [front, FrontPos, Nat.mul_assoc])

def suffixPos : Fin (suffix d L) ≃ Fin L × Fin (edges d) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin]; simp [suffix])

def frontWord : (Fin L → Header n d b) ≃ Bits (front n d b L) where
  toFun t j := let (l,p) := frontPos j
               p.elim (t l).1 (fun (i,a,c) => bit.symm ((t l).2 i a c))
  invFun w l := (fun i => w (frontPos.symm (l,.inl i)),
    fun i a c => bit (w (frontPos.symm (l,.inr (i,a,c)))))
  left_inv t := by funext l; apply Prod.ext <;> simp
  right_inv w := by
    funext j
    obtain ⟨⟨l,p⟩,rfl⟩ := frontPos.symm.surjective j
    cases p <;> simp

def suffixWord : (Fin L → Slot.Labels (edges d)) ≃ Bits (suffix d L) where
  toFun t j := t (suffixPos j).1 (suffixPos j).2
  invFun w l i := w (suffixPos.symm (l,i))
  left_inv t := by funext l i; simp
  right_inv w := by funext j; simp

def rawTape : Bits (random n d b k L) ≃ Raw n d b k L :=
  Fintype.equivOfCardEq (by
    simp [Raw,random,Seed,View,Tables,ReversiblePath.Tape,ReversibleRows.Row,Slot.Labels,
      Slot.edgeRange,Bits,pow_add,pow_mul,mul_pow, Nat.mul_comm]
    ring)

def owner (p : Fin n) (j : FrontPos n d b L) : Fin n :=
  j.2.elim (fun _ => p) (fun (_,a,_) => a)

private theorem front_local (g : Bits b → low (Fin n) d) (book : Bits k → Fin L → Bool)
    (p : Fin n) (x y : Bits n) (t : Raw n d b k L) (j : Fin (front n d b L))
    (h : x (owner p (frontPos j)) = y (owner p (frontPos j))) :
    frontWord (fun l => (run g book x t l).1) j =
      frontWord (fun l => (run g book y t l).1) j := by
  obtain ⟨⟨l,pos⟩,rfl⟩ := frontPos.symm.surjective j
  rcases pos with i | ⟨i,a,c⟩
  · simp [frontWord,run,one]
  · simp [owner] at h
    simp only [frontWord,Equiv.coe_fn_mk,Equiv.apply_symm_apply,Sum.elim_inr,run,one,
      sample,Slot.sample]
    exact congrArg (fun row => bit.symm (row c)) (visible_local a h _ i _)

/-- Send each matrix coordinate by the sender owning its row. All probe
and label bits depend on the common tape and can use any designated sender. -/
def split (p : Fin n) (g : Bits b → low (Fin n) d) (book : Bits k → Fin L → Bool)
    (decode : (Fin L → Output n d b) → Bool) :
    Split n (random n d b k L) (front n d b L) (suffix d L) where
  front := ⟨fun j => owner p (frontPos j), fun r j v => frontWord
    (fun l => (run g book (fun _ => v) (rawTape r) l).1) j⟩
  suffix := ⟨fun _ => p, fun r j _ => suffixWord
    (fun l => (run g book (fun _ => false) (rawTape r) l).2) j⟩
  decode t := decode (fun l => (frontWord.symm t.1 l, suffixWord.symm t.2 l))

theorem front_run (p : Fin n) (g : Bits b → low (Fin n) d) (book : Bits k → Fin L → Bool)
    (decode) (x : Bits n) (r : Bits (random n d b k L)) :
    (split p g book decode).front.run x r = frontWord (fun l => (run g book x (rawTape r) l).1) := by
  funext j
  exact front_local _ _ _ _ _ _ _ rfl

theorem suffix_run (p : Fin n) (g : Bits b → low (Fin n) d) (book : Bits k → Fin L → Bool)
    (decode) (x : Bits n) (r : Bits (random n d b k L)) :
    (split p g book decode).suffix.run x r = suffixWord (fun l => (run g book x (rawTape r) l).2) := rfl

/-- The full transcript bijection keeps the prefix and suffix coordinates distinct. -/
def pack : (Fin L → Output n d b) ≃ Bits (front n d b L) × Bits (suffix d L) where
  toFun t := (frontWord (fun l => (t l).1), suffixWord (fun l => (t l).2))
  invFun t l := (frontWord.symm t.1 l,suffixWord.symm t.2 l)
  left_inv t := by simp
  right_inv t := by simp

theorem joint_run (p : Fin n) (g : Bits b → low (Fin n) d) (book : Bits k → Fin L → Bool)
    (decode) (x : Bits n) (r : Bits (random n d b k L)) :
    joint (split p g book decode) x r = pack (run g book x (rawTape r)) :=
  Prod.ext (front_run p g book decode x r) (suffix_run p g book decode x r)

theorem mean_joint (p : Fin n) (g : Bits b → low (Fin n) d) (book : Bits k → Fin L → Bool)
    (decode) (x : Bits n) (test : Bits (front n d b L) × Bits (suffix d L) → ℝ) :
    (𝔼 r, test (joint (split p g book decode) x r)) =
      𝔼 u, test (pack (run g book x u)) :=
  Fintype.expect_equiv rawTape _ _ (fun r => congrArg test (joint_run ..))

abbrev Aux (d k L : ℕ) := Bits k × (Fin L → Fin (Slot.edgeRange (edges d)) × Slot.Labels (edges d))

/-- Independently invert the exposed rows while retaining all edge indices,
original vertex coins and the book index. -/
def frontEquiv (x : Bits n) : Raw n d b k L ≃ (Fin L → Header n d b) × Aux d k L where
  toFun t := (fun l => ((t.2 l).1, visible x (Slot.chooseEdge (Nat.zero_lt_succ _)
    (t.2 l).2.1) (t.2 l).2.2.1), t.1, fun l => ((t.2 l).2.1,(t.2 l).2.2.2))
  invFun z := (z.2.1,fun l => ((z.1 l).1, (z.2.2 l).1, (visible x (Slot.chooseEdge
    (Nat.zero_lt_succ _) (z.2.2 l).1)).symm (z.1 l).2, (z.2.2 l).2))
  left_inv t := by simp
  right_inv t := by simp

theorem uniform_prefix (p : Fin n) (g : Bits b → low (Fin n) d) (book : Bits k → Fin L → Bool)
    (decode) (x : Bits n) (a : Bits (front n d b L)) :
    Nat.card {r | (split p g book decode).front.run x r = a} = Nat.card (Aux d k L) := by
  let e := (rawTape (b := b)).trans ((frontEquiv x).trans (Equiv.prodCongr frontWord (Equiv.refl (Aux d k L))))
  have he (r) : (split p g book decode).front.run x r = (e r).1 := front_run .. 
  let iso : {r | (split p g book decode).front.run x r = a} ≃ Aux d k L := {
    toFun := fun r => (e r.val).2
    invFun := fun v => ⟨e.symm (a,v),by change (split p g book decode).front.run x (e.symm (a,v)) = a; rw [he,e.apply_symm_apply]⟩
    left_inv := fun r => by
      apply Subtype.ext
      apply e.injective
      rw [e.apply_symm_apply]
      exact Prod.ext ((he r.val).symm.trans r.property).symm rfl
    right_inv := fun v => by simp }
  exact Nat.card_congr iso

end
end PolynomialPrivate.ReversibleBatch

end

-- Source: PsmLean/PolynomialPrivate/CodebookChannel.lean
section
/-! # From a single-slot information gap to a common codebook

The assumptions are single-slot likelihood identities, means and support bounds.
The conclusion quantifies over a single public decoder and all private inputs.
-/
namespace PolynomialPrivate.Codebook
open Finset
open scoped BigOperators

variable {T X : Type*} [Fintype T] [Nonempty T] [Fintype X]

/-- The full analytic coding step from a binary-input memoryless channel.
`μ false` and `μ true` are its two information values; the thresholds supplied
by the theorem separate them whenever `μ false + d < μ true - d`.
The list is selected once for all inputs, with arbitrary length `2^k`. -/
theorem slot_common_decoder {k L : ℕ} (hL : 0 < L)
    (f : X → Bool) (z : X → ZMod 2 → T → ℝ) (μ : Bool → ℝ) {a b d : ℝ}
    (hw : a < b) (hd : 0 ≤ d) (hz : ∀ x u t, 0 ≤ z x u t)
    (hn : ∀ x u, (𝔼 t, z x u t) = 1) (hu : ∀ x t, (𝔼 u, z x u t) = 1)
    (hlog : ∀ x u t, 0 < z x u t → Real.logb 2 (z x u t) ∈ Set.Icc a b)
    (hm : ∀ x u, (𝔼 t, z x u t * Real.logb 2 (z x u t)) = μ (f x)) :
    let Z := fun x (v : Fin L → ZMod 2) (t : Fin L → T) => ∏ i, z x (v i) (t i)
    let p := Real.exp (-(2 * L * d^2) / (b-a)^2)
    let cut := (2:ℝ)^(L*(μ false + d))
    let threshold := (2:ℝ)^(L*(μ true - d))
    let δ := (Fintype.card {x // f x = false} : ℝ) * (p + Real.sqrt (cut / 2^k) / 2)
    ∃ s : (Fin k → Fin L → ZMod 2) × (Fin L → ZMod 2),
      let list := fun (u : Fin k → Bool) => affineEval u s
      let E := accept f list Z threshold
      (∀ x, f x = false → uniformTV (mixture list (Z x)) ≤ δ ∧
        eventMass (mixture list (Z x)) E ≤ (Fintype.card X : ℝ) * 2^k / threshold + δ) ∧
      (∀ x, f x = true → 1 - p ≤ eventMass (mixture list (Z x)) E) := by
  dsimp only
  apply affine_common_decoder f _ (fun x v t => prod_nonneg (fun i _ => hz x (v i) (t i)))
  · intro x v
    simp only [product_average, hn, prod_const_one]
  · intro x _ t
    rw [product_average (fun (i : Fin L) (u : ZMod 2) => z x u (t i))]
    simp only [hu, prod_const_one]
  · positivity
  · positivity
  · intro x hx
    rw [expect_comm]
    apply expect_le univ_nonempty
    intro v _
    have h := (product_likelihood_tails hL (fun i => z x (v i))
      (fun i => hz x (v i)) (fun i => hn x (v i)) hw hd
      (fun i => hlog x (v i)) (fun i => hm x (v i))).1
    simpa only [hx] using h
  · intro x hx v
    have h := (product_likelihood_tails hL (fun i => z x (v i))
      (fun i => hz x (v i)) (fun i => hn x (v i)) hw hd
      (fun i => hlog x (v i)) (fun i => hm x (v i))).2
    simpa only [hx, eventMass, Set.mem_setOf_eq] using h

end PolynomialPrivate.Codebook

end

-- Source: PsmLean/PolynomialPrivate/CodebookRates.lean
section
/-! # Explicit finite parameters for the one-sided decoder

Here `d` is one quarter of the information gap and `w` is the width of the
positive-support log-likelihood interval. All powers at rate thresholds use
base two. A ceiling makes the slot count integral.
-/
namespace PolynomialPrivate.Codebook
open scoped BigOperators
open Finset

/-- A sufficient number of slots for `n` private bits and error `2⁻ʰ`. -/
noncomputable def slotCount (n h : ℕ) (w d : ℝ) : ℕ :=
  ⌈(n + h + 3 : ℝ) * max (3/d) (w^2/d^2)⌉₊ + 1

theorem count_bounds (n h : ℕ) {w d : ℝ} (hd : 0 < d) :
    let L := slotCount n h w d
    (0 < L) ∧ 3 * (n+h+3 : ℝ) ≤ L*d ∧
      (n+h+3 : ℝ) * w^2 ≤ L*d^2 ∧
      (L : ℝ) ≤ (n+h+3 : ℝ) * max (3/d) (w^2/d^2) + 2 := by
  dsimp only
  let q := (n+h+3 : ℝ)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  let y := q * max (3/d) (w^2/d^2)
  have hy : 0 ≤ y := mul_nonneg hq ((le_max_left _ _).trans' (by positivity))
  have hle : y ≤ slotCount n h w d := by
    unfold slotCount
    push_cast
    exact le_trans (Nat.le_ceil y) (by linarith)
  have hlo : q * (3/d) ≤ slotCount n h w d :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hq).trans hle
  have hhi : q * (w^2/d^2) ≤ slotCount n h w d :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hq).trans hle
  refine ⟨Nat.zero_lt_succ _, ?_, ?_, ?_⟩
  · rw [← mul_div_assoc] at hlo
    exact (mul_comm q 3) ▸ (div_le_iff₀ hd).mp hlo
  · rw [← mul_div_assoc] at hhi
    exact (div_le_iff₀ (sq_pos_of_pos hd)).mp hhi
  · change ((⌈y⌉₊ + 1 : ℕ) : ℝ) ≤ y+2
    push_cast
    linarith [Nat.ceil_lt_add_one hy]

/-- The concentration and enumeration losses use different precision parameters.
The privacy estimate only pays for `tailBits` when the protected channels
have a single reference law for every fixed public list. -/
theorem split_rate_bounds (L tailBits unionBits : ℕ) {μ w d : ℝ}
    (hm : 0 ≤ μ) (hw : 0 < w) (hd : 0 < d)
    (hbits : 1 ≤ unionBits) (hl : 3*(unionBits:ℝ) ≤ L*d) (hv : (tailBits:ℝ)*w^2 ≤ L*d^2) :
    let k := ⌊(L:ℝ)*(μ+2*d)⌋₊
    Real.exp (-(2*L*d^2)/w^2) ≤ 1/(2:ℝ)^tailBits ∧
      Real.sqrt ((2:ℝ)^(L*(μ+d)) / 2^k) / 2 ≤ 1/(2:ℝ)^unionBits ∧
      (2:ℝ)^k / 2^(L*(μ+3*d)) ≤ 1/(2:ℝ)^unionBits := by
  let k := ⌊(L:ℝ)*(μ+2*d)⌋₊
  let q := (unionBits:ℝ)
  have hq : 1 ≤ q := by dsimp [q]; exact_mod_cast hbits
  change 3*q ≤ _ at hl
  have hk : (k : ℝ) ≤ L*(μ+2*d) := Nat.floor_le (by positivity)
  have hk' : L*(μ+2*d) < (k:ℝ) + 1 := Nat.lt_floor_add_one _
  have hε (s : ℕ) : 1 / (2:ℝ)^s = (2:ℝ)^(-(s:ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
  dsimp only
  rw [hε,hε]
  constructor
  · rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    apply Real.exp_le_exp.mpr
    apply (div_le_iff₀ (sq_pos_of_pos hw)).2
    have hl2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    have hq2 : Real.log 2 * tailBits ≤ tailBits := by
      nlinarith [mul_le_mul_of_nonneg_right hl2 (by linarith : 0 ≤ q)]
    nlinarith [mul_le_mul_of_nonneg_right hq2 (sq_nonneg w)]
  constructor
  · have hr : (2:ℝ)^(L*(μ+d)) / 2^k ≤ ((2:ℝ)^(-q))^2 := by
      rw [← Real.rpow_natCast (2:ℝ) k, ← Real.rpow_sub (by norm_num),
        ← Real.rpow_natCast ((2:ℝ)^(-q)) 2, ← Real.rpow_mul (by norm_num)]
      apply (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)).2
      push_cast
      nlinarith
    have hh := Real.sqrt_le_sqrt hr
    rw [Real.sqrt_sq (by positivity)] at hh
    linarith [show 0 < (2:ℝ)^(-q) by positivity]
  · rw [← Real.rpow_natCast (2:ℝ) k, ← Real.rpow_sub (by norm_num)]
    apply (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)).2
    nlinarith


/-- Coding rate and concentration estimates, including rounding the index length down. -/
theorem codebook_rates (n h : ℕ) {μ w d : ℝ} (hm : 0 ≤ μ) (hw : 0 < w) (hd : 0 < d) :
    let L := slotCount n h w d
    let k := ⌊(L:ℝ)*(μ+2*d)⌋₊
    let ε := 1 / (2:ℝ)^(n+h+3)
    Real.exp (-(2*L*d^2)/w^2) ≤ ε ∧
      Real.sqrt ((2:ℝ)^(L*(μ+d)) / 2^k) / 2 ≤ ε ∧
      (2:ℝ)^k / 2^(L*(μ+3*d)) ≤ ε := by
  dsimp only
  let hbounds := count_bounds n h (w := w) hd
  simpa using split_rate_bounds (slotCount n h w d) (n+h+3) (n+h+3) hm hw hd (by omega)
    (by simpa using hbounds.2.1) (by simpa using hbounds.2.2.1)

abbrev AffineSeed (k L : ℕ) := (Fin k → Fin L → ZMod 2) × (Fin L → ZMod 2)

def word {k L : ℕ} (s : AffineSeed k L) (u : Fin k → Bool) : Fin L → ZMod 2 := affineEval u s

noncomputable def repeated {X T : Type*} {L : ℕ} (z : X → ZMod 2 → T → ℝ)
    (x : X) (v : Fin L → ZMod 2) (t : Fin L → T) : ℝ := ∏ i, z x (v i) (t i)

/-- Worst-input correctness and zero-fiber privacy, with the transmitted list
index sampled uniformly and the public acceptance event depending only on the transcript. -/
def GoodCode {n k L h : ℕ} {T : Type*} [Fintype T] (f : (Fin n → Bool) → Bool)
    (z : (Fin n → Bool) → ZMod 2 → T → ℝ) (s : AffineSeed k L) (E : Set (Fin L → T)) : Prop :=
  let D := fun x => mixture (word s) (repeated z x)
  (∀ x, f x = false → uniformTV (D x) ≤ 1 / (2:ℝ)^h ∧
    eventMass (D x) E ≤ 1 / (2:ℝ)^h) ∧
  (∀ x, f x = true → 1 - 1 / (2:ℝ)^h ≤ eventMass (D x) E)

/-- A finite exact-parameter version of the single-slot to one-sided-private
channel theorem. The codebook is an affine map with at most `L` index bits and
the only private reference law needed on the zero fiber is uniform. -/
theorem one_sided_code {n h : ℕ} {T : Type*} [Fintype T] [Nonempty T]
    (f : (Fin n → Bool) → Bool) (z : (Fin n → Bool) → ZMod 2 → T → ℝ)
    (μ : Bool → ℝ) {a b : ℝ} (hw : a < b)
    (hm0 : 0 ≤ μ false) (hm1 : μ true ≤ 1) (gap : μ false < μ true)
    (hz : ∀ x u t, 0 ≤ z x u t) (hn : ∀ x u, (𝔼 t, z x u t) = 1)
    (hu : ∀ x t, (𝔼 u, z x u t) = 1)
    (hlog : ∀ x u t, 0 < z x u t → Real.logb 2 (z x u t) ∈ Set.Icc a b)
    (hm : ∀ x u, (𝔼 t, z x u t * Real.logb 2 (z x u t)) = μ (f x)) :
    let d := (μ true - μ false) / 4
    let L := slotCount n h (b-a) d
    let k := ⌊(L:ℝ) * (μ false+2*d)⌋₊
    k ≤ L ∧ ∃ (s : AffineSeed k L) (E : Set (Fin L → T)), GoodCode (h := h) f z s E := by
  classical
  let d := (μ true - μ false) / 4
  let L := slotCount n h (b-a) d
  let k := ⌊(L:ℝ) * (μ false+2*d)⌋₊
  let p := Real.exp (-(2*L*d^2)/(b-a)^2)
  let cut := (2:ℝ)^(L*(μ false+d))
  let threshold := (2:ℝ)^(L*(μ true-d))
  let ε := 1 / (2:ℝ)^(n+h+3)
  have hd : 0 < d := by dsimp [d]; linarith
  have hL : 0 < L := (count_bounds n h (w := b-a) hd).1
  have hk : k ≤ L := by
    have hl : (L:ℝ) * (μ false + 2*d) ≤ L := by
      calc
        _ ≤ (L:ℝ) * 1 := by gcongr; dsimp [d]; linarith
        _ = _ := mul_one _
    exact_mod_cast (Nat.floor_le (show 0 ≤ (L:ℝ)*(μ false+2*d) by positivity)).trans hl
  refine ⟨hk, ?_⟩
  obtain ⟨s, hs⟩ := slot_common_decoder (k := k) hL f z μ hw hd.le hz hn hu hlog hm
  let E := accept f (word s) (repeated z) threshold
  have hr := codebook_rates n h hm0 (sub_pos.mpr hw) hd
  have e1 : p ≤ ε := hr.1
  have e2 : Real.sqrt (cut / 2^k) / 2 ≤ ε := hr.2.1
  have e3 : (2:ℝ)^k / threshold ≤ ε := by
    have eqr : μ true - d = μ false + 3*d := by dsimp [d]; ring
    simpa only [threshold, eqr] using hr.2.2
  let N := (2:ℝ)^n
  let δ := (Fintype.card {x // f x = false} : ℝ) * (p + Real.sqrt (cut / 2^k) / 2)
  have hcard : (Fintype.card {x // f x = false} : ℝ) ≤ N := by
    have hh := Fintype.card_subtype_le (fun x => f x = false)
    simpa [N] using (show (Fintype.card {x // f x = false} : ℝ) ≤
      Fintype.card (Fin n → Bool) by exact_mod_cast hh)
  have hδ : δ ≤ N * (ε+ε) :=
    mul_le_mul hcard (add_le_add e1 e2) (by dsimp [p]; positivity) (by positivity)
  have budget : N * ε = (1 / (2:ℝ)^h) / 8 := by
    dsimp [N, ε]
    simp [pow_add]
    field_simp
    norm_num
  refine ⟨s, E, ?_, ?_⟩
  · intro x hx
    have hzerr := hs.1 x hx
    change uniformTV (mixture (word s) (repeated z x)) ≤ δ ∧
      eventMass (mixture (word s) (repeated z x)) E ≤
        (Fintype.card (Fin n → Bool) : ℝ) * 2^k / threshold + δ at hzerr
    have hN : (Fintype.card (Fin n → Bool) : ℝ) = N := by simp [N]
    rw [hN, mul_div_assoc] at hzerr
    have cash := mul_le_mul_of_nonneg_left e3 (show 0 ≤ N by positivity)
    have small : 0 ≤ 1 / (2:ℝ)^h := by positivity
    constructor
    · apply hzerr.1.trans
      rw [mul_add] at hδ
      linarith
    · apply hzerr.2.trans
      rw [mul_add] at hδ
      linarith
  · intro x hx
    apply le_trans _ (hs.2 x hx)
    apply sub_le_sub_left
    refine e1.trans ?_
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega)

end PolynomialPrivate.Codebook

end

-- Source: PsmLean/PolynomialPrivate/CodebookCycle.lean
section
/-! # The cycle experiment with a fixed affine codebook -/
namespace PolynomialPrivate.Codebook
open scoped BigOperators
open Finset Channel

/-- The output-one channel is supported on the positive-product sign class. -/
noncomputable def cycleInformation {m : ℕ} (hm : 0 < m) (b : Bool) : ℝ :=
  classInformation (Slot.frequency hm) (!b)

noncomputable def cycleQuarterGap {m : ℕ} (hm : 0 < m) : ℝ :=
  (cycleInformation hm true - cycleInformation hm false) / 4

noncomputable def cycleWidth (m : ℕ) : ℝ := 1 - Real.logb 2 (1/(m:ℝ))

noncomputable def cycleSlots (n h : ℕ) {m : ℕ} (hm : 0 < m) : ℕ :=
  slotCount n h (cycleWidth m) (cycleQuarterGap hm)

noncomputable def cycleIndexBits (n h : ℕ) {m : ℕ} (hm : 0 < m) : ℕ :=
  ⌊(cycleSlots n h hm : ℝ) * (cycleInformation hm false + 2*cycleQuarterGap hm)⌋₊

/-- Re-index the two channel inputs by the two elements of the binary field. -/
noncomputable def cycleDensity {n m : ℕ} {Y : Type*} (hm : 0 < m)
    (answer : (Fin n → Bool) → Y → Cube m) (x : Fin n → Bool)
    (u : ZMod 2) (t : Y × Cube m) : ℝ :=
  SlotInformation.slotRatio hm (answer x) (decide (u ≠ 0)) t

theorem cycle_gap_bound {m : ℕ} (hm : 2 ≤ m) (he : Even m) :
    1 / (16 * Real.log 2 * (2:ℝ)^m * (m:ℝ)^4) ≤ cycleQuarterGap (by omega : 0 < m) := by
  have hh := information_gap hm he _ (Slot.frequency_lower hm) (Slot.frequency_sum _)
  unfold cycleQuarterGap cycleInformation
  simp only [Bool.not_true, Bool.not_false]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 4))
  rw [div_div]
  congr 1
  ring

theorem cycleWidth_pos {m : ℕ} (hm : 2 ≤ m) : 0 < cycleWidth m := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  unfold cycleWidth
  apply sub_pos.mpr
  apply (Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<2) (by positivity)).2
  rw [Real.rpow_one]
  apply (div_lt_iff₀ (by linarith)).2
  linarith

/-- Given any public answer oracle of the prescribed parity, some fixed
binary affine codebook and a single accepting set achieve the claimed
`2⁻ʰ` correctness and zero-privacy errors with an index of at most `L` bits. -/
theorem cycle_coding {n m : ℕ} (h : ℕ) {Y : Type*} [Fintype Y] [Nonempty Y]
    (hm : 2 ≤ m) (he : Even m) (f : (Fin n → Bool) → Bool)
    (answer : (Fin n → Bool) → Y → Cube m)
    (ha : ∀ x y, parity (answer x y) = sign (!(f x))) :
    let L := cycleSlots n h (by omega : 0 < m)
    let k := cycleIndexBits n h (by omega : 0 < m)
    k ≤ L ∧ ∃ (s : AffineSeed k L) (E : Set (Fin L → Y × Cube m)),
      GoodCode (h := h) f (cycleDensity (by omega) answer) s E := by
  classical
  have hp : 0 < m := by omega
  let w := Slot.frequency hp
  have hn (i) : 0 ≤ w i := (Slot.frequency_lower hm i).trans' (by positivity)
  have hmem := classInformation_mem_Icc hp w hn (Slot.frequency_sum _) 
  have hg : 0 < cycleQuarterGap hp :=
    (show 0 < 1 / (16 * Real.log 2 * (2:ℝ)^m * (m:ℝ)^4) by
      have := Real.log_pos (by norm_num : (1:ℝ)<2)
      positivity).trans_le (cycle_gap_bound hm he)
  have hwidth := cycleWidth_pos hm
  unfold cycleWidth at hwidth
  have hh (x) := SlotInformation.slot_statistics hm he (answer x) (!(f x)) (ha x)
  let z := cycleDensity hp answer
  apply one_sided_code f z (cycleInformation hp) (sub_pos.mp hwidth)
    (hmem true).1 (hmem false).2
  · unfold cycleQuarterGap at hg; linarith
  · intro x u; exact (hh x).1 (decide (u ≠ 0))
  · intro x u; exact (hh x).2.1 (decide (u ≠ 0))
  · intro x t
    rw [Fintype.expect_eq_sum_div_card, ZMod.card]
    change (∑ u : Fin 2, z x u t) / (2:ℕ) = 1
    rw [Fin.sum_univ_two]
    exact (hh x).2.2.1 t
  · intro x u; exact (hh x).2.2.2.1 (decide (u ≠ 0))
  · intro x u; exact (hh x).2.2.2.2 (decide (u ≠ 0))

end PolynomialPrivate.Codebook

end

-- Source: PsmLean/PolynomialPrivate/HomogeneousCodebook.lean
section
/-! # One codebook for all protected inputs

Equivalence of the low-output channels removes the factor counting those
inputs from soft covering. A public header can vary with the input. For
each fixed header the false-positive test enumerates only the remaining
candidates. This distinction is used at both levels of the PSM.
-/
namespace PolynomialPrivate.Codebook
open Finset Channel SlotInformation
open scoped BigOperators
noncomputable section

/-- Equal parity lists have a common relabelling of the vertex bits that
preserves every edge discrepancy, simultaneously for both sign inputs. -/
theorem discrepancy_transport {m : ℕ} (hm : 0 < m) (a b : Cube m) (hab : parity a = parity b) :
    ∃ e : Equiv.Perm (Cube m), ∀ w, discrepancies b (e w) = discrepancies a w := by
  cases m with
  | zero => omega
  | succ n =>
    let fiber (z : Cube (n+1)) := Fintype.equivOfCardEq (α := {w // discrepancies a w = z})
      (β := {w // discrepancies b w = z}) (by
        simp only [discrepancies_eq,Cycle.signedFiber_card,hab])
    exact ⟨Equiv.ofFiberEquiv fiber,Equiv.ofFiberEquiv_map fiber⟩

/-- Rows and probes may have different public answers on two inputs. A
bijection on their common header space that matches the parity suffices. -/
theorem cycle_transport {m : ℕ} {U : Type*} (hm : 0 < m) (a b : U → Cube m)
    (φ : Equiv.Perm U) (h : ∀ u, parity (a u) = parity (b (φ u))) :
    ∃ e : Equiv.Perm (U × Cube m), ∀ t v, slotRatio hm a v t = slotRatio hm b v (e t) := by
  choose relabel hr using fun u => discrepancy_transport hm (a u) (b (φ u)) (h u)
  let e : Equiv.Perm (U × Cube m) :=
    (Equiv.prodCongrRight relabel).trans (Equiv.prodCongr φ (Equiv.refl _))
  exact ⟨e, fun t v => by
    change ratio _ v (discrepancies (a t.1) t.2) =
      ratio _ v (discrepancies (b (φ t.1)) (relabel t.1 t.2))
    rw [hr]⟩

variable {H X T : Type*} [Fintype X] [Fintype T] [Nonempty T]

omit [Nonempty T] in
private theorem mixture_tv_eq {I V : Type*} [Fintype I] {L : ℕ} (list : I → Fin L → V)
    (z z' : V → T → ℝ) (e : Equiv.Perm T) (he : ∀ u t, z u t = z' u (e t)) :
    uniformTV (mixture list (fun v (t : Fin L → T) => ∏ j, z (v j) (t j))) =
      uniformTV (mixture list (fun v (t : Fin L → T) => ∏ j, z' (v j) (t j))) := by
  unfold uniformTV mixture
  apply congrArg (· / 2)
  apply Fintype.expect_equiv (Equiv.piCongrRight (fun _ : Fin L => e))
  intro t
  simp only [he,Equiv.piCongrRight_apply,Pi.map_apply]

set_option maxHeartbeats 700000 in
-- Elaborate the affine word family under the two nested likelihood averages.
/-- One fixed book and one decoder per public header, with no count of
headers or zero-inputs in the covering error. The only cardinality loss is
the number of candidates tried by the referee once the header is given. -/
theorem header_decoder {k L : ℕ} (hL : 0 < L) (f : H → X → Bool)
    (z : H → X → ZMod 2 → T → ℝ) (μ : Bool → ℝ) {a b d : ℝ}
    (hw : a < b) (hd : 0 ≤ d) (hz : ∀ h x u t, 0 ≤ z h x u t)
    (hn : ∀ h x u, (𝔼 t, z h x u t) = 1) (hu : ∀ h x t, (𝔼 u, z h x u t) = 1)
    (hlog : ∀ h x u t, 0 < z h x u t → Real.logb 2 (z h x u t) ∈ Set.Icc a b)
    (hm : ∀ h x u, (𝔼 t, z h x u t * Real.logb 2 (z h x u t)) = μ (f h x))
    (same : ∀ h x h' x', f h x = false → f h' x' = false →
      ∃ e : Equiv.Perm T, ∀ u t, z h x u t = z h' x' u (e t)) :
    let Z := fun h x (v : Fin L → ZMod 2) (t : Fin L → T) => ∏ i, z h x (v i) (t i)
    let p := Real.exp (-(2 * L * d^2)/(b-a)^2)
    let cut := (2:ℝ)^(L*(μ false+d))
    let thresh := (2:ℝ)^(L*(μ true-d))
    let δ := p + Real.sqrt (cut / 2^k)/2
    ∃ s : AffineSeed k L, ∀ h,
      let E := accept (f h) (word s) (Z h) thresh
      (∀ x, f h x = false → uniformTV (mixture (word s) (Z h x)) ≤ δ ∧
        eventMass (mixture (word s) (Z h x)) E ≤ (Fintype.card X : ℝ) * 2^k / thresh + δ) ∧
      (∀ x, f h x = true → 1-p ≤ eventMass (mixture (word s) (Z h x)) E) := by
  classical
  intro Z p cut thresh δ
  have norm (h x) (v : Fin L → ZMod 2) : (𝔼 t, Z h x v t) = 1 := by
    simp only [Z,product_average,hn,prod_const_one]
  have nonneg (h x v t) : 0 ≤ Z h x v t := prod_nonneg (fun i _ => hz ..)
  have cover : ∃ s : AffineSeed k L, ∀ h x, f h x = false →
      uniformTV (mixture (word s) (Z h x)) ≤ δ := by
    by_cases present : ∃ h x, f h x = false
    · obtain ⟨h₀,x₀,hf⟩ := present
      have avg (t : Fin L → T) : (𝔼 v, Z h₀ x₀ v t) = 1 := by
        dsimp [Z]
        rw [product_average (fun i u => z h₀ x₀ u (t i))]
        simp only [hu,prod_const_one]
      have upper : (𝔼 t, 𝔼 v, if cut < Z h₀ x₀ v t then Z h₀ x₀ v t else 0) ≤ p := by
        rw [expect_comm]
        apply expect_le univ_nonempty
        intro v _
        have h := (product_likelihood_tails hL (fun i => z h₀ x₀ (v i))
          (fun i => hz h₀ x₀ (v i)) (fun i => hn h₀ x₀ (v i)) hw hd
          (fun i => hlog h₀ x₀ (v i)) (fun i => hm h₀ x₀ (v i))).1
        simpa only [hf] using h
      have hc := soft_covering (affine_pairwise (K := Fin k) (V := Fin L → ZMod 2))
        (Z h₀ x₀) (nonneg h₀ x₀) avg (show 0 ≤ cut by dsimp [cut]; positivity) upper
      obtain ⟨s,_,hs⟩ := exists_le_of_expect_le univ_nonempty hc
      refine ⟨s,fun h x hx => ?_⟩
      obtain ⟨e,he⟩ := same h x h₀ x₀ hx hf
      refine (mixture_tv_eq (word s) _ _ e he).trans_le ?_
      simpa only [uniformTV,mixture,word,Fintype.card_fun,Fintype.card_bool,
        Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using hs
    · exact ⟨0,fun h x hx => (present ⟨h,x,hx⟩).elim⟩
  obtain ⟨s,hs⟩ := cover
  refine ⟨s,fun h => ⟨fun x hx => ⟨hs h x hx,?_⟩,fun x hx => ?_⟩⟩
  · have hh := decoder_zero (f h) (word s) (Z h) (nonneg h) (norm h) x
      (show 0 < thresh by dsimp [thresh]; positivity)
    exact hh.trans (add_le_add (by simp) (hs h x hx))
  · apply decoder_one (f h) (word s) (Z h) (nonneg h) hx
    intro v
    have hh := (product_likelihood_tails hL (fun i => z h x (v i))
      (fun i => hz h x (v i)) (fun i => hn h x (v i)) hw hd
      (fun i => hlog h x (v i)) (fun i => hm h x (v i))).2
    simpa only [hx,eventMass,Set.mem_setOf_eq,p,Z,thresh] using hh

/-- The quadratic gap loss multiplies only the desired error precision.
The separate candidate count is charged linearly in the inverse gap. -/
def headerSlots (n h : ℕ) (w d : ℝ) : ℕ :=
  ⌈max ((h+3:ℝ)*w^2/d^2) (3*(n+h+3:ℝ)/d)⌉₊ + 1

theorem headerSlots_bounds (n h : ℕ) {w d : ℝ} (hd : 0 < d) :
    let L := headerSlots n h w d
    0 < L ∧ 3*(n+h+3:ℝ) ≤ L*d ∧ (h+3:ℝ)*w^2 ≤ L*d^2 ∧
      (L:ℝ) ≤ max ((h+3:ℝ)*w^2/d^2) (3*(n+h+3:ℝ)/d) + 2 := by
  let B := max ((h+3:ℝ)*w^2/d^2) (3*(n+h+3:ℝ)/d)
  have hb : 0 ≤ B := (show 0 ≤ (h+3:ℝ)*w^2/d^2 by positivity).trans (le_max_left ..)
  have hl : B ≤ (headerSlots n h w d:ℝ) := by
    change B ≤ ((⌈B⌉₊+1:ℕ):ℝ)
    push_cast; linarith [Nat.le_ceil B]
  refine ⟨Nat.zero_lt_succ _,(div_le_iff₀ hd).1 ((le_max_right ..).trans hl),
    (div_le_iff₀ (sq_pos_of_pos hd)).1 ((le_max_left ..).trans hl),?_⟩
  change ((⌈B⌉₊+1:ℕ):ℝ) ≤ B+2
  push_cast; linarith [Nat.ceil_lt_add_one hb]

/-- At most `2^n` candidates are tested at each header. The rate statement
includes the exact threshold; this lets downstream code prove bounds on
the degree of each individual test. -/
theorem bounded_header_decoder (n h : ℕ) (cardX : Fintype.card X ≤ 2^n)
    (f : H → X → Bool) (z : H → X → ZMod 2 → T → ℝ) (μ : Bool → ℝ) {a b : ℝ}
    (hw : a < b) (h0 : 0 ≤ μ false) (h1 : μ true ≤ 1) (gap : μ false < μ true)
    (hz : ∀ h x u t, 0 ≤ z h x u t) (hn : ∀ h x u, (𝔼 t, z h x u t) = 1)
    (hu : ∀ h x t, (𝔼 u, z h x u t) = 1)
    (hlog : ∀ h x u t, 0 < z h x u t → Real.logb 2 (z h x u t) ∈ Set.Icc a b)
    (hm : ∀ h x u, (𝔼 t, z h x u t * Real.logb 2 (z h x u t)) = μ (f h x))
    (same : ∀ h x h' x', f h x = false → f h' x' = false →
      ∃ e : Equiv.Perm T, ∀ u t, z h x u t = z h' x' u (e t)) :
    let d := (μ true-μ false)/4
    let L := headerSlots n h (b-a) d
    let k := ⌊(L:ℝ)*(μ false+2*d)⌋₊
    let thresh := (2:ℝ)^(L*(μ true-d))
    k ≤ L ∧ ∃ s : AffineSeed k L, ∀ c,
      let D := fun x => mixture (word s) (repeated (z c) x)
      let E := accept (f c) (word s) (repeated (z c)) thresh
      (∀ x, f c x = false → uniformTV (D x) ≤ 1/(2:ℝ)^h ∧ eventMass (D x) E ≤ 1/(2:ℝ)^h) ∧
      (∀ x, f c x = true → 1-1/(2:ℝ)^h ≤ eventMass (D x) E) := by
  intro d L k thresh
  have hd : 0 < d := by dsimp [d]; linarith
  obtain ⟨hL,hl,hv,-⟩ := headerSlots_bounds n h (w := b-a) hd
  have rates := split_rate_bounds L (h+3) (n+h+3) h0 (sub_pos.mpr hw) hd (by omega)
    (by simpa using hl) (by simpa using hv)
  obtain ⟨hc,hs,hu'⟩ := rates
  have eqr : μ true - d = μ false + 3*d := by dsimp [d]; ring
  have hk : k ≤ L := by
    have hl' : (L:ℝ)*(μ false+2*d) ≤ L := by
      calc _ ≤ (L:ℝ)*1 := by gcongr; dsimp [d]; linarith
           _ = _ := mul_one _
    exact_mod_cast (Nat.floor_le (show 0 ≤ (L:ℝ)*(μ false+2*d) by positivity)).trans hl'
  obtain ⟨s,book⟩ := header_decoder (k := k) hL f z μ hw hd.le hz hn hu hlog hm same
  have herr : 1/(2:ℝ)^(h+3) = (1/(2:ℝ)^h)/8 := by rw [pow_add]; ring
  have hs' : 1/(2:ℝ)^(n+h+3) ≤ 1/(2:ℝ)^(h+3) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have union : (Fintype.card X:ℝ)*(2:ℝ)^k/thresh ≤ 1/(2:ℝ)^(h+3) := by
    calc
      _ = (Fintype.card X:ℝ)*((2:ℝ)^k/thresh) := mul_div_assoc .. 
      _ ≤ (2:ℝ)^n*(1/(2:ℝ)^(n+h+3)) :=
        mul_le_mul (by exact_mod_cast cardX) (by simpa only [thresh,eqr] using hu')
          (by dsimp [thresh]; positivity) (by positivity)
      _ = _ := by rw [Nat.add_assoc,pow_add]; field_simp
  have hp : 0 < (1/(2:ℝ)^h) := by positivity
  refine ⟨hk,s,fun c => ⟨fun x hx => ?_,fun x hx => ?_⟩⟩
  · obtain ⟨hpr,hfp⟩ := (book c).1 x hx
    exact ⟨hpr.trans (by linarith [hs.trans hs',hc,herr]),
      hfp.trans (by linarith [hs.trans hs',hc,herr,union])⟩
  · exact (le_trans (by linarith [hc,herr]) ((book c).2 x hx))

end
end PolynomialPrivate.Codebook

end

-- Source: PsmLean/PolynomialPrivate/SliceAddress.lean
section
/-! # Short binary linear addresses for coalitions on a slice

A column of a binary linear map can be chosen to avoid one previously
determined difference for each ordered pair of candidate rows. This gives a
deterministic existence proof of the separating linear map, including the
surjectivity needed to make compressed fair rows uniform.
-/

namespace PolynomialPrivate.SliceSharing
open Finset

abbrev F := ZMod 2
abbrev Vector (d : ℕ) := Fin d → F

private def tailMap (p : ℕ) : Vector (p + 1) →ₗ[F] Vector p where
  toFun x i := x i.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem embed_more (d t : ℕ) (s : Finset (Vector (d + t)))
    (hs : s.card ^ 2 < 2 ^ d) :
    ∃ J : Vector (d + t) →ₗ[F] Vector d, Function.Surjective J ∧ Set.InjOn J s := by
  classical
  induction t with
  | zero => exact ⟨LinearMap.id, Function.surjective_id, fun _ _ _ _ h => h⟩
  | succ t ih =>
    let T := tailMap (d + t)
    have htail : (s.image T).card ^ 2 < 2 ^ d :=
      (Nat.pow_le_pow_left card_image_le 2).trans_lt hs
    obtain ⟨K,hK,hinj⟩ := ih (s.image T) htail
    let bad := (s ×ˢ s).image (fun w => K (T w.1) - K (T w.2))
    have hbad : bad.card < (univ : Finset (Vector d)).card := by
      calc
        bad.card ≤ (s ×ˢ s).card := card_image_le
        _ = s.card ^ 2 := by simp [pow_two]
        _ < 2 ^ d := hs
        _ = (univ : Finset (Vector d)).card := by simp [Vector, F, ZMod.card]
    obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card hbad
    let J := K.comp T + (LinearMap.proj 0).smulRight c
    have eval (x : Vector ((d + t)+1)) : J x = K (T x) + x 0 • c := rfl
    refine ⟨J, ?_, ?_⟩
    · intro y
      obtain ⟨x,rfl⟩ := hK y
      refine ⟨Fin.cons 0 x, ?_⟩
      simp [eval, T, tailMap]
    · intro x hx y hy he
      rw [eval, eval] at he
      have hneq (x y : Vector ((d + t)+1)) (hx : x ∈ s) (hy : y ∈ s) :
          K (T x) - K (T y) ≠ c := by
        intro h
        apply hc
        exact mem_image.mpr ⟨(x,y), mem_product.mpr ⟨hx,hy⟩, h⟩
      have zcases (a : F) : a = 0 ∨ a = 1 := by decide +revert
      have hhead : x 0 = y 0 := by
        rcases zcases (x 0) with h | h <;> rcases zcases (y 0) with g | g
        · exact h.trans g.symm
        · simp only [h, g, zero_smul, one_smul, add_zero] at he
          exact False.elim (hneq x y hx hy (sub_eq_iff_eq_add.mpr (he.trans (add_comm _ _))))
        · simp only [h, g, zero_smul, one_smul, add_zero] at he
          exact False.elim (hneq y x hy hx (sub_eq_iff_eq_add.mpr (he.symm.trans (add_comm _ _))))
        · exact h.trans g.symm
      rw [hhead] at he
      have hrest := hinj (mem_image_of_mem T hx) (mem_image_of_mem T hy) (add_right_cancel he)
      exact funext (Fin.cases hhead (fun j => congrFun hrest j))

/-- A finite set with fewer than 2^d ordered pairs admits a separating
surjection to at most d bits, independent of the ambient dimension. -/
theorem exists_short_address {p d : ℕ} (s : Finset (Vector p)) (hs : s.card ^ 2 < 2 ^ d) :
    ∃ m ≤ d, ∃ J : Vector p →ₗ[F] Vector m, Function.Surjective J ∧ Set.InjOn J s := by
  rcases le_total p d with h | h
  · exact ⟨p,h,LinearMap.id,Function.surjective_id, fun _ _ _ _ he => he⟩
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨d, le_rfl, embed_more d t s hs⟩

def rankHeight (n k : ℕ) : ℕ := 1 + Nat.clog 2 (n.choose k)

/-- For an injective representation of the k-sets, the bound is
2(1+ceil(log₂ (n choose k))). -/
theorem compress_coalitions {n k p : ℕ}
    (repr : {A : Finset (Fin n) // A.card = k} → Vector p) (hr : Function.Injective repr) :
    ∃ m ≤ 2 * rankHeight n k, ∃ J : Vector p →ₗ[F] Vector m,
      Function.Surjective J ∧ Function.Injective (J ∘ repr) := by
  classical
  let s := univ.image repr
  have hc : s.card = n.choose k := by
    simp [s, card_image_of_injective _ hr, Fintype.card_finset_len]
  have hle := Nat.le_pow_clog (b := 2) (by decide) (n.choose k)
  have hlt : s.card ^ 2 < 2 ^ (2 * rankHeight n k) := by
    calc
      _ ≤ (2 ^ Nat.clog 2 (n.choose k)) ^ 2 := Nat.pow_le_pow_left (hc ▸ hle) _
      _ = 2 ^ (Nat.clog 2 (n.choose k) * 2) := (pow_mul ..).symm
      _ < _ := Nat.pow_lt_pow_right (by decide) (by unfold rankHeight; omega)
  obtain ⟨m,hm,J,hJ,hi⟩ := exists_short_address s hlt
  exact ⟨m,hm,J,hJ,fun x y he => hr (hi (mem_image_of_mem repr (mem_univ x))
    (mem_image_of_mem repr (mem_univ y)) he)⟩

/-- The k evaluations used by the coalition recover the entire coefficient
vector of a degree-<k polynomial. -/
theorem recover_coefficients {E : Type*} [Field E] {k : ℕ} (α : Fin k ↪ E) :
    Function.Injective (Matrix.vandermonde α).mulVec :=
  Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr α.injective)))

end PolynomialPrivate.SliceSharing

end

-- Source: PsmLean/PolynomialPrivate/ProjectedTests.lean
section
/-! # Short public linear probes for the inner acceptance predicate

Any OR of degree-bounded tests can be replaced by a list of at most
`2*n+3` binary linear combinations of the same degree. Sampling a linear
combination of this list takes that many fair bits, regardless of the
original number of candidate tests. The bit is identically zero on a
rejecting transcript and exactly balanced on every accepting transcript.
-/
namespace PolynomialPrivate.ProjectedTests
open Finset Ragavan
open scoped BigOperators
noncomputable section

abbrev Vector := SliceSharing.Vector

def dot {m : ℕ} (u v : Vector m) : F := ∑ i, u i * v i

theorem probe_zero {m : ℕ} (u : Vector m) : dot u 0 = 0 := by simp [dot]

private theorem flip_dot {m : ℕ} (v : Vector m) (p : Fin m) (hp : v p = 1) (u : Vector m) :
    dot (u + Pi.single p 1) v = dot u v + 1 := by
  simp only [dot,Pi.add_apply,add_mul,sum_add_distrib,Pi.single_apply,ite_mul,one_mul,zero_mul]
  simp [hp]

/-- Every nonzero parity partitions the probe space into two equal fibers. -/
theorem dot_fiber {m : ℕ} {v : Vector m} (hv : v ≠ 0) (s : F) :
    2 * Fintype.card {u : Vector m // dot u v = s} = Fintype.card (Vector m) := by
  classical
  obtain ⟨p,hp⟩ : ∃ p, v p ≠ 0 := by
    by_contra! h; exact hv (funext h)
  have binary (t : F) : t = 0 ∨ t = 1 := by
    fin_cases t <;> first | exact Or.inl rfl | exact Or.inr rfl
  have hp' : v p = 1 := (binary (v p)).resolve_left hp
  let shift : Equiv.Perm (Vector m) := Equiv.addRight (Pi.single p 1)
  let e : {u : Vector m // dot u v = s} ≃ {u : Vector m // dot u v ≠ s} :=
    shift.subtypeEquiv fun u => by
      change dot u v = s ↔ dot (u + Pi.single p 1) v ≠ s
      rw [flip_dot v p hp']
      generalize dot u v = a
      rcases binary a with rfl | rfl <;> rcases binary s with rfl | rfl <;> simp [CharTwo.add_self_eq_zero]
  have hc := Fintype.card_congr e
  rw [Fintype.card_subtype_compl (fun u : Vector m => dot u v = s)] at hc
  have hle := Fintype.card_subtype_le (fun u : Vector m => dot u v = s)
  omega

theorem avg_dot {m : ℕ} {v : Vector m} (hv : v ≠ 0) (g : F → ℝ) :
    (𝔼 u : Vector m, g (dot u v)) = (g 0 + g 1)/2 := by
  rw [Fintype.expect_eq_sum_div_card, ← Fintype.sum_fiberwise' (fun u => dot u v) g]
  set N := Fintype.card (Vector m)
  have hc (s : F) := dot_fiber hv s
  have pos : 0 < N := Fintype.card_pos
  have he (s : F) : (Fintype.card {u : Vector m // dot u v = s} : ℝ) = (N:ℝ)/2 := by
    have hh : (2:ℝ) * Fintype.card {u : Vector m // dot u v = s} = N := by exact_mod_cast hc s
    linarith
  simp only [sum_const,card_univ,nsmul_eq_mul,he]
  change (∑ i : Fin 2, ((N:ℝ)/2) * g (i:F)) / N = _
  rw [Fin.sum_univ_two]
  have hNr : (N:ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  field_simp; ring_nf; rfl

theorem probe_transport {m : ℕ} {v w : Vector m} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ e : Equiv.Perm (Vector m), ∀ r, dot (e r) w = dot r v := by
  classical
  let fib (s : F) := Fintype.equivOfCardEq (α := {u : Vector m // dot u v = s})
    (β := {u : Vector m // dot u w = s}) (by have := dot_fiber hv s; have := dot_fiber hw s; omega)
  exact ⟨Equiv.ofFiberEquiv fib,Equiv.ofFiberEquiv_map fib⟩

/-- Compress the witness indicators by a fixed public linear map, then
take a fresh dot product. The bound holds for every Boolean transcript. -/
theorem compress {n d : ℕ} {J : Type} [Fintype J] (P : J → Ragavan.Poly (Fin n))
    (deg : ∀ j, LowDegree d (P j)) :
    ∃ r ≤ 2*n+3, ∃ v : Vector n → Vector r,
      (∀ x, v x = 0 ↔ ∀ j, P j x = 0) ∧ ∀ b, LowDegree d (fun x => dot b (v x)) := by
  classical
  let e := Fintype.equivFin J
  let eval (x : Vector n) (j : Fin (Fintype.card J)) : F := P (e.symm j) x
  let s := insert 0 (univ.image eval)
  have hs : s.card ≤ 2^n+1 :=
    (card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans (by simp [Vector,
      SliceSharing.Vector,SliceSharing.F,ZMod.card])) _)
  have hs' : s.card^2 < 2^(2*n+3) := by
    calc
      _ ≤ (2^(n+1))^2 := Nat.pow_le_pow_left
        (hs.trans (by rw [pow_succ]; have := Nat.two_pow_pos n; omega)) _
      _ = 2^((n+1)*2) := (pow_mul ..).symm
      _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨r,hr,A,_,inj⟩ := SliceSharing.exists_short_address s hs'
  refine ⟨r,hr,fun x => A (eval x), fun x => ⟨fun hx j => ?_,fun hx => ?_⟩,fun b => ?_⟩
  · have he : eval x = 0 := inj (mem_insert_of_mem (mem_image_of_mem _ (mem_univ x)))
      (mem_insert_self ..) (hx.trans A.map_zero.symm)
    simpa only [eval,Equiv.symm_apply_apply,Pi.zero_apply] using congrFun he (e j)
  · have he : eval x = 0 := by funext j; exact hx _
    change A (eval x) = 0
    rw [he,map_zero]
  · let coeff (j : Fin (Fintype.card J)) := dot b (A (Pi.single j 1))
    have expand (x : Vector n) : dot b (A (eval x)) = ∑ j, coeff j * eval x j := by
      have h (z : Vector (Fintype.card J)) : (∑ j, z j • Pi.single j (1:F)) = z := by
        funext i; simp [Pi.single_apply]
      conv_lhs => rw [← h (eval x),map_sum]
      simp only [map_smul,dot,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,coeff]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => by rw [sum_mul]; apply sum_congr rfl; intros; ring
    rw [show (fun x => dot b (A (eval x))) = ∑ j, coeff j • P (e.symm j) by
      funext x; simpa [eval] using expand x]
    exact Submodule.sum_mem _ fun j _ => (low _ d).smul_mem _ (deg _)

end
end PolynomialPrivate.ProjectedTests

end

-- Source: PsmLean/PolynomialPrivate/ProbedCycle.lean
section
/-! # Coding with a transmitted random parity probe

At an inner acceptance, the outer parity is the dot product with a
nonzero vector. At an inner rejection, all probes give the high channel.
A common codebook works on all inner acceptances even after revealing
the sampled probe. The covering error has no union loss over inner rows.
-/
namespace PolynomialPrivate.ProbedCycle
open Finset Channel Codebook SlotInformation
open scoped BigOperators
noncomputable section

variable {X H Y U : Type} [Fintype X] [Fintype Y] [Nonempty Y] [Fintype U] [Nonempty U]
variable {m : ℕ}

def density (hm : 0 < m) (A : H → X → U → Y → Cube m) (c : H) (x : X) (s : ZMod 2)
    (t : (U × Y) × Cube m) :=
  slotRatio hm (fun h => A c x h.1 h.2) (decide (s ≠ 0)) t

private lemma mean_prod {A B : Type} [Fintype A] [Fintype B] (g : A × B → ℝ) :
    (𝔼 p, g p) = 𝔼 a, 𝔼 b, g (a,b) := by
  rw [← univ_product_univ, expect_product' _ _ (fun a b => g (a,b))]

private lemma mean_three {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (g : (A × B) × C → ℝ) : (𝔼 p, g p) = 𝔼 a, 𝔼 q : B × C, g ((a,q.1),q.2) := by
  rw [← mean_prod (fun p : A × B × C => g ((p.1,p.2.1),p.2.2))]
  exact Fintype.expect_equiv (Equiv.prodAssoc A B C) _ _ (fun _ => rfl)

/-- This covers both the inner cycle (constant parity on each fiber) and
the outer cycle (balanced parity on its protected fiber). -/
theorem coding (n h : ℕ) (hm : 2 ≤ m) (he : Even m) (cardX : Fintype.card X ≤ 2^n)
    (f : H → X → Bool) (A : H → X → U → Y → Cube m) (par : H → X → U → Bool)
    (ha : ∀ c x u y, parity (A c x u y) = sign (par c x u))
    (μ : Bool → ℝ) (h0 : 0 ≤ μ false) (h1 : μ true ≤ 1) (gap : μ false < μ true)
    (avg : ∀ c x, (𝔼 u, classInformation (Slot.frequency (by omega : 0 < m)) (par c x u)) =
      μ (f c x))
    (same : ∀ c x c' x', f c x = false → f c' x' = false →
      ∃ e : Equiv.Perm U, ∀ u, par c x u = par c' x' (e u)) :
    let d := (μ true-μ false)/4
    let L := headerSlots n h (cycleWidth m) d
    let k := ⌊(L:ℝ)*(μ false+2*d)⌋₊
    let th := (2:ℝ)^(L*(μ true-d))
    let z := density (by omega) A
    k ≤ L ∧ ∃ s : AffineSeed k L, ∀ c,
      let D := fun x => mixture (word s) (repeated (z c) x)
      let E := accept (f c) (word s) (repeated (z c)) th
      (∀ x, f c x = false → uniformTV (D x) ≤ 1/(2:ℝ)^h ∧ eventMass (D x) E ≤ 1/(2:ℝ)^h) ∧
      (∀ x, f c x = true → 1-1/(2:ℝ)^h ≤ eventMass (D x) E) := by
  classical
  have hh c x u := slot_statistics hm he (A c x u) (par c x u) (ha c x u)
  let z := density (by omega : 0 < m) A
  apply bounded_header_decoder n h cardX f z μ (sub_pos.mp (cycleWidth_pos hm)) h0 h1 gap
  · intro c x s t; exact (hh c x t.1.1).1 _ (t.1.2,t.2)
  · intro c x s
    rw [mean_three (fun t => z c x s t)]
    calc _ = 𝔼 _u : U, (1:ℝ) := expect_congr rfl fun u _ => (hh c x u).2.1 _
         _ = _ := Fintype.expect_const _
  · intro c x t
    rw [Fintype.expect_eq_sum_div_card,ZMod.card]
    change (∑ s : Fin 2, z c x s t) / (2:ℕ) = 1
    rw [Fin.sum_univ_two]
    exact (hh c x t.1.1).2.2.1 (t.1.2,t.2)
  · intro c x s t; exact (hh c x t.1.1).2.2.2.1 _ (t.1.2,t.2)
  · intro c x s
    rw [mean_three (fun t => z c x s t * Real.logb 2 (z c x s t)),← avg]
    exact expect_congr rfl fun u _ => (hh c x u).2.2.2.2 _
  · intro c x c' x' hx hx'
    obtain ⟨e,heq⟩ := same c x c' x' hx hx'
    obtain ⟨E,hE⟩ := cycle_transport (by omega : 0 < m)
      (fun p : U × Y => A c x p.1 p.2) (fun p : U × Y => A c' x' p.1 p.2)
      (Equiv.prodCongr e (Equiv.refl Y)) (fun p => by simp [ha,heq])
    exact ⟨E,fun s t => hE t _⟩

/-- The two information values after a public random projection. -/
def mixedInformation (hm : 0 < m) (b : Bool) : ℝ :=
  let I := classInformation (Slot.frequency hm)
  if b then I false else (I false + I true)/2

theorem mixed_gap (hm : 0 < m) :
    (mixedInformation hm true - mixedInformation hm false)/4 = cycleQuarterGap hm / 2 := by
  simp [mixedInformation,cycleQuarterGap,cycleInformation]; ring

/-- Match parity and information means for the concrete uniform probe. -/
theorem projection_stats {r : ℕ} (hm : 0 < m) (v : ProjectedTests.Vector r) :
    (𝔼 u, classInformation (Slot.frequency hm) (decide (ProjectedTests.dot u v ≠ 0))) =
      mixedInformation hm (decide (v = 0)) := by
  classical
  by_cases h : v = 0
  · subst v; simp [mixedInformation,ProjectedTests.probe_zero]
  · have h' := ProjectedTests.avg_dot h
      (fun s => classInformation (Slot.frequency hm) (decide (s ≠ 0)))
    simpa [mixedInformation,h] using h'

end
end PolynomialPrivate.ProbedCycle

end

-- Source: PsmLean/PolynomialPrivate/PSMCycleCodes.lean
section
/-! # The two cycle codebooks used by the weak PSM

Each first-layer test corresponds to a specific public input and word. The
outer decoder fixes the disclosed inner header and tests all possible
short suffixes. At both layers all randomness is represented by a finite
fair-bit list index and the reversible-slot experiment.
-/
namespace PolynomialPrivate.PSMCycleCodes
open Finset Codebook SlotInformation Channel Ragavan ReversiblePath ReversibleSlot
open scoped BigOperators
noncomputable section

def innerMu (d : ℕ) := cycleInformation (Nat.zero_lt_succ (depth d))
def outerMu (d : ℕ) := ProbedCycle.mixedInformation (Nat.zero_lt_succ (depth d))
def gap (μ : Bool → ℝ) := (μ true-μ false)/4
def slots (n h d : ℕ) (μ : Bool → ℝ) := headerSlots n h (cycleWidth (edges d)) (gap μ)
def index (L : ℕ) (μ : Bool → ℝ) := ⌊(L:ℝ)*(μ false+2*gap μ)⌋₊
def threshold (L : ℕ) (μ : Bool → ℝ) := (2:ℝ)^(L*(μ true-gap μ))

/-- Statistical guarantees refer to the actual transmitted list mixture.
The exact acceptance set is retained for polynomial witness compilation. -/
def CodeOK {X Y : Type} [Fintype Y] {k L : ℕ} (h : ℕ) (f : X → Bool)
    (z : X → F → Y → ℝ) (s : AffineSeed k L) (th : ℝ) : Prop :=
  let D := fun x => mixture (word s) (repeated z x)
  let E := accept f (word s) (repeated z) th
  (∀ x, f x = false → uniformTV (D x) ≤ 1/(2:ℝ)^h ∧ eventMass (D x) E ≤ 1/(2:ℝ)^h) ∧
  (∀ x, f x = true → 1-1/(2:ℝ)^h ≤ eventMass (D x) E)

def innerDensity {n d : ℕ} (g : low (Fin n) d) (x : Bits n) (s : F) :=
  slotRatio (Nat.zero_lt_succ (depth d)) (answers g x) (decide (s ≠ 0))

private theorem info_mem (d : ℕ) (b : Bool) : classInformation
    (Slot.frequency (Nat.zero_lt_succ (depth d))) b ∈ Set.Icc (0:ℝ) 1 :=
  classInformation_mem_Icc (Nat.zero_lt_succ (depth d)) _ (fun i => (Slot.frequency_lower (edge_bounds d).1 i).trans' (by positivity))
    (Slot.frequency_sum _) b

private theorem posgap (d : ℕ) : 0 < cycleQuarterGap (Nat.zero_lt_succ (depth d)) :=
  (show 0 < 1 / (16*Real.log 2*(2:ℝ)^(edges d)*(edges d:ℝ)^4) by
    have := Real.log_pos (by norm_num : (1:ℝ)<2)
    have := (edge_bounds d).1
    positivity).trans_le (cycle_gap_bound (edge_bounds d).1 (edge_bounds d).2.1)

/-- A single codebook covers all publicly selected decoders, databases and
addresses. Only the candidates enumerated by one decoder affect its rate. -/
theorem pure_code {H X : Type} [Fintype X] (a h n d : ℕ) (cardX : Fintype.card X ≤ 2^a)
    (f : H → X → Bool) (db : H → X → low (Fin n) d) (addr : H → X → Bits n)
    (correct : ∀ c x, bit.symm ((db c x).val (address (addr c x))) = !(f c x)) :
    let μ := innerMu d
    let L := slots a h d μ
    let k := index L μ
    k ≤ L ∧ ∃ s : AffineSeed k L, ∀ c,
      CodeOK h (f c) (fun x => innerDensity (db c x) (addr c x)) s (threshold L μ) := by
  classical
  let z c x := innerDensity (db c x) (addr c x)
  have stats c x := slot_statistics (edge_bounds d).1 (edge_bounds d).2.1
    (answers (db c x) (addr c x)) (!(f c x))
    (fun t => (parity_answers _ _ t).trans (congrArg sign (correct c x)))
  have hm : innerMu d false < innerMu d true := by
    have hh := posgap d
    change 0 < (innerMu d true - innerMu d false)/4 at hh
    linarith
  exact bounded_header_decoder a h cardX f z (innerMu d) (sub_pos.mp (cycleWidth_pos (edge_bounds d).1))
    (info_mem d true).1 (info_mem d false).2 hm
    (fun c x s t => (stats c x).1 _ _) (fun c x s => (stats c x).2.1 _)
    (fun c x t => by
      rw [Fintype.expect_eq_sum_div_card,ZMod.card]
      change (∑ s : Fin 2, z c x s t)/(2:ℕ) = 1
      rw [Fin.sum_univ_two]; exact (stats c x).2.2.1 _)
    (fun c x s t => (stats c x).2.2.2.1 _ _) (fun c x s => (stats c x).2.2.2.2 _)
    (fun c x c' x' hx hx' => by
      obtain ⟨e,he⟩ := cycle_transport (Nat.zero_lt_succ (depth d))
        (answers (db c x) (addr c x)) (answers (db c' x') (addr c' x'))
        (Equiv.refl _) (fun t => by simp [parity_answers,correct,hx,hx'])
      exact ⟨e,fun s t => he t _⟩)

theorem inner_code (n h : ℕ) (f : Bits n → Bool) (g : low (Fin n) n)
    (correct : ∀ x, bit.symm (g.val (address x)) = !(f x)) :
    let μ := innerMu n
    let L := slots n h n μ
    let k := index L μ
    k ≤ L ∧ ∃ s : AffineSeed k L, CodeOK h f (innerDensity g) s (threshold L μ) := by
  obtain ⟨hk,s,hs⟩ := pure_code (H := Unit) n h n n (by simp [Bits])
    (fun _ => f) (fun _ _ => g) (fun _ x => x) (fun _ => correct)
  exact ⟨hk,s,hs ()⟩

/-- The projected outer code for any division of the actual physical inner
transcript into a public header and an `a`-bit suffix. -/
theorem outer_code {H : Type} {N d r : ℕ} (a h : ℕ) (addressOf : H → Bits a → Bits N)
    (g : ProjectedTests.Vector r → low (Fin N) d)
    (v : Bits N → ProjectedTests.Vector r)
    (hv : ∀ z b, (g b).val (address z) = ProjectedTests.dot b (v z)) :
    let μ := outerMu d
    let L := slots a h d μ
    let k := index L μ
    let z := ProbedCycle.density (Nat.zero_lt_succ (depth d))
      (fun c x b => answers (g b) (addressOf c x))
    k ≤ L ∧ ∃ s : AffineSeed k L, ∀ c,
      CodeOK h (fun x => decide (v (addressOf c x) = 0)) (z c) s (threshold L μ) := by
  classical
  let par := fun c x b => decide (ProjectedTests.dot b (v (addressOf c x)) ≠ 0)
  have hm : outerMu d false < outerMu d true := by
    have hh := posgap d
    change 0 < (innerMu d true - innerMu d false)/4 at hh
    simp only [outerMu,ProbedCycle.mixedInformation,if_true,Bool.false_eq_true,if_false,
      innerMu,cycleInformation,Bool.not_true,Bool.not_false] at *
    linarith
  have nonneg : 0 ≤ outerMu d false := by
    have h₁ := (info_mem d true).1
    have h₂ := (info_mem d false).1
    change 0 ≤ (_+_)/2; linarith
  refine ProbedCycle.coding a h (edge_bounds d).1 (edge_bounds d).2.1 (by simp [Bits])
    _ _ par (fun c x b t => ?_) (outerMu d) nonneg (info_mem d false).2 hm
    (fun c x => ProbedCycle.projection_stats _ _) (fun c x c' x' hx hx' => ?_)
  · simp [parity_answers,hv,par,bit]
  · have hl : v (addressOf c x) ≠ 0 := by simpa using hx
    have hr : v (addressOf c' x') ≠ 0 := by simpa using hx'
    obtain ⟨e,he⟩ := ProjectedTests.probe_transport hl hr
    exact ⟨e,fun u => by simp only [par,he]⟩

end
end PolynomialPrivate.PSMCycleCodes

end

-- Source: PsmLean/PolynomialPrivate/PSMParameters.lean
section
/-! Predicate-independent dimensions of the inner and outer bitwise PSM. -/
namespace PolynomialPrivate.PSMRates
open ReversiblePath ReversibleBatch PSMCycleCodes
noncomputable section

def l₁ (n h : ℕ) := slots n h n (innerMu n)
def k₁ (n h : ℕ) := index (l₁ n h) (innerMu n)
def p₁ (n h : ℕ) := front n n 0 (l₁ n h)
def s₁ (n h : ℕ) := suffix n (l₁ n h)
def r₁ (n h : ℕ) := random n n 0 (k₁ n h) (l₁ n h)
def size (n h : ℕ) := p₁ n h + s₁ n h
def degree (n h : ℕ) := l₁ n h * edges n * max 1 (4*n)
def probes (n h : ℕ) := 2*size n h+3
def l₂ (n h : ℕ) := slots (s₁ n h) h (degree n h) (outerMu (degree n h))
def k₂ (n h : ℕ) := index (l₂ n h) (outerMu (degree n h))
def p₂ (n h : ℕ) := front (size n h) (degree n h) (probes n h) (l₂ n h)
def s₂ (n h : ℕ) := suffix (degree n h) (l₂ n h)
def r₂ (n h : ℕ) := random (size n h) (degree n h) (probes n h) (k₂ n h) (l₂ n h)
def weakPrefix (n h : ℕ) := p₁ n h + p₂ n h
def weakSuffix (n h : ℕ) := s₂ n h
def weakCoins (n h : ℕ) := r₁ n h + r₂ n h

def groupWidth (n h : ℕ) := p₁ n h + (p₁ (s₁ n h) h + s₁ (s₁ n h) h)
def groupCoins (n h : ℕ) := r₁ n h + r₁ (s₁ n h) h

end
end PolynomialPrivate.PSMRates

end

-- Source: PsmLean/PolynomialPrivate/SoftCost.lean
section
/-! # Uniform natural-number costs up to fixed polylogarithms

The multiplier and logarithmic exponent are independent of input size. A
function admitting this bound at exponent zero is polylogarithmic.
-/
namespace PolynomialPrivate.SoftCost

def logFactor (n : ℕ) := (n+2).log2+1

def Bound (d : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ C k : ℕ, ∀ n, f n ≤ C * (n+2)^d * (logFactor n)^k

theorem mono {d : ℕ} {f g : ℕ → ℕ} (hf : Bound d f) (h : ∀ n, g n ≤ f n) :
    Bound d g := by obtain ⟨C,k,hC⟩ := hf; exact ⟨C,k,fun n => (h n).trans (hC n)⟩

theorem weaken {d e : ℕ} {f : ℕ → ℕ} (hf : Bound d f) (h : d ≤ e) : Bound e f := by
  obtain ⟨C,k,hC⟩ := hf
  exact ⟨C,k,fun n => (hC n).trans (by gcongr; omega)⟩

theorem const (c : ℕ) : Bound 0 (fun _ => c) := ⟨c,0,by simp⟩
theorem input : Bound 1 id := ⟨1,0,by simp⟩
theorem log_factor : Bound 0 logFactor := ⟨1,1,by simp⟩

theorem add {d : ℕ} {f g : ℕ → ℕ} (hf : Bound d f) (hg : Bound d g) :
    Bound d (fun n => f n+g n) := by
  obtain ⟨A,k,hA⟩ := hf
  obtain ⟨B,j,hB⟩ := hg
  refine ⟨A+B,k+j,fun n => (Nat.add_le_add (hA n) (hB n)).trans ?_⟩
  have hpos : 0 < logFactor n := Nat.zero_lt_succ _
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos (by omega)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos (by omega)))

theorem mul {d e : ℕ} {f g : ℕ → ℕ} (hf : Bound d f) (hg : Bound e g) :
    Bound (d+e) (fun n => f n*g n) := by
  obtain ⟨A,k,hA⟩ := hf
  obtain ⟨B,j,hB⟩ := hg
  exact ⟨A*B,k+j,fun n => (Nat.mul_le_mul (hA n) (hB n)).trans_eq (by rw [pow_add,pow_add]; ring)⟩

theorem pow {d : ℕ} {f : ℕ → ℕ} (hf : Bound d f) (k : ℕ) :
    Bound (d*k) (fun n => (f n)^k) := by
  obtain ⟨A,j,hA⟩ := hf
  refine ⟨A^k,j*k,fun n => (Nat.pow_le_pow_left (hA n) _).trans_eq ?_⟩
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul]

theorem logFactor_le (n : ℕ) : logFactor n ≤ n+2 := by
  have h := Nat.log_lt_self 2 (by omega : n+2 ≠ 0)
  unfold logFactor; rw [Nat.log2_eq_log_two]; omega

/-- The binary length of any softly polynomial resource is at most a
constant times the binary length of the input. -/
theorem log_le {d : ℕ} {f : ℕ → ℕ} (hf : Bound d f) :
    ∃ A, ∀ n, Nat.clog 2 (f n) ≤ A * logFactor n := by
  obtain ⟨C,k,hC⟩ := hf
  refine ⟨C+d+k,fun n => Nat.clog_le_of_le_pow ?_⟩
  let l := logFactor n
  have hx : n+2 ≤ 2^l := (Nat.lt_log2_self (n := n+2)).le
  have hc : C ≤ 2^(C*l) := (Nat.lt_two_pow_self (n := C)).le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)))
  calc
    f n ≤ C*(n+2)^d*l^k := hC n
    _ ≤ 2^(C*l)*(2^l)^d*(2^l)^k :=
      Nat.mul_le_mul (Nat.mul_le_mul hc (Nat.pow_le_pow_left hx _))
        (Nat.pow_le_pow_left ((logFactor_le n).trans hx) _)
    _ = _ := by rw [← pow_mul,← pow_mul,← pow_add,← pow_add]; congr 1; ring

theorem clog {d : ℕ} {f : ℕ → ℕ} (hf : Bound d f) : Bound 0 (fun n => Nat.clog 2 (f n)) := by
  obtain ⟨A,h⟩ := log_le hf
  exact ⟨A,1,by simpa using h⟩

theorem log2 {d : ℕ} {f : ℕ → ℕ} (hf : Bound d f) : Bound 0 (fun n => (f n).log2) :=
  mono (clog hf) (fun n => by rw [Nat.log2_eq_log_two]; exact Nat.log_le_clog ..)

theorem comp {a b : ℕ} {f g : ℕ → ℕ} (hf : Bound a f) (hg : Bound b g) :
    Bound (a*b) (fun n => f (g n)) := by
  obtain ⟨C,k,hC⟩ := hf
  have harg := add hg (weaken (const 2) (Nat.zero_le b))
  have hlog : Bound 0 (fun n => logFactor (g n)) := add (log2 harg) (const 1)
  have v := mul (mul (const C) (pow harg a)) (pow hlog k)
  exact mono (by simpa only [Nat.zero_add,Nat.zero_mul,Nat.add_zero,Nat.mul_comm b a] using v)
    (fun n => hC (g n))

end PolynomialPrivate.SoftCost

end

-- Source: PsmLean/PolynomialPrivate/Resources.lean
section
/-! # One-sided resource exponent

The logarithmic edge-count bound is expressed without rounding as
`(8/7)^m ≤ 10 (n+h+2)`. Taking fifth powers permits an entirely integral
exponent comparison: `4^5 < (8/7)^52` absorbs every fixed polynomial in `m`.
-/
namespace PolynomialPrivate.Resources
open PolynomialPrivate.Channel PolynomialPrivate.Codebook
noncomputable section

private lemma exponential_slack (k : ℕ) : ∃ B : ℕ, ∀ m : ℕ,
    (m:ℝ)^k * ((4:ℝ)^5)^m ≤ B * (((8/7:ℝ)^m)^52) := by
  let r : ℝ := 4^5 / ((8/7:ℝ)^52)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr' : r < 1 := by dsimp [r]; norm_num
  obtain ⟨b,hb⟩ := (tendsto_pow_const_mul_const_pow_of_lt_one k hr hr').bddAbove_range
  refine ⟨⌈b⌉₊,fun m ↦ ?_⟩
  have hm := (hb (Set.mem_range_self m)).trans (Nat.le_ceil b)
  change (m:ℝ)^k * (4^5 / ((8/7:ℝ)^52))^m ≤ _ at hm
  rw [div_pow,mul_div_assoc'] at hm
  have h := (div_le_iff₀ (by positivity)).mp hm
  simpa only [← pow_mul, Nat.mul_comm 52 m] using h

lemma log_width (m : ℕ) (hm : 2 ≤ m) :
    0 ≤ 1 - Real.logb 2 (1/(m:ℝ)) ∧ 1 - Real.logb 2 (1/(m:ℝ)) ≤ 3*m := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  rw [one_div,Real.logb_inv,sub_neg_eq_add]
  have hlo : 0 ≤ Real.logb 2 m := Real.logb_nonneg (by norm_num) (by linarith)
  have hln : (1/2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have hlog : Real.logb 2 m ≤ 2*m := by
    unfold Real.logb
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
    have hh := mul_le_mul_of_nonneg_left hln (by linarith : (0:ℝ) ≤ 2*m)
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < m)]
  constructor <;> linarith

private lemma regroup (a b c d e : ℝ) : a*b*(c*(d*e)) = a*c*d*(b*e) := by ring

set_option maxHeartbeats 1400000 in
-- Normalize polynomial cost identities of degree up to 67.
/-- An absolute bound for the communication or shared fair randomness when
its implementation uses at most `100 L m (n+1)² + L` bits. The fifth power
preserves the rational exponent `67/5` through the subsequent composition. -/
theorem oneSided_cost : ∃ A : ℕ, ∀ (n h m : ℕ) (hm : 2 ≤ m), Even m →
    (8/7:ℝ)^m ≤ 10*((n:ℝ)+h+2) →
    let I := classInformation (Slot.frequency (by omega : 0 < m))
    let L := slotCount n h (1 - Real.logb 2 (1/(m:ℝ))) ((I false-I true)/4)
    (100*L*m*(n+1)^2 + L)^5 ≤ A*(n+h+2)^67 := by
  obtain ⟨B,hB⟩ := exponential_slack 55
  let K : ℕ := 101*4*48^2
  refine ⟨K^5 * B * 10^52,?_⟩
  intro n h m hm he hedges
  let x : ℝ := n+h+2
  let I := classInformation (Slot.frequency (by omega : 0 < m))
  let d := (I false-I true)/4
  let w := 1-Real.logb 2 (1/(m:ℝ))
  let L := slotCount n h w d
  let q : ℝ := 16*2^m*(m:ℝ)^4
  change (100*L*m*(n+1)^2+L)^5 ≤ _*(n+h+2)^67
  have hmx : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hx : 2 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) h]
  have hpow : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  have hmpow : (1:ℝ) ≤ (m:ℝ)^4 := one_le_pow₀ (by linarith)
  have hq : 1 ≤ q := by dsimp [q]; nlinarith [mul_le_mul hpow hmpow (by norm_num) (by positivity)]
  have gap := information_gap hm he _ (Slot.frequency_lower hm) (Slot.frequency_sum _)
  change 1 / (4 * Real.log 2 * 2^m * (m:ℝ)^4) ≤ I false - I true at gap
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog' : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hscaled : 1/q ≤ d := by
    have hden : 4*Real.log 2 * (2:ℝ)^m * (m:ℝ)^4 ≤ q/4 := by
      dsimp [q]
      calc
        _ ≤ 4*1 * (2:ℝ)^m * (m:ℝ)^4 := by gcongr
        _ = _ := by ring
    have hh := (one_div_le_one_div_of_le (by positivity) hden).trans gap
    rw [one_div_div] at hh
    dsimp [d]; rw [← mul_one_div 4] at hh; linarith
  have hd : 0 < d := lt_of_lt_of_le (one_div_pos.mpr (by linarith)) hscaled
  have hinv : 1/d ≤ q := by simpa using one_div_le_one_div_of_le (by positivity) hscaled
  obtain ⟨hw,hwidth⟩ := log_width m hm
  have hw' : 0 ≤ w := hw
  let t : ℝ := 3*m*q
  have ht : 1 ≤ t := by
    dsimp [t]; nlinarith [mul_le_mul hmx hq (by norm_num) (by positivity)]
  have hmax : max (3/d) (w^2/d^2) ≤ t^2 := by
    apply max_le
    · calc
        3/d ≤ 3*q := by
          simpa only [mul_one_div] using
            mul_le_mul_of_nonneg_left hinv (by norm_num : (0:ℝ) ≤ 3)
        _ ≤ t := by dsimp [t]; nlinarith [mul_le_mul_of_nonneg_right hmx (by linarith : 0 ≤ q)]
        _ ≤ t^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ t) (sub_nonneg.mpr ht)]
    · rw [← div_pow]
      apply pow_le_pow_left₀ (div_nonneg hw' hd.le)
      calc
        w / d = w * (1/d) := by ring
        _ ≤ (3*m) * q := mul_le_mul hwidth hinv (by positivity) (by positivity)
  have hL : (L:ℝ) ≤ 4*x*t^2 := by
    have hh := (count_bounds n h (w := w) hd).2.2.2
    change (L:ℝ) ≤ (n+h+3 : ℝ) * _ + 2 at hh
    have hh' := mul_le_mul_of_nonneg_left hmax (by positivity : 0 ≤ (n+h+3:ℝ))
    have ht2 : 1 ≤ t^2 := one_le_pow₀ ht
    have ex : (n:ℝ)+h+3 = x+1 := by dsimp [x]; ring
    rw [ex] at hh hh'
    have hh1 := mul_le_mul_of_nonneg_right hx (sq_nonneg t)
    have hh2 := mul_le_mul hx ht2 (by norm_num) (by linarith)
    linarith only [hh.trans (add_le_add_left hh' 2), hh1, hh2]
  have hn : (n:ℝ)+1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) h]
  have hraw : 100*(L:ℝ)*m*((n:ℝ)+1)^2 + L ≤ (K:ℝ)*x^3*(m:ℝ)^11*((4:ℝ)^m) := by
    have hone : 1 ≤ (m:ℝ)*x^2 := by
      have hx2 : 1 ≤ x^2 := one_le_pow₀ (by linarith)
      nlinarith [mul_le_mul hmx hx2 (by norm_num) (by positivity)]
    calc
      _ ≤ 101*(L:ℝ)*m*x^2 := by
        have hlen := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn 2)
          (by positivity : 0 ≤ 100*(L:ℝ)*m)
        nlinarith [mul_le_mul_of_nonneg_left hone (Nat.cast_nonneg (α := ℝ) L)]
      _ ≤ 101*(4*x*t^2)*m*x^2 := by gcongr
      _ = _ := by
        dsimp [K,t,q]
        rw [show (4:ℝ)^m = ((2:ℝ)^m)^2 by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num]
        ring
  have hcost := pow_le_pow_left₀ (by positivity) hraw 5
  have hcl : ((K:ℝ)*x^3*(m:ℝ)^11*4^m)^5 =
      (K:ℝ)^5*x^15*((m:ℝ)^55*((4:ℝ)^5)^m) := by
    rw [show ((4:ℝ)^5)^m = ((4:ℝ)^m)^5 by rw [← pow_mul,← pow_mul,Nat.mul_comm]]
    ring
  rw [hcl] at hcost
  have hscale : (m:ℝ)^55*((4:ℝ)^5)^m ≤ B * (10*x)^52 :=
    (hB m).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hedges 52) (by positivity))
  have result := hcost.trans (mul_le_mul_of_nonneg_left hscale (by positivity))
  have hright : (K:ℝ)^5*x^15*(B*(10*x)^52) = (K:ℝ)^5*B*10^52*x^67 := by
    rw [mul_pow, show x^67 = x^15*x^52 from pow_add x 15 52]
    exact regroup _ _ _ _ _
  rw [hright] at result
  change (100*(L:ℝ)*m*((n:ℝ)+1)^2+L)^5 ≤ (K:ℝ)^5*B*10^52*((n:ℝ)+h+2)^67 at result
  exact_mod_cast result

end
end PolynomialPrivate.Resources

end

-- Source: PsmLean/PolynomialPrivate/PSMRates.lean
section
/-! Finite slot bounds separate the number of candidates from the degree
of the database polynomial. The same estimate applies when one sender
holds a whole database and when its address is distributed bit by bit. -/
namespace PolynomialPrivate.PSMRates
open Codebook ReversiblePath ReversibleBatch PSMCycleCodes SoftCost
noncomputable section

def invBudget (d : ℕ) := 128 * (d+1) * (edges d)^4

def majorant (q h d : ℕ) :=
  (h+3)*(3*edges d)^2*(invBudget d)^2 + 3*(q+h+3)*invBudget d + 2

private theorem inv_gap (d : ℕ) :
    1/(invBudget d : ℝ) ≤ gap (innerMu d) / 2 := by
  have hm := (edge_bounds d).1
  have hp : (0:ℝ) < edges d := by exact_mod_cast (by omega : 0 < edges d)
  have he : (2:ℝ)^(edges d) ≤ 4*((d:ℝ)+1) := by exact_mod_cast (edge_bounds d).2.2
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hd : 16*Real.log 2*(2:ℝ)^edges d*(edges d:ℝ)^4 ≤ (invBudget d : ℝ)/2 := by
    calc
      _ ≤ 16*1*(4*((d:ℝ)+1))*(edges d:ℝ)^4 := by gcongr
      _ = _ := by simp [invBudget]; ring
  have pos := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h := (one_div_le_one_div_of_le (by positivity) hd).trans
    (cycle_gap_bound hm (edge_bounds d).2.1)
  change 1 / ((invBudget d : ℝ) / 2) ≤ gap (innerMu d) at h
  rw [one_div_div,div_eq_mul_inv] at h
  rw [one_div]
  linarith

/-- A single integer bound covers both the pure and the projected channel. -/
theorem slots_le (q h d : ℕ) (μ : Bool → ℝ) (kind : μ = innerMu d ∨ μ = outerMu d) :
    slots q h d μ ≤ majorant q h d := by
  have hm := (edge_bounds d).1
  have hb : 0 < invBudget d := by unfold invBudget; positivity
  have hB : (0:ℝ) < invBudget d := by exact_mod_cast hb
  have hin := inv_gap d
  have hpos : (0:ℝ) < 1 / (invBudget d:ℝ) := by positivity
  have low : 1 / (invBudget d : ℝ) ≤ gap μ := by
    rcases kind with rfl | rfl
    · linarith
    · change _ ≤ (ProbedCycle.mixedInformation _ true - ProbedCycle.mixedInformation _ false)/4
      rw [ProbedCycle.mixed_gap]; exact hin
  have hd := lt_of_lt_of_le hpos low
  have rinv : 1/gap μ ≤ (invBudget d : ℝ) := by simpa using one_div_le_one_div_of_le hpos low
  have hw := Resources.log_width (edges d) hm
  have H := (headerSlots_bounds q h (w := cycleWidth (edges d)) hd).2.2.2
  have H1 : ((h:ℝ)+3)*(cycleWidth (edges d))^2/(gap μ)^2 ≤
      ((h:ℝ)+3)*(3*(edges d:ℝ))^2*(invBudget d:ℝ)^2 := by
    rw [show ((h:ℝ)+3)*(cycleWidth (edges d))^2/(gap μ)^2 =
      ((h:ℝ)+3)*(cycleWidth (edges d))^2*(1/gap μ)^2 by ring]
    gcongr <;> first | exact hw.1 | exact hw.2 | positivity
  have H2 : 3*((q:ℝ)+h+3)/gap μ ≤ 3*((q:ℝ)+h+3)*(invBudget d:ℝ) := by
    rw [div_eq_mul_one_div]; gcongr
  change (slots q h d μ : ℝ) ≤ _ at H
  have upper := H.trans (add_le_add_left (max_le_max H1 H2) 2)
  unfold majorant
  exact_mod_cast upper.trans (add_le_add_left (max_le_add_of_nonneg (by positivity) (by positivity)) 2)

theorem edges_soft {d : ℕ → ℕ} {a : ℕ} (hd : Bound a d) : Bound 0 (fun n => edges (d n)) :=
  mono (add (log2 (add hd (weaken (const 1) (Nat.zero_le _)))) (const 2)) fun n => by
    unfold edges depth; omega

theorem inverse_soft {d : ℕ → ℕ} {a : ℕ} (hd : Bound a d) : Bound a (fun n => invBudget (d n)) := by
  simpa only [Nat.zero_add,Nat.zero_mul,Nat.add_zero,invBudget] using
    mul (mul (const 128) (add hd (weaken (const 1) (Nat.zero_le _)))) (pow (edges_soft hd) 4)

/-- At precision polylogarithmic in the size, the slot exponent is bounded
by the larger of twice the degree exponent and the sum of the degree and
candidate-address exponents. -/
theorem slots_soft {q h d : ℕ → ℕ} {μ : ℕ → Bool → ℝ} {a c e : ℕ}
    (hq : Bound a q) (hh : Bound 0 h) (hd : Bound c d) (hcc : 2*c ≤ e) (hac : a+c ≤ e)
    (kind : ∀ n, μ n = innerMu (d n) ∨ μ n = outerMu (d n)) :
    Bound e (fun n => slots (q n) (h n) (d n) (μ n)) := by
  have h1 := mul (mul (add hh (const 3)) (pow (mul (const 3) (edges_soft hd)) 2))
    (pow (inverse_soft hd) 2)
  have h2 := mul (mul (const 3) (add (add hq (weaken hh (Nat.zero_le _)))
    (weaken (const 3) (Nat.zero_le _)))) (inverse_soft hd)
  exact mono (add (add (weaken h1 (by omega)) (weaken h2 (by omega)))
    (weaken (const 2) (Nat.zero_le e))) (fun n => slots_le _ _ _ _ (kind n))

private theorem book_le (L d : ℕ) (μ : Bool → ℝ) (kind : μ = innerMu d ∨ μ = outerMu d) :
    index L μ ≤ L := by
  have hw (b : Bool) := Channel.classInformation_mem_Icc (Nat.zero_lt_succ (depth d)) _
    (fun i => (Slot.frequency_lower (edge_bounds d).1 i).trans' (by positivity)) (Slot.frequency_sum _) b
  have h : μ false + 2*gap μ ≤ 1 := by
    rcases kind with rfl | rfl <;>
      simp [innerMu,outerMu,gap,cycleInformation,ProbedCycle.mixedInformation] <;>
      linarith [(hw true).2,(hw false).2]
  apply Nat.floor_le_of_le
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) L)).trans_eq (mul_one _)

private theorem random_soft {u d b k L : ℕ → ℕ} {a c e : ℕ}
    (hu : Bound a u) (hd : Bound c d) (hb : Bound (a+a) b) (hk : Bound e k)
    (hL : Bound e L) :
    Bound (e+(a+a)) (fun n => random (u n) (d n) (b n) (k n) (L n)) := by
  have he := edges_soft hd
  have hrow : Bound (a+a) (fun n => edges (d n)*u n*u n) := by simpa only [Nat.zero_add] using mul (mul he hu) hu
  exact add (weaken hk (by omega)) (mul hL (add hb (add (weaken (clog he) (Nat.zero_le _))
    (add hrow (weaken he (Nat.zero_le _))))))

attribute [local irreducible] slots index

/-- Pure-channel costs at an arbitrary address width, with the same number
of candidate bits. The precision is measured in the original size variable. -/
theorem pure_rates {u h : ℕ → ℕ} {a : ℕ} (hu : Bound a u) (hh : Bound 0 h) :
    Bound (2*a) (fun n => l₁ (u n) (h n)) ∧
    Bound (2*a) (fun n => s₁ (u n) (h n)) ∧
    Bound (2*a + (a+a)) (fun n => p₁ (u n) (h n)) ∧
    Bound (2*a + (a+a)) (fun n => r₁ (u n) (h n)) := by
  let L := fun n => l₁ (u n) (h n)
  let k := fun n => k₁ (u n) (h n)
  have hL : Bound (2*a) L := slots_soft (μ := fun n => innerMu (u n))
    hu hh hu le_rfl (by omega) (fun _ => Or.inl rfl)
  have hk : Bound (2*a) k := mono hL (fun n => book_le (L n) (u n) _ (Or.inl rfl))
  have he := edges_soft hu
  have row : Bound (a+a) (fun n => edges (u n) * u n * u n) := by
    simpa only [Nat.zero_add] using mul (mul he hu) hu
  exact ⟨hL,by change Bound (2*a) (fun n => L n * edges (u n)); exact mul hL he,
    mul hL (add (weaken (const 0) (Nat.zero_le _)) row),
    random_soft hu hu (weaken (const 0) (Nat.zero_le _)) hk hL⟩

/-- Both uses of the asymmetric channel charge the table only to its
holder. The second address has the size of the first list of labels. -/
theorem grouped_rates (h : ℕ → ℕ) (hh : Bound 0 h) :
    Bound 8 (fun n => groupWidth n (h n)) ∧ Bound 8 (fun n => groupCoins n (h n)) := by
  obtain ⟨_,ha,hp,hr⟩ := pure_rates input hh
  obtain ⟨_,hb,hq,hs⟩ := pure_rates ha hh
  exact ⟨add (weaken hp (by decide : 4 ≤ 8)) (add hq (weaken hb (by decide : 4 ≤ 8))),
    add (weaken hr (by decide : 4 ≤ 8)) hs⟩

private theorem intermediate (h : ℕ → ℕ) (hh : Bound 0 h) :
    Bound 4 (fun n => size n (h n)) ∧ Bound 3 (fun n => degree n (h n)) := by
  obtain ⟨hL,hs,hp,_⟩ := pure_rates input hh
  have he : Bound 0 edges := edges_soft input
  have factor : Bound 1 (fun n => max 1 (4*n)) :=
    mono (add (weaken (const 1) (by decide : 0≤1)) (mul (const 4) input))
      (fun n => by change max 1 (4*n) ≤ 1+4*n; omega)
  exact ⟨add hp (weaken hs (by decide : 2≤4)),mul (mul hL he) factor⟩

set_option maxHeartbeats 1600000 in
private theorem outer_rates (h : ℕ → ℕ) (hh : Bound 0 h) :
    Bound 14 (fun n => p₂ n (h n)) ∧ Bound 6 (fun n => s₂ n (h n)) ∧
    Bound 14 (fun n => r₂ n (h n)) := by
  let inst (f : ℕ → ℕ → ℕ) := fun n => f n (h n)
  obtain ⟨hN,hD⟩ := intermediate h hh
  have hs : Bound 2 (inst s₁) := (pure_rates input hh).2.1
  have hB : Bound 4 (inst probes) := add (mul (const 2) hN) (weaken (const 3) (by decide : 0 ≤ 4))
  have hL : Bound 6 (inst l₂) := slots_soft (μ := fun n => outerMu (inst degree n))
    hs hh hD (by decide) (by decide) (fun _ => Or.inr rfl)
  have hk : Bound 6 (inst k₂) := mono hL (fun n => book_le (l₂ n (h n))
    (degree n (h n)) (outerMu (degree n (h n))) (Or.inr rfl))
  have he := edges_soft hD
  have row : Bound 8 (fun n => edges (inst degree n)*inst size n*inst size n) := mul (mul he hN) hN
  have b8 := weaken hB (by decide : 4 ≤ 8)
  refine ⟨?_,?_,?_⟩
  · change Bound 14 (fun n => inst l₂ n * (inst probes n + edges (inst degree n) * inst size n * inst size n))
    let z := fun n => edges (inst degree n) * inst size n * inst size n
    have v := @SoftCost.add 8 (inst probes) z b8 row
    exact @SoftCost.mul 6 8 (inst l₂) (fun n => inst probes n + z n) hL v
  · change Bound 6 (fun n => inst l₂ n * edges (inst degree n))
    exact @SoftCost.mul 6 0 (inst l₂) (fun n => edges (inst degree n)) hL he
  · change Bound 14 (fun n => random (inst size n) (inst degree n) (inst probes n) (inst k₂ n) (inst l₂ n))
    exact random_soft (u := inst size) (d := inst degree) (b := inst probes) (k := inst k₂)
      (L := inst l₂) hN hD b8 hk hL

/-- Communication and fair randomness for every weak bitwise PSM, together
with the smaller suffix charged by the exact repair. -/
theorem weak_rates (h : ℕ → ℕ) (hh : Bound 0 h) :
    Bound 14 (fun n => weakPrefix n (h n)) ∧ Bound 6 (fun n => weakSuffix n (h n)) ∧
    Bound 14 (fun n => weakCoins n (h n)) := by
  obtain ⟨_,_,hp,hr⟩ := pure_rates input hh
  obtain ⟨hq,hs,hv⟩ := outer_rates h hh
  exact ⟨add (weaken hp (by decide : 4 ≤ 14)) hq,hs,add (weaken hr (by decide : 4 ≤ 14)) hv⟩

end
end PolynomialPrivate.PSMRates

end

-- Source: PsmLean/PolynomialPrivate/Composition.lean
section
/-! # Composition of opposite one-sided protocols

We test privacy against every real function valued in [0,1], the variational
form of total variation on a finite space. Simulators here have finite fair
tapes, as in the reference channel and its randomized local delivery. -/
namespace PolynomialPrivate.Composition
noncomputable section
open Finset
open scoped BigOperators

def err (a b : Bool) : ℝ := if a = b then 0 else 1

theorem err_triangle (a b c : Bool) : err a c ≤ err a b + err b c := by
  cases a <;> cases b <;> cases c <;> norm_num [err]

def unitTest {T : Type} (g : T → ℝ) : Prop := ∀ t, 0 ≤ g t ∧ g t ≤ 1

structure OneSided {n : ℕ} (P : Encoding n) (f : Bits n → Bool) (side : Bool) (ε : ℝ) where
  simCoins : ℕ
  sim : Bits simCoins → Bits P.width
  correct : ∀ x, (𝔼 r, err (P.decode (P.encode x r)) (f x)) ≤ ε
  privateLaw : ∀ x, f x = side → ∀ g, unitTest g →
    |(𝔼 r, g (P.encode x r)) - 𝔼 s, g (sim s)| ≤ ε

def splitTape (r s : ℕ) : Bits (r + s) ≃ Bits r × Bits s :=
  Fintype.equivOfCardEq (by simp [Bits, pow_add])

private theorem split_mean (r s : ℕ) (g : Bits r → Bits s → ℝ) :
    (𝔼 t, g (splitTape r s t).1 (splitTape r s t).2) = 𝔼 u, 𝔼 v, g u v := by
  calc _ = 𝔼 t : Bits r × Bits s, g t.1 t.2 :=
          Fintype.expect_equiv (splitTape r s) _ _ (fun _ => rfl)
       _ = _ := by rw [← univ_product_univ, expect_product']

def compose {n : ℕ} (P : Encoding n) (Q : Encoding P.width) : Encoding n where
  coins := P.coins + Q.coins
  width := Q.width
  owner i := P.owner (Q.owner i)
  label r i b :=
    let t := splitTape P.coins Q.coins r
    Q.label t.2 i (P.label t.1 (Q.owner i) b)
  decode := Q.decode

theorem compose_mean {n : ℕ} (P : Encoding n) (Q : Encoding P.width)
    (x : Bits n) (g : Bits Q.width → ℝ) :
    (𝔼 r, g ((compose P Q).encode x r)) = 𝔼 u, 𝔼 v, g (Q.encode (P.encode x u) v) :=
  split_mean _ _ (fun u v => g (Q.encode (P.encode x u) v))

private theorem avg_unit {T : Type} [Fintype T] [Nonempty T] {g : T → ℝ}
    (h : unitTest g) : 0 ≤ 𝔼 t, g t ∧ (𝔼 t, g t) ≤ 1 :=
  ⟨expect_nonneg fun t _ => (h t).1,
   (expect_le_expect (s := univ) fun t _ => (h t).2).trans_eq (Fintype.expect_const 1)⟩

private theorem abs_avg_le {T : Type} [Fintype T] (g : T → ℝ) :
    |𝔼 t, g t| ≤ 𝔼 t, |g t| := by
  rw [abs_le]
  constructor
  · rw [← expect_neg_distrib]
    exact expect_le_expect fun t _ => neg_abs_le _
  · exact expect_le_expect fun t _ => le_abs_self _

/-- The same composed bit encoders realize both simulators. The decoder has
error at most 2ε on every input; the privacy losses are ε and 2ε. -/
theorem opposite {n : ℕ} {P : Encoding n} {f : Bits n → Bool} {Q : Encoding P.width}
    {ε : ℝ} (hε : 0 ≤ ε) (h : OneSided P f false ε)
    (k : OneSided Q P.decode true ε) :
    Nonempty (OneSided (compose P Q) f false (2*ε)) ∧
    Nonempty (OneSided (compose P Q) f true (2*ε)) := by
  have corr (x : Bits n) :
      (𝔼 r, err ((compose P Q).decode ((compose P Q).encode x r)) (f x)) ≤ 2*ε := by
    change (𝔼 r, err (Q.decode ((compose P Q).encode x r)) (f x)) ≤ _
    rw [compose_mean P Q x (fun z => err (Q.decode z) (f x))]
    calc _ ≤ 𝔼 u, 𝔼 v, (err (Q.decode (Q.encode (P.encode x u) v)) (P.decode (P.encode x u)) +
                      err (P.decode (P.encode x u)) (f x)) := by
            apply expect_le_expect; intro u _
            exact expect_le_expect fun v _ => err_triangle ..
         _ ≤ 𝔼 u, (ε + err (P.decode (P.encode x u)) (f x)) := by
            apply expect_le_expect; intro u _
            rw [expect_add_distrib, Fintype.expect_const]
            exact add_le_add_left (k.correct _) _
         _ ≤ 2*ε := by rw [expect_add_distrib, Fintype.expect_const]; linarith [h.correct x]
  constructor
  · refine ⟨⟨h.simCoins + Q.coins,
      (fun r => Q.encode (h.sim (splitTape _ _ r).1) (splitTape _ _ r).2),
      corr, ?_⟩⟩
    intro x hx g hg
    change Bits Q.width → ℝ at g
    rw [compose_mean P Q x g, split_mean h.simCoins Q.coins (fun u v => g (Q.encode (h.sim u) v))]
    exact (h.privateLaw x hx (fun z => 𝔼 v, g (Q.encode z v))
      (fun z => avg_unit (fun v => hg _))).trans (by linarith)
  · refine ⟨⟨k.simCoins,k.sim,corr,?_⟩⟩
    intro x hx g hg
    change Bits Q.width → ℝ at g
    rw [compose_mean P Q x g]
    let F (z : Bits P.width) := 𝔼 v, g (Q.encode z v)
    let S := 𝔼 s, g (k.sim s)
    have hs : 0 ≤ S ∧ S ≤ 1 := avg_unit (fun _ => hg _)
    have point (z : Bits P.width) : |F z - S| ≤ ε + err (P.decode z) true := by
      by_cases hz : P.decode z = true
      · simpa [F, S, err, hz] using k.privateLaw z hz g hg
      · have hf : 0 ≤ F z ∧ F z ≤ 1 := avg_unit (fun _ => hg _)
        simp only [err, if_neg hz, abs_le]; constructor <;> linarith
    change |(𝔼 u, F (P.encode x u)) - S| ≤ _
    rw [← Fintype.expect_const (ι := Bits P.coins) S, ← expect_sub_distrib]
    calc _ ≤ 𝔼 u, |F (P.encode x u) - S| := abs_avg_le _
         _ ≤ 𝔼 u, (ε + err (P.decode (P.encode x u)) true) := expect_le_expect fun u _ => point _
         _ ≤ _ := by rw [expect_add_distrib, Fintype.expect_const, ← hx]; linarith [h.correct x]

end
end PolynomialPrivate.Composition

end

-- Source: PsmLean/PolynomialPrivate/CodingTests.lean
section
/-! # Statistical tests on the realized coded transcript -/
namespace PolynomialPrivate.Codebook
open scoped BigOperators
open Finset Sampling Composition

/-- A test in [0,1] sees a difference of at most half the ℓ¹ distance.
Centering the test at 1/2 uses the fact that the density has mass one. -/
theorem test_le_uniformTV {T : Type} [Fintype T] [Nonempty T] (D : T → ℝ)
    (hn : (𝔼 t, D t) = 1) (g : T → ℝ) (hg : unitTest g) :
    |(𝔼 t, D t * g t) - 𝔼 t, g t| ≤ uniformTV D := by
  have heq (t) : (D t - 1) * (g t - 1/2) = (D t * g t - g t) - (D t - 1)/2 := by ring
  have hc : (𝔼 t, (D t-1)*(g t-1/2)) = (𝔼 t, D t*g t) - 𝔼 t, g t := by
    simp only [heq, expect_sub_distrib, ← expect_div, hn, Fintype.expect_const,
      sub_self, zero_div, sub_zero]
  rw [← hc]
  apply (abs_expect_le ..).trans
  unfold uniformTV
  rw [expect_div]
  apply expect_le_expect
  intro t _
  rw [abs_mul, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith [(hg t).1,(hg t).2]

/-- Decoder of a public acceptance region. -/
noncomputable def eventDecoder {T : Type} (E : Set T) (t : T) : Bool := by
  classical exact decide (t ∈ E)

/-- The two raw hypotheses of `Delivery.deliver_one_sided` for the realized
experiment. The common zero-input simulator draws a uniform reference transcript. -/
theorem coding_tests {n k L h : ℕ} {S T : Type} [Fintype S] [Nonempty S] [Fintype T] [Nonempty T]
    (f : Bits n → Bool) (z : Bits n → ZMod 2 → T → ℝ) (s : AffineSeed k L)
    (E : Set (Fin L → T)) (F : Bits n → S → (Fin L → T))
    (hd : ∀ x, HasDensity (F x) (mixture (word s) (repeated z x)))
    (hc : GoodCode (h := h) f z s E) :
    (∀ x, (𝔼 r, err (eventDecoder E (F x r)) (f x)) ≤ 1/(2:ℝ)^h) ∧
    (∀ x, f x = false → ∀ g, unitTest g →
      |(𝔼 r, g (F x r)) - 𝔼 t, g t| ≤ 1/(2:ℝ)^h) := by
  classical
  let D := fun x => mixture (word s) (repeated z x)
  have norm (x) : (𝔼 t, D x t) = 1 := by
    simpa only [Fintype.expect_const, mul_one] using (hd x (fun _ => 1)).symm
  constructor
  · intro x
    rw [hd x (fun t => err (eventDecoder E t) (f x))]
    cases hx : f x with
    | false =>
      apply le_trans _ (hc.1 x hx).2
      unfold eventMass
      apply expect_le_expect
      intro t _
      by_cases hE : t ∈ E <;> simp [err, eventDecoder, hE]
    | true =>
      have heq (t) : D x t * err (eventDecoder E t) true =
          D x t - (if t ∈ E then D x t else 0) := by
        by_cases hE : t ∈ E <;> simp [err, eventDecoder, hE]
      change (𝔼 t, D x t * err (eventDecoder E t) true) ≤ _
      simp_rw [heq, expect_sub_distrib, norm]
      exact sub_le_comm.mp (hc.2 x hx)
  · intro x hx g hg
    rw [hd x g]
    exact (test_le_uniformTV (D x) (norm x) g hg).trans (hc.1 x hx).1

end PolynomialPrivate.Codebook

end

-- Source: PsmLean/PolynomialPrivate/PrefixRepair.lean
section
/-! # Dyadic repair of just the suffix of a transcript

The original seed is reused on a hit. All corrections are deterministic
functions of a hypothetical full input and that same seed. Ordinary messages
retain their original prefix. The output classes and the guessed input block
are distinct parameters, so this applies to PSM fibers and to two-secret
fibers at a fixed rejecting CDS input.
-/
namespace PolynomialPrivate.PrefixRepair
open Finset Repair
noncomputable section

variable {X R Y W C G : Type*} [Fintype X] [Fintype R] [Fintype G]

abbrev Slice (headView : X → R → Y) (x : X) (z : Y) := {r : R // headView x r = z}

def sliceHist (headView : X → R → Y) (suffix : X → R → W) (x : X) (z : Y) (w : W) : ℕ := by
  classical exact hist (fun r : Slice headView x z => suffix x r.val) w

def sliceEventCount (headView : X → R → Y) (suffix : X → R → W) (x : X) (z : Y)
    (S : Finset W) : ℕ := by
  classical exact eventCount (fun r : Slice headView x z => suffix x r.val) S

/-- Observable joint view before implementing the hidden choice by a private
selector. Ordinary and correction suffixes are evaluated on the same seed. -/
def selected (key : X → G) (headView : X → R → Y) (suffix correction : X → R → W)
    (x : X) (u : G × R) : Y × W := by
  classical exact (headView x u.2, if u.1 = key x then correction x u.2 else suffix x u.2)

omit [Fintype X] in
theorem sum_sliceHist [Fintype W] (headView : X → R → Y) (suffix : X → R → W)
    (x : X) (z : Y) : ∑ w, sliceHist headView suffix x z w = Nat.card (Slice headView x z) := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact sum_hist (fun r : Slice headView x z => suffix x r.val)

omit [Fintype X] in
theorem sliceEvent_eq_sum [Fintype W] (headView : X → R → Y) (suffix : X → R → W)
    (x : X) (z : Y) (A : Finset W) :
    sliceEventCount headView suffix x z A = ∑ w ∈ A, sliceHist headView suffix x z w := by
  classical exact (sum_hist_on (fun r : Slice headView x z => suffix x r.val) A).symm

omit [Fintype X] in
theorem hist_pair_slice (headView : X → R → Y) (suffix : X → R → W)
    (x : X) (z : Y) (w : W) :
    hist (fun r => (headView x r, suffix x r)) (z,w) = sliceHist headView suffix x z w := by
  classical
  rw [sliceHist,hist,hist, card_filter, card_filter]
  rw [← subtype_univ (fun r => headView x r = z),
    sum_subtype_eq_sum_filter (fun r => if suffix x r = w then 1 else 0), sum_filter]
  simp only [Prod.mk.injEq]
  apply sum_congr rfl
  intro r _
  by_cases h : headView x r = z <;> simp [h]

omit [Fintype X] in
/-- Exact numerator at a prescribed prefix and suffix. -/
theorem selected_hist (key : X → G) (headView : X → R → Y) (suffix correction : X → R → W)
    (x : X) (z : Y) (w : W) :
    hist (selected key headView suffix correction x) (z,w) =
      (Fintype.card G - 1) * sliceHist headView suffix x z w +
        sliceHist headView correction x z w := by
  classical
  let cnt (g : G) := hist (fun r => selected key headView suffix correction x (g,r)) (z,w)
  have split : hist (selected key headView suffix correction x) (z,w) = ∑ g, cnt g := by
    simp only [cnt, hist, card_filter, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro g _
    apply sum_congr rfl
    intro r _
    by_cases h : selected key headView suffix correction x (g,r) = (z,w) <;> simp [h]
  have hit : cnt (key x) = sliceHist headView correction x z w := by
    simpa [cnt,selected] using hist_pair_slice headView correction x z w
  have miss (g : G) (h : g ≠ key x) : cnt g = sliceHist headView suffix x z w := by
    simpa [cnt,selected,h] using hist_pair_slice headView suffix x z w
  rw [split, ← sum_erase_add _ cnt (mem_univ (key x)), hit]
  congr 1
  calc
    _ = ∑ _g ∈ univ.erase (key x), sliceHist headView suffix x z w :=
      sum_congr rfl fun g hg => miss g (mem_erase.mp hg).1
    _ = _ := by simp

omit [Fintype X] in
/-- Two histograms on different tape fibers can be compared on events without
choosing a bijection of those fibers. -/
theorem slice_excess_le [Fintype W] (headView : X → R → Y) (suffix : X → R → W)
    (x y : X) (z : Y) (d : ℕ)
    (h : ∀ S, sliceEventCount headView suffix x z S ≤ sliceEventCount headView suffix y z S + d) :
    ∑ w, (sliceHist headView suffix x z w - sliceHist headView suffix y z w) ≤ d := by
  classical
  let P := sliceHist headView suffix x z
  let Q := sliceHist headView suffix y z
  let S := univ.filter fun w => Q w < P w
  have hcap := h S
  change eventCount (fun r : Slice headView x z => suffix x r.val) S ≤
      eventCount (fun r : Slice headView y z => suffix y r.val) S + d at hcap
  rw [← sum_hist_on,← sum_hist_on] at hcap
  change ∑ w ∈ S, P w ≤ ∑ w ∈ S, Q w + d at hcap
  have eu : ∑ w, (P w - Q w) = ∑ w ∈ S, (P w - Q w) := by
    symm; apply sum_subset (subset_univ _)
    intro w _ hw
    have : ¬Q w < P w := by simpa [S] using hw
    omega
  have es : (∑ w ∈ S, (P w-Q w)) + ∑ w ∈ S, Q w = ∑ w ∈ S, P w := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun w hw => Nat.sub_add_cancel (le_of_lt (mem_filter.mp hw).2)
  change ∑ w, (P w-Q w) ≤ d
  omega

omit [Fintype X] in
/-- A common number of seeds per prefix yields an exact conditional law with
the same denominator on every addressed fiber. `L` bounds the number of inputs
in a privacy class, and only the guessed block ranges over `G`. No correction
coins are required beyond the independent uniform guess. -/
theorem repair_slices [Finite X] [Finite W]
    (key : X → G) (cls : X → C) (headView : X → R → Y) (suffix : X → R → W)
    (valid : C → Y → W → Prop) (D L d : ℕ) (hD : 0 < D)
    (hcard : ∀ x z, Nat.card (Slice headView x z) = D)
    (hclass : ∀ c, Nat.card {x : X // cls x = c} ≤ L)
    (hok : ∀ x r, valid (cls x) (headView x r) (suffix x r))
    (hclose : ∀ x y, cls x = cls y → ∀ z S,
      sliceEventCount headView suffix x z S ≤ sliceEventCount headView suffix y z S + d)
    (hsmall : (Fintype.card G - 1) * ((L - 1) * d) ≤ D) :
    ∃ correction : X → R → W,
      (∀ x u, valid (cls x) (selected key headView suffix correction x u).1
        (selected key headView suffix correction x u).2) ∧
      (∀ x y, cls x = cls y → ∀ t, hist (selected key headView suffix correction x) t =
        hist (selected key headView suffix correction y) t) := by
  classical
  letI := Fintype.ofFinite X
  letI := Fintype.ofFinite W
  let fiber (c : C) := {x : X // cls x = c}
  have card_slice (x z) : Fintype.card (Slice headView x z) = D := by
    simpa only [Nat.card_eq_fintype_card] using hcard x z
  have construction (c : Set.range cls) (z : Y) :
      ∃ (Q : W → ℕ) (replace : (a : fiber c.val) → Slice headView a.val z → W),
      (∀ a w, (Fintype.card G-1)*sliceHist headView suffix a.val z w + hist (replace a) w = Q w) ∧
      (∀ a r, valid c.val z (replace a r)) := by
    obtain ⟨x₀,hx₀⟩ := c.property
    let a₀ : fiber c.val := ⟨x₀,hx₀⟩
    let P (a : fiber c.val) := sliceHist headView suffix a.val z
    have hne : Nonempty (Slice headView x₀ z) := Fintype.card_pos_iff.mp (by rwa [card_slice])
    let r₀ := Classical.choice hne
    let anchor := suffix x₀ r₀.val
    have ha : valid c.val z anchor := by simpa [anchor, hx₀,r₀.property] using hok x₀ r₀.val
    have mass (a) : ∑ w, P a w = D := (sum_hist _).trans (card_slice _ _)
    have supp (a : fiber c.val) (w) (hn : ¬valid c.val z w) : P a w = 0 := by
      have none (r : Slice headView a.val z) : suffix a.val r.val ≠ w := by
        intro he; exact hn (by simpa [a.property,r.property,he] using hok a.val r.val)
      simp [P,sliceHist,hist,none]
    have hM : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨key x₀⟩
    have hL : Fintype.card (fiber c.val) ≤ L := by
      simpa only [Nat.card_eq_fintype_card] using hclass c.val
    have hs := (Nat.mul_le_mul_left (Fintype.card G-1)
      (Nat.mul_le_mul_right d (Nat.sub_le_sub_right hL 1))).trans hsmall
    obtain ⟨Q,K,_,hm,he,_,hk⟩ := common_correction P a₀ anchor (valid c.val z) D
      (Fintype.card G) d hM mass
      (fun a => slice_excess_le headView suffix a.val x₀ z d
        (hclose _ _ (a.property.trans hx₀.symm) z)) hs ha supp
    choose replace hh using fun a => sample_histogram (R := Slice headView a.val z) (K a)
      ((hm a).trans (card_slice _ _).symm)
    refine ⟨Q,replace,fun a w => by rw [hh]; exact he a w,?_⟩
    intro a r
    by_contra h
    have hz := (hh a (replace a r)).trans (hk a _ h)
    have hp : 0 < hist (replace a) (replace a r) := card_pos.mpr ⟨r, by simp⟩
    omega
  choose Q replace hcount hvalid using construction
  let out (x : X) : Set.range cls := ⟨cls x,x,rfl⟩
  let a (x : X) : fiber (out x).val := ⟨x,rfl⟩
  let co (x : X) (r : R) := replace (out x) (headView x r) (a x) ⟨r,rfl⟩
  have hco (x z w) : sliceHist headView co x z w = hist (replace (out x) z (a x)) w := by
    unfold sliceHist
    congr 1
    funext r
    rcases r with ⟨r,hr⟩
    subst z
    rfl
  refine ⟨co,?_,?_⟩
  · rintro x ⟨g,r⟩
    by_cases h : g = key x
    · simpa [selected,h,co] using hvalid (out x) (headView x r) (a x) ⟨r,rfl⟩
    · simpa [selected,h] using hok x r
  · rintro x y hxy ⟨z,w⟩
    have e : out x = out y := Subtype.ext hxy
    rw [selected_hist,selected_hist,hco,hco,hcount (out x) z (a x) w,
      hcount (out y) z (a y) w,e]

end
end PolynomialPrivate.PrefixRepair

end

-- Source: PsmLean/PolynomialPrivate/PSMInner.lean
section
/-! The first level of the bitwise construction. The low-degree tests refer to
the same transmitted strings used by the likelihood decoder. The compression
uses a fixed number of probe bits for every predicate at the same input width. -/
namespace PolynomialPrivate.PSMInner
noncomputable section
open Finset Ragavan ReversiblePath ReversibleSlot ReversibleBatch
open PSMCycleCodes PrefixPSM Codebook Composition
open scoped BigOperators

variable {n d L k : ℕ}

def strip : (Fin L → Output n d 0) ≃ (Fin L → View n d) :=
  Equiv.piCongrRight fun _ => Equiv.prodCongr (Equiv.uniqueProd _ (Bits 0)) (Equiv.refl _)

def toBits : (Fin L → View n d) ≃ Bits (front n d 0 L) × Bits (suffix d L) :=
  strip.symm.trans pack

def rowIndex : Wires n d L → Fin (front n d 0 L + suffix d L)
  | (l,.inl ij) => finSumFinEquiv (.inl (frontPos.symm (l,.inr ij)))
  | (l,.inr i) => finSumFinEquiv (.inr (suffixPos.symm (l,i)))

def toBool {a : ℕ} (x : Fin a → F) : Bits a := fun j => bit.symm (x j)

theorem unpack_eq (q : Fin (front n d 0 L + suffix d L) → F) :
    unpack (fun w => q (rowIndex w)) = toBits.symm (pairWord (toBool q)) := by
  funext l
  apply Prod.ext
  · funext i a c
    simp [toBits,strip,pack,frontWord,pairWord,toBool,unpack,rowIndex]
  · funext i
    simp [toBits,strip,pack,suffixWord,pairWord,toBool,unpack,rowIndex]

def bookBits (s : AffineSeed k L) (u : Bits k) (j : Fin L) := bit.symm (word s u j)

def event (f : Bits n → Bool) (g : low (Fin n) d) (s : AffineSeed k L) (th : ℝ) :=
  accept f (word s) (repeated (innerDensity g)) th

theorem density_strip (g : low (Fin n) d) (s : AffineSeed k L) (x : Bits n) :
    Sampling.HasDensity (fun u => strip (run (fun _ : Bits 0 => g) (bookBits s) x u))
      (mixture (word s) (repeated (innerDensity g) x)) := by
  intro test
  have hr := run_density (fun _ : Bits 0 => g) (bookBits s) x (fun t => test (strip t))
  refine hr.trans (Fintype.expect_equiv strip _ _ ?_)
  intro t
  rfl

/-- A uniform probe width permits parallel calls for different predicates
without revealing which predicate used a shorter compression. -/
private theorem pad {N D r M : ℕ} (hr : r ≤ M) (v : (Fin N → F) → ProjectedTests.Vector r)
    (deg : ∀ b, LowDegree D (fun q => ProjectedTests.dot b (v q))) :
    ∃ w : (Fin N → F) → ProjectedTests.Vector M,
      (∀ q, w q = 0 ↔ v q = 0) ∧ ∀ b, LowDegree D (fun q => ProjectedTests.dot b (w q)) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hr
  refine ⟨fun q => Fin.append (v q) 0,fun q => ⟨fun h => ?_,fun h => ?_⟩,fun b => ?_⟩
  · funext i
    simpa using congrFun h (Fin.castAdd t i)
  · change Fin.append (v q) 0 = 0
    rw [h]; funext i; exact Fin.addCases (fun j => by simp) (fun j => by simp) i
  · simpa only [ProjectedTests.dot,Fin.sum_univ_add,Fin.append_left,Fin.append_right,Pi.zero_apply,
      mul_zero,sum_const_zero,add_zero] using deg (fun i => b (Fin.castAdd t i))

/-- Compress the individual physical acceptance witnesses once. Every probe
is a polynomial at the given degree, including on unreachable transcripts. -/
theorem project (f : Bits n → Bool) (g : low (Fin n) d) (s : AffineSeed k L) (th : ℝ) :
    let N := front n d 0 L + suffix d L
    let D := L*edges d*max 1 (4*d)
    ∃ v : Bits N → ProjectedTests.Vector (2*N+3),
      ∃ G : ProjectedTests.Vector (2*N+3) → low (Fin N) D,
      (∀ z b, (G b).val (address z) = ProjectedTests.dot b (v z)) ∧
      ∀ z, v z ≠ 0 ↔ toBits.symm (pairWord z) ∈ event f g s th := by
  classical
  intro N D
  obtain ⟨J,hdeg,hpass⟩ := accept_witnesses g f (bookBits s) th
  let J' (j : Bits n × Bits k) (q : Fin N → F) := J j.1 j.2 (fun w => q (rowIndex w))
  have deg' (j) : LowDegree D (J' j) := by
    simpa only [Nat.mul_one] using BooleanDegree.substs (hdeg j.1 j.2)
      (fun w q => q (rowIndex w)) (fun w => BooleanDegree.coord (rowIndex w))
  obtain ⟨r,hr,v,hv,hd⟩ := ProjectedTests.compress J' deg'
  obtain ⟨w,hw,hdegree⟩ := pad hr v hd
  refine ⟨fun z => w (address z),fun b => ⟨_,hdegree b⟩,fun _ _ => rfl,fun z => ?_⟩
  have hu : toBool (address z) = z := by funext i; simp [toBool,address]
  have hre := hpass (fun i => address z (rowIndex i))
  rw [unpack_eq,hu] at hre
  change w (address z) ≠ 0 ↔ _
  rw [ne_eq,hw,hv]
  push Not
  exact (show (∃ j : Bits n × Bits k, J' j (address z) ≠ 0) ↔
    ∃ x u, J x u (fun i => address z (rowIndex i)) ≠ 0 from Prod.exists).trans hre.symm

def candidate (f : Bits n → Bool) : low (Fin n) n :=
  ⟨fun q => bit (!(f (toBool q))), of_depends univ (by simp) _ (fun _ _ he =>
    congrArg (fun q => bit (!(f (toBool q)))) (funext fun i => he i (mem_univ _)))⟩

theorem candidate_eval (f : Bits n → Bool) (x : Bits n) :
    bit.symm ((candidate f).val (address x)) = !(f x) := by
  have he : toBool (address x) = x := by funext i; simp [toBool,address]
  simp [candidate,he]

/-- The fixed-width bitwise inner PSM, its protected fiber, the uniform
physical prefix, and the polynomial interface consumed by the outer code. -/
theorem stage (p₀ : Fin n) (h : ℕ) (f : Bits n → Bool) :
    let μ := innerMu n
    let L := slots n h n μ
    let k := index L μ
    let p := front n n 0 L
    let a := suffix n L
    let N := p+a
    let D := L*edges n*max 1 (4*n)
    ∃ P : Split n (random n n 0 k L) p a, ∃ M : ℕ,
      (∀ x z, Nat.card (PrefixRepair.Slice P.front.run x z) = M) ∧
      (∀ x, (𝔼 r, err (P.decode (joint P x r)) (f x)) ≤ 1/(2:ℝ)^h) ∧
      (∀ x, f x = false → ∀ test, unitTest test →
        |(𝔼 r, test (joint P x r)) - 𝔼 t, test t| ≤ 1/(2:ℝ)^h) ∧
      ∃ v : Bits N → ProjectedTests.Vector (2*N+3),
        ∃ G : ProjectedTests.Vector (2*N+3) → low (Fin N) D,
        (∀ z b, (G b).val (address z) = ProjectedTests.dot b (v z)) ∧
        ∀ z, v z ≠ 0 ↔ P.decode (pairWord z) = true := by
  classical
  intro μ L k p a N D
  let g := candidate f
  obtain ⟨_,s,hs⟩ := inner_code n h f g (candidate_eval f)
  let th := threshold L μ
  let E := event f g s th
  let dec := fun t => eventDecoder E (strip t)
  let P := ReversibleBatch.split p₀ (fun _ : Bits 0 => g) (bookBits s) dec
  have good := coding_tests f (innerDensity g) s E
    (fun x u => strip (run (fun _ : Bits 0 => g) (bookBits s) x u))
    (density_strip g s) hs
  refine ⟨P,Nat.card (Aux n k L), uniform_prefix p₀ _ _ dec,fun x => ?_,fun x hx test ut => ?_,?_⟩
  · rw [mean_joint p₀ (fun _ : Bits 0 => g) (bookBits s) dec x
      (fun t => err (P.decode t) (f x))]
    simpa [P,ReversibleBatch.split,pack,dec] using good.1 x
  · rw [mean_joint p₀ (fun _ : Bits 0 => g) (bookBits s) dec x test]
    have hu := Fintype.expect_equiv (toBits (n := n) (d := n) (L := L))
      (fun t => test (toBits t)) test (fun _ => rfl)
    rw [← hu]
    simpa [toBits] using good.2 x hx (fun t => test (toBits t)) (fun t => ut _)
  · obtain ⟨v,G,hG,hv⟩ := project f g s th
    exact ⟨v,G,hG,fun z => (hv z).trans (by simp [P,ReversibleBatch.split,dec,E,
      toBits,pack,eventDecoder])⟩

end
end PolynomialPrivate.PSMInner

end

-- Source: PsmLean/PolynomialPrivate/TwoLayers.lean
section
/-! # Weak PSM with the actual inner header disclosed

The first encoder outputs a header and a short label string. The second
encoder takes the entire first transcript as its bitwise input. Its referee
may use the disclosed header. The combined PSM sends both row headers and
only the outer label suffix. All messages remain unary in the original bits.
-/
namespace PolynomialPrivate.TwoLayers
open Finset PrefixPSM Composition
open scoped BigOperators
noncomputable section

variable {n r p s v q a : ℕ}

def pass (A : Layout n r p) (v : ℕ) : Layout n (r+v) p where
  owner := A.owner
  label z i := A.label (splitTape r v z).1 i

def chain (A : Layout n r (p+s)) (B : Layout (p+s) v q) : Layout n (r+v) q where
  owner i := A.owner (B.owner i)
  label z i b := B.label (splitTape r v z).2 i (A.label (splitTape r v z).1 (B.owner i) b)

def assemble (P : Split n r p s) (Q : Split (p+s) v q a)
    (dec : Bits p → Bits q × Bits a → Bool) : Split n (r+v) (p+q) a where
  front := (pass P.front v).append (chain (P.front.append P.suffix) Q.front)
  suffix := chain (P.front.append P.suffix) Q.suffix
  decode z := dec (pairWord z.1).1 ((pairWord z.1).2,z.2)

def merge (c : Bits p) (t : Bits q × Bits a) : Bits (p+q) × Bits a :=
  (pairWord.symm (c,t.1),t.2)

@[simp] private theorem chain_run (A : Layout n r (p+s)) (B : Layout (p+s) v q)
    (x : Bits n) (t : Bits (r+v)) :
    (chain A B).run x t = B.run (A.run x (splitTape r v t).1) (splitTape r v t).2 := rfl

theorem joint_eq (P : Split n r p s) (Q : Split (p+s) v q a)
    (dec : Bits p → Bits q × Bits a → Bool) (x : Bits n) (t : Bits (r+v)) :
    joint (assemble P Q dec) x t = merge (P.front.run x (splitTape r v t).1)
      (joint Q (pairWord.symm (joint P x (splitTape r v t).1)) (splitTape r v t).2) := by
  simp only [joint,assemble,append_run,chain_run,merge]
  rfl

theorem mean_split {r v : ℕ} (g : Bits r → Bits v → ℝ) :
    (𝔼 t, g (splitTape r v t).1 (splitTape r v t).2) = 𝔼 u, 𝔼 w, g u w := by
  calc _ = 𝔼 t : Bits r × Bits v, g t.1 t.2 :=
          Fintype.expect_equiv (splitTape r v) _ _ (fun _ => rfl)
       _ = _ := by rw [← univ_product_univ, expect_product']

theorem mean_prod {A B : Type} [Fintype A] [Fintype B] (g : A → B → ℝ) :
    (𝔼 t : A × B, g t.1 t.2) = 𝔼 u, 𝔼 w, g u w := by
  rw [← univ_product_univ, expect_product' _ _ g]

theorem avg_unit {T : Type} [Fintype T] [Nonempty T] {g : T → ℝ}
    (hg : unitTest g) : 0 ≤ 𝔼 x, g x ∧ (𝔼 x, g x) ≤ 1 :=
  ⟨expect_nonneg (fun x _ => (hg x).1),
   (expect_le_expect (s := univ) fun x _ => (hg x).2).trans_eq (Fintype.expect_const 1)⟩

/-- The output simulator on a zero evaluates the outer channel on uniform
inner messages. On a one it draws all final messages uniformly. -/
def zeroSim (P : Split n r p s) (Q : Split (p+s) v q a)
    (t : Bits p × Bits s) (w : Bits v) := merge t.1 (joint Q (pairWord.symm t) w)

def UniformFront (P : Split n r p s) :=
  ∀ x (test : Bits p → ℝ), (𝔼 t, test (P.front.run x t)) = 𝔼 c, test c

theorem uniform_of_count (P : Split n r p s) (M : ℕ)
    (h : ∀ x c, Nat.card {u | P.front.run x u = c} = M) : UniformFront P := by
  classical
  intro x test
  have hc (c : Bits p) : Fintype.card {u // P.front.run x u = c} = M := by
    simpa [Fintype.card_subtype] using h x c
  have hm : Fintype.card (Bits p) * M = Fintype.card (Bits r) := by
    simpa [Fintype.card_sigma,hc] using Fintype.card_congr (Equiv.sigmaFiberEquiv (P.front.run x))
  have hm' : (Fintype.card (Bits p):ℝ) * M = Fintype.card (Bits r) := by exact_mod_cast hm
  have hp : (Fintype.card (Bits p):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hr : (Fintype.card (Bits r):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
    ← Fintype.sum_fiberwise' (P.front.run x) test]
  simp only [sum_const,card_univ,nsmul_eq_mul,hc,← mul_sum]
  field_simp
  rw [← hm']; ring

theorem uniform_front (P : Split n r p s) (Q : Split (p+s) v q a)
    (dec : Bits p → Bits q × Bits a → Bool) (hP : UniformFront P) (hQ : UniformFront Q) :
    UniformFront (assemble P Q dec) := by
  intro x test
  let F (c : Bits p) (d : Bits q) := test (pairWord.symm (c,d))
  change (𝔼 t, test (((pass P.front v).append (chain (P.front.append P.suffix) Q.front)).run x t)) = _
  simp only [append_run,chain_run]
  change (𝔼 t, F (P.front.run x (splitTape r v t).1)
    (Q.front.run (pairWord.symm (joint P x (splitTape r v t).1)) (splitTape r v t).2)) = _
  rw [mean_split (fun u w => F (P.front.run x u) (Q.front.run (pairWord.symm (joint P x u)) w))]
  have he (u : Bits r) := hQ (pairWord.symm (joint P x u)) (F (P.front.run x u))
  rw [show (𝔼 u, 𝔼 w, F (P.front.run x u) (Q.front.run (pairWord.symm (joint P x u)) w)) =
      𝔼 u, 𝔼 d, F (P.front.run x u) d from expect_congr rfl fun u _ => he u]
  rw [hP x (fun c => 𝔼 d, F c d),← mean_prod]
  exact Fintype.expect_equiv pairWord.symm _ _ (fun _ => rfl)

def Correct (P : Split n r p s) (f : Bits n → Bool) (ε : ℝ) :=
  ∀ x, (𝔼 t, err (P.decode (joint P x t)) (f x)) ≤ ε

/-- The outer statistical hypotheses are conditional on the genuine inner
transcript, with its header already known to the referee. -/
theorem correctness (P : Split n r p s) (Q : Split (p+s) v q a)
    (dec : Bits p → Bits q × Bits a → Bool) (f : Bits n → Bool) (ε : ℝ)
    (hP : Correct P f ε)
    (hQ : ∀ z : Bits p × Bits s, (𝔼 w, err (dec z.1 (joint Q (pairWord.symm z) w))
      (P.decode z)) ≤ ε) :
    Correct (assemble P Q dec) f (2*ε) := by
  intro x
  have hdec (c : Bits p) (z : Bits q × Bits a) : (assemble P Q dec).decode (merge c z) = dec c z := by
    simp [assemble,merge]
  simp_rw [joint_eq,hdec]
  let F := fun u w => err (dec (joint P x u).1 (joint Q (pairWord.symm (joint P x u)) w)) (f x)
  change (𝔼 t, F (splitTape r v t).1 (splitTape r v t).2) ≤ _
  rw [mean_split]
  calc
    _ ≤ 𝔼 u, (ε + err (P.decode (joint P x u)) (f x)) := by
      apply expect_le_expect; intro u _
      calc
        _ ≤ 𝔼 w, (err (dec (joint P x u).1 (joint Q (pairWord.symm (joint P x u)) w))
              (P.decode (joint P x u)) + err (P.decode (joint P x u)) (f x)) :=
          expect_le_expect (fun w _ => err_triangle ..)
        _ ≤ _ := by rw [expect_add_distrib,Fintype.expect_const]; exact add_le_add_left (hQ _) _
    _ ≤ _ := by rw [expect_add_distrib,Fintype.expect_const]; linarith [hP x]

theorem zero_private (P : Split n r p s) (Q : Split (p+s) v q a)
    (dec : Bits p → Bits q × Bits a → Bool) (x : Bits n) (ε : ℝ)
    (h : ∀ g, unitTest g → |(𝔼 u, g (joint P x u)) - 𝔼 t, g t| ≤ ε)
    (g : Bits (p+q) × Bits a → ℝ) (hg : unitTest g) :
    |(𝔼 t, g (joint (assemble P Q dec) x t)) -
      𝔼 t : Bits p × Bits s, 𝔼 w, g (zeroSim P Q t w)| ≤ ε := by
  simp_rw [joint_eq]
  change |(𝔼 t, g (zeroSim P Q (joint P x (splitTape r v t).1) (splitTape r v t).2)) - _| ≤ _
  rw [mean_split (fun u w => g (zeroSim P Q (joint P x u) w))]
  exact h (fun z => 𝔼 w, g (zeroSim P Q z w)) (fun z => avg_unit fun _ => hg _)

theorem one_private (P : Split n r p s) (Q : Split (p+s) v q a)
    (dec : Bits p → Bits q × Bits a → Bool) (x : Bits n) (ε : ℝ) (hε : 0 ≤ ε)
    (hP : (𝔼 t, err (P.decode (joint P x t)) true) ≤ ε) (hu : UniformFront P)
    (hQ : ∀ z : Bits p × Bits s, P.decode z = true → ∀ g, unitTest g →
      |(𝔼 w, g (joint Q (pairWord.symm z) w)) - 𝔼 t, g t| ≤ ε)
    (g : Bits (p+q) × Bits a → ℝ) (hg : unitTest g) :
    |(𝔼 t, g (joint (assemble P Q dec) x t)) -
      𝔼 c : Bits p, 𝔼 t : Bits q × Bits a, g (merge c t)| ≤ 2*ε := by
  let R (z : Bits p × Bits s) := 𝔼 w, g (zeroSim P Q z w)
  let S (c : Bits p) := 𝔼 t : Bits q × Bits a, g (merge c t)
  have step (z : Bits p × Bits s) : |R z - S z.1| ≤ ε + err (P.decode z) true := by
    by_cases h : P.decode z = true
    · simpa [R,S,zeroSim,err,h] using
        hQ z h (fun t => g (merge z.1 t)) (fun _ => hg _)
    · have h₁ : 0 ≤ R z ∧ R z ≤ 1 := avg_unit fun _ => hg _
      have h₂ : 0 ≤ S z.1 ∧ S z.1 ≤ 1 := avg_unit fun _ => hg _
      simp only [err,if_neg h,abs_le]; constructor <;> linarith
  have hs := hu x S
  simp_rw [joint_eq]
  change |(𝔼 t, g (zeroSim P Q (joint P x (splitTape r v t).1) (splitTape r v t).2)) - 𝔼 c, S c| ≤ _
  rw [mean_split (fun u w => g (zeroSim P Q (joint P x u) w)),← hs]
  change |(𝔼 u, R (joint P x u)) - 𝔼 u, S (joint P x u).1| ≤ _
  rw [← expect_sub_distrib]
  have hi := expect_le_expect (s := univ) fun u _ => (abs_le.mp (step (joint P x u))).2
  have lo := expect_le_expect (s := univ) fun u _ => (abs_le.mp (step (joint P x u))).1
  rw [expect_add_distrib,Fintype.expect_const] at hi
  rw [expect_neg_distrib,expect_add_distrib,Fintype.expect_const] at lo
  rw [abs_le]; constructor <;> linarith


/-- One fixed fair-bit simulator tape works on both output fibers. -/
def simTape (p s v q a : ℕ) :
    Bits ((p+s)+(v+(q+a))) ≃ (Bits p × Bits s) × Bits v × (Bits q × Bits a) :=
  (splitTape (p+s) (v+(q+a))).trans (Equiv.prodCongr pairWord
    ((splitTape v (q+a)).trans (Equiv.prodCongr (Equiv.refl _) pairWord)))

def simulator (P : Split n r p s) (Q : Split (p+s) v q a)
    (b : Bool) (w : Bits ((p+s)+(v+(q+a)))) : Bits (p+q) × Bits a :=
  let y := simTape p s v q a w
  if b then merge y.1.1 y.2.2 else zeroSim P Q y.1 y.2.1

theorem simulator_zero (P : Split n r p s) (Q : Split (p+s) v q a) (g : Bits (p+q) × Bits a → ℝ) :
    (𝔼 w, g (simulator P Q false w)) = 𝔼 u, 𝔼 v, g (zeroSim P Q u v) := by
  let G (y : (Bits p × Bits s) × Bits v × (Bits q × Bits a)) : ℝ := g (zeroSim P Q y.1 y.2.1)
  rw [show (𝔼 w, g (simulator P Q false w)) = 𝔼 y, G y from
    Fintype.expect_equiv (simTape p s v q a) _ _ (fun _ => rfl)]
  dsimp only [G]
  rw [mean_prod (fun u (w : Bits v × (Bits q × Bits a)) => g (zeroSim P Q u w.1))]
  apply expect_congr rfl; intro u _
  rw [mean_prod (fun w (_ : Bits q × Bits a) => g (zeroSim P Q u w))]
  simp_rw [Fintype.expect_const]

theorem simulator_one (P : Split n r p s) (Q : Split (p+s) v q a) (g : Bits (p+q) × Bits a → ℝ) :
    (𝔼 w, g (simulator P Q true w)) = 𝔼 c : Bits p, 𝔼 z : Bits q × Bits a, g (merge c z) := by
  let G (y : (Bits p × Bits s) × Bits v × (Bits q × Bits a)) : ℝ := g (merge y.1.1 y.2.2)
  rw [show (𝔼 w, g (simulator P Q true w)) = 𝔼 y, G y from
    Fintype.expect_equiv (simTape p s v q a) _ _ (fun _ => rfl)]
  dsimp only [G]
  rw [mean_prod (fun (u : Bits p × Bits s) (w : Bits v × (Bits q × Bits a)) => g (merge u.1 w.2))]
  calc
    _ = 𝔼 u : Bits p × Bits s, 𝔼 z : Bits q × Bits a, g (merge u.1 z) := by
      apply expect_congr rfl; intro u _
      rw [mean_prod (fun (_ : Bits v) (z : Bits q × Bits a) => g (merge u.1 z)),Fintype.expect_const]
    _ = _ := by
      rw [mean_prod (fun (c : Bits p) (_ : Bits s) => 𝔼 z : Bits q × Bits a, g (merge c z))]
      simp_rw [Fintype.expect_const]

end
end PolynomialPrivate.TwoLayers

end

-- Source: PsmLean/PolynomialPrivate/PSMOuter.lean
section
/-! # The outer physical PSM

The referee retains the disclosed first-stage header. It uses the same
outer affine book for every such header and scans only first-stage suffixes.
The public probe coordinates are drawn along with the outer matrix rows.
-/
namespace PolynomialPrivate.PSMOuter
noncomputable section
open Finset Ragavan ReversiblePath ReversibleSlot ReversibleBatch PrefixPSM PSMCycleCodes
open Codebook Composition
open scoped BigOperators

variable {n d L k r p a : ℕ}

abbrev ProbeView (n d r : ℕ) := (ProjectedTests.Vector r × Tables n d) × Slot.Labels (edges d)

def probes : Bits r ≃ ProjectedTests.Vector r := Equiv.piCongrRight (fun _ => bit)

def analytic : (Fin L → Output n d r) ≃ (Fin L → ProbeView n d r) :=
  Equiv.piCongrRight fun _ => Equiv.prodCongr
    (Equiv.prodCongr probes (Equiv.refl _)) (Equiv.refl _)

private theorem density_probe (g : ProjectedTests.Vector r → low (Fin n) d)
    (s : AffineSeed k L) (x : Bits n) :
    Sampling.HasDensity (fun u => analytic (run (fun b => g (probes b)) (PSMInner.bookBits s) x u))
      (mixture (word s) (repeated (fun _ : Unit => ProbedCycle.density (Nat.zero_lt_succ _)
        (fun (_ : Unit) (_ : Unit) b => answers (g b) x) () ()) ())) := by
  intro test
  have hr := run_density (fun b => g (probes b)) (PSMInner.bookBits s) x (fun t => test (analytic t))
  exact hr.trans (Fintype.expect_equiv analytic _ _ (fun _ => rfl))

private theorem flip_err (x y : Bool) : err (!x) (!y) = err x y := by cases x <;> cases y <;> rfl

theorem stage (party : Fin (p+a)) (h : ℕ) (decode : Bits p × Bits a → Bool)
    (v : Bits (p+a) → ProjectedTests.Vector r) (g : ProjectedTests.Vector r → low (Fin (p+a)) d)
    (hv : ∀ z b, (g b).val (address z) = ProjectedTests.dot b (v z))
    (hd : ∀ z, v z ≠ 0 ↔ decode (pairWord z) = true) :
    let μ := outerMu d
    let L := slots a h d μ
    let k := index L μ
    let q := front (p+a) d r L
    let t := suffix d L
    ∃ Q : Split (p+a) (random (p+a) d r k L) q t,
      ∃ dec : Bits p → Bits q × Bits t → Bool, TwoLayers.UniformFront Q ∧
      (∀ z : Bits p × Bits a, (𝔼 w, err (dec z.1 (joint Q (pairWord.symm z) w)) (decode z)) ≤
        1/(2:ℝ)^h) ∧
      ∀ z : Bits p × Bits a, decode z = true → ∀ test, unitTest test →
        |(𝔼 w, test (joint Q (pairWord.symm z) w)) - 𝔼 y, test y| ≤ 1/(2:ℝ)^h := by
  classical
  intro μ L k q t
  let add (c : Bits p) (x : Bits a) := pairWord.symm (c,x)
  let f (c : Bits p) (x : Bits a) := decide (v (add c x) = 0)
  let Z := ProbedCycle.density (Nat.zero_lt_succ (depth d))
    (fun c x b => answers (g b) (add c x))
  obtain ⟨_,s,hs⟩ := outer_code a h add g v hv
  let E (c : Bits p) := accept (f c) (word s) (repeated (Z c)) (threshold L μ)
  let G (b : Bits r) := g (probes b)
  let B := PSMInner.bookBits s
  let F (c : Bits p) (x : Bits a) (u : Raw (p+a) d r k L) := analytic (run G B (add c x) u)
  have good (c : Bits p) := coding_tests (f c) (Z c) s (E c) (F c)
    (fun x => density_probe g s (add c x)) (hs c)
  let Q := ReversibleBatch.split party G B (fun _ => false)
  let inter : (Fin L → ProbeView (p+a) d r) ≃ Bits q × Bits t := analytic.symm.trans pack
  let dec (c : Bits p) (z : Bits q × Bits t) := !(eventDecoder (E c) (inter.symm z))
  have flip (c : Bits p) (x : Bits a) : decode (c,x) = !(f c x) := by
    have hh : v (add c x) ≠ 0 ↔ decode (c,x) = true := by simpa [add] using hd (add c x)
    by_cases h0 : v (add c x) = 0
    · have h1 : decode (c,x) ≠ true := fun ht => hh.mpr ht h0
      simpa [f,h0] using Bool.eq_false_iff.mpr h1
    · simpa [f,h0] using hh.mp h0
  refine ⟨Q,dec,TwoLayers.uniform_of_count Q (Nat.card (Aux d k L))
    (uniform_prefix party G B _),fun ⟨c,x⟩ => ?_,fun ⟨c,x⟩ hx test ut => ?_⟩
  · rw [flip,mean_joint party G B (fun _ => false) (add c x)
      (fun y => err (dec c y) (!(f c x)))]
    simpa [dec,inter,flip_err,F] using (good c).1 x
  · have hf : f c x = false := by rw [flip] at hx; simpa using hx
    rw [mean_joint party G B (fun _ => false) (add c x) test]
    have hu := Fintype.expect_equiv inter (fun y => test (inter y)) test (fun _ => rfl)
    rw [← hu]
    simpa [inter,F] using (good c).2 x hf (fun y => test (inter y)) (fun _ => ut _)

end
end PolynomialPrivate.PSMOuter

end

-- Source: PsmLean/PolynomialPrivate/PrefixShiftPSM.lean
section
/-! # Bit-local implementation of a list shift and corrected short suffix -/
namespace PolynomialPrivate.PrefixPSM
open Repair RepairSelector PrefixOffsets
noncomputable section

def indexCode (ℓ : ℕ) : Bits ℓ ≃ Fin (2^ℓ) :=
  Fintype.equivOfCardEq (by simp [Bits])

def shiftTape (r ℓ : ℕ) : Bits (r+ℓ) ≃ Fin (2^ℓ) × Bits r :=
  Fintype.equivOfCardEq (by simp [Bits, pow_add, mul_comm])

def suffixCode (ℓ s : ℕ) : Fin (2^ℓ) × Bits s ≃ Bits (ℓ+s) :=
  (Equiv.prodCongr (indexCode ℓ).symm (Equiv.refl _)).trans pairWord.symm

variable {n r p s ℓ : ℕ} (P : Split n r p s) (party : Fin n) (C : Fin (2^ℓ) → Bits p)

private def tapeSuffix : Layout n (r+ℓ) s where
  owner := P.suffix.owner
  label u := P.suffix.label ((shiftTape r ℓ u).2)

private def indexLayout : Layout n (r+ℓ) ℓ where
  owner _ := party
  label u j _ := (indexCode ℓ).symm (shiftTape r ℓ u).1 j

/-- Every sender forms its own shifted prefix bits locally. The short list
index is part of the suffix protected by the subsequent selector. -/
def shift : Split n (r+ℓ) p (ℓ+s) where
  front := ⟨P.front.owner, fun u i b =>
    (P.front.label (shiftTape r ℓ u).2 i b).xor (C (shiftTape r ℓ u).1 i)⟩
  suffix := (indexLayout party).append (tapeSuffix P)
  decode t :=
    let sw := (suffixCode ℓ s).symm t.2
    P.decode (PrefixOffsets.translate t.1 (C sw.1), sw.2)

def rawShift (x : Bits n) (u : Fin (2^ℓ) × Bits r) : Bits p × (Fin (2^ℓ) × Bits s) :=
  (PrefixOffsets.translate (P.front.run x u.2) (C u.1), u.1, P.suffix.run x u.2)

def packShift (v : Bits p × (Fin (2^ℓ) × Bits s)) : Bits p × Bits (ℓ+s) :=
  (v.1, suffixCode ℓ s v.2)

theorem shift_joint (x : Bits n) (u : Bits (r+ℓ)) :
    joint (shift P party C) x u = packShift (rawShift P C x (shiftTape r ℓ u)) := by
  unfold joint shift
  rw [append_run]
  rfl

theorem shift_decodes (x : Bits n) (u : Fin (2^ℓ) × Bits r) :
    (shift P party C).decode (packShift (rawShift P C x u)) = P.decode (joint P x u.2) := by
  simp [shift,packShift,rawShift,joint]
  congr 2
  funext i
  simp [PrefixOffsets.translate]

def rawSelected (co : Bits n → Fin (2^ℓ) × Bits r → Fin (2^ℓ) × Bits s)
    (x : Bits n) (u : Bits n × (Fin (2^ℓ) × Bits r)) : Bits p × (Fin (2^ℓ) × Bits s) :=
  let w := rawShift P C x u.2
  (w.1, if u.1 = x then co x u.2 else w.2)

private def bitCorrection (co : Bits n → Fin (2^ℓ) × Bits r → Fin (2^ℓ) × Bits s)
    (x : Bits n) (u : Bits (r+ℓ)) := suffixCode ℓ s (co x (shiftTape r ℓ u))

private theorem selected_shift_eq
    (co : Bits n → Fin (2^ℓ) × Bits r → Fin (2^ℓ) × Bits s)
    (x : Bits n) (u : Bits n × Bits (r+ℓ)) :
    selected (shift P party C) (bitCorrection co) x u =
      packShift (rawSelected P C co x (u.1,shiftTape r ℓ u.2)) := by
  by_cases h : u.1 = x
  · simp only [selected,rawSelected,h,if_true]
    rfl
  · simp only [selected,rawSelected,if_neg h]
    exact shift_joint P party C x u.2

private theorem hist_of_reindex {A B : Type*} [Fintype A] (e : Equiv.Perm A) (u v : A → B)
    (he : ∀ a, u a = v (e a)) (b : B) : hist u b = hist v b := by
  classical
  simp only [hist,Finset.card_filter]
  exact Fintype.sum_equiv e _ _ (fun a => by rw [he a])

/-- Serialize both the offset index and the corrected labels, preserving exact
correctness and full-view privacy of the abstract hidden-guess experiment. -/
theorem realize_shift (f : Bits n → Bool)
    (co : Bits n → Fin (2^ℓ) × Bits r → Fin (2^ℓ) × Bits s)
    (hc : ∀ x u, (shift P party C).decode (packShift (rawSelected P C co x u)) = f x)
    (hp : ∀ x y, f x = f y → ∀ t, hist (rawSelected P C co x) t =
      hist (rawSelected P C co y) t) :
    ∃ Q : Encoding n, Nonempty (Q.Perfect f) ∧
      Q.width = p + (ℓ+s) * (coinBits n + 1) ∧ Q.coins = n + (r+ℓ) + (ℓ+s) * coinBits n := by
  apply realize (shift P party C) (bitCorrection co) f
  · intro x u; rw [selected_shift_eq]; exact hc _ _
  · intro x y hxy
    obtain ⟨e, he⟩ := RepairProtocol.relabel _ _ (hp x y hxy)
    let ec := Equiv.prodCongr (Equiv.refl (Bits n)) (shiftTape r ℓ)
    let eb := ec.trans (e.trans ec.symm)
    apply hist_of_reindex eb
    intro a
    rw [selected_shift_eq,selected_shift_eq]
    change packShift (rawSelected P C co x (ec a)) = packShift (rawSelected P C co y (ec (eb a)))
    rw [show ec (eb a) = e (ec a) from ec.apply_symm_apply _, he]

end
end PolynomialPrivate.PrefixPSM

end

-- Source: PsmLean/PolynomialPrivate/PrefixShiftRepair.lean
section
/-! # From joint transcript distance to an exactly repaired prefix protocol

Translating the uniform prefix by a hidden-indexed public offset, then including
the index in the suffix, exposes a common number of tapes over each shifted
prefix. Its conditional excess is the sum of the original excesses over the
public offset list. Integer counts implement the subsequent common-envelope
correction directly on those tapes.
-/
namespace PolynomialPrivate.PrefixShiftRepair
open Finset PrefixRepair Repair PrefixOffsets
open scoped BigOperators
noncomputable section

variable {n p : ℕ} {R W J : Type*}
variable (headView : Bits n → R → Bits p) (suffix : Bits n → R → W)

def shiftedHead (C : J → Bits p) (x : Bits n) (u : J × R) :=
  translate (headView x u.2) (C u.1)

def shiftedSuffix (x : Bits n) (u : J × R) := (u.1,suffix x u.2)

private lemma involution (z c : Bits p) : translate (translate z c) c = z := by
  funext i
  change xor (xor (z i) (c i)) (c i) = z i
  simp

private lemma shift_iff (u z c : Bits p) : translate u c = z ↔ u = translate z c :=
  ⟨fun h => by rw [← h,involution], fun h => by rw [h,involution]⟩

private def fibers (C : J → Bits p) (x : Bits n) (z : Bits p) :
    Slice (shiftedHead headView C) x z ≃ Σ j, Slice headView x (translate z (C j)) where
  toFun r := ⟨r.val.1,r.val.2,(shift_iff ..).mp r.property⟩
  invFun r := ⟨(r.1,r.2.val),(shift_iff ..).mpr r.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype R] [Fintype J]

theorem shifted_card (C : J → Bits p) (x : Bits n) (z : Bits p) (D : ℕ)
    (h : ∀ y, Nat.card (Slice headView x y) = D) :
    Nat.card (Slice (shiftedHead headView C) x z) = Fintype.card J * D := by
  classical
  have hh (y) : Fintype.card (Slice headView x y) = D := by simpa using h y
  rw [Nat.card_eq_fintype_card,Fintype.card_congr (fibers headView C x z),Fintype.card_sigma]
  simp [hh]

theorem shifted_hist (C : J → Bits p) (x : Bits n) (z : Bits p) (j : J) (w : W) :
    sliceHist (shiftedHead headView C) (shiftedSuffix suffix) x z (j,w) =
      sliceHist headView suffix x (translate z (C j)) w := by
  classical
  rw [← hist_pair_slice, ← hist_pair_slice]
  simp only [hist,card_filter,Fintype.sum_prod_type]
  rw [sum_eq_single j]
  · apply sum_congr rfl
    intro r _
    simp [shiftedHead,shiftedSuffix,shift_iff,Prod.ext_iff]
  · intro i _ hij
    simp [shiftedSuffix,hij,Prod.ext_iff]
  · simp

variable [Fintype W]

def excess (x y : Bits n) (z : Bits p) :=
  ∑ w, (sliceHist headView suffix x z w - sliceHist headView suffix y z w)

omit [Fintype J] in
private theorem excess_sum (x y : Bits n) :
    ∑ z, excess headView suffix x y z =
      ∑ t : Bits p × W, (hist (fun r => (headView x r,suffix x r)) t -
                         hist (fun r => (headView y r,suffix y r)) t) := by
  rw [Fintype.sum_prod_type]
  simp only [hist_pair_slice,excess]

omit [Fintype J] in
private theorem excess_le (x y : Bits n) (z : Bits p) (D : ℕ)
    (hD : Nat.card (Slice headView x z) = D) : excess headView suffix x y z ≤ D := calc
  _ ≤ ∑ w, sliceHist headView suffix x z w := sum_le_sum fun _ _ => Nat.sub_le _ _
  _ = _ := (sum_sliceHist headView suffix x z).trans hD

private theorem shifted_event_le (C : J → Bits p) (x y : Bits n) (z : Bits p)
    (A : Finset (J × W)) :
    sliceEventCount (shiftedHead headView C) (shiftedSuffix suffix) x z A ≤
      sliceEventCount (shiftedHead headView C) (shiftedSuffix suffix) y z A +
        ∑ j, excess headView suffix x y (translate z (C j)) := by
  classical
  let P := sliceHist (shiftedHead headView C) (shiftedSuffix suffix)
  have hsum (u) : sliceEventCount (shiftedHead headView C) (shiftedSuffix suffix) u z A =
      ∑ t ∈ A, P u z t := sliceEvent_eq_sum _ _ _ _ _
  rw [hsum,hsum]
  have h (t) : P x z t ≤ P y z t + (P x z t - P y z t) := by omega
  calc
    _ ≤ ∑ t ∈ A, (P y z t + (P x z t - P y z t)) := sum_le_sum fun t _ => h t
    _ ≤ (∑ t ∈ A, P y z t) + ∑ t, (P x z t - P y z t) := by
      rw [sum_add_distrib]; gcongr; exact subset_univ A
    _ = _ := by rw [Fintype.sum_prod_type]; simp only [P,shifted_hist,excess]

omit [Fintype J] in
/-- Perfectly correct ordinary wires with a uniform prefix and globally close
same-output joint laws admit a single public list and deterministic replacement
suffixes. Perfect decoding and exact joint privacy hold on the actual uniform
guess, offset index, and original finite tape. -/
theorem repair (f : Bits n → Bool) (decode : Bits p × W → Bool)
    (D e : ℕ) (hD : 0 < D)
    (hcard : ∀ x z, Nat.card (Slice headView x z) = D)
    (hok : ∀ x r, decode (headView x r,suffix x r) = f x)
    (hclose : ∀ x y, f x = f y → ∀ A,
      eventCount (fun r => (headView x r,suffix x r)) A ≤
      eventCount (fun r => (headView y r,suffix y r)) A + e)
    (hsmall : e * 2^(3*n+1) ≤ D * 2^p) :
    ∃ (C : Fin (2 ^ indexBits n p) → Bits p)
      (co : Bits n → (Fin (2 ^ indexBits n p) × R) → Fin (2 ^ indexBits n p) × W),
      let view := selected id (shiftedHead headView C) (shiftedSuffix suffix) co
      (∀ x u, decode (translate (view x u).1 (C (view x u).2.1), (view x u).2.2) = f x) ∧
      (∀ x y, f x = f y → ∀ t, hist (view x) t = hist (view y) t) := by
  classical
  let K := 2 ^ indexBits n p
  let M := 2^n
  let H := 2^(3*n)
  let diff (x y : Bits n) (z : Bits p) :=
    if f x = f y then (excess headView suffix x y z : ℝ) / D else 0
  have hDr : (0:ℝ) < D := by exact_mod_cast hD
  have hHr : (0:ℝ) < H := by dsimp [H]; positivity
  have hτ : tolerance n = (H:ℝ)⁻¹ := by simp [H,tolerance]
  have bound x y z : diff x y z ∈ Set.Icc (0:ℝ) 1 := by
    dsimp [diff]
    split
    · exact ⟨by positivity,(div_le_one hDr).mpr (by exact_mod_cast excess_le _ _ _ _ _ _ (hcard _ _))⟩
    · norm_num
  have avg x y : (𝔼 z, diff x y z) ≤ tolerance n / 2 := by
    by_cases h : f x = f y
    · have hc := sum_hist_excess_le _ _ e (hclose x y h)
      rw [← excess_sum] at hc
      simp only [diff,if_pos h, Fintype.expect_eq_sum_div_card, ← sum_div, ← Nat.cast_sum]
      rw [hτ]
      have he : (e:ℝ) * ((H:ℝ)*2) ≤ (D:ℝ) * (2:ℝ)^p := by
        exact_mod_cast (by simpa [H,pow_succ] using hsmall : e * (H*2) ≤ D*2^p)
      have hsum : (∑ z, excess headView suffix x y z : ℕ) ≤ e := hc
      have hs : ((∑ z, excess headView suffix x y z : ℕ) : ℝ) ≤ e := by exact_mod_cast hsum
      simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
      rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      calc
        _ ≤ (e:ℝ)*2 := by gcongr
        _ ≤ _ := by field_simp; linarith
    · simp [diff,h,hτ]; positivity
  obtain ⟨C,hC⟩ := flatten diff bound avg
  let d := K*D / H
  have conditional (x y : Bits n) (h : f x = f y) (z : Bits p) (A) :
      sliceEventCount (shiftedHead headView C) (shiftedSuffix suffix) x z A ≤
        sliceEventCount (shiftedHead headView C) (shiftedSuffix suffix) y z A + d := by
    apply (shifted_event_le _ _ _ _ _ _ _).trans (Nat.add_le_add_left _ _)
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < H)).mpr
    have hc := (hC x y z).le
    simp only [diff,if_pos h,← sum_div,← Nat.cast_sum,hτ] at hc
    have hkr : (2:ℝ)^(indexBits n p) = K := by simp [K]
    rw [hkr,← div_eq_mul_inv,div_le_div_iff₀ hDr hHr] at hc
    exact_mod_cast hc
  have num : M*M ≤ H := by
    dsimp [M,H]
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have size : (M-1)*((M-1)*d) ≤ K*D := calc
    _ ≤ M*(M*d) := Nat.mul_le_mul (Nat.sub_le ..) (Nat.mul_le_mul_right _ (Nat.sub_le ..))
    _ ≤ H*d := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right d num
    _ ≤ _ := by simpa [d,Nat.mul_comm] using Nat.div_mul_le_self (K*D) H
  let valid (b : Bool) (z : Bits p) (w : Fin K × W) := decode (translate z (C w.1),w.2) = b
  obtain ⟨co,ok,law⟩ := repair_slices id f (shiftedHead headView C) (shiftedSuffix suffix)
    valid (K*D) M d (Nat.mul_pos (Nat.two_pow_pos _) hD)
    (fun x z => by simpa [K] using shifted_card headView C x z D (hcard x))
    (fun b => by
      simpa [M,Bits] using Fintype.card_subtype_le (fun x : Bits n => f x = b))
    (by rintro x ⟨j,r⟩; simpa [valid,shiftedHead,shiftedSuffix,involution] using hok x r)
    conditional (by simpa [Bits,M] using size)
  exact ⟨C,co,ok,law⟩

end
end PolynomialPrivate.PrefixShiftRepair

end

-- Source: PsmLean/PolynomialPrivate/UniformPrefixRepair.lean
section
/-! # Exact repair for a local PSM with a long uniform prefix

Starts from the original statistical correctness, joint privacy and exact
uniformity of the first p bits. Returns a perfect PSM in the project's
fixed-layout fair-bit model. The short-suffix implementation uses one
quadratic-cost lookup per selected bit.
-/
namespace PolynomialPrivate.PrefixPSM
open Finset Repair PrefixOffsets
noncomputable section

theorem uniform_prefix_repair {n r p s : ℕ} (hn : 0 < n) (P : Split n r p s)
    (f : Bits n → Bool) (D E d : ℕ)
    (hunif : ∀ x z, Nat.card (PrefixRepair.Slice P.front.run x z) = D)
    (herr : ∀ x, eventCount (joint P x) (univ.filter fun t => P.decode t ≠ f x) ≤ E)
    (hpair : ∀ x y, f x = f y → ∀ A,
      eventCount (joint P x) A ≤ eventCount (joint P y) A + d)
    (hE : 2 ^ (8 * n) * E ≤ 2 ^ r) (hd : 2 ^ (8 * n) * d ≤ 2 ^ r) :
    let ℓ := indexBits n p
    let w := ℓ + ((s + 1) + n)
    ∃ Q : Encoding n, Nonempty (Q.Perfect f) ∧
      Q.width = p + w * (RepairSelector.coinBits n + 1) ∧
      Q.coins = n + (r + ℓ) + w * RepairSelector.coinBits n := by
  classical
  let party : Fin n := ⟨0, hn⟩
  let P' := fallback P party f
  let e := d + 2 * (2 ^ n * E)
  have hmass : D * 2 ^ p = 2 ^ r := by
    let x : Bits n := fun _ => false
    have h (z) : Fintype.card (PrefixRepair.Slice P.front.run x z) = D := by simpa using hunif x z
    have he := Fintype.card_congr (Equiv.sigmaFiberEquiv (P.front.run x))
    simpa [Fintype.card_sigma, h, Bits, Nat.mul_comm, PrefixRepair.Slice] using he
  have hD : 0 < D := by
    by_contra! he
    simp [Nat.eq_zero_of_le_zero he] at hmass
    exact (Nat.two_pow_pos r).ne hmass
  have hs : e * 2 ^ (3 * n + 1) ≤ D * 2 ^ p := by
    rw [hmass, Nat.mul_comm]; exact budget hn hE hd
  obtain ⟨C,co,hc,hp⟩ := PrefixShiftRepair.repair P'.front.run P'.suffix.run f P'.decode
    D e hD hunif (fallback_correct P party f) (fallback_close P party f E d herr hpair) hs
  have eqv : PrefixRepair.selected id (PrefixShiftRepair.shiftedHead P'.front.run C)
      (PrefixShiftRepair.shiftedSuffix P'.suffix.run) co = rawSelected P' C co := by
    funext x u
    by_cases h : u.1 = x <;> simp [PrefixRepair.selected, PrefixShiftRepair.shiftedHead,
      PrefixShiftRepair.shiftedSuffix, rawSelected, rawShift, h]
  rw [eqv] at hc hp
  apply realize_shift P' party C f co
  · intro x u
    simpa only [shift,packShift,Equiv.symm_apply_apply] using hc x u
  · exact hp

end
end PolynomialPrivate.PrefixPSM

end

-- Source: PsmLean/PolynomialPrivate/LocalCopies.lean
section
/-! # Independent copies of a split PSM after local randomized preprocessing

Each logical input wire is an encoding of one physical party's bit using the
common preprocessing tape. All remaining tapes are independent per copy.
The output decoder operates on the vector of decoded weak output bits.
-/
namespace PolynomialPrivate.LocalCopies
open PrefixPSM Finset
open scoped BigOperators
noncomputable section

def blocks (c w : ℕ) : Bits (c*w) ≃ (Fin c → Bits w) where
  toFun z i j := z (finProdFinEquiv (i,j))
  invFun zs j := zs (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  left_inv z := by funext j; exact congrArg z (finProdFinEquiv.apply_symm_apply j)
  right_inv zs := by funext i j; simp

def copyTape (a c r : ℕ) : Bits (a+c*r) ≃ Bits a × (Fin c → Bits r) :=
  pairWord.trans (Equiv.prodCongr (Equiv.refl _) (blocks c r))

variable {n u a c r p s w : ℕ} (pre : Fin c → Layout n a u)
    (calls : Fin c → Split u r p s)

def layer (out : Fin c → Layout u r w) : Layout n (a+c*r) (c*w) where
  owner pos :=
    let ij := finProdFinEquiv.symm pos
    (pre ij.1).owner ((out ij.1).owner ij.2)
  label seed pos b :=
    let ij := finProdFinEquiv.symm pos
    let coins := copyTape a c r seed
    (out ij.1).label (coins.2 ij.1) ij.2
      ((pre ij.1).label coins.1 ((out ij.1).owner ij.2) b)

theorem layer_run (out : Fin c → Layout u r w) (x : Bits n) (seed : Bits (a+c*r)) :
    blocks c w ((layer pre out).run x seed) =
      fun i => (out i).run ((pre i).run x (copyTape a c r seed).1) ((copyTape a c r seed).2 i) := by
  funext i j
  simp only [layer,Layout.run,blocks,Equiv.coe_fn_mk,Equiv.symm_apply_apply]

def compile (decode : Bits c → Bool) : Split n (a+c*r) (c*p) (c*s) where
  front := layer pre (fun i => (calls i).front)
  suffix := layer pre (fun i => (calls i).suffix)
  decode v := decode (fun i => (calls i).decode (blocks c p v.1 i, blocks c s v.2 i))

def views (x : Bits n) (seed : Bits a × (Fin c → Bits r)) (i : Fin c) :=
  joint (calls i) ((pre i).run x seed.1) (seed.2 i)

def unpack : Bits (c*p) × Bits (c*s) ≃ (Fin c → Bits p × Bits s) where
  toFun v i := (blocks c p v.1 i, blocks c s v.2 i)
  invFun v := ((blocks c p).symm (fun i => (v i).1),(blocks c s).symm (fun i => (v i).2))
  left_inv v := by simp
  right_inv v := by funext i; simp

theorem joint_run (decode : Bits c → Bool) (x : Bits n) (seed : Bits (a+c*r)) :
    unpack (joint (compile pre calls decode) x seed) = views pre calls x (copyTape a c r seed) := by
  funext i
  simp only [unpack, Equiv.coe_fn_mk, joint, compile]
  rw [layer_run,layer_run]
  rfl

/-- Exact correctness is tested on the concatenation of genuine local
transcripts, after unpacking each field bit and applying the final decoder. -/
theorem decode_run (decode : Bits c → Bool) (x : Bits n) (seed : Bits (a+c*r)) :
    (compile pre calls decode).decode (joint (compile pre calls decode) x seed) =
      decode (fun i => (calls i).decode (views pre calls x (copyTape a c r seed) i)) := by
  change decode (fun i => (calls i).decode (unpack (joint (compile pre calls decode) x seed) i)) = _
  rw [joint_run]

private theorem hist_copies {I R T : Type*} [Fintype I] [DecidableEq I] [Fintype R] (f : I → R → T)
    (z : I → T) :
    Repair.hist (fun q : I → R => fun i => f i (q i)) z = ∏ i, Repair.hist (f i) (z i) := by
  classical
  simp only [Repair.hist, card_filter, Fintype.prod_sum]
  apply sum_congr rfl
  intro q _
  by_cases h : (fun i => f i (q i)) = z
  · simp [h,congrFun h]
  · obtain ⟨i,hi⟩ : ∃ i, f i (q i) ≠ z i := by simpa [funext_iff] using h
    rw [if_neg h,eq_comm]
    exact prod_eq_zero (mem_univ i) (if_neg hi)

/-- Exact uniformity of the whole prefix, even though the calls' inputs may
be correlated arbitrarily by the physical input and preprocessing tape. -/
theorem uniform_front (decode : Bits c → Bool) (D : ℕ)
    (h : ∀ i x z, Nat.card (PrefixRepair.Slice (calls i).front.run x z) = D)
    (x : Bits n) (z : Bits (c*p)) :
    Nat.card (PrefixRepair.Slice (compile pre calls decode).front.run x z) = 2^a * D^c := by
  classical
  have hc (i x z) : Repair.hist ((calls i).front.run x) z = D := by
    have h' : Fintype.card {v : Bits r // (calls i).front.run x v = z} = D :=
      Nat.card_eq_fintype_card.symm.trans (h i x z)
    rw [Fintype.card_subtype] at h'
    refine Eq.trans ?_ h'
    unfold Repair.hist
    apply congrArg Finset.card
    ext v
    simp
  simp only [PrefixRepair.Slice,Nat.card_eq_fintype_card,Fintype.card_subtype,compile]
  rw [card_filter]
  calc
    _ = ∑ q : Bits a × (Fin c → Bits r),
        if (fun i => (calls i).front.run ((pre i).run x q.1) (q.2 i)) = blocks c p z
        then 1 else 0 := by
      apply Fintype.sum_equiv (copyTape a c r)
      intro v
      have heq := layer_run pre (fun i => (calls i).front) x v
      split_ifs with h1 h2 h2 <;> try rfl
      · exact False.elim (h2 (heq.symm.trans (congrArg (blocks c p) h1)))
      · exact False.elim (h1 ((blocks c p).injective (heq.trans h2)))
    _ = ∑ _v : Bits a, D^c := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro v _
      have hh := hist_copies (fun i => (calls i).front.run ((pre i).run x v)) (blocks c p z)
      simp only [hc,prod_const,card_univ,Fintype.card_fin] at hh
      simpa only [Repair.hist,card_filter] using hh
    _ = _ := by simp [Bits]


def mass {T A : Type*} [Fintype A] [DecidableEq T] (v : A → T) (z : T) : ℝ :=
  𝔼 a, if v a = z then 1 else 0

/-- The probability of an actual serialized transcript factors into independent
weak-call masses conditional on the preprocessing tape. -/
theorem joint_mass (decode : Bits c → Bool) (x : Bits n) (z : Fin c → Bits p × Bits s) :
    mass (fun seed => unpack (joint (compile pre calls decode) x seed)) z =
      𝔼 v : Bits a, ∏ i, mass (joint (calls i) ((pre i).run x v)) (z i) := by
  classical
  calc
    _ = 𝔼 q : Bits a × (Fin c → Bits r), if views pre calls x q = z then (1:ℝ) else 0 :=
      Fintype.expect_equiv (copyTape a c r) _ _ (fun seed => by simp only [joint_run])
    _ = _ := by
      rw [← univ_product_univ, expect_product]
      apply expect_congr rfl
      intro v _
      change (𝔼 q : Fin c → Bits r, if views pre calls x (v,q) = z then (1:ℝ) else 0) =
        ∏ i, mass _ _
      unfold mass
      rw [← Codebook.product_average (fun i u =>
        if joint (calls i) ((pre i).run x v) u = z i then (1:ℝ) else 0)]
      apply expect_congr rfl
      intro q _
      by_cases hh : views pre calls x (v,q) = z
      · have hz (i) : joint (calls i) ((pre i).run x v) (q i) = z i := congrFun hh i
        simp [hh,hz]
      · obtain ⟨i,hi⟩ : ∃ i, views pre calls x (v,q) i ≠ z i := by
          simpa [funext_iff] using hh
        rw [if_neg hh,eq_comm]
        exact prod_eq_zero (mem_univ i) (if_neg hi)

end
end PolynomialPrivate.LocalCopies

end

-- Source: PsmLean/PolynomialPrivate/CurvePrivacy.lean
section
/-!
# Privacy amplification by a polynomial sharing curve

Condition on the masked output polynomial. The real distribution of the
node inputs can depend on the original input, but its restrictions to at
most `t` nodes agree throughout an output fiber. Given all node inputs,
the calls use independent tapes. Expanding around the fixed output
simulators kills the terms of orders zero through `t`. This file proves
the residual total variation bound for arbitrary finite node channels.
-/

namespace PolynomialPrivate.CurvePrivacy

open Finset
noncomputable section

variable {I X Y : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]

/-- Joint transcript mass after sampling the entire vector of node inputs. -/
def joint (μ : (I → X) → ℝ) (p : I → X → Y → ℝ) (y : I → Y) : ℝ :=
  ∑ x, μ x * ∏ i, p i (x i) (y i)

/-- Equality of the distributions of all sets of at most `t` node inputs,
in finite test-function form. -/
def AgreeThrough (μ ν : (I → X) → ℝ) (t : ℕ) : Prop :=
  ∀ (S : Finset I), S.card ≤ t → ∀ g : (S → X) → ℝ,
    ∑ x, μ x * g (fun i => x i.val) = ∑ x, ν x * g (fun i => x i.val)

/-- A term of the expansion indexed by the nodes at which the simulator
is replaced by the difference between its actual and simulated laws. -/
private def term (p : I → X → Y → ℝ) (q : I → Y → ℝ)
    (x : I → X) (y : I → Y) (S : Finset I) : ℝ :=
  (∏ i ∈ S, (p i (x i) (y i) - q i (y i))) * ∏ i ∈ Sᶜ, q i (y i)

private def coefficient (μ : (I → X) → ℝ) (p : I → X → Y → ℝ)
    (q : I → Y → ℝ) (S : Finset I) (y : I → Y) : ℝ :=
  ∑ x, μ x * term p q x y S

omit [Fintype Y] in
private theorem expansion (μ : (I → X) → ℝ) (p : I → X → Y → ℝ)
    (q : I → Y → ℝ) (y : I → Y) :
    joint μ p y = ∑ S, coefficient μ p q S y := by
  classical
  unfold joint coefficient
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum]
  have he := Fintype.prod_add (fun i => p i (x i) (y i) - q i (y i)) (fun i => q i (y i))
  simpa only [sub_add_cancel, term] using congrArg (μ x * ·) he

omit [Fintype Y] in
private theorem coefficient_eq {μ ν : (I → X) → ℝ} {t : ℕ} (h : AgreeThrough μ ν t)
    (p : I → X → Y → ℝ) (q : I → Y → ℝ) (y : I → Y) (S : Finset I) (hs : S.card ≤ t) :
    coefficient μ p q S y = coefficient ν p q S y := by
  classical
  let test (z : S → X) : ℝ :=
    (∏ i : S, (p i.val (z i) (y i.val) - q i.val (y i.val))) * ∏ i ∈ Sᶜ, q i (y i)
  have eqtest (x : I → X) : test (fun i => x i.val) = term p q x y S := by
    simp only [test, term, ← S.prod_attach]
    rfl
  simpa only [coefficient, eqtest] using h S hs test

omit [Fintype X] in
private theorem term_norm (p : I → X → Y → ℝ) (q : I → Y → ℝ) (δ : ℝ)
    (hq : ∀ i, ∑ z, |q i z| = 1)
    (hp : ∀ i x, ∑ z, |p i x z - q i z| ≤ δ)
    (x : I → X) (S : Finset I) : ∑ y, |term p q x y S| ≤ δ ^ S.card := by
  classical
  let u (i : I) (z : Y) := if i ∈ S then |p i (x i) z - q i z| else |q i z|
  have hu (y : I → Y) : |term p q x y S| = ∏ i, u i (y i) := by
    rw [← prod_mul_prod_compl S (fun i => u i (y i))]
    simp only [term, abs_mul, Finset.abs_prod]
    congr 1
    · exact prod_congr rfl fun i hi => by simp [u,hi]
    · exact prod_congr rfl fun i hi => by simp [u, mem_compl.mp hi]
  simp_rw [hu]
  rw [← Fintype.prod_sum, ← prod_mul_prod_compl S (fun i => ∑ z, u i z)]
  have h1 : ∏ i ∈ Sᶜ, ∑ z, u i z = 1 := prod_eq_one fun i hi => by
    simpa [u,mem_compl.mp hi] using hq i
  rw [h1, mul_one, ← prod_const]
  exact prod_le_prod (fun i _ => sum_nonneg fun z _ => by dsimp [u]; split <;> positivity)
    (fun i hi => by simpa [u,hi] using hp i (x i))

private theorem coefficient_norm (μ : (I → X) → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (mass : ∑ x, μ x = 1) (p : I → X → Y → ℝ) (q : I → Y → ℝ) (δ : ℝ)
    (hq : ∀ i, ∑ z, |q i z| = 1) (hp : ∀ i x, ∑ z, |p i x z - q i z| ≤ δ)
    (S : Finset I) : ∑ y, |coefficient μ p q S y| ≤ δ ^ S.card := by
  classical
  calc
    _ ≤ ∑ y, ∑ x, |μ x * term p q x y S| :=
      sum_le_sum fun y _ => abs_sum_le_sum_abs _ _
    _ = ∑ x, μ x * ∑ y, |term p q x y S| := by
      rw [sum_comm]
      simp [abs_mul,abs_of_nonneg (hμ _),mul_sum]
    _ ≤ ∑ x, μ x * δ ^ S.card := sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (term_norm p q δ hq hp x S) (hμ x)
    _ = _ := by rw [← sum_mul, mass, one_mul]

/-- The total variation of the joint transcript laws is bounded by the
sum over all node subsets of size greater than the privacy threshold.
Here `δ` is the per-node ℓ¹ distance, twice the per-node TV distance. -/
theorem joint_tv_le_tail (μ ν : (I → X) → ℝ) (p : I → X → Y → ℝ) (q : I → Y → ℝ)
    (t : ℕ) (δ : ℝ) (same : AgreeThrough μ ν t)
    (hμ : ∀ x, 0 ≤ μ x) (mμ : ∑ x, μ x = 1)
    (hν : ∀ x, 0 ≤ ν x) (mν : ∑ x, ν x = 1)
    (hq : ∀ i, ∑ z, |q i z| = 1) (hp : ∀ i x, ∑ z, |p i x z - q i z| ≤ δ) :
    (∑ y, |joint μ p y - joint ν p y|) / 2 ≤
      ∑ S : Finset I with t < S.card, δ ^ S.card := by
  classical
  let large := univ.filter (fun S : Finset I => t < S.card)
  let diff (S : Finset I) (y : I → Y) := coefficient μ p q S y - coefficient ν p q S y
  have expand (y : I → Y) : joint μ p y - joint ν p y = ∑ S ∈ large, diff S y := by
    rw [expansion μ p q, expansion ν p q, ← sum_sub_distrib]
    refine (sum_subset (filter_subset ..) (fun S _ hS => ?_)).symm
    have hs : S.card ≤ t := by simpa [large] using hS
    exact sub_eq_zero.mpr (coefficient_eq same p q y S hs)
  have bound (S : Finset I) : ∑ y, |diff S y| ≤ 2 * δ ^ S.card := by
    calc
      _ ≤ ∑ y, (|coefficient μ p q S y| + |coefficient ν p q S y|) :=
        sum_le_sum fun y _ => abs_sub _ _
      _ ≤ _ := by
        rw [sum_add_distrib, two_mul]
        exact add_le_add (coefficient_norm μ hμ mμ p q δ hq hp S)
          (coefficient_norm ν hν mν p q δ hq hp S)
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).2
  calc
    _ ≤ ∑ y : I → Y, ∑ S ∈ large, |diff S y| :=
      sum_le_sum fun y _ => (expand y ▸ abs_sum_le_sum_abs _ _)
    _ = ∑ S ∈ large, ∑ y : I → Y, |diff S y| := sum_comm
    _ ≤ ∑ S ∈ large, 2 * δ ^ S.card := sum_le_sum fun S _ => bound S
    _ = _ := by rw [← mul_sum,mul_comm]

end
end PolynomialPrivate.CurvePrivacy

end

-- Source: PsmLean/PolynomialPrivate/CurveSharing.lean
section
/-! # Polynomial tapes for the PSM curve amplifier

A degree-`t` Shamir curve is stored as its nonconstant coefficients. Translating
those coefficients by a polynomial which vanishes on a chosen set carries one
sharing to another with identical node data there. A second triangular tape
bijection replaces the independent additive mask by the independently sampled
nonconstant coefficients of the masked output polynomial.
-/
namespace PolynomialPrivate.CurveSharing
open Finset Polynomial
open scoped BigOperators Polynomial
noncomputable section

variable {K : Type*} [Field K] [DecidableEq K] {n t L : ℕ}

abbrev Coeff (K : Type*) (t : ℕ) := Fin t → K
abbrev Tapes (K : Type*) (n t : ℕ) := Fin n → Coeff K t

def curve (x : K) (u : Coeff K t) : K[X] :=
  ofFn (t+1) (Fin.cons x u)

theorem degree_curve (x : K) (u : Coeff K t) : (curve x u).natDegree ≤ t :=
  Nat.lt_succ_iff.mp (ofFn_natDegree_lt (n := t+1) (by omega) _)

@[simp] theorem eval_zero_curve (x : K) (u : Coeff K t) : (curve x u).eval 0 = x := by
  rw [← coeff_zero_eq_eval_zero,curve,ofFn_coeff_eq_val_of_lt _ (by omega)]
  rfl

def tailCoeffs (t : ℕ) (P : K[X]) : Coeff K t := fun i => P.coeff (i.val+1)

theorem curve_of_tail (P : K[X]) (hd : P.natDegree ≤ t) :
    curve (P.eval 0) (tailCoeffs t P) = P := by
  calc
    _ = ofFn (t+1) (toFn (t+1) P) := by
      apply congrArg (ofFn (t+1))
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [Polynomial.toFn,coeff_zero_eq_eval_zero]
      · simp [tailCoeffs,Polynomial.toFn]
    _ = P := ofFn_comp_toFn_eq_id_of_natDegree_lt (by omega)

private theorem curve_add (a b : K) (u v : Coeff K t) :
    curve (a+b) (u+v) = curve a u + curve b v := by
  unfold curve
  rw [← LinearMap.map_add]
  congr 1
  funext i
  exact Fin.cases (by rfl) (fun _ => by rfl) i

def bitsAsField (x : Bits n) : Fin n → K := fun i => if x i then 1 else 0

/-- The unique multilinear extension, given as the sum of its Boolean minterms. -/
def extension {A : Type*} [CommRing A] (f : Bits n → Bool) (v : Fin n → A) : A :=
  ∑ b : Bits n, if f b then ∏ j, (if b j then v j else 1-v j) else 0

omit [DecidableEq K] in
theorem extension_bits (f : Bits n → Bool) (x : Bits n) :
    extension f (bitsAsField (K := K) x) = (if f x then 1 else 0) := by
  classical
  unfold extension
  rw [sum_eq_single x]
  · have h (j : Fin n) : (if x j then bitsAsField (K := K) x j else 1-bitsAsField x j) = 1 := by
      cases h : x j <;> simp [h,bitsAsField]
    simp [h]
  · intro b _ hb
    obtain ⟨j,hj⟩ : ∃ j, b j ≠ x j := by simpa [funext_iff] using hb
    have zero : (if b j then bitsAsField (K := K) x j else 1-bitsAsField x j) = 0 := by
      cases h : x j <;> cases g : b j <;> simp_all [bitsAsField]
    split <;> first | exact prod_eq_zero (mem_univ j) zero | rfl
  · simp

def along (f : Bits n → Bool) (x : Bits n) (u : Tapes K n t) : K[X] :=
  extension f (fun j => curve (bitsAsField x j) (u j))

theorem eval_along (f : Bits n → Bool) (x : Bits n) (u : Tapes K n t) (a : K) :
    (along f x u).eval a = extension f (fun j => (curve (bitsAsField x j) (u j)).eval a) := by
  classical
  simp only [along,extension,eval_finsetSum]
  apply sum_congr rfl
  intro b _
  split <;> simp [eval_prod,apply_ite (eval a)]

theorem along_degree (f : Bits n → Bool) (x : Bits n) (u : Tapes K n t) :
    (along f x u).natDegree ≤ n*t := by
  classical
  apply natDegree_sum_le_of_forall_le
  intro b _
  split
  · calc
      _ ≤ _ := natDegree_prod_le _ _
      _ ≤ ∑ _j : Fin n, t := sum_le_sum fun j _ => by
        split <;> first | exact degree_curve _ _ |
          exact (natDegree_sub_le ..).trans (max_le (by simp) (degree_curve _ _))
      _ = _ := by simp
  · simp

private def vanish (point : Fin L → K) (S : Finset (Fin L)) : K[X] :=
  ∏ j ∈ S, (1-C (point j)⁻¹ * X)

omit [DecidableEq K] in
private lemma vanish_zero (point : Fin L → K) (S : Finset (Fin L)) :
    (vanish point S).eval 0 = 1 := by simp [vanish,eval_prod]

omit [DecidableEq K] in
private lemma vanish_at (point : Fin L → K) (hn : ∀ i, point i ≠ 0)
    (S : Finset (Fin L)) (i : S) : (vanish point S).eval (point i) = 0 := by
  classical
  rw [vanish,eval_prod]
  apply prod_eq_zero i.property
  simp [hn]

omit [DecidableEq K] in
private lemma vanish_degree (point : Fin L → K) (S : Finset (Fin L)) :
    (vanish point S).natDegree ≤ S.card := by
  unfold vanish
  calc
    _ ≤ ∑ j ∈ S, (1 - C (point j)⁻¹ * X).natDegree :=
      natDegree_prod_le S (fun j => 1 - C (point j)⁻¹ * X)
    _ ≤ ∑ _j ∈ S, 1 := by
      apply sum_le_sum
      intro j _
      apply (natDegree_sub_le (1 : K[X]) (C (point j)⁻¹ * X)).trans
      exact max_le (by simp) (by simpa using natDegree_C_mul_le (point j)⁻¹ (X : K[X]))
    _ = _ := by simp

private def bump (point : Fin L → K) (S : Finset (Fin L)) (x y : K) : K[X] :=
  C (y-x) * vanish point S

def shiftTapes (point : Fin L → K) (S : Finset (Fin L)) (x y : Bits n) :
    Equiv.Perm (Tapes K n t) :=
  Equiv.addRight (fun j => tailCoeffs t (bump point S (bitsAsField x j) (bitsAsField y j)))

theorem shares_shift (point : Fin L → K) (hn : ∀ i, point i ≠ 0)
    (S : Finset (Fin L)) (hs : S.card ≤ t) (x y : Bits n) (u : Tapes K n t)
    (i : S) (j : Fin n) :
    (curve (bitsAsField y j) (shiftTapes point S x y u j)).eval (point i) =
    (curve (bitsAsField x j) (u j)).eval (point i) := by
  let P := bump point S (bitsAsField (K := K) x j) (bitsAsField y j)
  have hdeg : P.natDegree ≤ t := (natDegree_C_mul_le ..).trans ((vanish_degree point S).trans hs)
  have hz : P.eval 0 = bitsAsField y j - bitsAsField x j := by simp [P,bump,vanish_zero]
  have h0 : bitsAsField y j = bitsAsField x j + P.eval 0 := by rw [hz]; abel
  change (curve _ (u j + tailCoeffs t P)).eval _ = _
  rw [h0,curve_add,curve_of_tail P hdeg,eval_add]
  simp [P,bump,vanish_at point hn S i]

def node (point : Fin L → K) (f : Bits n → Bool) (x : Bits n)
    (v : K[X]) (u : Tapes K n t) (i : Fin L) : (Fin n → K) × K :=
  let a := fun j => (curve (bitsAsField x j) (u j)).eval (point i)
  (a, v.eval (point i) - extension f a)

/-- Once the masked output polynomial is fixed, at most `t` observed complete
node inputs have identical laws at every pair of original inputs. The
additive output mask is included in every observed node input. -/
theorem node_marginals [Fintype K] (point : Fin L → K) (hn : ∀ i, point i ≠ 0)
    (f : Bits n → Bool) (v : K[X]) (x y : Bits n) (S : Finset (Fin L)) (hs : S.card ≤ t)
    (g : (S → (Fin n → K) × K) → ℝ) :
    (𝔼 u : Tapes K n t, g (fun i => node point f x v u i)) =
      𝔼 u : Tapes K n t, g (fun i => node point f y v u i) := by
  apply Fintype.expect_equiv (shiftTapes point S x y)
  intro u
  apply congrArg g
  funext i
  have he := funext (shares_shift point hn S hs x y u i)
  simp only [node,he]

/-- Reparameterize the output-mask tail on the actual independent coefficient tape. -/
def maskEquiv (f : Bits n → Bool) (x : Bits n) (u : Tapes K n t) :
    Equiv.Perm (Coeff K (n*t)) := Equiv.addLeft (tailCoeffs (n*t) (along f x u))

theorem masked_identity (f : Bits n → Bool) (x : Bits n) (u : Tapes K n t)
    (r : Coeff K (n*t)) :
    along f x u + curve 0 r = curve (if f x then 1 else 0) (maskEquiv f x u r) := by
  have h0 : (along f x u).eval 0 = (if f x then 1 else 0) := by
    rw [eval_along]; simpa using extension_bits (K := K) f x
  change _ = curve _ (tailCoeffs _ (along f x u) + r)
  conv_rhs => rw [← h0, ← add_zero ((along f x u).eval 0), curve_add,
    curve_of_tail _ (along_degree f x u)]

/-- In the new coordinates the output polynomial has independent uniform tail,
and the input curves have their original product law. -/
theorem masked_law [Fintype K] (f : Bits n → Bool) (x : Bits n)
    (test : Tapes K n t → K[X] → ℝ) :
    (𝔼 u : Tapes K n t, 𝔼 r : Coeff K (n*t), test u (along f x u + curve 0 r)) =
    𝔼 u : Tapes K n t, 𝔼 r : Coeff K (n*t), test u (curve (if f x then 1 else 0) r) := by
  apply expect_congr rfl
  intro u _
  apply Fintype.expect_equiv (maskEquiv f x u)
  intro r
  rw [masked_identity]

end
end PolynomialPrivate.CurveSharing

end

-- Source: PsmLean/PolynomialPrivate/CurveAmplification.lean
section
/-! # Statistical privacy of polynomial-curve amplification

The node transcript law is allowed to depend on both the field-valued shares
and the additive mask at that node. The simulator is indexed by the decoded
field symbol. Conditional on the masked output polynomial, every possible
share vector determines a compatible mask; this pairs each node channel with
the correct simulator throughout the signed expansion.
-/

namespace PolynomialPrivate.CurveSharing
open Finset Polynomial CurvePrivacy
open scoped BigOperators Polynomial
noncomputable section

variable {K Y : Type*} [Field K] [DecidableEq K] [Fintype K] [Fintype Y] {n t L : ℕ}

abbrev State (K : Type*) (n : ℕ) := (Fin n → K) × K

/-- Law of the complete transcript on the original independent input-polynomial
and output-mask tapes, with fresh independent channels at the nodes. -/
def realLaw (t : ℕ) (point : Fin L → K) (_f : Bits n → Bool)
    (p : Fin L → State K n → Y → ℝ) (x : Bits n) (out : Fin L → Y) : ℝ :=
  𝔼 u : Tapes K n t, 𝔼 r : Coeff K (n*t), ∏ i, p i
    ((fun j => (curve (bitsAsField x j) (u j)).eval (point i)),(curve 0 r).eval (point i)) (out i)

def lawOf {A B : Type*} [Fintype A] (F : A → B) (b : B) : ℝ := by
  classical exact 𝔼 a, if F a = b then 1 else 0

theorem law_test {A B : Type*} [Fintype A] [Fintype B] (F : A → B) (g : B → ℝ) :
    ∑ b, lawOf F b * g b = 𝔼 a, g (F a) := by
  classical
  simp only [lawOf,expect_mul]
  rw [← expect_sum_comm]
  apply expect_congr rfl
  intro a _
  simp [ite_mul]

private def inputs (point : Fin L → K) (x : Bits n) (u : Tapes K n t) (i : Fin L) :
    Fin n → K := fun j => (curve (bitsAsField x j) (u j)).eval (point i)

private def channel (point : Fin L → K) (f : Bits n → Bool) (v : K[X])
    (p : Fin L → State K n → Y → ℝ) (i : Fin L) (a : Fin n → K) :=
  p i (a,v.eval (point i) - extension f a)

private theorem input_agreement (point : Fin L → K) (hn : ∀ i, point i ≠ 0) (x y : Bits n) :
    AgreeThrough (lawOf (inputs (t := t) point x)) (lawOf (inputs (t := t) point y)) t := by
  intro S hs g
  rw [law_test,law_test]
  apply Fintype.expect_equiv (shiftTapes point S x y)
  intro u
  apply congrArg g
  funext i j
  exact (shares_shift point hn S hs x y u i j).symm

omit [Fintype Y] in
private theorem conditional_representation (point : Fin L → K) (f : Bits n → Bool)
    (p : Fin L → State K n → Y → ℝ) (x : Bits n) (out : Fin L → Y) :
    realLaw t point f p x out = 𝔼 r : Coeff K (n*t),
      joint (lawOf (inputs (t := t) point x))
        (channel point f (curve (if f x then 1 else 0) r) p) out := by
  let test (u : Tapes K n t) (v : K[X]) := ∏ i, p i (node point f x v u i) (out i)
  have he (u : Tapes K n t) (r : Coeff K (n*t)) :
      test u (along f x u + curve 0 r) = ∏ i, p i
        ((fun j => (curve (bitsAsField x j) (u j)).eval (point i)),(curve 0 r).eval (point i))
          (out i) := by simp [test,node,eval_along]
  rw [realLaw]
  simp_rw [← he]
  rw [masked_law,expect_comm]
  apply expect_congr rfl
  intro r _
  rw [joint,law_test]
  rfl

/-- Pointwise conditional channel simulation implies pairwise privacy
amplification for the actual curve experiment on every Boolean output fiber. -/
theorem transcript_tv (point : Fin L → K) (hn : ∀ i, point i ≠ 0) (f : Bits n → Bool)
    (p : Fin L → State K n → Y → ℝ) (q : Fin L → K → Y → ℝ) (δ : ℝ)
    (hq : ∀ i v, ∑ out, |q i v out| = 1)
    (hchannel : ∀ i a r, ∑ out, |p i (a,r) out - q i (extension f a + r) out| ≤ δ)
    (x y : Bits n) (hxy : f x = f y) :
    (∑ out, |realLaw t point f p x out - realLaw t point f p y out|)/2 ≤
      ∑ S : Finset (Fin L) with t < S.card, δ ^ S.card := by
  classical
  let cond (z : Bits n) (r : Coeff K (n*t)) : (Fin L → Y) → ℝ :=
    joint (lawOf (inputs (t := t) point z)) (channel point f (curve (if f x then 1 else 0) r) p)
  have hnμ (z : Bits n) : ∀ a, 0 ≤ lawOf (inputs (t := t) point z) a := by
    intro a; apply expect_nonneg; intro u _; split <;> norm_num
  have hmμ (z : Bits n) : ∑ a, lawOf (inputs (t := t) point z) a = 1 := by
    simpa using law_test (inputs (t := t) point z) (fun _ => (1:ℝ))
  have bound (r : Coeff K (n*t)) :
      (∑ out, |cond x r out - cond y r out|)/2 ≤
        ∑ S : Finset (Fin L) with t < S.card, δ^S.card := by
    let v := curve (if f x then (1:K) else 0) r
    exact joint_tv_le_tail _ _ _ (fun i => q i (v.eval (point i))) t δ
      (input_agreement point hn x y) (hnμ x) (hmμ x) (hnμ y) (hmμ y)
      (fun i => hq i _) (fun i a => by
        simpa [channel,v] using hchannel i a (v.eval (point i)-extension f a))
  have hx := conditional_representation (t := t) point f p x
  have hy := conditional_representation (t := t) point f p y
  simp_rw [← hxy] at hy
  simp only [hx,hy,← expect_sub_distrib]
  change (∑ out, |(𝔼 r, (cond x r out - cond y r out))|)/2 ≤ _
  calc
    _ ≤ (∑ out, (𝔼 r, |cond x r out - cond y r out|))/2 := by
      gcongr with out
      exact abs_expect_le .. 
    _ = 𝔼 r, ((∑ out, |cond x r out-cond y r out|)/2) := by rw [← expect_div,expect_sum_comm]
    _ ≤ _ := (expect_le_expect (s := univ) fun r _ => bound r).trans_eq (Fintype.expect_const _)

/-- Choosing the low-order privacy parameter linear in the original input
length keeps a quadratic (up to logarithms) number of calls. With this choice
the elementary bound below suffices without estimating individual binomial
coefficients. -/
theorem subset_tail (L t : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (hsmall : 4*(L:ℝ)*δ ≤ 1) :
    (∑ S : Finset (Fin L) with t < S.card, δ ^ S.card) ≤ 2 * ((2:ℝ)⁻¹) ^ (t+1) := by
  classical
  let w := (2:ℝ)⁻¹ ^ (t+1)
  have hsum : (∑ S : Finset (Fin L), (2*δ)^S.card) = (1+2*δ)^L := by
    have e := Fintype.prod_add (fun _ : Fin L => 2*δ) (fun _ => (1:ℝ))
    simpa [add_comm] using e.symm
  have hx : (1+2*δ)^L ≤ 2 := by
    calc
      _ ≤ (Real.exp (2*δ))^L := pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp (2*δ)]) _
      _ = Real.exp ((L:ℝ)*(2*δ)) := (Real.exp_nat_mul ..).symm
      _ ≤ Real.exp (1/2) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 2 := by
        have h := Real.add_one_le_exp (-(1/2:ℝ))
        rw [Real.exp_neg] at h
        have ht := mul_le_mul_of_nonneg_right h (Real.exp_pos (1/2)).le
        rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at ht
        linarith
  have term (S : Finset (Fin L)) (hs : t < S.card) : δ ^ S.card ≤ w * (2*δ)^S.card := by
    have h := pow_le_pow_of_le_one (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num) hs
    calc
      _ = (2:ℝ)⁻¹ ^ S.card * (2*δ)^S.card := by rw [←mul_pow]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
  calc
    _ ≤ ∑ S : Finset (Fin L) with t < S.card, w*(2*δ)^S.card :=
      sum_le_sum fun _ h => term _ (mem_filter.mp h).2
    _ ≤ ∑ S : Finset (Fin L), w*(2*δ)^S.card := sum_le_sum_of_subset_of_nonneg
      (filter_subset ..) (fun _ _ _ => by dsimp [w]; positivity)
    _ ≤ _ := by rw [← mul_sum,hsum,mul_comm]; gcongr


end
end PolynomialPrivate.CurveSharing

end

-- Source: PsmLean/PolynomialPrivate/CurveDecoding.lean
section
/-! # Error correction for the curve amplifier

The referee searches for a low-degree polynomial whose evaluation word lies
within the prescribed radius. An exponential-moment argument on independent
node tapes bounds the chance of more errors than this radius allows.
-/
namespace PolynomialPrivate.CurveSharing
open Finset Polynomial Codebook
open scoped BigOperators Polynomial
noncomputable section

variable {K : Type*} [Field K] [DecidableEq K] {L : ℕ}

def disagreements (point : Fin L → K) (recv : Fin L → K) (P : K[X]) : Finset (Fin L) :=
  univ.filter fun i => P.eval (point i) ≠ recv i

private theorem unique_near (point : Fin L → K) (hi : Function.Injective point)
    (recv : Fin L → K) (P Q : K[X]) (d : ℕ) (hL : 2*d < L)
    (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d)
    (ep : 4*(disagreements point recv P).card < L)
    (eq : 4*(disagreements point recv Q).card < L) : P = Q := by
  let bad := disagreements point recv P ∪ disagreements point recv Q
  let good := univ \ bad
  have hsum := card_sdiff_add_card_eq_card (subset_univ bad)
  have hbad : bad.card ≤ (disagreements point recv P).card + (disagreements point recv Q).card :=
    card_union_le _ _
  have hgood : d < good.card := by
    change good.card + bad.card = _ at hsum
    simp only [card_univ,Fintype.card_fin] at hsum
    omega
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq good hi.injOn
    ((degree_le_of_natDegree_le hp).trans_lt (by exact_mod_cast hgood))
    ((degree_le_of_natDegree_le hq).trans_lt (by exact_mod_cast hgood))
  intro i hg
  have hg' := (mem_sdiff.mp hg).2
  simp [bad,disagreements] at hg'
  exact hg'.1.trans hg'.2.symm

/-- Value at zero of the unique sufficiently nearby degree-bounded codeword,
with a fixed default outside all decoding balls. -/
def recover (point : Fin L → K) (d : ℕ) (recv : Fin L → K) : K := by
  classical exact if h : ∃ P : K[X], P.natDegree ≤ d ∧ 4*(disagreements point recv P).card < L
    then h.choose.eval 0 else 0

theorem recover_correct (point : Fin L → K) (hi : Function.Injective point)
    (d : ℕ) (hL : 2*d < L) (recv : Fin L → K) (P : K[X]) (hp : P.natDegree ≤ d)
    (herr : 4*(disagreements point recv P).card < L) :
    recover point d recv = P.eval 0 := by
  classical
  let h : ∃ Q : K[X], Q.natDegree ≤ d ∧ 4*(disagreements point recv Q).card < L := ⟨P,hp,herr⟩
  rw [recover,dif_pos h]
  exact congrArg (eval 0) (unique_near point hi recv _ P d hL h.choose_spec.1 hp h.choose_spec.2 herr)

/-- With error at most 1/256 at each independent symbol, the probability
that at least one fourth of all symbols err is at most 2 to the minus L. -/
theorem too_many_errors {R : Type*} [Fintype R] [Nonempty R]
    (err : Fin L → R → Bool)
    (herr : ∀ i, (𝔼 r, if err i r then (1:ℝ) else 0) ≤ 1/256) :
    (𝔼 u : Fin L → R, if L ≤ 4*(univ.filter fun i => err i (u i)).card then (1:ℝ) else 0)
      ≤ (2:ℝ)⁻¹ ^ L := by
  let mg (i : Fin L) (r : R) := if err i r then (256:ℝ) else 1
  have mean (i) : (𝔼 r, mg i r) ≤ 2 := by
    have e (r) : mg i r = 1 + 255*(if err i r then (1:ℝ) else 0) := by
      cases h : err i r <;> norm_num [mg,h]
    simp_rw [e, expect_add_distrib, ← mul_expect, Fintype.expect_const]
    linarith [herr i]
  have test (u : Fin L → R) :
      (if L ≤ 4*(univ.filter fun i => err i (u i)).card then (1:ℝ) else 0) * 4^L ≤
        ∏ i, mg i (u i) := by
    split_ifs with h
    · rw [one_mul]
      simp only [mg,prod_ite,prod_const_one,mul_one,prod_const]
      rw [show (4:ℝ) = 2^2 by norm_num, show (256:ℝ) = 2^8 by norm_num]
      rw [←pow_mul,←pow_mul]
      apply pow_le_pow_right₀ (by norm_num)
      omega
    · simp only [zero_mul]
      exact prod_nonneg fun i _ => by dsimp [mg]; split <;> norm_num
  have hm := expect_le_expect (s := univ) fun u _ => test u
  rw [← expect_mul,product_average] at hm
  have hb : (∏ i, 𝔼 r, mg i r) ≤ (2:ℝ)^L := by
    calc
      _ ≤ ∏ _i : Fin L, (2:ℝ) := prod_le_prod (fun i _ => expect_nonneg fun r _ => by dsimp [mg]; split <;> norm_num)
        (fun i _ => mean i)
      _ = _ := by simp
  have h4 : (2:ℝ)⁻¹ ^ L = (2:ℝ)^L / 4^L := by rw [←div_pow]; congr 1; norm_num
  rw [h4,le_div_iff₀ (by positivity)]
  exact hm.trans hb

end
end PolynomialPrivate.CurveSharing

end

-- Source: PsmLean/PolynomialPrivate/CurveProtocol.lean
section
/-! # The physical bitwise polynomial-curve compiler

The first logical field element is the mask. Its digits are assigned to one
designated sender. Each subsequent field element uses only the bit of the
party owning the corresponding input curve. All statements concern a local
PSM on the original n bits.
-/
namespace PolynomialPrivate.CurveProtocol
open CurveSharing PrefixPSM LocalCopies Finset
open scoped BigOperators
noncomputable section

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] {b n t L r p s : ℕ}

def curveBits (b n t : ℕ) := (n*t)*b + (n*t)*b

def coefficientTape (digit : K ≃ Bits b) :
    Bits (curveBits b n t) ≃ Tapes K n t × Coeff K (n*t) :=
  Fintype.equivOfCardEq (by
    have hK : Fintype.card K = 2^b := by simpa [Bits] using Fintype.card_congr digit
    have hbits (m : ℕ) : Fintype.card (Bits m) = 2^m := by simp [Bits]
    rw [hbits, Fintype.card_prod]
    simp only [Tapes, Coeff, Fintype.card_fun, Fintype.card_fin, hK, ← pow_mul, ← pow_add]
    congr 1
    unfold curveBits
    ring)

def nodeWord (digit : K ≃ Bits b) (a : (Fin n → K) × K) : Bits ((n+1)*b) :=
  (blocks (n+1) b).symm (Fin.cases (digit a.2) (fun j => digit (a.1 j)))

def nodeState (point : Fin L → K) (x : Bits n) (u : Tapes K n t × Coeff K (n*t))
    (i : Fin L) : (Fin n → K) × K :=
  (fun j => (curve (bitsAsField x j) (u.1 j)).eval (point i), (curve 0 u.2).eval (point i))

def preprocess (digit : K ≃ Bits b) (party : Fin n) (point : Fin L → K) (i : Fin L) :
    Layout n (curveBits b n t) ((n+1)*b) where
  owner k := Fin.cases party id (finProdFinEquiv.symm k).1
  label v k x :=
    let j := finProdFinEquiv.symm k
    let u := coefficientTape digit v
    Fin.cases (digit ((curve 0 u.2).eval (point i)))
      (fun l => digit ((curve (if x then 1 else 0) (u.1 l)).eval (point i))) j.1 j.2

theorem preprocess_run (digit : K ≃ Bits b) (party : Fin n) (point : Fin L → K)
    (i : Fin L) (x : Bits n) (v : Bits (curveBits b n t)) :
    (preprocess digit party point i).run x v = nodeWord digit (nodeState point x (coefficientTape digit v) i) := by
  apply (blocks (n+1) b).injective
  rw [nodeWord,Equiv.apply_symm_apply]
  funext j k
  refine Fin.cases ?_ (fun l => ?_) j <;>
    simp only [blocks,Equiv.coe_fn_mk,Layout.run,preprocess,Equiv.symm_apply_apply,
      Fin.cases_zero,Fin.cases_succ,Function.id_def,nodeState,bitsAsField]

/-- Node output predicate on arbitrary binary logical inputs. -/
def target (digit : K ≃ Bits b) (f : Bits n → Bool) (k : Fin b)
    (v : Bits ((n+1)*b)) : Bool :=
  let a := blocks (n+1) b v
  digit (extension f (fun j => digit.symm (a j.succ)) + digit.symm (a 0)) k

theorem target_word (digit : K ≃ Bits b) (f : Bits n → Bool) (a : (Fin n → K) × K) :
    (fun k => target digit f k (nodeWord digit a)) = digit (extension f a.1 + a.2) := by
  simp [target,nodeWord]

def lastDecode (digit : K ≃ Bits b) (point : Fin L → K) (d : ℕ) (v : Bits (L*b)) : Bool :=
  decide (CurveSharing.recover point d (fun i => digit.symm (blocks L b v i)) = 1)

variable (digit : K ≃ Bits b) (party : Fin n) (point : Fin L → K)
    (weak : Fin b → Split ((n+1)*b) r p s)

def circuit : Split n (curveBits b n t + (L*b)*r) ((L*b)*p) ((L*b)*s) :=
  compile
    (fun j : Fin (L*b) => preprocess digit party point (finProdFinEquiv.symm j).1)
    (fun j : Fin (L*b) => weak (finProdFinEquiv.symm j).2)
    (lastDecode digit point (n*t))

theorem uniform_circuit (D : ℕ)
    (h : ∀ k x z, Nat.card (PrefixRepair.Slice (weak k).front.run x z) = D)
    (x : Bits n) (z : Bits ((L*b)*p)) :
    Nat.card (PrefixRepair.Slice (circuit (t := t) digit party point weak).front.run x z) =
      2^(curveBits b n t) * D^(L*b) := uniform_front _ _ _ _ (fun j => h _) x z

def nodeMass (a : (Fin n → K) × K) (y : Fin b → Bits p × Bits s) : ℝ :=
  ∏ k, mass (joint (weak k) (nodeWord digit a)) (y k)

def unpackCurve (z : Bits ((L*b)*p) × Bits ((L*b)*s)) (i : Fin L) (k : Fin b) :=
  unpack z (finProdFinEquiv (i,k))

def outputMap : (Fin (L*b) → Bits p × Bits s) ≃ (Fin L → Fin b → Bits p × Bits s) where
  toFun z i k := z (finProdFinEquiv (i,k))
  invFun y j := y (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  left_inv z := by funext j; exact congrArg z (finProdFinEquiv.apply_symm_apply j)
  right_inv y := by funext i k; simp only [Equiv.symm_apply_apply]

def packCurveEquiv : Bits ((L*b)*p) × Bits ((L*b)*s) ≃ (Fin L → Fin b → Bits p × Bits s) :=
  unpack.trans outputMap

theorem mass_circuit (f : Bits n → Bool) (x : Bits n) (y : Fin L → Fin b → Bits p × Bits s) :
    mass (fun seed => unpackCurve (joint (circuit (t := t) digit party point weak) x seed)) y =
      CurveSharing.realLaw t point f (fun _ => nodeMass digit weak) x y := by
  let pre := fun j : Fin (L*b) => preprocess (t := t) digit party point (finProdFinEquiv.symm j).1
  let calls := fun j : Fin (L*b) => weak (finProdFinEquiv.symm j).2
  let dec := lastDecode digit point (n*t)
  have he (z : Fin (L*b) → Bits p × Bits s) : outputMap z = y ↔ z = outputMap.symm y :=
    (Equiv.eq_symm_apply outputMap).symm
  have start : mass (fun seed => unpackCurve (joint (circuit (t := t) digit party point weak) x seed)) y =
      mass (fun seed => unpack (joint (compile pre calls dec) x seed)) (outputMap.symm y) := by
    unfold mass
    apply expect_congr rfl
    intro seed _
    change (if outputMap (unpack (joint (compile pre calls dec) x seed)) = y then _ else _) = _
    simp only [he]
  rw [start,joint_mass]
  unfold CurveSharing.realLaw
  calc
    _ = 𝔼 v : Tapes K n t × Coeff K (n*t),
        ∏ i, nodeMass digit weak (nodeState point x v i) (y i) := by
      apply Fintype.expect_equiv (coefficientTape digit)
      intro v
      unfold nodeMass
      rw [← Fintype.prod_prod_type']
      apply Fintype.prod_equiv finProdFinEquiv.symm
      intro j
      simp only [pre,calls,preprocess_run,outputMap,Equiv.coe_fn_symm_mk]
    _ = _ := by rw [← univ_product_univ, expect_product]; rfl

end
end PolynomialPrivate.CurveProtocol

end

-- Source: PsmLean/PolynomialPrivate/CurveExperiments.lean
section
/-! # Correctness and privacy of the fair-tape curve experiment -/

namespace PolynomialPrivate.CurveSharing
open Finset Polynomial
open scoped BigOperators Polynomial
noncomputable section

variable {K Y Ω : Type*} [Field K] [DecidableEq K] [Fintype K] [Fintype Ω] [Nonempty Ω]
variable {n t L : ℕ}

def rawState (point : Fin L → K) (x : Bits n) (u : Tapes K n t) (r : Coeff K (n*t))
    (i : Fin L) : State K n :=
  ((fun j => (curve (bitsAsField x j) (u j)).eval (point i)),(curve 0 r).eval (point i))

def observe (point : Fin L → K) (run : Fin L → State K n → Ω → Y) (x : Bits n)
    (u : Tapes K n t) (r : Coeff K (n*t)) (s : Fin L → Ω) (i : Fin L) :=
  run i (rawState point x u r i) (s i)

omit [Fintype K] in
private theorem nodeWord (point : Fin L → K) (f : Bits n → Bool) (x : Bits n)
    (u : Tapes K n t) (r : Coeff K (n*t)) (i : Fin L) :
    extension f (rawState point x u r i).1 + (rawState point x u r i).2 =
      (along f x u + curve 0 r).eval (point i) := by
  simp [rawState,eval_along]

/-- An actual noisy decoder on the complete vector of observed node transcripts. -/
def output (point : Fin L → K) (d : ℕ) (val : Fin L → Y → K) (out : Fin L → Y) : Bool :=
  decide (recover point d (fun i => val i (out i)) = 1)

omit [Fintype K] in
/-- Correctness holds even conditional on every input-sharing and additive-mask
coefficient. Only the node tapes are averaged in this bound. -/
theorem observe_correct (point : Fin L → K) (hi : Function.Injective point)
    (hL : 2*(n*t) < L) (f : Bits n → Bool) (run : Fin L → State K n → Ω → Y)
    (val : Fin L → Y → K)
    (he : ∀ i a, (𝔼 r, if val i (run i a r) ≠ extension f a.1 + a.2 then (1:ℝ) else 0) ≤ 1/256)
    (x : Bits n) (u : Tapes K n t) (r : Coeff K (n*t)) :
    (𝔼 s, if output point (n*t) val (observe point run x u r s) ≠ f x then (1:ℝ) else 0)
      ≤ (2:ℝ)⁻¹ ^ L := by
  classical
  let P := along f x u + curve 0 r
  let A := rawState point x u r
  let err (i : Fin L) (s : Ω) := decide (val i (run i (A i) s) ≠ P.eval (point i))
  have hdeg : P.natDegree ≤ n*t := (natDegree_add_le ..).trans
    (max_le (along_degree f x u) (degree_curve _ _))
  have hz : P.eval 0 = (if f x then 1 else 0) := by
    simp only [P,eval_add,eval_along,eval_zero_curve,add_zero]
    exact extension_bits f x
  have h := too_many_errors err (fun i => by
    have hn := he i (A i)
    rw [show extension f (A i).1 + (A i).2 = P.eval (point i) from nodeWord point f x u r i] at hn
    simpa only [err,decide_eq_true_eq] using hn)
  apply le_trans (expect_le_expect (s := univ) fun s _ => ?_) h
  let recv (i : Fin L) := val i (observe point run x u r s i)
  have es : (univ.filter fun i => err i (s i)) = disagreements point recv P := by
    ext i
    unfold disagreements
    rw [mem_filter, mem_filter]
    simp [err,recv,observe,A,ne_comm]
  by_cases hc : 4*(disagreements point recv P).card < L
  · have hrec := (recover_correct point hi _ hL recv P hdeg hc).trans hz
    have out : output point (n*t) val (observe point run x u r s) = f x := by
      unfold output
      change decide (recover point (n*t) recv = 1) = _
      rw [hrec]
      cases f x <;> simp
    simp [out,es,not_le_of_gt hc]
  · by_cases h : output point (n*t) val (observe point run x u r s) = f x <;>
      simp [es,le_of_not_gt hc,h]

variable [Fintype Y]

omit [Nonempty Ω] [Fintype Y] in
theorem product_sample (run : Fin L → Ω → Y) (out : Fin L → Y) :
    lawOf (fun s : Fin L → Ω => fun i => run i (s i)) out =
      ∏ i, lawOf (run i) (out i) := by
  classical
  unfold lawOf
  rw [← Codebook.product_average (fun i r => if run i r = out i then (1:ℝ) else 0)]
  apply expect_congr rfl
  intro s _
  by_cases h : (fun i => run i (s i)) = out
  · simp [fun i => congrFun h i]
  · obtain ⟨i,hi⟩ : ∃ i, run i (s i) ≠ out i := by simpa [funext_iff] using h
    rw [if_neg h, eq_comm]
    exact prod_eq_zero (mem_univ i) (if_neg hi)

/-- The product of node masses used in the privacy proof is the actual law
of the local observations on independent node seeds, for every joint test. -/
theorem observe_law (point : Fin L → K) (f : Bits n → Bool)
    (run : Fin L → State K n → Ω → Y) (x : Bits n) (g : (Fin L → Y) → ℝ) :
    (𝔼 u : Tapes K n t, 𝔼 r : Coeff K (n*t), 𝔼 s : Fin L → Ω, g (observe point run x u r s)) =
      ∑ out, realLaw t point f (fun i a => lawOf (run i a)) x out * g out := by
  classical
  simp only [realLaw,expect_mul]
  rw [← expect_sum_comm]
  apply expect_congr rfl
  intro u _
  rw [← expect_sum_comm]
  apply expect_congr rfl
  intro r _
  rw [← law_test (observe point run x u r) g]
  apply sum_congr rfl
  intro out _
  exact congrArg (· * g out) (product_sample (fun i => run i (rawState point x u r i)) out)

theorem event_test {A : Type*} [Fintype A] (P Q : A → ℝ)
    (g : A → ℝ) (hg : ∀ a, g a ∈ Set.Icc (0:ℝ) 1) :
    (∑ a, P a * g a) - ∑ a, Q a * g a ≤ ∑ a, |P a - Q a| := by
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro a _
  rw [←sub_mul]
  calc
    _ ≤ |P a-Q a| * g a := mul_le_mul_of_nonneg_right (le_abs_self _) (hg a).1
    _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) (hg a).2

/-- Event-level indistinguishability on the explicit coefficient tapes and the
independent node tapes, at accuracy exponential in `t`. -/
theorem observe_private (point : Fin L → K) (hn : ∀ i, point i ≠ 0) (f : Bits n → Bool)
    (run : Fin L → State K n → Ω → Y) (q : Fin L → K → Y → ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hsmall : 4*(L:ℝ)*δ ≤ 1) (hq : ∀ i v, ∑ out, |q i v out| = 1)
    (hchan : ∀ i a, ∑ out, |lawOf (run i a) out - q i (extension f a.1 + a.2) out| ≤ δ)
    (x y : Bits n) (hf : f x = f y) (g : (Fin L → Y) → ℝ) (hg : ∀ a, g a ∈ Set.Icc 0 1) :
    (𝔼 u : Tapes K n t, 𝔼 r : Coeff K (n*t), 𝔼 s : Fin L → Ω, g (observe point run x u r s)) ≤
    (𝔼 u : Tapes K n t, 𝔼 r : Coeff K (n*t), 𝔼 s : Fin L → Ω, g (observe point run y u r s))
      + 4*((2:ℝ)⁻¹)^(t+1) := by
  let p := fun i a => lawOf (run i a)
  have h := (transcript_tv (t := t) point hn f p q δ hq (fun i a r => hchan i (a,r))
    x y hf).trans (subset_tail L t δ hδ hsmall)
  rw [observe_law point f,observe_law point f]
  linarith only [h,event_test (realLaw t point f p x) (realLaw t point f p y) g hg]

/-- Transfer a bound on the total absolute difference of point masses to the
integer event counts on the original finite fair tape. The visible transcript
can be packed by any equivalence. -/
theorem eventCount_of_l1 {A T V : Type*} [Fintype A] [Nonempty A] [Fintype V]
    (v w : A → T) (pack : T ≃ V) (k : ℕ)
    (h : ∑ z, |lawOf (pack ∘ v) z - lawOf (pack ∘ w) z| ≤ (2:ℝ)⁻¹ ^ k)
    (B : Finset T) :
    Repair.eventCount v B ≤ Repair.eventCount w B + Fintype.card A / 2^k := by
  classical
  let g (z : V) : ℝ := if pack.symm z ∈ B then 1 else 0
  have hg (z) : g z ∈ Set.Icc 0 1 := by dsimp [g]; split <;> norm_num
  have hh := (event_test (lawOf (pack ∘ v)) (lawOf (pack ∘ w)) g hg).trans h
  rw [law_test,law_test] at hh
  have ct (s : A → T) : (𝔼 a, g (pack (s a))) = (Repair.eventCount s B : ℝ) / Fintype.card A := by
    rw [Fintype.expect_eq_sum_div_card]
    congr 1
    rw [Repair.eventCount,card_filter,Nat.cast_sum]
    apply sum_congr rfl
    intro a _
    by_cases h : s a ∈ B <;> simp [g,h]
  change (𝔼 a, g (pack (v a))) - (𝔼 a, g (pack (w a))) ≤ _ at hh
  rw [ct,ct,← sub_div,inv_pow,← one_div,div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos)
    (by positivity)] at hh
  by_cases hl : Repair.eventCount w B ≤ Repair.eventCount v B
  · have hb : (Repair.eventCount v B - Repair.eventCount w B)*2^k ≤ Fintype.card A := by
      exact_mod_cast (by simpa [Nat.cast_sub hl] using hh :
        ((Repair.eventCount v B - Repair.eventCount w B : ℕ):ℝ)*2^k ≤ Fintype.card A)
    have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr hb
    omega
  · exact (Nat.le_of_not_ge hl).trans (Nat.le_add_right _ _)


end
end PolynomialPrivate.CurveSharing

end

-- Source: PsmLean/PolynomialPrivate/IndependentBits.lean
section
/-! # Turning bit-channel guarantees into a field-symbol guarantee -/
namespace PolynomialPrivate.CurveProtocol
open Finset LocalCopies PrefixPSM
open scoped BigOperators
noncomputable section
variable {T R : Type*} [Fintype T] [Fintype R]

/-- Independent sampling incurs the sum of the bitwise ℓ¹ discrepancies. -/
theorem product_distance {b : ℕ} (P Q : Fin b → T → ℝ)
    (p0 : ∀ i t, 0 ≤ P i t) (q0 : ∀ i t, 0 ≤ Q i t)
    (p1 : ∀ i, ∑ z, P i z = 1) (q1 : ∀ i, ∑ z, Q i z = 1) :
    (∑ y : Fin b → T, |(∏ i, P i (y i)) - ∏ i, Q i (y i)|) ≤
      ∑ i, ∑ z, |P i z - Q i z| := by
  classical
  induction b with
  | zero => simp
  | succ b ih =>
    let A (v : Fin b → T) := ∏ i, P i.succ (v i)
    let B (v : Fin b → T) := ∏ i, Q i.succ (v i)
    have hb : ∀ v, 0 ≤ B v := fun v => prod_nonneg (fun i _ => q0 _ _)
    have norm : ∑ v, B v = 1 := by
      simp [B,← Fintype.prod_sum,q1]
    have prev : (∑ v, |A v - B v|) ≤ ∑ i : Fin b, ∑ z, |P i.succ z - Q i.succ z| :=
      ih (fun i => P i.succ) (fun i => Q i.succ) (fun i => p0 _) (fun i => q0 _)
        (fun i => p1 _) (fun i => q1 _)
    have diff (a) (v : Fin b → T) : |P 0 a * A v - Q 0 a * B v| ≤
        P 0 a * |A v - B v| + |P 0 a - Q 0 a| * B v := by
      rw [show P 0 a * A v - Q 0 a * B v = P 0 a * (A v - B v) + (P 0 a - Q 0 a)*B v by ring]
      simpa only [abs_mul,abs_of_nonneg (p0 _ _),abs_of_nonneg (hb v)] using
        abs_add_le (P 0 a * (A v - B v)) ((P 0 a - Q 0 a)* B v)
    calc
      _ = ∑ a : T, ∑ v : Fin b → T, |P 0 a * A v - Q 0 a * B v| := by
        rw [← Fintype.sum_prod_type' (fun a v => |P 0 a * A v - Q 0 a * B v|)]
        apply Fintype.sum_equiv (Fin.consEquiv (fun _ => T)).symm
        intro v
        simp only [Fin.prod_univ_succ,A,B,Fin.consEquiv,Equiv.coe_fn_symm_mk,Fin.tail]
      _ ≤ ∑ a : T, ∑ v : Fin b → T,
          (P 0 a * |A v - B v| + |P 0 a - Q 0 a| * B v) :=
        sum_le_sum (fun a _ => sum_le_sum (fun v _ => diff a v))
      _ = (∑ v, |A v - B v|) + ∑ z, |P 0 z - Q 0 z| := by
        simp only [sum_add_distrib,← mul_sum,norm,mul_one,← sum_mul,p1,one_mul]
      _ ≤ _ := by rw [Fin.sum_univ_succ,add_comm]; linarith

theorem mass_nonneg {A B : Type*} [Fintype A] [DecidableEq B] (v : A → B) (z : B) :
    0 ≤ mass v z := expect_nonneg (fun _ _ => by split <;> norm_num)

theorem mass_total {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [DecidableEq B]
    (v : A → B) : ∑ z, mass v z = 1 := by
  classical
  simp [mass,← expect_sum_comm]

/-- Uniform independent call tapes turned into a single bit-word channel. -/
def runNode {K : Type*} {b n r p s : ℕ} (digit : K ≃ Bits b)
    (weak : Fin b → Split ((n+1)*b) r p s) (a : (Fin n → K) × K)
    (v : Fin b → Bits r) (k : Fin b) := joint (weak k) (nodeWord digit a) (v k)

def readNode {K : Type*} {b n r p s : ℕ} (digit : K ≃ Bits b)
    (weak : Fin b → Split ((n+1)*b) r p s) (v : Fin b → Bits p × Bits s) : K :=
  digit.symm (fun i => (weak i).decode (v i))

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] {b n r p s : ℕ}
    (digit : K ≃ Bits b) (weak : Fin b → Split ((n+1)*b) r p s)
    (f : Bits n → Bool)

theorem symbol_simulation (q : Fin b → Bool → Bits p × Bits s → ℝ) (ε : ℝ)
    (hq0 : ∀ i v z, 0 ≤ q i v z) (hq1 : ∀ i v, ∑ z, q i v z = 1)
    (hbit : ∀ i x, (∑ z, |mass (joint (weak i) x) z - q i (target digit f i x) z|) ≤ ε)
    (a : (Fin n → K) × K) :
    (∑ z : Fin b → Bits p × Bits s, |nodeMass digit weak a z -
      ∏ i, q i (digit (CurveSharing.extension f a.1 + a.2) i) (z i)|) ≤ b*ε := by
  have h := product_distance (fun i => mass (joint (weak i) (nodeWord digit a)))
    (fun i => q i (digit (CurveSharing.extension f a.1 + a.2) i))
    (fun _ => mass_nonneg _) (fun i => hq0 _ _) (fun _ => mass_total _) (fun i => hq1 _ _)
  refine h.trans ?_
  calc
    _ ≤ ∑ _i : Fin b, ε := sum_le_sum fun i _ => by
      simpa only [← congrFun (target_word digit f a) i] using hbit i (nodeWord digit a)
    _ = _ := by simp

theorem mean_coordinate {b : ℕ} [Nonempty R] (i : Fin b) (g : R → ℝ) :
    (𝔼 v : Fin b → R, g (v i)) = 𝔼 r, g r := by
  classical
  let G (j : Fin b) (u : R) := if j = i then g u else 1
  have h (q : Fin b → R) : ∏ j, G j (q j) = g (q i) := by simp [G]
  calc
    _ = 𝔼 q : Fin b → R, ∏ j, G j (q j) := by simp_rw [h]
    _ = ∏ j, 𝔼 v, G j v := Codebook.product_average G
    _ = _ := by
      have hj (j) : (𝔼 v, G j v) = if j = i then (𝔼 v, g v) else 1 := by
        by_cases he : j = i <;> simp [G,he]
      simp [hj]

theorem symbol_error (ε : ℝ)
    (hbit : ∀ i x,
      (𝔼 q, if (weak i).decode (joint (weak i) x q) ≠ target digit f i x then (1:ℝ) else 0) ≤ ε)
    (a : (Fin n → K) × K) :
    (𝔼 v, if readNode digit weak (runNode digit weak a v) ≠ CurveSharing.extension f a.1 + a.2
      then (1:ℝ) else 0) ≤ b*ε := by
  classical
  let val := CurveSharing.extension f a.1 + a.2
  let err (i : Fin b) (r : Bits r) : ℝ := if
    (weak i).decode (joint (weak i) (nodeWord digit a) r) ≠ digit val i then 1 else 0
  have h (v) : (if readNode digit weak (runNode digit weak a v) ≠ val then (1:ℝ) else 0) ≤
      ∑ i, err i (v i) := by
    have nn (i) : 0 ≤ err i (v i) := by dsimp [err]; split <;> norm_num
    split_ifs with hm
    · obtain ⟨i,hi⟩ : ∃ i, (weak i).decode (joint (weak i) (nodeWord digit a) (v i)) ≠ digit val i := by
        by_contra! h
        exact hm (by simp [readNode,runNode,funext h])
      exact (show err i (v i) = 1 from if_pos hi) ▸ single_le_sum (fun i _ => nn i) (mem_univ i)
    · exact sum_nonneg fun _ _ => nn _
  apply (expect_le_expect (s := univ) fun v _ => h v).trans
  rw [expect_sum_comm]
  calc
    _ ≤ ∑ _i : Fin b, ε := sum_le_sum fun i _ => by
      rw [mean_coordinate i]
      simpa only [err,val,← congrFun (target_word digit f a) i] using hbit i (nodeWord digit a)
    _ = _ := by simp

end
end PolynomialPrivate.CurveProtocol

end

-- Source: PsmLean/PolynomialPrivate/RepairMain.lean
section
/-! # The uniform polynomial implication from the one-sided construction

The fifth-power bounds encode exponent 67/5 without rounding at either
invocation. All costs and constants are shared over functions of a given size.
The final implication has the one-sided protocol family as an explicit premise.
-/
namespace PolynomialPrivate.RepairMain
open Composition RepairProtocol Repair
open Finset
open scoped BigOperators
noncomputable section

def OneSidedRate : Prop :=
  ∃ A : ℕ, ∀ n h : ℕ, 0 < h → ∀ f : Bits n → Bool, ∃ P : Encoding n,
    Nonempty (OneSided P f false ((2 : ℝ) ^ h)⁻¹) ∧
    P.width ^ 5 ≤ A * (n + h + 2) ^ 67 ∧ P.coins ^ 5 ≤ A * (n + h + 2) ^ 67

def accuracy (n : ℕ) := 10 * (n + 1) + 2

private def negate {n : ℕ} (P : Encoding n) : Encoding n := { P with
  decode := fun t => !(P.decode t) }

private def complement {n : ℕ} {P : Encoding n} {f : Bits n → Bool} {ε : ℝ}
    (p : OneSided P (fun x => !(f x)) false ε) : OneSided (negate P) f true ε := by
  refine ⟨p.simCoins, p.sim, fun x => ?_, fun x hx => p.privateLaw x (by simp [hx])⟩
  have he (a b : Bool) : err (!a) b = err a (!b) := by cases a <;> cases b <;> rfl
  exact (show (𝔼 r, err (!(P.decode (P.encode x r))) (f x)) ≤ ε by
    simp only [he]; exact p.correct x)

theorem mean_count {r c : ℕ} (v : Bits r → Bits c) (A : Finset (Bits c)) :
    (𝔼 s, if v s ∈ A then (1 : ℝ) else 0) = (eventCount v A : ℝ) / 2 ^ r := by
  classical rw [Fintype.expect_eq_sum_div_card]; simp [eventCount, Bits]

theorem repair_budget (M D K E d : ℕ) (hm : 1 ≤ M) (hD : 0 < D)
    (hK : 8 * M ^ 3 ≤ K) (hE : E * K ≤ 2 * D) (hd : d * K ≤ 4 * D) :
    M * E < D ∧ (M-1) * ((M-1) * (d + 2 * (M * E))) ≤ D := by
  have hmp : 0 < M := hm
  have hKpos : 0 < K := (show 0 < 8 * M ^ 3 by positivity).trans_le hK
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := K)
    calc
      M * E * K = M * (E * K) := by ring
      _ ≤ M * (2 * D) := Nat.mul_le_mul_left _ hE
      _ < D * K := by
        have hlt : 2 * M < K := by nlinarith [Nat.le_self_pow (n := 3) (by decide) M]
        simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
          Nat.mul_lt_mul_of_pos_right hlt hD
  · apply Nat.le_of_mul_le_mul_right (c := K) _ hKpos
    calc
      _ ≤ M * (M * (d + 2 * (M * E))) * K :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.sub_le ..)
          (Nat.mul_le_mul_right _ (Nat.sub_le ..)))
      _ = M * (M * (d * K + 2 * (M * (E * K)))) := by ring
      _ ≤ M * (M * (4 * D + 2 * (M * (2 * D)))) := by gcongr
      _ ≤ D * (8 * M ^ 3) := by
        have hMD := Nat.mul_le_mul_right (M ^ 2 * (4 * D)) hm
        nlinarith only [hMD]
      _ ≤ D * K := Nat.mul_le_mul_left _ hK

/-- Convert variational error bounds to integer tape counts, including the
rounding when the accuracy denominator exceeds the original tape space. -/
theorem exactify_two_sided {n : ℕ} (P : Encoding n) (f : Bits n → Bool)
    (H : ∀ b, Nonempty (OneSided P f b (2 * ((2 : ℝ) ^ accuracy n)⁻¹))) :
    ∃ P' : Encoding n, Nonempty (P'.Perfect f) ∧
      P'.width = messageLength n P.width ∧ P'.coins = tapeLength n P.coins P.width := by
  classical
  let K := 2 ^ accuracy n
  let D := 2 ^ P.coins
  have hK : 0 < K := Nat.two_pow_pos _
  have hD : 0 < D := Nat.two_pow_pos _
  have hKr : 0 < (K : ℝ) := by exact_mod_cast hK
  have hDr : 0 < (D : ℝ) := by exact_mod_cast hD
  have hKeq : (K : ℝ) = 2 ^ accuracy n := by simp [K]
  have hDeq : (D : ℝ) = 2 ^ P.coins := by simp [D]
  let E := 2 * D / K
  let d := 4 * D / K
  have hsize : 8 * (2 ^ n) ^ 3 ≤ K := by
    calc
      _ = 2 ^ (3 + n * 3) := by rw [pow_add, pow_mul]; norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold accuracy; omega)
  obtain ⟨hgood,hsmall⟩ := repair_budget (2 ^ n) D K E d (Nat.two_pow_pos _) hD hsize
    (Nat.div_mul_le_self ..) (Nat.div_mul_le_self ..)
  apply exactify P f E d _ _ hgood hsmall
  · intro x
    let A := univ.filter fun t => P.decode t ≠ f x
    let C := eventCount (P.encode x) A
    have h := (H false).some.correct x
    have indicator_eq (r : Bits P.coins) : err (P.decode (P.encode x r)) (f x) =
        (if P.encode x r ∈ A then (1:ℝ) else 0) := by
      simp [err, A]
    rw [show (fun r => err (P.decode (P.encode x r)) (f x)) =
        (fun r => if P.encode x r ∈ A then (1:ℝ) else 0) from funext indicator_eq, mean_count,
        ← hDeq, ← hKeq, ← div_eq_mul_inv] at h
    have hh := (div_le_div_iff₀ hDr hKr).mp h
    apply (Nat.le_div_iff_mul_le hK).2
    exact_mod_cast hh
  · intro x y hxy A
    let C := eventCount (P.encode x) A
    let B := eventCount (P.encode y) A
    let S := (H (f x)).some
    let g (t : Bits P.width) : ℝ := if t ∈ A then 1 else 0
    have hg : unitTest g := by intro t; dsimp [g]; split <;> norm_num
    have hx := S.privateLaw x rfl g hg
    have hy := S.privateLaw y hxy.symm g hg
    have hΔ : ((𝔼 r, g (P.encode x r)) - (𝔼 r, g (P.encode y r))) ≤
        4 * ((2:ℝ)^accuracy n)⁻¹ := by
      rw [abs_le] at hx hy; linarith
    simp only [g, mean_count, ← hDeq, ← hKeq, ← sub_div, ← div_eq_mul_inv] at hΔ
    have hh := (div_le_div_iff₀ hDr hKr).mp hΔ
    change C ≤ B + d
    by_cases ht : C ≤ B
    · exact ht.trans (Nat.le_add_right _ _)
    · have hdiff : (C - B) * K ≤ 4 * D := by
        have hr : (↑(C-B) : ℝ) * K ≤ 4 * D := by
          rw [Nat.cast_sub (by omega : B ≤ C)]
          exact hh
        exact_mod_cast hr
      have := (Nat.le_div_iff_mul_le hK).2 hdiff
      omega

private def innerCoeff (A : ℕ) := (A + 1) * 14 ^ 67
private def outerCoeff (A : ℕ) := A ^ 5 * (32 * innerCoeff A) ^ 67 + innerCoeff A + 1

private theorem inner_bound (A n u : ℕ) (h : u ^ 5 ≤ A * (n + accuracy n + 2) ^ 67) :
    u ^ 5 ≤ innerCoeff A * (n + 2) ^ 67 := by
  calc
    _ ≤ A * (n + accuracy n + 2) ^ 67 := h
    _ ≤ (A + 1) * (14 * (n + 2)) ^ 67 := by
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by unfold accuracy; omega) _)
    _ = _ := by rw [mul_pow]; exact (Nat.mul_assoc ..).symm

set_option exponentiation.threshold 5000 in
set_option maxHeartbeats 600000 in
-- Normalizing the two fifth-power inequalities requires additional elaboration steps.
/-- Keep fifth powers through both invocations: 67 squared is 4489, below
25 times 180. This avoids paying a separate integer rounding at each layer. -/
private theorem outer_bound (A n u w : ℕ) (hu : u ^ 5 ≤ innerCoeff A * (n + 2) ^ 67)
    (hw : w ^ 5 ≤ A * (u + accuracy n + 2) ^ 67) : w ≤ outerCoeff A * (n + 2) ^ 180 := by
  let s := n + 2
  let C := innerCoeff A
  have hlen : (accuracy n + 2) ^ 5 ≤ C * s ^ 67 := by
    calc
      _ ≤ (14 * s) ^ 5 := Nat.pow_le_pow_left (by unfold accuracy s; omega) _
      _ ≤ (14 * s) ^ 67 := Nat.pow_le_pow_right (n := 14 * s) (i := 5) (j := 67)
        (by unfold s; omega) (by decide)
      _ ≤ (A + 1) * (14 * s) ^ 67 := Nat.le_mul_of_pos_left _ (by omega)
      _ = _ := by rw [mul_pow]; exact (Nat.mul_assoc ..).symm
  have hm : (max u (accuracy n + 2)) ^ 5 ≤ C * s ^ 67 := by
    rcases le_total u (accuracy n + 2) with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have harg : (u + accuracy n + 2) ^ 5 ≤ (32 * C) * s ^ 67 := by
    calc
      _ ≤ (2 * max u (accuracy n + 2)) ^ 5 :=
        Nat.pow_le_pow_left (by have := le_max_left u (accuracy n+2)
                                have := le_max_right u (accuracy n+2); omega) _
      _ = 32 * (max u (accuracy n + 2)) ^ 5 := by rw [mul_pow]; norm_num
      _ ≤ _ := (Nat.mul_le_mul_left 32 hm).trans_eq (Nat.mul_assoc ..).symm
  apply (Nat.pow_le_pow_iff_left (n := 25) (by decide)).mp
  calc
    _ = (w ^ 5) ^ 5 := by rw [← pow_mul]
    _ ≤ (A * (u + accuracy n + 2) ^ 67) ^ 5 := Nat.pow_le_pow_left hw _
    _ = A ^ 5 * ((u + accuracy n + 2) ^ 5) ^ 67 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ A ^ 5 * ((32 * C) * s ^ 67) ^ 67 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
    _ = (A ^ 5 * (32 * C) ^ 67) * s ^ 4489 := by rw [mul_pow, ← pow_mul, Nat.mul_assoc]
    _ ≤ (outerCoeff A) ^ 25 * s ^ (180 * 25) := by
      apply Nat.mul_le_mul
      · exact (show A ^ 5 * (32*C) ^ 67 ≤ outerCoeff A by unfold outerCoeff C; omega).trans
          (Nat.le_self_pow (n := 25) (by decide) (outerCoeff A))
      · exact Nat.pow_le_pow_right (n := s) (i := 4489) (j := 180 * 25)
          (by unfold s; omega) (by decide)
    _ = _ := by rw [mul_pow, ← pow_mul]

private theorem final_budget (A n c r q : ℕ)
    (hc : c ≤ A * (n + 2) ^ 180) (hr : r ≤ A * (n + 2) ^ 180) (hq : q ≤ A * (n + 2) ^ 180) :
    messageLength n c ≤ (13*A+1) * (n + 2) ^ 183 ∧
    tapeLength n (r+q) c ≤ (13*A+1) * (n + 2) ^ 183 := by
  let s := n+2
  have hsp : 0 < s := by unfold s; omega
  have hsel : RepairSelector.coinBits n + 1 ≤ 8 * s ^ 2 :=
    (RepairSelector.selector_cost n).trans
      (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) _))
  have hw : c * (RepairSelector.coinBits n + 1) ≤ (8*A) * s ^ 183 := by
    calc
      _ ≤ (A * s ^ 180) * (8 * s ^ 2) := Nat.mul_le_mul hc hsel
      _ = 8*A * s ^ 182 := by
        rw [show 182 = 180 + 2 by decide, pow_add]
        exact mul_mul_mul_comm _ _ _ _ |>.trans (by rw [Nat.mul_comm A 8])
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hsp (by decide))
  have hbig := Nat.pow_le_pow_right (i := 180) (j := 183) hsp (by decide)
  have hr' : r ≤ A * s ^ 183 := hr.trans (Nat.mul_le_mul_left A hbig)
  have hq' : q ≤ A * s ^ 183 := hq.trans (Nat.mul_le_mul_left A hbig)
  have hn : n ≤ s ^ 183 := (show n ≤ s by omega).trans (Nat.le_self_pow (by decide) _)
  have hc' : c * RepairSelector.coinBits n ≤ (8*A) * s ^ 183 :=
    (Nat.mul_le_mul_left c (Nat.le_succ _)).trans hw
  change c * _ ≤ _ * s ^ 183 ∧ n + 2*(r+q) + c * _ ≤ _ * s ^ 183
  generalize s ^ 183 = B at hw hr' hq' hn hc' ⊢
  constructor
  · exact hw.trans (Nat.mul_le_mul_right _ (by omega))
  · calc
      _ ≤ B + 2 * (A*B + A*B) + 8*A*B :=
        Nat.add_le_add (Nat.add_le_add hn (Nat.mul_le_mul_left _ (Nat.add_le_add hr' hq'))) hc'
      _ ≤ (13*A + 1)*B := by nlinarith

/-- Theorem 1 follows from the §2 one-sided family with uniform exponent
67/5. The two applications use independent tapes. The proof constructs an
actual perfectly private encoding with a simulator on the complete transcript. -/
theorem theoremOne_of_one_sided (h : OneSidedRate) : TheoremOne := by
  classical
  obtain ⟨A, rate⟩ := h
  refine ⟨13 * outerCoeff A + 1, fun n f => ?_⟩
  have hp : 0 < accuracy n := by unfold accuracy; omega
  obtain ⟨P, ⟨p⟩, hP, hr⟩ := rate n (accuracy n) hp f
  obtain ⟨Q, ⟨q⟩, hQ, hq⟩ := rate P.width (accuracy n) hp (fun t => !(P.decode t))
  let Q' := negate Q
  let P' := compose P Q'
  obtain ⟨h₀,h₁⟩ := opposite (Q := Q') (by positivity) p (complement q)
  have H (b : Bool) : Nonempty (OneSided P' f b (2 * ((2:ℝ) ^ accuracy n)⁻¹)) := by
    cases b <;> assumption
  obtain ⟨W, perf, hw, ht⟩ := exactify_two_sided P' f H
  have hin := inner_bound A n P.width hP
  have hinner : P.coins ≤ outerCoeff A * (n + 2)^180 := by
    calc
      _ ≤ P.coins ^ 5 := Nat.le_self_pow (by decide) _
      _ ≤ innerCoeff A * (n + 2)^67 := inner_bound A n P.coins hr
      _ ≤ _ := Nat.mul_le_mul (by unfold outerCoeff; omega)
        (Nat.pow_le_pow_right (by omega) (by decide))
  obtain ⟨bc,br⟩ := final_budget (outerCoeff A) n _ _ _
    (outer_bound A n P.width Q.width hin hQ) hinner (outer_bound A n P.width Q.coins hin hq)
  exact ⟨W, perf, hw ▸ bc, ht ▸ br⟩

end
end PolynomialPrivate.RepairMain

end

-- Source: PsmLean/PolynomialPrivate/CurveExact.lean
section
/-! # Perfect PSM from inverse-polynomial private bit calls

This compiler charges independent calls on every field-symbol digit. Its
hypotheses are properties of the weak bit protocols that go into the
compiler. The sharing, noisy decoding, amplified privacy, prefix uniformity
and exact repair are all proved here or in the component modules.
-/
namespace PolynomialPrivate.CurveProtocol
open CurveSharing PrefixPSM PrefixOffsets LocalCopies Finset
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] {b n t L r p s : ℕ}
    (digit : K ≃ Bits b) (party : Fin n) (point : Fin L → K)
    (weak : Fin b → Split ((n+1)*b) r p s) (f : Bits n → Bool)

private theorem law_eq_mass {A B : Type*} [Fintype A] [DecidableEq B] (v : A → B) (z : B) :
    lawOf v z = mass v z := by
  classical
  apply expect_congr rfl
  intro a _
  by_cases h : v a = z <;> simp [h]

private theorem node_law (a : State K n) (z : Fin b → Bits p × Bits s) :
    lawOf (runNode digit weak a) z = nodeMass digit weak a z := by
  calc
    _ = ∏ i, lawOf (joint (weak i) (CurveProtocol.nodeWord digit a)) (z i) :=
      product_sample (fun i => joint (weak i) (CurveProtocol.nodeWord digit a)) z
    _ = _ := by simp [nodeMass,law_eq_mass]

private theorem full_law (x : Bits n) (z : Fin L → Fin b → Bits p × Bits s) :
    lawOf (packCurveEquiv ∘ joint (circuit (t := t) digit party point weak) x) z =
      realLaw t point f (fun _ => nodeMass digit weak) x z :=
  (law_eq_mass _ _).trans (mass_circuit digit party point weak f x z)

private theorem full_output (v : Bits ((L*b)*p) × Bits ((L*b)*s)) :
    (circuit (t := t) digit party point weak).decode v =
      output point (n*t) (fun _ => readNode digit weak) (packCurveEquiv v) := by
  apply congrArg (fun word => decide (recover point (n*t) word = 1))
  funext i
  apply congrArg digit.symm
  funext k
  simp only [blocks, Equiv.coe_fn_mk, Equiv.symm_apply_apply,
    packCurveEquiv, unpack, outputMap,Equiv.trans_apply,readNode]

include f in
private theorem full_test (x : Bits n) (g : (Fin L → Fin b → Bits p × Bits s) → ℝ) :
    (𝔼 seed, g (packCurveEquiv (joint (circuit (t := t) digit party point weak) x seed))) =
      𝔼 u : Tapes K n t, 𝔼 v : Coeff K (n*t), 𝔼 q,
        g (observe point (fun _ => runNode digit weak) x u v q) := by
  rw [observe_law point f]
  change (𝔼 seed, g ((packCurveEquiv ∘ joint (circuit (t := t) digit party point weak) x) seed)) = _
  rw [← law_test (packCurveEquiv ∘ joint (circuit (t := t) digit party point weak) x) g]
  have he (a : State K n) : lawOf (runNode digit weak a) = nodeMass digit weak a :=
    funext (node_law digit weak a)
  simp only [full_law digit party point weak f,he]

theorem correct_mean (hi : Function.Injective point) (hL : 2*(n*t) < L)
    (ε : ℝ) (hε : b*ε ≤ 1/256)
    (herr : ∀ i x, (𝔼 q, if (weak i).decode (joint (weak i) x q) ≠ target digit f i x
      then (1:ℝ) else 0) ≤ ε) (x : Bits n) :
    let P := circuit (t := t) digit party point weak
    (𝔼 seed, if P.decode (joint P x seed) ≠ f x then (1:ℝ) else 0) ≤ (2:ℝ)⁻¹ ^ L := by
  dsimp only
  let g (z : Fin L → Fin b → Bits p × Bits s) :=
    if output point (n*t) (fun _ => readNode digit weak) z ≠ f x then (1:ℝ) else 0
  simp_rw [full_output digit party point weak]
  change (𝔼 seed, g (packCurveEquiv (joint (circuit (t := t) digit party point weak) x seed))) ≤ _
  rw [full_test digit party point weak f x g]
  apply expect_le univ_nonempty
  intro u _
  apply expect_le univ_nonempty
  intro v _
  exact observe_correct point hi hL f _ _ (fun _ a => (symbol_error digit weak f ε herr a).trans hε)
    x u v

theorem private_count (hpoint : ∀ i, point i ≠ 0) (ht : 8*n+1 ≤ t) (ε : ℝ) (he : 0 ≤ ε)
    (hε : 4*(L:ℝ)*(b*ε) ≤ 1)
    (q : Fin b → Bool → Bits p × Bits s → ℝ) (hq0 : ∀ i v z, 0 ≤ q i v z)
    (hq1 : ∀ i v, ∑ z, q i v z = 1)
    (hbit : ∀ i x, (∑ z, |mass (joint (weak i) x) z - q i (target digit f i x) z|) ≤ ε)
    (x y : Bits n) (hxy : f x = f y) (A : Finset (Bits ((L*b)*p) × Bits ((L*b)*s))) :
    let P := circuit (t := t) digit party point weak
    Repair.eventCount (joint P x) A ≤ Repair.eventCount (joint P y) A +
      2^(curveBits b n t+(L*b)*r) / 2^(8*n) := by
  classical
  let sim (_i : Fin L) (v : K) (z : Fin b → Bits p × Bits s) := ∏ k, q k (digit v k) (z k)
  have hq i v : ∑ out, |sim i v out| = 1 := by
    simp only [sim,Finset.abs_prod,abs_of_nonneg (hq0 _ _ _),← Fintype.prod_sum,hq1,prod_const_one]
  have h := transcript_tv (t := t) point hpoint f (fun _ => nodeMass digit weak) sim (b*ε) hq
    (fun _ a z => symbol_simulation digit weak f q ε hq0 hq1 hbit (a,z)) x y hxy
  have htail := subset_tail L t (b*ε) (by positivity) hε
  have htr : (∑ z, |realLaw t point f (fun _ => nodeMass digit weak) x z -
      realLaw t point f (fun _ => nodeMass digit weak) y z|) ≤ (2:ℝ)⁻¹^(8*n) := by
    calc
      _ ≤ 4*((2:ℝ)⁻¹)^(t+1) := by linarith
      _ ≤ 4*((2:ℝ)⁻¹)^(8*n+2) := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by norm_num)
      _ = _ := by rw [pow_add]; ring
  have ht' : ∑ z, |lawOf (packCurveEquiv ∘ joint (circuit (t := t) digit party point weak) x) z -
      lawOf (packCurveEquiv ∘ joint (circuit (t := t) digit party point weak) y) z| ≤ (2:ℝ)⁻¹^(8*n) := by
    simpa only [full_law digit party point weak f] using htr
  simpa [Bits] using eventCount_of_l1 _ _ _ _ ht' A

include party in
/-- Exact communication and fair randomness, from uniform-prefix weak calls
with inverse-polynomially small correctness error and ℓ¹ simulation error. -/
theorem perfect_from_weak (hi : Function.Injective point) (hnz : ∀ i, point i ≠ 0)
    (ht : 8*n+1 ≤ t) (hL : 2*(n*t) < L) (hLn : 8*n ≤ L)
    (D : ℕ) (hunif : ∀ i x z, Nat.card (PrefixRepair.Slice (weak i).front.run x z) = D)
    (ε δ : ℝ) (hε : b*ε ≤ 1/256) (hδ : 0 ≤ δ) (hδ' : 4*(L:ℝ)*(b*δ) ≤ 1)
    (herr : ∀ i x, (𝔼 q, if (weak i).decode (joint (weak i) x q) ≠ target digit f i x
      then (1:ℝ) else 0) ≤ ε)
    (q : Fin b → Bool → Bits p × Bits s → ℝ) (hq0 : ∀ i v z, 0 ≤ q i v z)
    (hq1 : ∀ i v, ∑ z, q i v z = 1)
    (hbit : ∀ i x, (∑ z, |mass (joint (weak i) x) z - q i (target digit f i x) z|) ≤ δ) :
    let prefixWidth := (L*b)*p
    let weakTape := curveBits b n t + (L*b)*r
    let ℓ := indexBits n prefixWidth
    let w := ℓ + ((L*b)*s + 1 + n)
    ∃ Q : Encoding n, Nonempty (Q.Perfect f) ∧
      Q.width = prefixWidth + w * (RepairSelector.coinBits n + 1) ∧
      Q.coins = n + (weakTape + ℓ) + w * RepairSelector.coinBits n := by
  classical
  let N := 2^(curveBits b n t + (L*b)*r)
  let E := N / 2^(8*n)
  have he : 2^(8*n)*E ≤ N := Nat.mul_div_le ..
  apply uniform_prefix_repair (Nat.pos_of_ne_zero (fun h => by subst n; exact Fin.elim0 party))
    (circuit digit party point weak) f _ E E (uniform_circuit digit party point weak D hunif) _
    (private_count digit party point weak f hnz ht δ hδ hδ' q hq0 hq1 hbit) he he
  intro x
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  have hc := correct_mean (t := t) digit party point weak f hi hL ε hε herr x
  have hb : (2:ℝ)⁻¹^L ≤ (2:ℝ)⁻¹^(8*n) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hLn
  let P := circuit (t := t) digit party point weak
  let B := univ.filter fun z => P.decode z ≠ f x
  have hc' : (𝔼 seed, if joint P x seed ∈ B then (1:ℝ) else 0) ≤ (2:ℝ)⁻¹ ^ (8*n) := by
    simpa [B,P] using hc.trans hb
  have mean_event : (𝔼 seed, if joint P x seed ∈ B then (1:ℝ) else 0) =
      (Repair.eventCount (joint P x) B : ℝ) / N := by
    rw [Fintype.expect_eq_sum_div_card]
    have cardR : (Fintype.card (Bits (curveBits b n t + (L*b)*r)) : ℝ) = N := by
      simp [N,Bits]
    rw [cardR]
    congr 1
    rw [Repair.eventCount,card_filter,Nat.cast_sum]
    apply sum_congr rfl
    intro seed _
    by_cases h : joint P x seed ∈ B <;> simp [h]
  rw [mean_event,inv_pow,← one_div,div_le_div_iff₀ (by dsimp [N]; positivity) (by positivity),
    one_mul] at hc'
  exact_mod_cast hc'

end
end PolynomialPrivate.CurveProtocol

end

-- Source: PsmLean/PolynomialPrivate/CurveParameters.lean
section
/-! # Finite-field instantiation of polynomial-curve amplification -/
namespace PolynomialPrivate.CurveParameters
noncomputable section

def threshold (n : ℕ) := 8*n + 2
def nodes (n : ℕ) := 2*(n*threshold n + 1)
def fieldBits (n : ℕ) := Nat.clog 2 (nodes n + 1)
abbrev FieldType (n : ℕ) := GaloisField 2 (fieldBits n)

noncomputable instance fieldFintype (n : ℕ) : Fintype (FieldType n) := Fintype.ofFinite _
noncomputable instance fieldDecidableEq (n : ℕ) : DecidableEq (FieldType n) :=
  Classical.decEq _

theorem degree_room (n : ℕ) : 2*(n*threshold n) < nodes n := by unfold nodes; omega

theorem field_card (n : ℕ) : Fintype.card (FieldType n) = 2^(fieldBits n) := by
  rw [← Nat.card_eq_fintype_card]
  apply GaloisField.card
  have h : 1 < nodes n + 1 := by unfold nodes; omega
  exact (Nat.clog_pos (by decide) h).ne'

def digit (n : ℕ) : FieldType n ≃ Bits (fieldBits n) :=
  Fintype.equivOfCardEq (by rw [field_card]; simp [Bits])

private def units (n : ℕ) : Fin (nodes n) ↪ (FieldType n)ˣ := by
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin,Fintype.card_units,field_card]
  have h := Nat.le_pow_clog (b := 2) (by decide) (nodes n + 1)
  change nodes n + 1 ≤ 2 ^ fieldBits n at h
  omega

def point (n : ℕ) (i : Fin (nodes n)) : FieldType n := units n i

theorem point_injective (n : ℕ) : Function.Injective (point n) :=
  Units.val_injective.comp (units n).injective

theorem point_nonzero (n : ℕ) (i : Fin (nodes n)) : point n i ≠ 0 := (units n i).ne_zero

theorem parameter_bounds (n : ℕ) : nodes n ≤ 22*(n+2)^2 ∧
    fieldBits n ≤ 5 + 2*Nat.clog 2 (n+2) := by
  have hn : nodes n + 1 ≤ 22*(n+2)^2 := by unfold nodes threshold; nlinarith
  refine ⟨by omega, Nat.clog_le_of_le_pow ?_⟩
  calc
    _ ≤ 22*(n+2)^2 := hn
    _ ≤ 2^5*(2^Nat.clog 2 (n+2))^2 := Nat.mul_le_mul (by decide)
      (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
    _ = _ := by rw [pow_add,Nat.mul_comm 2 _,pow_mul]

end
end PolynomialPrivate.CurveParameters

end

-- Source: PsmLean/PolynomialPrivate/CurveRates.lean
section
/-! # Uniform soft exponent 16 from a two-sided weak PSM family

The argument uses the absolute precision 16 + 4 ceil(log₂(u+2)) at every
logical input length u. Both the tape and total communication may have soft
exponent 14 at that precision. Only the protected suffix is charged for the
physical exactification lookup.
-/
namespace PolynomialPrivate.CurveRates
open scoped BigOperators
open Finset SoftCost PrefixPSM LocalCopies CurveParameters CurveProtocol
noncomputable section

def precision (u : ℕ) := 16 + 4 * Nat.clog 2 (u+2)
def epsilon (u : ℕ) : ℝ := 8 / (2:ℝ)^(precision u)
def logical (n : ℕ) := (n+1)*fieldBits n
def copies (n : ℕ) := nodes n * fieldBits n

theorem precision_soft : Bound 0 precision :=
  add (const 16) (mul (const 4) (clog (add input (weaken (const 2) (by decide : 0 ≤ 1)))))

theorem bpos (n : ℕ) : 0 < fieldBits n := Nat.clog_pos (by decide) (by unfold nodes; omega)

private theorem precision_bounds_real (U B L H : ℝ) (hu : 0 ≤ U) (hb0 : 0 ≤ B)
    (hb : B ≤ U) (hl : L ≤ 22*(U+2)^2) (hd : 65536*(U+2)^4 ≤ H) (hp : 0 < H) :
    B*(8/H) ≤ 1/256 ∧ 4*L*(B*(8/H)) ≤ 1 := by
  have hs := sq_nonneg U
  have hc : 0 ≤ U^3 := pow_nonneg hu _
  have hf : 0 ≤ U^4 := pow_nonneg hu _
  constructor
  · rw [←mul_div_assoc,div_le_div_iff₀ hp (by norm_num)]
    nlinarith only [hd,hb,hu,hs,hc,hf]
  · rw [←mul_div_assoc,←mul_div_assoc,div_le_iff₀ hp]
    have hp' := mul_le_mul hl hb hb0 (by positivity)
    nlinarith only [hp',hd,hu,hs,hc,hf]

theorem bounds (n : ℕ) :
    fieldBits n * epsilon (logical n) ≤ 1/256 ∧
      4 * (nodes n : ℝ) * (fieldBits n * epsilon (logical n)) ≤ 1 := by
  let u := logical n
  have hb : fieldBits n ≤ u := by
    unfold u logical
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hn : n ≤ u := by
    exact (Nat.le_succ n).trans (Nat.le_mul_of_pos_right _ (bpos n))
  have hL : nodes n ≤ 22*(u+2)^2 := (parameter_bounds n).1.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have den : 2^16 * (u+2)^4 ≤ 2 ^ precision u := by
    unfold precision
    rw [pow_add,Nat.mul_comm 4 _,pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  have d : (65536:ℝ)*((u:ℝ)+2)^4 ≤ (2:ℝ)^precision u := by exact_mod_cast den
  have b : (fieldBits n : ℝ) ≤ u := by exact_mod_cast hb
  have l : (nodes n : ℝ) ≤ 22*((u:ℝ)+2)^2 := by exact_mod_cast hL
  change (fieldBits n : ℝ) * (8 / (2:ℝ)^precision u) ≤ 1/256 ∧
    4*(nodes n : ℝ)*((fieldBits n : ℝ)*(8 / (2:ℝ)^precision u)) ≤ 1
  exact precision_bounds_real u _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) b l d (by positivity)

/-- For each predicate on u logical bits, provide the physical weak protocol
and a simulator on both of its register blocks. Its widths are common to all
predicates at that u. -/
structure WeakFamily (R P S : ℕ → ℕ) : Prop where
  protocols : ∀ u, 0 < u → ∀ g : Bits u → Bool,
    ∃ (W : Split u (R u) (P u) (S u)) (q : Bool → Bits (P u) × Bits (S u) → ℝ),
      (∀ x z, Nat.card (PrefixRepair.Slice W.front.run x z) = 2^(R u - P u)) ∧
      (∀ x, (𝔼 v, if W.decode (joint W x v) ≠ g x then (1:ℝ) else 0) ≤ epsilon u) ∧
      (∀ b z, 0 ≤ q b z) ∧ (∀ b, ∑ z, q b z = 1) ∧
      (∀ x, (∑ z, |mass (joint W x) z - q (g x) z|) ≤ epsilon u)

private def frontCost (P : ℕ → ℕ) (n : ℕ) := copies n * P (logical n)
private def initialTape (R : ℕ → ℕ) (n : ℕ) :=
  curveBits (fieldBits n) n (threshold n) + copies n * R (logical n)
private def indexLen (P : ℕ → ℕ) (n : ℕ) := PrefixOffsets.indexBits n (frontCost P n)
private def suffixCost (P S : ℕ → ℕ) (n : ℕ) :=
  indexLen P n + (copies n * S (logical n) + 1 + n)
private def width (P S : ℕ → ℕ) (n : ℕ) :=
  frontCost P n + suffixCost P S n * (RepairSelector.coinBits n + 1)
private def tape (R P S : ℕ → ℕ) (n : ℕ) :=
  n + (initialTape R n + indexLen P n) + suffixCost P S n * RepairSelector.coinBits n

private theorem finite_target {R P S : ℕ → ℕ} (W : WeakFamily R P S)
    (n : ℕ) (hn : 0 < n) (f : Bits n → Bool) :
    ∃ Q : Encoding n, Nonempty (Q.Perfect f) ∧ Q.width = width P S n ∧ Q.coins = tape R P S n := by
  let u := logical n
  let b := fieldBits n
  have hu : 0 < logical n := Nat.mul_pos (by omega) (bpos _)
  choose weak q hf he h0 h1 hsim using fun i =>
    W.protocols u hu (target (digit n) f i)
  have hl : 8*n ≤ nodes n := by unfold nodes threshold; nlinarith
  exact perfect_from_weak (t := threshold n) (digit n) ⟨0,hn⟩ (point n) weak f
    (point_injective n) (point_nonzero n) (by unfold threshold; omega) (degree_room n) hl
    _ hf _ _ (bounds n).1 (by unfold epsilon; positivity) (bounds n).2 he q h0 h1 hsim

theorem field_soft : Bound 0 fieldBits :=
  mono (add (const 5) (mul (const 2) (clog (add input (weaken (const 2) (by decide : 0 ≤ 1))))))
    (fun n => (parameter_bounds n).2)

theorem nodes_soft : Bound 2 nodes :=
  mono (mul (const 22) (pow (add input (weaken (const 2) (by decide : 0 ≤ 1))) 2))
    (fun n => (parameter_bounds n).1)

theorem logical_soft : Bound 1 logical :=
  mul (add input (weaken (const 1) (by decide : 0 ≤ 1))) field_soft

theorem copies_soft : Bound 2 copies := mul nodes_soft field_soft

private theorem index_soft {P : ℕ → ℕ} (hP : Bound 14 P) : Bound 1 (indexLen P) := by
  have hp := mul copies_soft (comp hP logical_soft)
  have ht := add (add hp (weaken (mul (const 2) input) (by decide : 1 ≤ 16)))
    (weaken (const 1) (by decide : 0 ≤ 16))
  exact add (add (mul (const 6) input) (weaken (const 1) (by decide : 0 ≤ 1)))
    (weaken (clog ht) (by decide))

private theorem short_soft {P S : ℕ → ℕ} (hP : Bound 14 P) (hS : Bound 6 S) :
    Bound 8 (suffixCost P S) := by
  exact add (weaken (index_soft hP) (by decide)) (add (add (mul copies_soft (comp hS logical_soft))
    (weaken (const 1) (by decide))) (weaken input (by decide)))

private theorem lookup_soft : Bound 2 (fun n => RepairSelector.coinBits n + 1) :=
  mono (mul (const 8) (pow (add input (weaken (const 1) (by decide : 0 ≤ 1))) 2))
    RepairSelector.selector_cost

attribute [local irreducible] SoftCost.Bound

private theorem width_soft {P S : ℕ → ℕ} (hP : Bound 14 P) (hS : Bound 6 S) :
    Bound 16 (width P S) := by
  have first := mul copies_soft (comp hP logical_soft)
  have second := weaken (mul (short_soft hP hS) lookup_soft) (by decide : 8+2 ≤ 16)
  exact add first second

private theorem tape_soft {R P S : ℕ → ℕ} (hR : Bound 14 R) (hP : Bound 14 P) (hS : Bound 6 S) :
    Bound 16 (tape R P S) := by
  have ht : Bound 1 threshold := add (mul (const 8) input) (weaken (const 2) (by decide))
  have hbase := mul (mul input ht) field_soft
  have hcurve := add hbase hbase
  have hi : Bound 16 (initialTape R) := by
    have h1 := weaken hcurve (by decide : 2 ≤ 16)
    have h2 := mul copies_soft (comp hR logical_soft)
    exact add h1 h2
  have hh := mono lookup_soft (g := RepairSelector.coinBits) (fun n => Nat.le_succ _)
  unfold tape
  exact add (add (weaken input (by decide : 1 ≤ 16)) (add hi (weaken (index_soft hP) (by decide : 1 ≤ 16))))
    (weaken (mul (short_soft hP hS) hh) (by decide : 8+2 ≤ 16))

/-- One fixed polylogarithmic factor may be used for all n and truth tables;
both fair randomness and communication obey the same soft exponent. -/
def SoftPerfectPSM (d : ℕ) : Prop :=
  ∃ budget : ℕ → ℕ, Bound d budget ∧ ∀ n (f : Bits n → Bool),
    ∃ Q : Encoding n, Nonempty (Q.Perfect f) ∧ Q.width ≤ budget n ∧ Q.coins ≤ budget n

theorem perfect_psm_16_of_weak {R P S : ℕ → ℕ} (W : WeakFamily R P S)
    (hR : Bound 14 R) (hP : Bound 14 P) (hS : Bound 6 S) : SoftPerfectPSM 16 := by
  refine ⟨fun n => width P S n + tape R P S n, add (width_soft hP hS) (tape_soft hR hP hS), ?_⟩
  intro n f
  cases n with
  | zero =>
    let base : Bits 0 := fun i => Fin.elim0 i
    let Q : Encoding 0 := ⟨0,0,id,fun _ i => Fin.elim0 i,fun _ => f base⟩
    refine ⟨Q,⟨⟨fun _ => (fair 0).map (Q.encode base),fun x _ => ?_,fun x => ?_⟩⟩,
      Nat.zero_le _,Nat.zero_le _⟩ <;> rw [Subsingleton.elim x base] <;> rfl
  | succ n =>
    obtain ⟨Q,hq,hc,hr⟩ := finite_target W (n+1) (by omega) f
    exact ⟨Q,hq,hc.trans_le (Nat.le_add_right ..),hr.trans_le (Nat.le_add_left ..)⟩

end
end PolynomialPrivate.CurveRates

end

-- Source: PsmLean/PolynomialPrivate/CurveWeakTests.lean
section
/-! # From finite tests on weak PSMs to the compiler's bit-channel interface -/
namespace PolynomialPrivate.CurveRates
open PrefixPSM CurveProtocol CurveSharing LocalCopies Finset
open scoped BigOperators
noncomputable section

theorem front_count_of_tests {n r p : ℕ} (front : Layout n r p)
    (h : ∀ x (test : Bits p → ℝ), (𝔼 u, test (front.run x u)) = 𝔼 z, test z)
    (x : Bits n) (z : Bits p) : Nat.card (PrefixRepair.Slice front.run x z) = 2^(r-p) := by
  classical
  let C := Nat.card (PrefixRepair.Slice front.run x z)
  have avg := h x (fun v => if v = z then (1:ℝ) else 0)
  have cn : C = (univ.filter fun u => front.run x u = z).card := by
    unfold C
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have ce : ∑ u, (if front.run x u = z then (1:ℝ) else 0) = C := by
    rw [cn,card_filter,Nat.cast_sum]
    apply sum_congr rfl
    intro u _
    by_cases he : front.run x u = z <;> simp [he]
  simp only [Fintype.expect_eq_sum_div_card,ce,sum_ite_eq',mem_univ,if_true,Bits,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] at avg
  have eqR : (C : ℝ)*2^p = 2^r := by
    have := (div_eq_div_iff (by positivity) (by positivity)).mp avg
    simpa using this
  have eqN : C*2^p = 2^r := by exact_mod_cast eqR
  have pos : 0 < C := by
    by_contra! hh
    simp [Nat.eq_zero_of_le_zero hh] at eqN
    exact (Nat.two_pow_pos _).ne eqN
  have le : p ≤ r := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_left _ pos).trans_eq eqN)
  change C = _
  apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos p)
  rw [eqN,←pow_add,Nat.sub_add_cancel le]

theorem l1_of_tests {A B T : Type} [Fintype A] [Fintype B] [Fintype T] [DecidableEq T]
    (real : A → T) (sim : B → T) (ε : ℝ)
    (h : ∀ g : T → ℝ, Composition.unitTest g →
      |(𝔼 u, g (real u)) - 𝔼 v, g (sim v)| ≤ ε) :
    (∑ z, |mass real z - mass sim z|) ≤ 2*ε := by
  classical
  let Δ (z : T) := mass real z - mass sim z
  let positive (z : T) : ℝ := if 0 ≤ Δ z then 1 else 0
  let negative (z : T) : ℝ := if 0 ≤ Δ z then 0 else 1
  have test (g : T → ℝ) (hg : Composition.unitTest g) : |∑ z, Δ z * g z| ≤ ε := by
    have hm {Ω : Type} [Fintype Ω] (a : Ω → T) : ∑ z, mass a z * g z = 𝔼 u, g (a u) := by
      have eqz (z : T) : mass a z = lawOf a z := by
        apply expect_congr rfl
        intro v _
        by_cases he : a v = z <;> simp [he]
      simpa only [eqz] using law_test a g
    simp only [Δ,sub_mul,sum_sub_distrib]
    rw [hm real,hm sim]
    exact h g hg
  have hp := ((abs_le.mp (test positive (fun z => by dsimp [positive]; split <;> norm_num))).2)
  have hn := ((abs_le.mp (test negative (fun z => by dsimp [negative]; split <;> norm_num))).1)
  have totals : ∑ z, |Δ z| = (∑ z, Δ z*positive z) - ∑ z, Δ z*negative z := by
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro z _
    by_cases hz : 0 ≤ Δ z
    · simp [positive,negative,hz,abs_of_nonneg]
    · simp [positive,negative,hz,abs_of_neg (lt_of_not_ge hz)]
  change ∑ z, |Δ z| ≤ _
  linarith

/-- A single hypothesis per logical length in the test-function convention.
The simulator may use a different number of fair bits from the encoding. -/
theorem weakFamily_of_tests {R P S : ℕ → ℕ}
    (h : ∀ u, 0 < u → ∀ g : Bits u → Bool,
      ∃ (W : Split u (R u) (P u) (S u)) (v : ℕ)
        (sim : Bool → Bits v → Bits (P u) × Bits (S u)),
        (∀ x (test : Bits (P u) → ℝ), (𝔼 seed, test (W.front.run x seed)) = 𝔼 y, test y) ∧
        (∀ x, (𝔼 seed, Composition.err (W.decode (joint W x seed)) (g x)) ≤
          4 / (2:ℝ)^(precision u)) ∧
        (∀ x test, Composition.unitTest test →
          |(𝔼 seed, test (joint W x seed)) - 𝔼 seed, test (sim (g x) seed)| ≤
            4 / (2:ℝ)^(precision u))) : WeakFamily R P S := by
  refine ⟨fun u hu g => ?_⟩
  obtain ⟨W,v,sim,hf,hc,hp⟩ := h u hu g
  refine ⟨W,fun b => mass (sim b),front_count_of_tests W.front hf,?_,fun _ => mass_nonneg _,
    fun _ => mass_total _,?_⟩
  · intro x
    have hh := hc x
    simp only [Composition.err,ne_eq,ite_not] at *
    exact hh.trans (by unfold epsilon; gcongr <;> norm_num)
  · intro x
    exact (l1_of_tests _ _ _ (hp x)).trans_eq (by unfold epsilon; ring)

end
end PolynomialPrivate.CurveRates

end

-- Source: PsmLean/PolynomialPrivate/PSMWeak.lean
section
/-! # A two-sided weak bitwise PSM on every Boolean predicate -/
namespace PolynomialPrivate.PSMWeak
noncomputable section
open Composition PrefixPSM TwoLayers PSMRates Finset
open scoped BigOperators

theorem stage (n h : ℕ) (hn : 0 < n) (f : Bits n → Bool) :
    ∃ (W : Split n (weakCoins n h) (weakPrefix n h) (weakSuffix n h)) (v : ℕ)
      (sim : Bool → Bits v → Bits (weakPrefix n h) × Bits (weakSuffix n h)),
      UniformFront W ∧ Correct W f (2*(1/(2:ℝ)^h)) ∧
      ∀ x test, unitTest test →
        |(𝔼 t, test (joint W x t)) - 𝔼 t, test (sim (f x) t)| ≤ 2*(1/(2:ℝ)^h) := by
  classical
  obtain ⟨P,M,hM,hP,tP,v,G,hG,hv⟩ := PSMInner.stage ⟨0,hn⟩ h f
  have em : 0 < s₁ n h := Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
  have hn' : 0 < p₁ n h + s₁ n h := by omega
  obtain ⟨Q,dec,uQ,hQ,tQ⟩ := PSMOuter.stage ⟨0,hn'⟩ h P.decode v G hG hv
  have uP := uniform_of_count P M hM
  refine ⟨assemble P Q dec,_,simulator P Q,uniform_front P Q dec uP uQ,
    correctness P Q dec f _ hP hQ,fun x test ut => ?_⟩
  cases hx : f x with
  | false =>
    erw [simulator_zero P Q test]
    have he : 0 ≤ 1/(2:ℝ)^h := by positivity
    exact (zero_private P Q dec x _ (tP x hx) test ut).trans (by linarith)
  | true =>
    erw [simulator_one P Q test]
    exact one_private P Q dec x _ (by positivity) (by simpa [hx] using hP x) uP tQ test ut

theorem weak_family :
    CurveRates.WeakFamily (fun n => weakCoins n (CurveRates.precision n))
      (fun n => weakPrefix n (CurveRates.precision n)) (fun n => weakSuffix n (CurveRates.precision n)) := by
  apply CurveRates.weakFamily_of_tests
  intro n hn f
  obtain ⟨W,v,sim,hu,hc,hp⟩ := stage n (CurveRates.precision n) hn f
  have he : 2*(1/(2:ℝ)^CurveRates.precision n) ≤ 4/2^CurveRates.precision n := by
    rw [← mul_div_assoc,mul_one]; gcongr <;> norm_num
  exact ⟨W,v,sim,hu,fun x => (hc x).trans he,fun x g hg => (hp x g hg).trans he⟩

end
end PolynomialPrivate.PSMWeak

end

-- Source: PsmLean/PolynomialPrivate/ImprovedPSM.lean
section
/-! # A perfect bitwise PSM of soft size n¹⁶

The public predicate is arbitrary. Both communication and the bounded shared
fair tape are measured in bits. Encoders use just one input bit each. The
referee is correct on every tape, and its entire message law is simulated by
the output bit alone. Local computation and nonuniform public advice are free.
-/
namespace PolynomialPrivate

theorem perfect_psm_16 : CurveRates.SoftPerfectPSM 16 := by
  obtain ⟨hp,hs,hr⟩ := PSMRates.weak_rates CurveRates.precision CurveRates.precision_soft
  exact CurveRates.perfect_psm_16_of_weak PSMWeak.weak_family hr hp hs

end PolynomialPrivate

end
theorem solution :
    ∃ C k : ℕ, ∀ n (f : (Fin n → Bool) → Bool),
    ∃ r w : ℕ, ∃ owner : Fin w → Fin n,
    ∃ label : (Fin r → Bool) → Fin w → Bool → Bool,
    ∃ decode : (Fin w → Bool) → Bool,
    ∃ sim : Bool → PMF (Fin w → Bool),
      let encode := fun (x : Fin n → Bool) (t : Fin r → Bool) i =>
        label t i (x (owner i))
      (∀ x t, decode (encode x t) = f x) ∧
      (∀ x, (PMF.uniformOfFintype (Fin r → Bool)).map (encode x) = sim (f x)) ∧
      w ≤ C * (n + 2)^16 * ((n + 2).log2 + 1)^k ∧
      r ≤ C * (n + 2)^16 * ((n + 2).log2 + 1)^k := by
  obtain ⟨budget, ⟨C, k, hb⟩, h⟩ := PolynomialPrivate.perfect_psm_16
  refine ⟨C, k, ?_⟩
  intro n f
  obtain ⟨Q, ⟨p⟩, hw, hr⟩ := h n f
  exact ⟨Q.coins, Q.width, Q.owner, Q.label, Q.decode, p.sim, p.correct, p.privateLaw,
    hw.trans (hb n), hr.trans (hb n)⟩
