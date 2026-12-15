-- Prove2me | solution 1 for P06JointChainDegree
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-15T01:14:56.26584+00:00
-- url     : https://prove2.me/submissions/1c8dd80f-8ec6-4d11-8879-52b08764fe33

import Definitions.hex_45.hex_61.Def_P06ChainJoined

/-!
A Boolean-cube degree obstruction over `F₂`. This is an auxiliary theorem
for the P06 chain lower bound, not a completed IPS lower bound.
-/

namespace BooleanCubeDegree

open MvPolynomial
open scoped BigOperators


/-- A monomial missing a coordinate has zero sum over the Boolean cube. -/
theorem sum_eval_monomial_eq_zero_of_missing {n : ℕ}
    (e : Fin n →₀ ℕ) (a : K) (j : Fin n) (hj : e j = 0) :
    (∑ x : Fin n → K, MvPolynomial.eval x (MvPolynomial.monomial e a)) = 0 := by
  classical
  have hproduct : (∏ i : Fin n, ∑ b : K, b ^ e i) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    have htwo : (2 : K) = 0 := by decide
    simp [hj, ZMod.card, htwo]
  have hsum : (∑ x : Fin n → K, ∏ i : Fin n, (x i) ^ e i) = 0 := by
    calc
      (∑ x : Fin n → K, ∏ i : Fin n, (x i) ^ e i) =
          ∏ i : Fin n, ∑ b : K, b ^ e i :=
        (Fintype.prod_sum (fun i : Fin n => fun b : K => b ^ e i)).symm
      _ = 0 := hproduct
  simp_rw [MvPolynomial.eval_monomial, Finsupp.prod_pow]
  rw [← Finset.mul_sum, hsum, mul_zero]

/-- A polynomial of total degree below the number of variables has zero
sum over all Boolean assignments. -/
theorem sum_eval_eq_zero_of_totalDegree_lt {n : ℕ}
    (p : MvPolynomial (Fin n) K) (hp : p.totalDegree < n) :
    (∑ x : Fin n → K, MvPolynomial.eval x p) = 0 := by
  classical
  calc
    (∑ x : Fin n → K, MvPolynomial.eval x p) =
        ∑ x : Fin n → K, ∑ e ∈ p.support,
          MvPolynomial.eval x (MvPolynomial.monomial e (MvPolynomial.coeff e p)) := by
      apply Finset.sum_congr rfl
      intro x _
      simpa only [map_sum] using
        congrArg (MvPolynomial.eval x) (MvPolynomial.as_sum p)
    _ = ∑ e ∈ p.support, ∑ x : Fin n → K,
          MvPolynomial.eval x (MvPolynomial.monomial e (MvPolynomial.coeff e p)) := by
      rw [Finset.sum_comm]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      have hd : e.degree < n := by
        have hl := MvPolynomial.le_totalDegree he
        change e.degree ≤ p.totalDegree at hl
        exact lt_of_le_of_lt hl hp
      have hm : ∃ j : Fin n, e j = 0 := by
        by_contra h
        have hpos : ∀ j : Fin n, 1 ≤ e j := by
          intro j
          exact Nat.one_le_iff_ne_zero.mpr (fun hz => h ⟨j, hz⟩)
        have hsum : n ≤ e.degree := by
          rw [Finsupp.degree_eq_sum]
          calc
            n = ∑ _j : Fin n, 1 := by simp
            _ ≤ ∑ j : Fin n, e j := by
              apply Finset.sum_le_sum
              intro j _
              exact hpos j
        omega
      obtain ⟨j, hj⟩ := hm
      exact sum_eval_monomial_eq_zero_of_missing e (MvPolynomial.coeff e p) j hj

/-- A polynomial that is one at exactly one Boolean assignment has full
total degree. -/
theorem indicator_degree_ge {n : ℕ} (p : MvPolynomial (Fin n) K)
    (target : Fin n → K)
    (h : ∀ x, MvPolynomial.eval x p = if x = target then 1 else 0) :
    n ≤ p.totalDegree := by
  classical
  by_contra hn
  have hz := sum_eval_eq_zero_of_totalDegree_lt p (Nat.lt_of_not_ge hn)
  have ho : (∑ x : Fin n → K, MvPolynomial.eval x p) = 1 := by
    simp_rw [h]
    simp
  exact one_ne_zero (ho.symm.trans hz)

/-- The complement of a one-point indicator also has full total degree. -/
theorem single_zero_degree_ge {n : ℕ} (p : MvPolynomial (Fin n) K)
    (target : Fin n → K)
    (h : ∀ x, MvPolynomial.eval x p = if x = target then 0 else 1) :
    n ≤ p.totalDegree := by
  classical
  let q := p + 1
  have hq : ∀ x, MvPolynomial.eval x q = if x = target then 1 else 0 := by
    intro x
    by_cases hx : x = target
    · subst x
      have ht : MvPolynomial.eval target p = 0 := by simpa using h target
      simp [q, ht]
    · have ht : MvPolynomial.eval x p = 1 := by simpa [hx] using h x
      simp [q, ht, hx, CharTwo.add_self_eq_zero]
  have hl := indicator_degree_ge q target hq
  have hd : q.totalDegree ≤ p.totalDegree := by
    dsimp [q]
    exact (MvPolynomial.totalDegree_add p 1).trans (by simp)
  exact hl.trans hd


/-- The one-exception degree bound is invariant under finite reindexing. -/
theorem single_zero_degree_ge_finite {α : Type*} [Fintype α]
    (p : P α) (target : α → K)
    (h : ∀ x, MvPolynomial.eval x p = if x = target then 0 else 1) :
    Fintype.card α ≤ p.totalDegree := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let t : Fin (Fintype.card α) → K := fun i => target (e.symm i)
  have ht : ∀ x, MvPolynomial.eval x (MvPolynomial.rename e p) =
      if x = t then 0 else 1 := by
    intro x
    rw [MvPolynomial.eval_rename]
    have he : (x ∘ e = target) ↔ x = t := by
      constructor
      · intro hh
        funext i
        have hi := congrFun hh (e.symm i)
        simpa [Function.comp_def, t] using hi
      · intro hh
        subst x
        funext i
        simp [Function.comp_def, t]
    rw [h (x ∘ e)]
    simp only [he]
  have hd := single_zero_degree_ge (MvPolynomial.rename e p) t ht
  exact hd.trans (MvPolynomial.totalDegree_rename_le e p)

/-- For a linear certificate, if one source is supported at a single
Boolean point and the remaining source terms vanish there, their sum has
full Boolean-cube degree. -/
theorem linear_exception_degree {α : Type*} [Fintype α]
    (q g rest : P α) (target : α → K) (d : ℕ)
    (hspecial : ∀ x, x ≠ target → MvPolynomial.eval x g = 0)
    (hzero : MvPolynomial.eval target rest = 0)
    (hidentity : ∀ x, MvPolynomial.eval x (q * g + rest) = 1)
    (hbound : rest.totalDegree ≤ d) :
    Fintype.card α ≤ d := by
  have hrest : ∀ x, MvPolynomial.eval x rest = if x = target then 0 else 1 := by
    intro x
    by_cases hx : x = target
    · subst x
      simpa using hzero
    · have hg := hspecial x hx
      have hi := hidentity x
      simpa [map_add, map_mul, hg, hx] using hi
  exact (single_zero_degree_ge_finite rest target hrest).trans hbound

private theorem monomial_subst_degree {α β : Type*}
    (a : α → P β) (ha : ∀ i, (a i).totalDegree ≤ 1)
    (e : α →₀ ℕ) (c : K) :
    (MvPolynomial.aeval a (MvPolynomial.monomial e c)).totalDegree ≤
      e.sum (fun _ t => t) := by
  rw [MvPolynomial.aeval_monomial]
  apply (MvPolynomial.totalDegree_mul _ _).trans
  simp only [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd e.support (fun i => a i ^ e i)).trans ?_
  rw [Finsupp.sum]
  apply Finset.sum_le_sum
  intro i _
  refine (MvPolynomial.totalDegree_pow ..).trans ?_
  simpa using (Nat.mul_le_mul_left (e i) (ha i))

/-- Substitution of affine polynomials cannot increase total degree. -/
theorem affine_subst_degree {α β : Type*}
    (a : α → P β) (ha : ∀ i, (a i).totalDegree ≤ 1) (p : P α) :
    (MvPolynomial.aeval a p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro e he
  exact (monomial_subst_degree a ha e _).trans (MvPolynomial.le_totalDegree he)

private theorem eval_after_subst {α β : Type*} (a : α → P β)
    (x : β → K) (p : P α) :
    MvPolynomial.eval x (MvPolynomial.aeval a p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (a i)) p := by
  have h : (MvPolynomial.aeval x).comp (MvPolynomial.aeval a) =
      MvPolynomial.aeval (fun i => MvPolynomial.aeval x (a i)) := by
    ext i
    simp
  simpa only [AlgHom.comp_apply, MvPolynomial.aeval_eq_eval] using DFunLike.congr_fun h p

noncomputable def fullImage {n : ℕ} {σ : Type*} (a : σ → P (Fin n)) :
    Fin n ⊕ σ → P (Fin n) := Sum.elim MvPolynomial.X a

noncomputable def zeroImage {n : ℕ} {σ : Type*} :
    Fin n ⊕ σ → P (Fin n) := Sum.elim MvPolynomial.X (fun _ => 0)

noncomputable def maskedImage {n : ℕ} {σ : Type*} [DecidableEq σ]
    (special : σ) (a : σ → P (Fin n)) :
    Fin n ⊕ σ → P (Fin n) :=
  Sum.elim MvPolynomial.X (fun i => if i = special then 0 else a i)

/-- A general nonlinear source-degree lower bound. If all ordinary source
images are affine and vanish at one Boolean point, while the remaining source
image vanishes away from that point, every certificate satisfying both IPS
identities has degree at least the number of input variables. -/
theorem one_exception_source_degree_ge {n : ℕ} {σ : Type*} [DecidableEq σ]
    (special : σ) (a : σ → P (Fin n)) (target : Fin n → K)
    (H : P (Fin n ⊕ σ))
    (ha : ∀ i, i ≠ special → (a i).totalDegree ≤ 1)
    (hzero : ∀ i, i ≠ special → MvPolynomial.eval target (a i) = 0)
    (hspecial : ∀ x, x ≠ target → MvPolynomial.eval x (a special) = 0)
    (hweak : MvPolynomial.aeval (zeroImage (σ := σ)) H = 0)
    (hstrong : ∀ x, MvPolynomial.eval x (MvPolynomial.aeval (fullImage a) H) = 1) :
    n ≤ H.totalDegree := by
  classical
  let q := MvPolynomial.aeval (maskedImage special a) H
  have hq : ∀ x, MvPolynomial.eval x q = if x = target then 0 else 1 := by
    intro x
    by_cases hx : x = target
    · subst x
      have heq : MvPolynomial.eval target q =
          MvPolynomial.eval target (MvPolynomial.aeval (zeroImage (σ := σ)) H) := by
        dsimp [q]
        rw [eval_after_subst, eval_after_subst]
        apply congrArg (fun assignment => MvPolynomial.eval assignment H)
        funext v
        cases v with
        | inl i => rfl
        | inr i =>
          by_cases hi : i = special
          · simp [maskedImage, zeroImage, hi]
          · simp [maskedImage, zeroImage, hi, hzero i hi]
      simp [heq, hweak]
    · have heq : MvPolynomial.eval x q =
          MvPolynomial.eval x (MvPolynomial.aeval (fullImage a) H) := by
        dsimp [q]
        rw [eval_after_subst, eval_after_subst]
        apply congrArg (fun assignment => MvPolynomial.eval assignment H)
        funext v
        cases v with
        | inl i => rfl
        | inr i =>
          by_cases hi : i = special
          · subst i
            simp [maskedImage, fullImage, hspecial x hx]
          · simp [maskedImage, fullImage, hi]
      simp [heq, hstrong x, hx]
  have hd : q.totalDegree ≤ H.totalDegree := by
    apply affine_subst_degree
    intro v
    cases v with
    | inl i => simp [maskedImage]
    | inr i =>
      by_cases hi : i = special
      · simp [maskedImage, hi]
      · simpa [maskedImage, hi] using ha i hi
  exact (single_zero_degree_ge q target hq).trans hd

/-- Restrict the input variables while retaining all source variables. -/
noncomputable def restrictionImage {α σ : Type*} {n : ℕ}
    (ρ : α → P (Fin n)) : α ⊕ σ → P (Fin n ⊕ σ) :=
  Sum.elim
    (fun i => MvPolynomial.aeval
      (fun j : Fin n => MvPolynomial.X (Sum.inl j : Fin n ⊕ σ)) (ρ i))
    (fun i => MvPolynomial.X (Sum.inr i : Fin n ⊕ σ))

private theorem evaluate_embedded {σ : Type*} {n : ℕ}
    (a : Fin n ⊕ σ → P (Fin n))
    (ha : ∀ i, a (Sum.inl i) = MvPolynomial.X i) (p : P (Fin n)) :
    MvPolynomial.aeval (R := K) a
      (MvPolynomial.aeval (R := K)
        (fun i : Fin n => MvPolynomial.X (Sum.inl i : Fin n ⊕ σ)) p) = p := by
  have h : (MvPolynomial.aeval (R := K) a).comp
      (MvPolynomial.aeval (R := K)
        (fun i : Fin n => (MvPolynomial.X (Sum.inl i : Fin n ⊕ σ) : P (Fin n ⊕ σ)))) =
      AlgHom.id K (P (Fin n)) := by
    ext i
    simp [ha]
  simpa only [AlgHom.comp_apply, AlgHom.id_apply] using DFunLike.congr_fun h p

theorem restriction_degree_le {α σ : Type*} {n : ℕ}
    (ρ : α → P (Fin n)) (hρ : ∀ i, (ρ i).totalDegree ≤ 1) (H : P (α ⊕ σ)) :
    (MvPolynomial.aeval (restrictionImage (σ := σ) ρ) H).totalDegree ≤ H.totalDegree := by
  apply affine_subst_degree
  intro v
  cases v with
  | inl i =>
    change (MvPolynomial.aeval
      (fun j : Fin n => MvPolynomial.X (Sum.inl j : Fin n ⊕ σ)) (ρ i)).totalDegree ≤ 1
    exact (affine_subst_degree _ (by intro j; simp) (ρ i)).trans (hρ i)
  | inr i => simp [restrictionImage]

theorem restriction_weak {α σ : Type*} {n : ℕ}
    (ρ : α → P (Fin n)) (H : P (α ⊕ σ))
    (hweak : MvPolynomial.aeval (originalZeroImage (σ := σ)) H = 0) :
    MvPolynomial.aeval (zeroImage (σ := σ))
      (MvPolynomial.aeval (restrictionImage (σ := σ) ρ) H) = 0 := by
  have heq : (MvPolynomial.aeval (zeroImage (σ := σ))).comp
      (MvPolynomial.aeval (restrictionImage (σ := σ) ρ)) =
      (MvPolynomial.aeval ρ).comp
        (MvPolynomial.aeval (originalZeroImage (σ := σ))) := by
    ext v
    cases v with
    | inl i =>
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, restrictionImage, Sum.elim_inl]
      rw [evaluate_embedded _ (by intro j; rfl)]
      simp [originalZeroImage]
    | inr i => simp [restrictionImage, zeroImage, originalZeroImage]
  have hv := DFunLike.congr_fun heq H
  simp only [AlgHom.comp_apply] at hv
  rw [hv, hweak, map_zero]

theorem restriction_strong {α σ : Type*} {n : ℕ}
    (ρ : α → P (Fin n)) (a : σ → P α) (H : P (α ⊕ σ))
    (hstrong : MvPolynomial.aeval (originalFullImage a) H = 1) :
    MvPolynomial.aeval (fullImage (fun i => MvPolynomial.aeval ρ (a i)))
      (MvPolynomial.aeval (restrictionImage (σ := σ) ρ) H) = 1 := by
  have heq : (MvPolynomial.aeval (fullImage (fun i => MvPolynomial.aeval ρ (a i)))).comp
      (MvPolynomial.aeval (restrictionImage (σ := σ) ρ)) =
      (MvPolynomial.aeval ρ).comp (MvPolynomial.aeval (originalFullImage a)) := by
    ext v
    cases v with
    | inl i =>
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, restrictionImage, Sum.elim_inl]
      rw [evaluate_embedded _ (by intro j; rfl)]
      simp [originalFullImage]
    | inr i => simp [restrictionImage, fullImage, originalFullImage]
  have hv := DFunLike.congr_fun heq H
  simp only [AlgHom.comp_apply] at hv
  rw [hv, hstrong, map_one]

/-- A restriction can use simpler source images that agree on the Boolean
cube. In particular Boolean-axiom images may be replaced by zero. -/
theorem restricted_source_degree_ge {α σ : Type*} [DecidableEq σ] {n : ℕ}
    (ρ : α → P (Fin n)) (hρ : ∀ i, (ρ i).totalDegree ≤ 1)
    (original : σ → P α) (simple : σ → P (Fin n)) (special : σ)
    (target : Fin n → K) (H : P (α ⊕ σ))
    (heval : ∀ i x, MvPolynomial.eval x (MvPolynomial.aeval ρ (original i)) =
      MvPolynomial.eval x (simple i))
    (ha : ∀ i, i ≠ special → (simple i).totalDegree ≤ 1)
    (hzero : ∀ i, i ≠ special → MvPolynomial.eval target (simple i) = 0)
    (hspecial : ∀ x, x ≠ target → MvPolynomial.eval x (simple special) = 0)
    (hweak : MvPolynomial.aeval (originalZeroImage (σ := σ)) H = 0)
    (hstrong : MvPolynomial.aeval (originalFullImage original) H = 1) :
    n ≤ H.totalDegree := by
  let q := MvPolynomial.aeval (restrictionImage (σ := σ) ρ) H
  have hw : MvPolynomial.aeval (zeroImage (σ := σ)) q = 0 :=
    restriction_weak ρ H hweak
  have hs : ∀ x, MvPolynomial.eval x (MvPolynomial.aeval (fullImage simple) q) = 1 := by
    intro x
    have hcongr :
        MvPolynomial.eval x (MvPolynomial.aeval (fullImage simple) q) =
        MvPolynomial.eval x
          (MvPolynomial.aeval
            (fullImage (fun i => MvPolynomial.aeval ρ (original i))) q) := by
      conv_lhs => rw [eval_after_subst]
      conv_rhs => rw [eval_after_subst]
      apply congrArg (fun assignment => MvPolynomial.eval assignment q)
      funext v
      cases v with
      | inl i => rfl
      | inr i => simpa [fullImage] using (heval i x).symm
    rw [hcongr]
    simp [q, restriction_strong ρ original H hstrong]
  have hl := one_exception_source_degree_ge special simple target q ha hzero hspecial hw hs
  exact hl.trans (restriction_degree_le ρ hρ H)

end BooleanCubeDegree

namespace SinglePointIPS

open MvPolynomial BooleanCubeDegree
open scoped BigOperators

/-- Source images for `xᵢ = 1` together with `∏ xᵢ = 0`. -/
noncomputable def sourceImages {n : ℕ} : Option (Fin n) → P (Fin n)
  | none => ∏ i : Fin n, MvPolynomial.X i
  | some i => 1 + MvPolynomial.X i

/-- The all-one assignment. -/
def target {n : ℕ} : Fin n → K := fun _ => 1

/-- Every source certificate for the product contradiction has degree at
least the number of input variables. The strong identity is only needed
on Boolean assignments. -/
theorem source_degree_lower {n : ℕ} (H : P (Fin n ⊕ Option (Fin n)))
    (hweak : MvPolynomial.aeval (zeroImage (σ := Option (Fin n))) H = 0)
    (hstrong : ∀ x, MvPolynomial.eval x (MvPolynomial.aeval (fullImage sourceImages) H) = 1) :
    n ≤ H.totalDegree := by
  classical
  apply one_exception_source_degree_ge none sourceImages target H
  · intro i hi
    cases i with
    | none => exact (hi rfl).elim
    | some i =>
      change (1 + MvPolynomial.X i : P (Fin n)).totalDegree ≤ 1
      exact (MvPolynomial.totalDegree_add 1 (MvPolynomial.X i)).trans (by simp)
  · intro i hi
    cases i with
    | none => exact (hi rfl).elim
    | some i => simp [sourceImages, target, CharTwo.add_self_eq_zero]
  · intro x hx
    have hex : ∃ i : Fin n, x i ≠ 1 := by
      by_contra h
      apply hx
      funext i
      by_contra hi
      exact h ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hex
    have h01 : ∀ z : K, z = 0 ∨ z = 1 := by decide
    have hi0 : x i = 0 := (h01 (x i)).resolve_right hi
    simp only [sourceImages, map_prod, MvPolynomial.eval_X]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi0
  · exact hweak
  · exact hstrong

/-- A source certificate matching the lower bound for nonempty products. -/
noncomputable def certificate {n : ℕ} : P (Fin n ⊕ Option (Fin n)) :=
  1 + MvPolynomial.X (Sum.inr none) +
    ∏ i : Fin n, (1 + MvPolynomial.X (Sum.inr (some i)))

theorem certificate_weak {n : ℕ} :
    MvPolynomial.aeval (zeroImage (σ := Option (Fin n))) certificate = 0 := by
  simp [certificate, zeroImage, CharTwo.add_self_eq_zero]

theorem certificate_strong {n : ℕ} :
    MvPolynomial.aeval (fullImage sourceImages) (certificate (n := n)) = 1 := by
  have h (i : Fin n) :
      (1 : P (Fin n)) + (1 + MvPolynomial.X i) = MvPolynomial.X i :=
    CharTwo.add_cancel_left 1 (MvPolynomial.X i)
  simp only [certificate, map_add, map_one, MvPolynomial.aeval_X, fullImage,
    Sum.elim_inr, sourceImages, map_prod, h]
  exact CharTwo.add_cancel_right 1 (∏ i : Fin n, MvPolynomial.X i)

theorem certificate_degree_upper {n : ℕ} (hn : 1 ≤ n) :
    (certificate (n := n)).totalDegree ≤ n := by
  have hunit (i : Fin n) :
      (1 + MvPolynomial.X (Sum.inr (some i)) :
        P (Fin n ⊕ Option (Fin n))).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add 1 _).trans (by simp)
  have hprod :
      (∏ i : Fin n, (1 + MvPolynomial.X (Sum.inr (some i)) :
        P (Fin n ⊕ Option (Fin n)))).totalDegree ≤ n := by
    refine (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans ?_
    calc
      (∑ i : Fin n, (1 + MvPolynomial.X (Sum.inr (some i)) :
        P (Fin n ⊕ Option (Fin n))).totalDegree) ≤
          ∑ _i : Fin n, 1 := by
            apply Finset.sum_le_sum
            intro i _
            exact hunit i
      _ = n := by simp
  have hbase :
      (1 + MvPolynomial.X (Sum.inr none) :
        P (Fin n ⊕ Option (Fin n))).totalDegree ≤ n :=
    ((MvPolynomial.totalDegree_add 1 _).trans (by simp)).trans hn
  change ((1 + MvPolynomial.X (Sum.inr none)) +
    ∏ i : Fin n, (1 + MvPolynomial.X (Sum.inr (some i)) :
      P (Fin n ⊕ Option (Fin n)))).totalDegree ≤ n
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le hbase hprod)

/-- Exact source degree for the specified product contradiction. -/
theorem exact_source_degree {n : ℕ} (hn : 1 ≤ n) :
    (∃ H : P (Fin n ⊕ Option (Fin n)),
      MvPolynomial.aeval (zeroImage (σ := Option (Fin n))) H = 0 ∧
      MvPolynomial.aeval (fullImage sourceImages) H = 1 ∧ H.totalDegree ≤ n) ∧
    (∀ H : P (Fin n ⊕ Option (Fin n)),
      MvPolynomial.aeval (zeroImage (σ := Option (Fin n))) H = 0 →
      (∀ x, MvPolynomial.eval x (MvPolynomial.aeval (fullImage sourceImages) H) = 1) →
      n ≤ H.totalDegree) := by
  constructor
  · exact ⟨certificate, certificate_weak, certificate_strong, certificate_degree_upper hn⟩
  · exact source_degree_lower

end SinglePointIPS

namespace TransitiveChainLower

open MvPolynomial BooleanCubeDegree
open scoped BigOperators

/-- Keep the first node of each chain and set the others to one; complement
the sink variable so the distinguished point is all ones. -/
noncomputable def restrict {h : ℕ} {len : Fin h → ℕ} :
    Var len → P (Fin (h + 1))
  | none => 1 + MvPolynomial.X 0
  | some ⟨i, j⟩ => if j.val = 0 then MvPolynomial.X i.succ else 1

/-- Boolean-equivalent simplified source images after the restriction. -/
noncomputable def simpleSources {h : ℕ} {len : Fin h → ℕ} :
    Slot len → P (Fin (h + 1))
  | .sink => ∏ i : Fin (h + 1), MvPolynomial.X i
  | .sinkUnit => 1 + MvPolynomial.X 0
  | .edge i j => if j.val = 0 then 1 + MvPolynomial.X i.succ else 0
  | .boolean _ => 0

theorem restrict_affine {h : ℕ} {len : Fin h → ℕ} (v : Var len) :
    (restrict v).totalDegree ≤ 1 := by
  cases v with
  | none =>
    exact (MvPolynomial.totalDegree_add 1 (MvPolynomial.X 0)).trans (by simp)
  | some v =>
    rcases v with ⟨i, j⟩
    by_cases hj : j.val = 0 <;> simp [restrict, hj]

private theorem restricted_chain_product {h : ℕ} {len : Fin h → ℕ}
    (hn : ∀ i, 0 < len i) (i : Fin h) :
    (∏ j : Fin (len i), restrict (node i j)) = MvPolynomial.X i.succ := by
  classical
  let first : Fin (len i) := ⟨0, hn i⟩
  rw [Finset.prod_eq_single first]
  · simp [first, restrict, node]
  · intro j _ hj
    have hj0 : j.val ≠ 0 := by
      intro hz
      apply hj
      apply Fin.ext
      simpa [first] using hz
    simp [restrict, node, hj0]
  · simp

/-- Restriction preserves every source on Boolean evaluations; Boolean
source terms become zero. -/
theorem restricted_sources_eval {h : ℕ} (len : Fin h → ℕ)
    (hn : ∀ i, 0 < len i) (s : Slot len) (x : Fin (h + 1) → K) :
    MvPolynomial.eval x (MvPolynomial.aeval restrict (sources len s)) =
      MvPolynomial.eval x (simpleSources s) := by
  classical
  cases s with
  | sink =>
    have he : MvPolynomial.aeval restrict (sources len .sink) =
        simpleSources (Slot.sink : Slot len) := by
      simp only [sources, map_mul, map_add, map_one, map_prod, MvPolynomial.aeval_X]
      change (1 + (1 + MvPolynomial.X 0)) *
        (∏ i : Fin h, ∏ j : Fin (len i), restrict (node i j)) =
          ∏ i : Fin (h + 1), MvPolynomial.X i
      rw [CharTwo.add_cancel_left]
      simp only [restricted_chain_product hn]
      rw [Fin.prod_univ_succ]
    rw [he]
  | sinkUnit => simp [sources, simpleSources, restrict]
  | edge i j =>
    by_cases hj : j.val = 0
    · simp [sources, simpleSources, restrict, node, hj]
    · simp [sources, simpleSources, restrict, node, hj, CharTwo.add_self_eq_zero]
  | boolean v =>
    have hb : ∀ z : K, z ^ 2 + z = 0 := by decide
    simpa [sources, simpleSources] using hb (MvPolynomial.eval x (restrict v))

private theorem product_zero_off_target {n : ℕ} (x : Fin n → K)
    (hx : x ≠ SinglePointIPS.target) :
    MvPolynomial.eval x (∏ i : Fin n, MvPolynomial.X i) = 0 := by
  classical
  have hex : ∃ i : Fin n, x i ≠ 1 := by
    by_contra h
    apply hx
    funext i
    by_contra hi
    exact h ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hex
  have h01 : ∀ z : K, z = 0 ∨ z = 1 := by decide
  have hi0 : x i = 0 := (h01 (x i)).resolve_right hi
  simp only [map_prod, MvPolynomial.eval_X]
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi0

/-- For the actual clause encoding, arbitrary (including nonlinear) IPS
certificates have source degree at least the number of chains plus one. -/
theorem source_degree_lower {h : ℕ} (len : Fin h → ℕ)
    (hn : ∀ i, 0 < len i) (H : P (Var len ⊕ Slot len))
    (hweak : MvPolynomial.aeval (originalZeroImage (σ := Slot len)) H = 0)
    (hstrong : MvPolynomial.aeval (originalFullImage (sources len)) H = 1) :
    h + 1 ≤ H.totalDegree := by
  classical
  apply restricted_source_degree_ge restrict restrict_affine (sources len)
    simpleSources Slot.sink SinglePointIPS.target H
  · exact restricted_sources_eval len hn
  · intro s hs
    cases s with
    | sink => exact (hs rfl).elim
    | sinkUnit =>
      exact (MvPolynomial.totalDegree_add 1 (MvPolynomial.X 0)).trans (by simp)
    | edge i j =>
      by_cases hj : j.val = 0
      · simp only [simpleSources, hj, if_true]
        exact (MvPolynomial.totalDegree_add 1 (MvPolynomial.X i.succ)).trans (by simp)
      · simp [simpleSources, hj]
    | boolean v => simp [simpleSources]
  · intro s hs
    cases s with
    | sink => exact (hs rfl).elim
    | sinkUnit => simp [simpleSources, SinglePointIPS.target, CharTwo.add_self_eq_zero]
    | edge i j =>
      by_cases hj : j.val = 0 <;>
        simp [simpleSources, SinglePointIPS.target, hj, CharTwo.add_self_eq_zero]
    | boolean v => simp [simpleSources]
  · intro x hx
    exact product_zero_off_target x hx
  · exact hweak
  · exact hstrong

private theorem chain_telescope {R : Type*} [CommRing R] [CharP R 2]
    (n : ℕ) (x : Fin n → R) :
    (∑ j : Fin n, (1 + x j) *
        ∏ k : Fin n, if k.val < j.val then x k else 1) =
      1 + ∏ j : Fin n, x j := by
  classical
  induction n with
  | zero => simp [CharTwo.add_self_eq_zero]
  | succ n ih =>
    have hp0 :
        (∏ k : Fin (n + 1), if k.val < (0 : Fin (n + 1)).val then x k else 1) = 1 := by
      simp
    have hps (j : Fin n) :
        (∏ k : Fin (n + 1), if k.val < j.succ.val then x k else 1) =
          x 0 * ∏ k : Fin n, if k.val < j.val then x k.succ else 1 := by
      rw [Fin.prod_univ_succ]
      simp
    calc
      (∑ j : Fin (n + 1), (1 + x j) *
          ∏ k : Fin (n + 1), if k.val < j.val then x k else 1) =
          (1 + x 0) + x 0 *
            (∑ j : Fin n, (1 + x j.succ) *
              ∏ k : Fin n, if k.val < j.val then x k.succ else 1) := by
        rw [Fin.sum_univ_succ]
        simp only [hp0, mul_one, hps, Finset.mul_sum]
        apply congrArg ((1 + x 0) + ·)
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = (1 + x 0) + x 0 * (1 + ∏ j : Fin n, x j.succ) := by
        rw [ih (fun j => x j.succ)]
      _ = 1 + (x 0 + x 0) + x 0 * (∏ j : Fin n, x j.succ) := by ring
      _ = 1 + x 0 * (∏ j : Fin n, x j.succ) := by
        simp [CharTwo.add_self_eq_zero]
      _ = 1 + ∏ j : Fin (n + 1), x j := by rw [Fin.prod_univ_succ]

private def omitAt {R : Type*} [One R] {h : ℕ} (m : Fin h) (x : Fin h → R)
    (i : Fin h) : R := if i = m then 1 else x i

private def orderedRest {R : Type*} [CommMonoid R] {h : ℕ}
    (m : Fin h) (x : Fin h → R) (i : Fin h) : R :=
  if i = m then ∏ k : Fin h, omitAt m x k
  else ∏ k : Fin h, if k.val < i.val then omitAt m x k else 1

/-- The product telescope may process any selected component last. -/
private theorem reorder_telescope {R : Type*} [CommRing R] [CharP R 2]
    {h : ℕ} (m : Fin h) (x : Fin h → R) :
    (∑ i : Fin h, (1 + x i) * orderedRest m x i) =
      1 + ∏ i : Fin h, x i := by
  classical
  let y : Fin h → R := omitAt m x
  let p : R := ∏ k : Fin h, y k
  let pre : Fin h → R := fun i =>
    ∏ k : Fin h, if k.val < i.val then y k else 1
  have hy : y m = 1 := by simp [y, omitAt]
  have hp : p * x m = ∏ k : Fin h, x k := by
    calc
      p * x m = (∏ k ∈ Finset.univ.erase m, y k) * x m := by
        dsimp [p]
        rw [Finset.prod_erase Finset.univ hy]
      _ = (∏ k ∈ Finset.univ.erase m, x k) * x m := by
        congr 1
        apply Finset.prod_congr rfl
        intro k hk
        have hne : k ≠ m := (Finset.mem_erase.mp hk).1
        simp [y, omitAt, hne]
      _ = ∏ k : Fin h, x k :=
        Finset.prod_erase_mul Finset.univ x (Finset.mem_univ m)
  have ht : (∑ i : Fin h, (1 + y i) * pre i) = 1 + p := by
    simpa [pre, p] using chain_telescope h y
  have heach (i : Fin h) :
      (1 + x i) * orderedRest m x i =
        (1 + y i) * pre i + if i = m then p * (1 + x m) else 0 := by
    by_cases hi : i = m
    · subst i
      simp [orderedRest, y, omitAt, p, hy, CharTwo.add_self_eq_zero, mul_comm]
    · simp [orderedRest, y, omitAt, pre, hi]
  calc
    (∑ i : Fin h, (1 + x i) * orderedRest m x i) =
        ∑ i : Fin h, ((1 + y i) * pre i + if i = m then p * (1 + x m) else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      exact heach i
    _ = (∑ i : Fin h, (1 + y i) * pre i) + p * (1 + x m) := by
      simp [Finset.sum_add_distrib]
    _ = (1 + p) + p * (1 + x m) := by rw [ht]
    _ = 1 + (p + p) + p * x m := by ring
    _ = 1 + p * x m := by simp [CharTwo.add_self_eq_zero]
    _ = 1 + ∏ k : Fin h, x k := by rw [hp]

/-- Explicit source certificate for the transitive-chain contradiction. -/
noncomputable def certificate {h : ℕ} (len : Fin h → ℕ) :
    P (Var len ⊕ Slot len) :=
  1 + MvPolynomial.X (Sum.inr Slot.sink) +
    (1 + MvPolynomial.X (Sum.inr Slot.sinkUnit)) *
      ∏ i : Fin h, (1 + ∑ j : Fin (len i),
        MvPolynomial.X (Sum.inr (Slot.edge i j)))

theorem certificate_weak {h : ℕ} (len : Fin h → ℕ) :
    MvPolynomial.aeval (originalZeroImage (σ := Slot len)) (certificate len) = 0 := by
  simp [certificate, originalZeroImage, CharTwo.add_self_eq_zero]

theorem certificate_strong {h : ℕ} (len : Fin h → ℕ) :
    MvPolynomial.aeval (originalFullImage (sources len)) (certificate len) = 1 := by
  have hchain (i : Fin h) :
      (∑ j : Fin (len i), sources len (Slot.edge i j)) =
        1 + ∏ j : Fin (len i), MvPolynomial.X (node i j) := by
    simpa only [sources] using
      (chain_telescope (len i) (fun j => (MvPolynomial.X (node i j) : P (Var len))))
  have hfactor (i : Fin h) :
      1 + (∑ j : Fin (len i), sources len (Slot.edge i j)) =
        ∏ j : Fin (len i), MvPolynomial.X (node i j) := by
    rw [hchain]
    exact CharTwo.add_cancel_left 1 _
  simp only [certificate, map_add, map_mul, map_one, map_prod, map_sum,
    MvPolynomial.aeval_X, originalFullImage, Sum.elim_inr]
  change 1 + sources len Slot.sink +
    (1 + sources len Slot.sinkUnit) *
      ∏ i : Fin h, (1 + ∑ j : Fin (len i), sources len (Slot.edge i j)) = 1
  simp only [hfactor]
  change 1 + ((1 + MvPolynomial.X none) *
      ∏ i : Fin h, ∏ j : Fin (len i), MvPolynomial.X (node i j)) +
    ((1 + MvPolynomial.X none) *
      ∏ i : Fin h, ∏ j : Fin (len i), MvPolynomial.X (node i j)) = 1
  exact CharTwo.add_cancel_right 1 _

theorem certificate_degree_upper {h : ℕ} (len : Fin h → ℕ) :
    (certificate len).totalDegree ≤ h + 1 := by
  have hedge (i : Fin h) :
      (∑ j : Fin (len i), MvPolynomial.X (Sum.inr (Slot.edge i j)) :
        P (Var len ⊕ Slot len)).totalDegree ≤ 1 := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro j _
    simp
  have hfactor (i : Fin h) :
      (1 + ∑ j : Fin (len i), MvPolynomial.X (Sum.inr (Slot.edge i j)) :
        P (Var len ⊕ Slot len)).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add 1 _).trans (by simpa using hedge i)
  have hprod :
      (∏ i : Fin h, (1 + ∑ j : Fin (len i), MvPolynomial.X (Sum.inr (Slot.edge i j)) :
        P (Var len ⊕ Slot len))).totalDegree ≤ h := by
    refine (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans ?_
    calc
      (∑ i : Fin h, (1 + ∑ j : Fin (len i), MvPolynomial.X (Sum.inr (Slot.edge i j)) :
        P (Var len ⊕ Slot len)).totalDegree) ≤ ∑ _i : Fin h, 1 := by
          apply Finset.sum_le_sum
          intro i _
          exact hfactor i
      _ = h := by simp
  have hsink :
      (1 + MvPolynomial.X (Sum.inr (Slot.sinkUnit : Slot len)) :
        P (Var len ⊕ Slot len)).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add 1 _).trans (by simp)
  have hbase :
      (1 + MvPolynomial.X (Sum.inr (Slot.sink : Slot len)) :
        P (Var len ⊕ Slot len)).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add 1 _).trans (by simp)
  change ((1 + MvPolynomial.X (Sum.inr Slot.sink)) +
    (1 + MvPolynomial.X (Sum.inr Slot.sinkUnit)) *
      ∏ i : Fin h, (1 + ∑ j : Fin (len i),
        MvPolynomial.X (Sum.inr (Slot.edge i j)))).totalDegree ≤ h + 1
  have hm := MvPolynomial.totalDegree_mul
    (1 + MvPolynomial.X (Sum.inr (Slot.sinkUnit : Slot len)) : P (Var len ⊕ Slot len))
    (∏ i : Fin h, (1 + ∑ j : Fin (len i),
      MvPolynomial.X (Sum.inr (Slot.edge i j))) : P (Var len ⊕ Slot len))
  have ha := MvPolynomial.totalDegree_add
    (1 + MvPolynomial.X (Sum.inr (Slot.sink : Slot len)) : P (Var len ⊕ Slot len))
    ((1 + MvPolynomial.X (Sum.inr (Slot.sinkUnit : Slot len))) *
      ∏ i : Fin h, (1 + ∑ j : Fin (len i),
        MvPolynomial.X (Sum.inr (Slot.edge i j))) : P (Var len ⊕ Slot len))
  omega

/-- The minimum source degree is exactly `h + 1`, with no linearity
assumption on certificates. -/
theorem exact_source_degree {h : ℕ} (len : Fin h → ℕ)
    (hn : ∀ i, 0 < len i) :
    (∃ H : P (Var len ⊕ Slot len),
      MvPolynomial.aeval (originalZeroImage (σ := Slot len)) H = 0 ∧
      MvPolynomial.aeval (originalFullImage (sources len)) H = 1 ∧
      H.totalDegree ≤ h + 1) ∧
    (∀ H : P (Var len ⊕ Slot len),
      MvPolynomial.aeval (originalZeroImage (σ := Slot len)) H = 0 →
      MvPolynomial.aeval (originalFullImage (sources len)) H = 1 →
      h + 1 ≤ H.totalDegree) := by
  constructor
  · exact ⟨certificate len, certificate_weak len, certificate_strong len,
      certificate_degree_upper len⟩
  · exact source_degree_lower len hn

/-- The sink is false everywhere on the Boolean cube except at the
contradictory all-chains-one, sink-zero assignment. -/
def originalTarget {h : ℕ} {len : Fin h → ℕ} : Var len → K
  | none => 0
  | some _ => 1

theorem sink_zero_off_target {h : ℕ} (len : Fin h → ℕ) (x : Var len → K)
    (hx : x ≠ originalTarget) :
    MvPolynomial.eval x (sources len Slot.sink) = 0 := by
  classical
  have h01 : ∀ z : K, z = 0 ∨ z = 1 := by decide
  by_cases hs : x none = 0
  · have hex : ∃ i : Fin h, ∃ j : Fin (len i), x (node i j) ≠ 1 := by
      by_contra h
      apply hx
      funext v
      cases v with
      | none => exact hs
      | some v =>
        rcases v with ⟨i, j⟩
        by_contra hj
        exact h ⟨i, j, hj⟩
    obtain ⟨i, j, hj⟩ := hex
    have hj0 : x (node i j) = 0 := (h01 (x (node i j))).resolve_right hj
    have hi0 : (∏ j : Fin (len i), x (node i j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hj0
    have hp0 : (∏ i : Fin h, ∏ j : Fin (len i), x (node i j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hi0
    simp only [sources, map_mul, map_add, map_one, map_prod, MvPolynomial.eval_X]
    rw [hp0, mul_zero]
  · have hs1 : x none = 1 := (h01 (x none)).resolve_left hs
    simp [sources, hs1, CharTwo.add_self_eq_zero]

/-- Each chain clause has total degree at most its chain length. -/
theorem edge_degree_le {h : ℕ} (len : Fin h → ℕ)
    (i : Fin h) (j : Fin (len i)) :
    (sources len (Slot.edge i j)).totalDegree ≤ len i := by
  classical
  let pred : Finset (Fin (len i)) := Finset.univ.filter (fun k => k.val < j.val)
  have hproper : pred ⊂ Finset.univ := by
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · exact Finset.subset_univ pred
    · intro he
      have hj : j ∈ pred := by rw [he]; simp
      simpa [pred] using hj
  have hcard : pred.card < len i := by
    simpa using Finset.card_lt_card hproper
  have hp :
      (∏ k : Fin (len i), if k.val < j.val then MvPolynomial.X (node i k) else 1 :
        P (Var len)).totalDegree ≤ pred.card := by
    rw [← Finset.prod_filter]
    refine (MvPolynomial.totalDegree_finsetProd pred _).trans ?_
    simp
  have hf : (1 + MvPolynomial.X (node i j) : P (Var len)).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add 1 _).trans (by simp)
  have hm := MvPolynomial.totalDegree_mul
    (1 + MvPolynomial.X (node i j) : P (Var len))
    (∏ k : Fin (len i), if k.val < j.val then MvPolynomial.X (node i k) else 1 :
      P (Var len))
  change ((1 + MvPolynomial.X (node i j)) *
    ∏ k : Fin (len i), if k.val < j.val then MvPolynomial.X (node i k) else 1).totalDegree ≤ len i
  omega

noncomputable def linearRest {h : ℕ} (len : Fin h → ℕ)
    (unit : P (Var len)) (edge : ∀ i : Fin h, Fin (len i) → P (Var len)) :
    P (Var len) :=
  unit * sources len Slot.sinkUnit +
    ∑ i : Fin h, ∑ j : Fin (len i), edge i j * sources len (Slot.edge i j)

/-- The linear-certificate lower bound. `d` bounds the degree of each
coefficient plus its source variable; Boolean sources are unrestricted. -/
theorem linear_degree_lower {h : ℕ} (len : Fin h → ℕ)
    (A d : ℕ) (hA : 1 ≤ A) (hmax : ∀ i, len i ≤ A)
    (sink unit : P (Var len))
    (edge : ∀ i : Fin h, Fin (len i) → P (Var len))
    (boolean : Var len → P (Var len))
    (hunit : unit.totalDegree + 1 ≤ d)
    (hedge : ∀ i j, (edge i j).totalDegree + 1 ≤ d)
    (hcert : sink * sources len Slot.sink + linearRest len unit edge +
      ∑ v : Var len, boolean v * sources len (Slot.boolean v) = 1) :
    (∑ i : Fin h, len i) + 2 ≤ d + A := by
  classical
  let rest := linearRest len unit edge
  have hzero : MvPolynomial.eval originalTarget rest = 0 := by
    simp [rest, linearRest, sources, originalTarget, node, CharTwo.add_self_eq_zero]
  have hid : ∀ x, MvPolynomial.eval x (sink * sources len Slot.sink + rest) = 1 := by
    intro x
    have hb : ∀ z : K, z ^ 2 + z = 0 := by decide
    have hc := congrArg (MvPolynomial.eval x) hcert
    simpa [rest, sources, hb] using hc
  have hbound : rest.totalDegree ≤ d - 1 + A := by
    have hu : (unit * sources len Slot.sinkUnit).totalDegree ≤ d - 1 + A := by
      have hd := MvPolynomial.totalDegree_mul unit (sources len Slot.sinkUnit)
      have hx : (sources len Slot.sinkUnit).totalDegree ≤ 1 := by simp [sources]
      omega
    have he : (∑ i : Fin h, ∑ j : Fin (len i),
        edge i j * sources len (Slot.edge i j)).totalDegree ≤ d - 1 + A := by
      apply MvPolynomial.totalDegree_finsetSum_le
      intro i _
      apply MvPolynomial.totalDegree_finsetSum_le
      intro j _
      have hd := MvPolynomial.totalDegree_mul (edge i j) (sources len (Slot.edge i j))
      have hc := edge_degree_le len i j
      have hm := hmax i
      have hq := hedge i j
      omega
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le hu he)
  have hl := linear_exception_degree sink (sources len Slot.sink) rest originalTarget
    (d - 1 + A) (sink_zero_off_target len) hzero hid hbound
  have hcard : Fintype.card (Var len) = 1 + ∑ i : Fin h, len i := by
    simp [Var, add_comm]
  rw [hcard] at hl
  omega

noncomputable def chainProduct {h : ℕ} (len : Fin h → ℕ) (i : Fin h) :
    P (Var len) := ∏ j : Fin (len i), MvPolynomial.X (node i j)


noncomputable def orderedEdgeCoefficients {h : ℕ} (len : Fin h → ℕ)
    (m : Fin h) : ∀ i : Fin h, Fin (len i) → P (Var len) :=
  fun i _ => (1 + MvPolynomial.X none) * orderedRest m (chainProduct len) i

/-- A linear certificate processes the selected chain last. -/
theorem ordered_linear_identity {h : ℕ} (len : Fin h → ℕ) (m : Fin h) :
    (1 : P (Var len)) * sources len Slot.sink +
      linearRest len 1 (orderedEdgeCoefficients len m) = 1 := by
  have hchain (i : Fin h) :
      (∑ j : Fin (len i), sources len (Slot.edge i j)) = 1 + chainProduct len i := by
    simpa only [sources, chainProduct] using
      (chain_telescope (len i) (fun j => (MvPolynomial.X (node i j) : P (Var len))))
  have hsum :
      (∑ i : Fin h, ∑ j : Fin (len i),
        orderedEdgeCoefficients len m i j * sources len (Slot.edge i j)) =
      (1 + MvPolynomial.X none) * (1 + ∏ i : Fin h, chainProduct len i) := by
    calc
      (∑ i : Fin h, ∑ j : Fin (len i),
          orderedEdgeCoefficients len m i j * sources len (Slot.edge i j)) =
          ∑ i : Fin h, (1 + MvPolynomial.X none) *
            ((1 + chainProduct len i) * orderedRest m (chainProduct len) i) := by
        apply Finset.sum_congr rfl
        intro i _
        calc
          (∑ j : Fin (len i), orderedEdgeCoefficients len m i j *
              sources len (Slot.edge i j)) =
              ((1 + MvPolynomial.X none) * orderedRest m (chainProduct len) i) *
                (∑ j : Fin (len i), sources len (Slot.edge i j)) := by
            simp only [orderedEdgeCoefficients, Finset.mul_sum]
          _ = (1 + MvPolynomial.X none) *
              ((1 + chainProduct len i) * orderedRest m (chainProduct len) i) := by
            rw [hchain]
            ring
      _ = (1 + MvPolynomial.X none) *
          (∑ i : Fin h, (1 + chainProduct len i) * orderedRest m (chainProduct len) i) := by
        rw [Finset.mul_sum]
      _ = (1 + MvPolynomial.X none) * (1 + ∏ i : Fin h, chainProduct len i) := by
        rw [reorder_telescope]
  have hs : sources len Slot.sink =
      (1 + MvPolynomial.X none) * ∏ i : Fin h, chainProduct len i := rfl
  have hu : sources len Slot.sinkUnit = MvPolynomial.X none := rfl
  simp only [linearRest, one_mul, hs, hu, hsum]
  let s : P (Var len) := MvPolynomial.X none
  let p : P (Var len) := ∏ i : Fin h, chainProduct len i
  change (1 + s) * p + (s + (1 + s) * (1 + p)) = 1
  calc
    (1 + s) * p + (s + (1 + s) * (1 + p)) =
      1 + (s + s) + ((1 + s) * p + (1 + s) * p) := by ring
    _ = 1 := by simp [CharTwo.add_self_eq_zero]

theorem remaining_add_length {h : ℕ} (len : Fin h → ℕ) (m : Fin h) :
    remainingLength len m + len m = ∑ i : Fin h, len i := by
  classical
  have hs : remainingLength len m = ∑ i ∈ Finset.univ.erase m, len i := by
    unfold remainingLength
    calc
      (∑ i : Fin h, if i = m then 0 else len i) =
          ∑ i ∈ Finset.univ.erase m, (if i = m then 0 else len i) := by
        symm
        apply Finset.sum_erase
        simp
      _ = ∑ i ∈ Finset.univ.erase m, len i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hne : i ≠ m := (Finset.mem_erase.mp hi).1
        simp [hne]
  rw [hs]
  exact Finset.sum_erase_add Finset.univ len (Finset.mem_univ m)

theorem ordered_edge_degree_bound {h : ℕ} (len : Fin h → ℕ) (m i : Fin h)
    (j : Fin (len i)) :
    (orderedEdgeCoefficients len m i j).totalDegree + 1 ≤ remainingLength len m + 2 := by
  classical
  let bound : Fin h → ℕ := fun k => if k = m then 0 else len k
  have hc (k : Fin h) : (chainProduct len k).totalDegree ≤ len k := by
    unfold chainProduct
    refine (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans ?_
    simp
  have ho (k : Fin h) : (omitAt m (chainProduct len) k).totalDegree ≤ bound k := by
    by_cases hk : k = m
    · simp [omitAt, bound, hk]
    · simpa [omitAt, bound, hk] using hc k
  have hp : (∏ k : Fin h, omitAt m (chainProduct len) k).totalDegree ≤
      remainingLength len m := by
    refine (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans ?_
    change (∑ k : Fin h, (omitAt m (chainProduct len) k).totalDegree) ≤ ∑ k : Fin h, bound k
    exact Finset.sum_le_sum (fun k _ => ho k)
  have hpre : (∏ k : Fin h,
      if k.val < i.val then omitAt m (chainProduct len) k else 1).totalDegree ≤
      remainingLength len m := by
    refine (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans ?_
    change (∑ k : Fin h,
      (if k.val < i.val then omitAt m (chainProduct len) k else 1).totalDegree) ≤
        ∑ k : Fin h, bound k
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : k.val < i.val
    · simpa [hk] using ho k
    · simp only [if_neg hk, MvPolynomial.totalDegree_one]
      exact Nat.zero_le _
  have hr : (orderedRest m (chainProduct len) i).totalDegree ≤ remainingLength len m := by
    unfold orderedRest
    split_ifs with hi
    · exact hp
    · exact hpre
  have hs : (1 + MvPolynomial.X none : P (Var len)).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add 1 _).trans (by simp)
  have hm := MvPolynomial.totalDegree_mul
    (1 + MvPolynomial.X none : P (Var len)) (orderedRest m (chainProduct len) i)
  change ((1 + MvPolynomial.X none) * orderedRest m (chainProduct len) i).totalDegree + 1 ≤
    remainingLength len m + 2
  omega

/-- Coefficient-wise source-degree budget for a linear IPS certificate. -/
def LinearBudget {h : ℕ} (len : Fin h → ℕ) (d : ℕ) : Prop :=
  ∃ (sink unit : P (Var len))
    (edge : ∀ i : Fin h, Fin (len i) → P (Var len))
    (boolean : Var len → P (Var len)),
    sink.totalDegree + 1 ≤ d ∧ unit.totalDegree + 1 ≤ d ∧
    (∀ i j, (edge i j).totalDegree + 1 ≤ d) ∧
    (∀ v, (boolean v).totalDegree + 1 ≤ d) ∧
    sink * sources len Slot.sink + linearRest len unit edge +
      ∑ v : Var len, boolean v * sources len (Slot.boolean v) = 1

/-- When `m` indexes a longest nonempty chain, linear IPS has the exact
coefficient-wise source degree `sum(len) - len(m) + 2`. -/
theorem linear_exact {h : ℕ} (len : Fin h → ℕ) (m : Fin h)
    (hm : 1 ≤ len m) (hmax : ∀ i, len i ≤ len m) :
    LinearBudget len (remainingLength len m + 2) ∧
      ∀ d, LinearBudget len d → remainingLength len m + 2 ≤ d := by
  constructor
  · refine ⟨1, 1, orderedEdgeCoefficients len m, fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · exact ordered_edge_degree_bound len m
    · intro v
      simp
    · simpa using ordered_linear_identity len m
  · intro d h
    rcases h with ⟨sink, unit, edge, boolean, _, hu, he, _, hc⟩
    have hl := linear_degree_lower len (len m) d hm hmax sink unit edge boolean hu he hc
    have hs := remaining_add_length len m
    omega


/-- Two equal nonempty chains have unrestricted source degree three and
linear coefficient-wise source degree exactly `m + 2`. -/
theorem two_chain_separation (m : ℕ) (hm : 1 ≤ m) :
    (∃ H : P (Var (twoLengths m) ⊕ Slot (twoLengths m)),
      MvPolynomial.aeval (originalZeroImage (σ := Slot (twoLengths m))) H = 0 ∧
      MvPolynomial.aeval (originalFullImage (sources (twoLengths m))) H = 1 ∧
      H.totalDegree ≤ 3) ∧
    (∀ H : P (Var (twoLengths m) ⊕ Slot (twoLengths m)),
      MvPolynomial.aeval (originalZeroImage (σ := Slot (twoLengths m))) H = 0 →
      MvPolynomial.aeval (originalFullImage (sources (twoLengths m))) H = 1 →
      3 ≤ H.totalDegree) ∧
    LinearBudget (twoLengths m) (m + 2) ∧
      ∀ d, LinearBudget (twoLengths m) d → m + 2 ≤ d := by
  have hu := exact_source_degree (twoLengths m) (by intro i; exact hm)
  have hl := linear_exact (twoLengths m) (0 : Fin 2) hm (by intro i; simp [twoLengths])
  have hr : remainingLength (twoLengths m) (0 : Fin 2) = m := by
    simp [remainingLength, twoLengths, Fin.sum_univ_succ]
  rw [hr] at hl
  exact ⟨by simpa using hu.1, by simpa using hu.2, hl⟩

end TransitiveChainLower


/-!
A gate-count certificate for the explicit nonlinear transitive-chain IPS
certificate. This counts the syntax tree, so it remains valid without any
sharing assumptions. It does not formalize the separate comparison between
linear-slot coefficient degree and the total degree of a syntactic IPS
certificate.
-/

namespace ChainCertificateSize

open scoped BigOperators
open TransitiveChainLower

noncomputable section

abbrev F := ZMod 2
abbrev P (σ : Type*) := MvPolynomial σ F

inductive Circuit (σ : Type*)
  | zero
  | one
  | var (x : σ)
  | add (a b : Circuit σ)
  | mul (a b : Circuit σ)

def value {σ : Type*} : Circuit σ → P σ
  | .zero => 0
  | .one => 1
  | .var x => MvPolynomial.X x
  | .add a b => value a + value b
  | .mul a b => value a * value b

def size {σ : Type*} : Circuit σ → ℕ
  | .zero => 1
  | .one => 1
  | .var _ => 1
  | .add a b => 1 + size a + size b
  | .mul a b => 1 + size a + size b

def sumCircuit {σ : Type*} : (n : ℕ) → (Fin n → Circuit σ) → Circuit σ
  | 0, _ => .zero
  | n + 1, f => .add (f 0) (sumCircuit n (fun i => f i.succ))

def prodCircuit {σ : Type*} : (n : ℕ) → (Fin n → Circuit σ) → Circuit σ
  | 0, _ => .one
  | n + 1, f => .mul (f 0) (prodCircuit n (fun i => f i.succ))

theorem value_sumCircuit {σ : Type*} (n : ℕ) (f : Fin n → Circuit σ) :
    value (sumCircuit n f) = ∑ i : Fin n, value (f i) := by
  induction n with
  | zero => simp [sumCircuit, value]
  | succ n ih => simp [sumCircuit, value, Fin.sum_univ_succ, ih]

theorem value_prodCircuit {σ : Type*} (n : ℕ) (f : Fin n → Circuit σ) :
    value (prodCircuit n f) = ∏ i : Fin n, value (f i) := by
  induction n with
  | zero => simp [prodCircuit, value]
  | succ n ih => simp [prodCircuit, value, Fin.prod_univ_succ, ih]

theorem size_sumCircuit {σ : Type*} (n : ℕ) (f : Fin n → Circuit σ) :
    size (sumCircuit n f) = (∑ i : Fin n, size (f i)) + n + 1 := by
  induction n with
  | zero => simp [sumCircuit, size]
  | succ n ih =>
      simp only [sumCircuit, size, ih, Fin.sum_univ_succ]
      omega

theorem size_prodCircuit {σ : Type*} (n : ℕ) (f : Fin n → Circuit σ) :
    size (prodCircuit n f) = (∑ i : Fin n, size (f i)) + n + 1 := by
  induction n with
  | zero => simp [prodCircuit, size]
  | succ n ih =>
      simp only [prodCircuit, size, ih, Fin.sum_univ_succ]
      omega

/-- The explicit certificate as a tree circuit, without expanding its product. -/
def certificateCircuit {h : ℕ} (len : Fin h → ℕ) : Circuit (Var len ⊕ Slot len) :=
  .add (.add .one (.var (Sum.inr Slot.sink)))
    (.mul (.add .one (.var (Sum.inr Slot.sinkUnit)))
      (prodCircuit h fun i =>
        .add .one (sumCircuit (len i) fun j => .var (Sum.inr (Slot.edge i j)))))

theorem certificateCircuit_value {h : ℕ} (len : Fin h → ℕ) :
    value (certificateCircuit len) = certificate len := by
  simp [certificateCircuit, value, value_prodCircuit, value_sumCircuit, certificate]

/-- This concrete tree has linear size in the number of chain entries and
chains, even before permitting a DAG to share subexpressions. -/
theorem certificateCircuit_size {h : ℕ} (len : Fin h → ℕ) :
    size (certificateCircuit len) = 9 + 4 * h + 2 * (∑ i : Fin h, len i) := by
  have hs : (∑ i : Fin h, 2 * len i) = 2 * (∑ i : Fin h, len i) :=
    (Finset.mul_sum _ _ _).symm
  simp [certificateCircuit, size, size_prodCircuit, size_sumCircuit,
    Finset.sum_add_distrib, Finset.mul_sum]
  omega

/-- The explicit circuit computes the low-degree IPS certificate and has
linear size in the unexpanded chain encoding. -/
theorem certificateCircuit_correct {h : ℕ} (len : Fin h → ℕ) :
    MvPolynomial.aeval (BooleanCubeDegree.originalZeroImage (σ := Slot len))
        (value (certificateCircuit len)) = 0 ∧
    MvPolynomial.aeval (BooleanCubeDegree.originalFullImage (sources len))
        (value (certificateCircuit len)) = 1 ∧
    (value (certificateCircuit len)).totalDegree ≤ h + 1 ∧
    size (certificateCircuit len) = 9 + 4 * h + 2 * (∑ i : Fin h, len i) := by
  rw [certificateCircuit_value]
  exact ⟨certificate_weak len, certificate_strong len, certificate_degree_upper len,
    certificateCircuit_size len⟩

/-- The unbounded separation, with both the explicit tree-size bound and the
precise coefficient-wise linear-budget convention stated in the theorem. -/
theorem two_chain_small_certificate_separation (m : ℕ) (hm : 1 ≤ m) :
    (MvPolynomial.aeval
        (BooleanCubeDegree.originalZeroImage (σ := Slot (twoLengths m)))
        (value (certificateCircuit (twoLengths m))) = 0 ∧
      MvPolynomial.aeval
        (BooleanCubeDegree.originalFullImage (sources (twoLengths m)))
        (value (certificateCircuit (twoLengths m))) = 1 ∧
      (value (certificateCircuit (twoLengths m))).totalDegree ≤ 3 ∧
      size (certificateCircuit (twoLengths m)) = 17 + 4 * m) ∧
    (∀ H : P (Var (twoLengths m) ⊕ Slot (twoLengths m)),
      MvPolynomial.aeval (BooleanCubeDegree.originalZeroImage (σ := Slot (twoLengths m))) H = 0 →
      MvPolynomial.aeval (BooleanCubeDegree.originalFullImage (sources (twoLengths m))) H = 1 →
      3 ≤ H.totalDegree) ∧
    LinearBudget (twoLengths m) (m + 2) ∧
      ∀ d, LinearBudget (twoLengths m) d → m + 2 ≤ d := by
  have hc := certificateCircuit_correct (twoLengths m)
  have hs : (∑ i : Fin 2, twoLengths m i) = 2 * m := by
    simp [twoLengths]
  rw [hs] at hc
  have hsized : size (certificateCircuit (twoLengths m)) = 17 + 4 * m := by
    rcases hc with ⟨_, _, _, hs⟩
    omega
  have hsep := two_chain_separation m hm
  exact ⟨⟨hc.1, hc.2.1, by simpa using hc.2.2.1, hsized⟩, hsep.2⟩

end

end ChainCertificateSize


/-!
Relates the joint semantic total degree of an explicit source-linear IPS
polynomial to the coefficient-wise degree budget used by the transitive-chain
lower bound. This bridge does not cover certificates nonlinear in the sources.
-/

namespace ChainSyntacticDegree

open scoped BigOperators
open TransitiveChainLower BooleanCubeDegree

noncomputable section


/-- Multiplication by a fresh or existing indeterminate raises the total
degree of a nonzero polynomial by exactly one. -/
theorem degree_mul_X {σ : Type*} (p : P σ) (s : σ) (hp : p ≠ 0) :
    (p * MvPolynomial.X s).totalDegree = p.totalDegree + 1 := by
  classical
  apply le_antisymm
  · exact (MvPolynomial.totalDegree_mul p _).trans (by simp)
  · have hnon : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
    obtain ⟨e, he, hmax⟩ := p.support.exists_mem_eq_sup hnon
      (fun e => e.sum fun _ k => k)
    have hs : e + Finsupp.single s 1 ∈ (p * MvPolynomial.X s).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul_X]
      exact MvPolynomial.mem_support_iff.mp he
    have h := MvPolynomial.le_totalDegree hs
    have hadd : (e + Finsupp.single s 1).sum (fun _ k => k) =
        (e.sum fun _ k => k) + 1 := by
      rw [Finsupp.sum_add_index (by simp) (by simp)]
      simp
    rw [hadd] at h
    rw [MvPolynomial.totalDegree, hmax]
    exact h

def collapse {h : ℕ} {len : Fin h → ℕ} : Var len ⊕ Slot len → Var len :=
  Sum.elim id (fun _ => none)

/-- Embedding input variables in the disjoint input/source variable set
preserves degree, because it has an explicit left inverse. -/
theorem embed_degree {h : ℕ} {len : Fin h → ℕ} (p : P (Var len)) :
    (MvPolynomial.rename (Sum.inl : Var len → Var len ⊕ Slot len) p).totalDegree =
      p.totalDegree := by
  apply le_antisymm
  · exact MvPolynomial.totalDegree_rename_le _ _
  · have h := MvPolynomial.totalDegree_rename_le (collapse (len := len))
      (MvPolynomial.rename (Sum.inl : Var len → Var len ⊕ Slot len) p)
    have hf : (collapse (len := len)) ∘ (Sum.inl : Var len → Var len ⊕ Slot len) = id := rfl
    rw [MvPolynomial.rename_rename, hf, MvPolynomial.rename_id_apply] at h
    exact h

theorem embed_ne_zero {h : ℕ} {len : Fin h → ℕ} (p : P (Var len)) (hp : p ≠ 0) :
    MvPolynomial.rename (Sum.inl : Var len → Var len ⊕ Slot len) p ≠ 0 := by
  intro hz
  apply hp
  have h := congrArg (MvPolynomial.rename (collapse (len := len))) hz
  have hf : (collapse (len := len)) ∘ (Sum.inl : Var len → Var len ⊕ Slot len) = id := rfl
  simpa only [MvPolynomial.rename_rename, hf, MvPolynomial.rename_id_apply, map_zero] using h

def keepSlot {h : ℕ} {len : Fin h → ℕ} (s : Slot len) :
    Var len ⊕ Slot len → P (Var len ⊕ Slot len) :=
  Sum.elim (fun i => MvPolynomial.X (Sum.inl i))
    (fun t => if t = s then MvPolynomial.X (Sum.inr t) else 0)

theorem keepSlot_affine {h : ℕ} {len : Fin h → ℕ} (s : Slot len)
    (v : Var len ⊕ Slot len) : (keepSlot s v).totalDegree ≤ 1 := by
  cases v with
  | inl i => simp [keepSlot]
  | inr i => by_cases hi : i = s <;> simp [keepSlot, hi]

theorem keepSlot_embed {h : ℕ} {len : Fin h → ℕ} (s : Slot len)
    (p : P (Var len)) :
    MvPolynomial.aeval (keepSlot s)
      (MvPolynomial.rename (Sum.inl : Var len → Var len ⊕ Slot len) p) =
    MvPolynomial.rename (Sum.inl : Var len → Var len ⊕ Slot len) p := by
  rw [MvPolynomial.aeval_rename, MvPolynomial.rename_eq_aeval]
  rfl

theorem keepSlot_certificate {h : ℕ} {len : Fin h → ℕ}
    (c : Slot len → P (Var len)) (s : Slot len) :
    MvPolynomial.aeval (keepSlot s) (linearCertificate c) =
      MvPolynomial.rename (Sum.inl : Var len → Var len ⊕ Slot len) (c s) *
        MvPolynomial.X (Sum.inr s) := by
  classical
  simp only [linearCertificate, map_sum, map_mul, keepSlot_embed, MvPolynomial.aeval_X]
  simp [keepSlot, Finset.sum_ite_eq, mul_ite, eq_comm]

theorem linear_certificate_weak {h : ℕ} {len : Fin h → ℕ}
    (c : Slot len → P (Var len)) :
    MvPolynomial.aeval (originalZeroImage (σ := Slot len)) (linearCertificate c) = 0 := by
  simp [linearCertificate, map_sum, map_mul, originalZeroImage]

theorem linear_certificate_strong_image {h : ℕ} {len : Fin h → ℕ}
    (c : Slot len → P (Var len)) :
    MvPolynomial.aeval (originalFullImage (sources len)) (linearCertificate c) =
      ∑ s : Slot len, c s * sources len s := by
  classical
  simp [linearCertificate, map_sum, map_mul, MvPolynomial.aeval_rename,
    originalFullImage, MvPolynomial.aeval_X_left]

theorem slot_sum_expand {h : ℕ} (len : Fin h → ℕ)
    (c : Slot len → P (Var len)) :
    (∑ s : Slot len, c s * sources len s) =
      c .sink * sources len .sink +
      linearRest len (c .sinkUnit) (fun i j => c (.edge i j)) +
      ∑ v : Var len, c (.boolean v) * sources len (.boolean v) := by
  classical
  have he := (slotEquiv len).sum_comp (fun s => c s * sources len s)
  rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_sum_type,
    Fintype.sum_sigma] at he
  simpa [slotEquiv, linearRest, add_assoc] using he.symm

/-- A syntactic linear certificate's joint semantic total degree controls
each of its source coefficients, including zero coefficients. -/
theorem coefficients_degree_le {h : ℕ} {len : Fin h → ℕ}
    (c : Slot len → P (Var len)) (s : Slot len)
    (hpositive : 1 ≤ (linearCertificate c).totalDegree) :
    (c s).totalDegree + 1 ≤ (linearCertificate c).totalDegree := by
  classical
  by_cases hc : c s = 0
  · simpa [hc] using hpositive
  · have hd := affine_subst_degree (keepSlot s) (keepSlot_affine s) (linearCertificate c)
    rw [keepSlot_certificate, degree_mul_X _ _ (embed_ne_zero _ hc), embed_degree] at hd
    exact hd

theorem certificate_degree_le {h : ℕ} {len : Fin h → ℕ}
    (c : Slot len → P (Var len)) (d : ℕ)
    (hc : ∀ s, (c s).totalDegree + 1 ≤ d) :
    (linearCertificate c).totalDegree ≤ d := by
  classical
  apply MvPolynomial.totalDegree_finsetSum_le
  intro s _
  have ht := MvPolynomial.totalDegree_mul
    (MvPolynomial.rename (Sum.inl : Var len → Var len ⊕ Slot len) (c s))
    (MvPolynomial.X (Sum.inr s))
  rw [embed_degree, MvPolynomial.totalDegree_X] at ht
  exact ht.trans (hc s)

/-- On nonempty chains, coefficient-wise and joint semantic degree budgets
are exactly equivalent for certificates linear in the source placeholders. -/
theorem linear_budget_iff_joint_degree {h : ℕ} (len : Fin h → ℕ)
    (hn : ∀ i, 0 < len i) (d : ℕ) :
    LinearBudget len d ↔
      ∃ c : Slot len → P (Var len),
        MvPolynomial.aeval (originalFullImage (sources len)) (linearCertificate c) = 1 ∧
        (linearCertificate c).totalDegree ≤ d := by
  classical
  constructor
  · rintro ⟨sink, unit, edge, boolean, hs, hu, he, hb, hid⟩
    let c : Slot len → P (Var len)
      | .sink => sink
      | .sinkUnit => unit
      | .edge i j => edge i j
      | .boolean v => boolean v
    have hc : ∀ s, (c s).totalDegree + 1 ≤ d := by
      intro s
      cases s with
      | sink => exact hs
      | sinkUnit => exact hu
      | edge i j => exact he i j
      | boolean v => exact hb v
    refine ⟨c, ?_, certificate_degree_le c d hc⟩
    rw [linear_certificate_strong_image, slot_sum_expand]
    exact hid
  · rintro ⟨c, hid, hdegree⟩
    have hpos : 1 ≤ (linearCertificate c).totalDegree := by
      have hl := source_degree_lower len hn (linearCertificate c)
        (linear_certificate_weak c) hid
      omega
    have hc : ∀ s, (c s).totalDegree + 1 ≤ d :=
      fun s => (coefficients_degree_le c s hpos).trans hdegree
    refine ⟨c .sink, c .sinkUnit, (fun i j => c (.edge i j)),
      (fun v => c (.boolean v)), hc .sink, hc .sinkUnit,
      (fun i j => hc (.edge i j)), (fun v => hc (.boolean v)), ?_⟩
    rw [linear_certificate_strong_image, slot_sum_expand] at hid
    exact hid

/-- For any number of nonempty fully transitive chains, both minima are
exact in the common joint semantic degree model. -/
theorem all_chains_joint_degree_separation {h : ℕ} (len : Fin h → ℕ)
    (hn : ∀ i, 0 < len i) (m : Fin h) (hmax : ∀ i, len i ≤ len m) :
    (∃ H : P (Var len ⊕ Slot len),
      MvPolynomial.aeval (originalZeroImage (σ := Slot len)) H = 0 ∧
      MvPolynomial.aeval (originalFullImage (sources len)) H = 1 ∧
      H.totalDegree ≤ h + 1) ∧
    (∀ H : P (Var len ⊕ Slot len),
      MvPolynomial.aeval (originalZeroImage (σ := Slot len)) H = 0 →
      MvPolynomial.aeval (originalFullImage (sources len)) H = 1 →
      h + 1 ≤ H.totalDegree) ∧
    (∃ c : Slot len → P (Var len),
      MvPolynomial.aeval (originalFullImage (sources len)) (linearCertificate c) = 1 ∧
      (linearCertificate c).totalDegree ≤ remainingLength len m + 2) ∧
    (∀ c : Slot len → P (Var len),
      MvPolynomial.aeval (originalFullImage (sources len)) (linearCertificate c) = 1 →
      remainingLength len m + 2 ≤ (linearCertificate c).totalDegree) := by
  obtain ⟨hupper, hlower⟩ := exact_source_degree len hn
  obtain ⟨hlinear, hlinear_lower⟩ := linear_exact len m (hn m) hmax
  refine ⟨hupper, hlower, (linear_budget_iff_joint_degree len hn _).mp hlinear, ?_⟩
  intro c hid
  apply hlinear_lower
  exact (linear_budget_iff_joint_degree len hn _).mpr ⟨c, hid, le_rfl⟩

/-- Two equal nonempty chains: the true minimum joint total degree is 3
for arbitrary IPS certificates and m+2 for source-linear certificates. -/
theorem two_chain_joint_degree_separation (m : ℕ) (hm : 1 ≤ m) :
    (∃ H : P (Var (twoLengths m) ⊕ Slot (twoLengths m)),
      MvPolynomial.aeval (originalZeroImage (σ := Slot (twoLengths m))) H = 0 ∧
      MvPolynomial.aeval (originalFullImage (sources (twoLengths m))) H = 1 ∧
      H.totalDegree ≤ 3) ∧
    (∀ H : P (Var (twoLengths m) ⊕ Slot (twoLengths m)),
      MvPolynomial.aeval (originalZeroImage (σ := Slot (twoLengths m))) H = 0 →
      MvPolynomial.aeval (originalFullImage (sources (twoLengths m))) H = 1 →
      3 ≤ H.totalDegree) ∧
    (∃ c : Slot (twoLengths m) → P (Var (twoLengths m)),
      MvPolynomial.aeval (originalFullImage (sources (twoLengths m)))
        (linearCertificate c) = 1 ∧ (linearCertificate c).totalDegree ≤ m + 2) ∧
    (∀ c : Slot (twoLengths m) → P (Var (twoLengths m)),
      MvPolynomial.aeval (originalFullImage (sources (twoLengths m)))
        (linearCertificate c) = 1 → m + 2 ≤ (linearCertificate c).totalDegree) := by
  have hnon : ∀ i, 0 < twoLengths m i := by intro i; exact hm
  obtain ⟨hupper, hlower, hlinear, hlinear_lower⟩ := two_chain_separation m hm
  refine ⟨hupper, hlower, (linear_budget_iff_joint_degree _ hnon _).mp hlinear, ?_⟩
  intro c hid
  apply hlinear_lower
  exact (linear_budget_iff_joint_degree _ hnon _).mpr ⟨c, hid, le_rfl⟩

end
end ChainSyntacticDegree

open ChainSyntacticDegree TransitiveChainLower BooleanCubeDegree

theorem solution {h : ℕ} (len : Fin h → ℕ)
    (hn : ∀ i, 0 < len i) (m : Fin h) (hmax : ∀ i, len i ≤ len m) :
    (∃ H : ChainSyntacticDegree.P (Var len ⊕ Slot len),
      MvPolynomial.aeval (originalZeroImage (σ := Slot len)) H = 0 ∧
      MvPolynomial.aeval (originalFullImage (sources len)) H = 1 ∧
      H.totalDegree ≤ h + 1) ∧
    (∀ H : ChainSyntacticDegree.P (Var len ⊕ Slot len),
      MvPolynomial.aeval (originalZeroImage (σ := Slot len)) H = 0 →
      MvPolynomial.aeval (originalFullImage (sources len)) H = 1 →
      h + 1 ≤ H.totalDegree) ∧
    (∃ c : Slot len → ChainSyntacticDegree.P (Var len),
      MvPolynomial.aeval (originalFullImage (sources len)) (linearCertificate c) = 1 ∧
      (linearCertificate c).totalDegree ≤ remainingLength len m + 2) ∧
    (∀ c : Slot len → ChainSyntacticDegree.P (Var len),
      MvPolynomial.aeval (originalFullImage (sources len)) (linearCertificate c) = 1 →
      remainingLength len m + 2 ≤ (linearCertificate c).totalDegree) :=
  all_chains_joint_degree_separation len hn m hmax
