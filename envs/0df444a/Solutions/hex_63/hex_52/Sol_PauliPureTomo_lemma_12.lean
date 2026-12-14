-- Prove2me | solution 1 for PauliPureTomo.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-13T23:58:39.007884+00:00
-- url     : https://prove2.me/submissions/8e61b253-626c-4319-b15a-194c26849f7f

import Mathlib
import Definitions.hex_6b.hex_d6.Def_PauliPureTomo_estimate
open scoped BigOperators ComplexConjugate Matrix ComplexOrder
noncomputable section
open LindbladTolerant.Testing PauliPureTomo

private lemma p12_norm_proj {n : ℕ} (x : Vec n) (hx : IsUnitVec x) :
    (∑ i, ∑ j, Complex.normSq (proj x i j)) = 1 := by
  unfold IsUnitVec at hx
  simp only [proj, Complex.star_def, map_mul, Complex.normSq_conj, ← Finset.mul_sum, hx, mul_one]

-- The cross term factors into an inner product and its conjugate.
private lemma p12_cross {n : ℕ} (x y : Vec n) :
    (∑ i, ∑ j, (proj x i j * conj (proj y i j)).re) = fidelity x y := by
  have h : (∑ i, ∑ j, proj x i j * conj (proj y i j)) =
      (fidelity x y : ℂ) := by
    rw [fidelity, ← Complex.mul_conj]
    simp only [PauliPureTomo.inner, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    simp only [proj, Complex.star_def, map_mul, starRingEnd_self_apply]
    ring
  simpa only [Complex.re_sum, Complex.ofReal_re] using congrArg Complex.re h

private lemma p12_dist {n : ℕ} (x y : Vec n) (hx : IsUnitVec x) (hy : IsUnitVec y) :
    dF x y ^ 2 = 2 - 2 * fidelity x y := by
  unfold dF hsNorm
  rw [Real.sq_sqrt]
  swap
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  simp only [Matrix.sub_apply, Complex.normSq_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, p12_norm_proj x hx, p12_norm_proj y hy, p12_cross]
  ring

private lemma p12_split {m : ℕ} {α : Type*} [AddCommMonoid α] (f : Qubits (m + 1) → α) :
    ∑ z, f z = (∑ z : Qubits m, f (Fin.cons false z)) +
      ∑ z : Qubits m, f (Fin.cons true z) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp f,
    Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

private lemma p12_glue_unit {m : ℕ} (x y : Vec m) (hx : IsUnitVec x) (hy : IsUnitVec y)
    (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1) :
    IsUnitVec (glue a b x y) := by
  unfold IsUnitVec at *
  rw [p12_split]
  simpa [glue, map_mul, ← Finset.mul_sum, hx, hy] using h

-- A positive-weight prefix restricts the state to exactly one copy of the suffix space.
private lemma p12_cond_unit {n k : ℕ} (ψ : Vec n) (hk : k ≤ n) (x : Fin (n - k) → Bool)
    (hx : 0 < prefixWeight ψ x) : IsUnitVec (condState ψ k x) := by
  classical
  let cut : Qubits n → Qubits k := fun y j => y ⟨n - k + j.val, by omega⟩
  have hleft : Function.LeftInverse cut (PauliPureTomo.join (n := n) (k := k) x) := by
    intro z
    funext j
    dsimp only [cut, PauliPureTomo.join]
    rw [dif_neg (by omega)]
    exact congrArg z (Fin.ext (by simp))
  have hsum : (∑ z : Qubits k, Complex.normSq (ψ (PauliPureTomo.join x z))) =
      prefixWeight ψ x := by
    unfold prefixWeight
    refine Fintype.sum_of_injective _ hleft.injective _ _ ?_ ?_
    · intro y hy
      refine if_neg fun hp => hy ⟨cut y, ?_⟩
      funext i
      unfold PauliPureTomo.join
      split
      · rename_i hi
        exact (hp ⟨i.val, hi⟩ i.isLt).symm
      · dsimp only [cut]
        exact congrArg y (Fin.ext (by dsimp; omega))
    · intro z
      refine (if_pos ?_).symm
      intro j hj
      simp only [PauliPureTomo.join, dif_pos j.isLt]
  unfold IsUnitVec condState
  simp only [Complex.normSq_div, Complex.normSq_ofReal, ← sq, Real.sq_sqrt hx.le,
    ← Finset.sum_div, hsum, div_self hx.ne']

-- All recursive estimates are unit vectors, even at unused or unready nodes.
private lemma p12_est_unit {n : ℕ} (ε : ℝ) (Q : QueryFamily) (FC : FindCoeffs)
    (M : List MPair) (o : Fin M.length → Qubits n)
    (hunit : ∀ (m : ℕ) (φ₀ φ₁ : Vec m) (ε' : ℝ) (ans : List Bool),
      Complex.normSq (FC m φ₀ φ₁ ε' ans).1 + Complex.normSq (FC m φ₀ φ₁ ε' ans).2 = 1)
    (k : ℕ) (x : Fin (n - k) → Bool) : IsUnitVec (estimate FC Q ε M o k x) := by
  induction k with
  | zero => simp [estimate, IsUnitVec]
  | succ k ih =>
    rw [estimate]
    refine p12_glue_unit _ _ (ih _) (ih _) _ _ ?_
    dsimp only [nodeCoeffs]
    split
    · exact hunit _ _ _ _ _
    · simp

private lemma p12_symm {k : ℕ} (x y : Vec k) : dF x y = dF y x := by
  unfold dF hsNorm
  apply congrArg Real.sqrt
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [Matrix.sub_apply, Matrix.sub_apply, ← Complex.normSq_neg, neg_sub]

private lemma p12_leaf (x y : Vec 0) (hx : IsUnitVec x) (hy : IsUnitVec y) :
    dF x y = 0 := by
  unfold IsUnitVec at hx hy
  rw [Fintype.sum_unique] at hx hy
  simp only [dF, hsNorm, Fintype.sum_unique, Matrix.sub_apply, proj, Complex.star_def,
    Complex.mul_conj, hx, hy, sub_self, map_zero, Real.sqrt_zero]

-- The grid is traversed from the finest dyadic precision upward.
private lemma p12_find (p : ℝ → Bool) (r : ℝ) (hr : p r = true)
    (l : List ℝ) (hl : l.Pairwise (· ≤ ·)) (hm : r ∈ l) :
    ∃ s, l.find? p = some s ∧ s ≤ r := by
  induction l with
  | nil => simp at hm
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.pairwise_cons.mp hl
    rw [List.find?_cons]
    cases hp : p a with
    | false =>
      refine ih hl' ((List.mem_cons.mp hm).resolve_left ?_)
      rintro rfl
      simp [hr] at hp
    | true =>
      refine ⟨a, rfl, ?_⟩
      rcases List.mem_cons.mp hm with h | h
      · exact h.ge
      · exact ha _ h

private lemma p12_grid (n : ℕ) (ε : ℝ) : (epsGrid n ε).Pairwise (· ≤ ·) := by
  rw [epsGrid, List.pairwise_map, List.pairwise_reverse]
  apply List.pairwise_lt_range.imp
  intro i j hij
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hij.le

theorem solution (n : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (ψ : Vec n) (hψ : IsUnitVec ψ)
    (Q : QueryFamily) (FC : FindCoeffs) (M : List MPair) (o : Fin M.length → Qubits n)
    (h11 : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ x : Fin (n - k) → Bool,
      0 < prefixWeight ψ x → epsNode ε ψ x < 2 →
        ∃ ε' ∈ epsGrid n ε, ε' ≤ 0.01 * epsNode ε ψ x ∧ Ready M o Q k x ε')
    (hunit : ∀ (m : ℕ) (φ₀ φ₁ : Vec m) (ε' : ℝ) (ans : List Bool),
      Complex.normSq (FC m φ₀ φ₁ ε' ans).1 + Complex.normSq (FC m φ₀ φ₁ ε' ans).2 = 1)
    (hFC : ∀ k : ℕ, k + 1 ≤ n → ∀ x : Fin (n - (k + 1)) → Bool, 0 < prefixWeight ψ x →
      ∀ ε' : ℝ, firstReady M o Q ε (k + 1) x = some ε' → ε' ≤ 0.1 * epsNode ε ψ x →
        (∀ b : Bool, 0 < prefixWeight ψ (childPrefix x b) →
          dF (estimate FC Q ε M o k (childPrefix x b)) (condState ψ k (childPrefix x b)) ≤
            ((k : ℝ) + 1) * Real.sqrt (epsNode ε ψ (childPrefix x b))) →
        dF (estimate FC Q ε M o (k + 1) x) (condState ψ (k + 1) x) ≤
          ((k : ℝ) + 2) * Real.sqrt (epsNode ε ψ x)) :
    ∀ k : ℕ, k ≤ n → ∀ x : Fin (n - k) → Bool, 0 < prefixWeight ψ x →
      dF (condState ψ k x) (estimate FC Q ε M o k x) ≤
        ((k : ℝ) + 1) * Real.sqrt (epsNode ε ψ x) := by
  classical
  -- The induction only uses local normalization and positivity of ε.
  have _ := hε1
  have _ := hψ
  intro k
  induction k with
  | zero =>
    intro hk x hx
    rw [p12_leaf _ _ (p12_cond_unit ψ hk x hx) (p12_est_unit ε Q FC M o hunit 0 x)]
    positivity
  | succ k ih =>
    intro hk x hx
    rw [Nat.cast_succ, show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
    by_cases he : epsNode ε ψ x < 2
    · obtain ⟨r, hr, hrε, hready⟩ := h11 (k + 1) (Nat.succ_pos _) hk x hx he
      obtain ⟨s, hs, hsr⟩ := p12_find (fun t => decide (Ready M o Q (k + 1) x t))
        r (by simp [hready]) _ (p12_grid n ε) hr
      have hp : 0 < epsNode ε ψ x := by
        unfold epsNode
        positivity
      rw [p12_symm]
      apply hFC k hk x hx s hs (by linarith only [hsr, hrε, hp])
      intro b hb
      rw [p12_symm]
      exact ih (Nat.le_of_succ_le hk) _ hb
    · have hbound : dF (condState ψ (k + 1) x) (estimate FC Q ε M o (k + 1) x) ≤
          Real.sqrt (epsNode ε ψ x) := by
        apply Real.le_sqrt_of_sq_le
        rw [p12_dist _ _ (p12_cond_unit ψ hk x hx) (p12_est_unit ε Q FC M o hunit _ x)]
        exact le_trans (sub_le_self _ (mul_nonneg (by norm_num) (Complex.normSq_nonneg _)))
          (le_of_not_gt he)
      exact hbound.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by
        linarith only [Nat.cast_nonneg (α := ℝ) k]))
