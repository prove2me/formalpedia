-- Prove2me | solution 1 for Prove2MeByrneTaitNonnormalSidon.uniform_gap
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:17:03.208584+00:00
-- url     : https://prove2.me/submissions/42fb359c-404d-42a0-84a5-cc0730e88ffd

import Definitions.hex_ef.hex_bb.Def_Prove2MeByrneTaitNonnormalSidon

open Prove2MeByrneTaitNonnormalSidon

open scoped BigOperators

namespace P2M_66067a49

open Matrix Polynomial

theorem wp_cons {Γ : Type*} [Group Γ] (A : Finset Γ) (n : ℕ) (a : {x : Γ // x ∈ A})
    (w : Fin n → {x : Γ // x ∈ A}) :
    wordProduct A (n + 1) (Fin.cons a w) = a.val * wordProduct A n w := by
  unfold wordProduct
  rw [List.ofFn_succ]
  simp

theorem spectral {Γ : Type*} [Group Γ] {Q : Type*} [Fintype Q] [DecidableEq Q] [MulAction Γ Q]
    (A : Finset Γ) (hQ : 2 ≤ Fintype.card Q)
    (hfix : ∀ x : Q, (A.filter (fun a => a • x = x)).card ≤ 1)
    (hmQ : Fintype.card Q < A.card) :
    ∃ μ : ℂ, ∃ v : Q → ℂ, v ≠ 0 ∧ ∑ x, v x = 0 ∧ (∀ x, ∑ a ∈ A, v (a⁻¹ • x) = μ * v x) ∧
      ((A.card : ℝ) - Fintype.card Q) / ((Fintype.card Q : ℝ) - 1) ≤ ‖μ‖ := by
  classical
  set h := Fintype.card Q with hh_def
  set m := A.card with hm_def
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
  let M : Matrix Q Q ℂ := Matrix.of fun x y => ((A.filter (fun a => a • y = x)).card : ℂ)
  let J : Matrix Q Q ℂ := Matrix.of fun _ _ => 1
  let N : Matrix Q Q ℂ := M - ((m : ℂ) / h) • J
  have hMv : ∀ v : Q → ℂ, ∀ x, (M *ᵥ v) x = ∑ a ∈ A, v (a⁻¹ • x) := by
    intro v x
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Finset.card_filter]
    push_cast
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    simp_rw [ite_mul, one_mul, zero_mul]
    simp [smul_eq_iff_eq_inv_smul]
  have hvM : ∀ v : Q → ℂ, ∀ y, (v ᵥ* M) y = ∑ a ∈ A, v (a • y) := by
    intro v y
    simp only [Matrix.vecMul, dotProduct, M, Matrix.of_apply, Finset.card_filter]
    push_cast
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    simp_rw [mul_ite, mul_one, mul_zero]
    simp
  have hJv : ∀ v : Q → ℂ, J *ᵥ v = fun _ => ∑ x, v x := by
    intro v; funext x; simp [J, Matrix.mulVec, dotProduct]
  have hvJ : ∀ v : Q → ℂ, v ᵥ* J = fun _ => ∑ x, v x := by
    intro v; funext x; simp [J, Matrix.vecMul, dotProduct]
  have hN1 : N *ᵥ (fun _ => (1 : ℂ)) = 0 := by
    funext x
    simp only [N, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, hMv, hJv]
    simp
    field_simp
    ring
  have h1N : (fun _ => (1 : ℂ)) ᵥ* N = 0 := by
    funext y
    simp only [N, Matrix.vecMul_sub, Matrix.vecMul_smul, Pi.sub_apply, Pi.smul_apply, hvM, hvJ]
    simp
    field_simp
    ring
  have hne : Nonempty Q := by
    rw [← Fintype.card_pos_iff]; omega
  have hdet : N.det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨fun _ => 1, ?_, hN1⟩
    intro hc
    obtain ⟨x⟩ := hne
    have := congrFun hc x
    simp at this
  have hroot0 : (0 : ℂ) ∈ N.charpoly.roots := by
    rw [Polynomial.mem_roots N.charpoly_monic.ne_zero, Polynomial.IsRoot, Matrix.eval_charpoly]
    simp [Matrix.det_neg, hdet]
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hroot0
  have hcard : Multiset.card s = h - 1 := by
    have := IsAlgClosed.card_roots_eq_natDegree (p := N.charpoly)
    rw [Matrix.charpoly_natDegree_eq_dim, hs, Multiset.card_cons] at this
    omega
  have htr : N.trace = s.sum := by
    rw [Matrix.trace_eq_sum_roots_charpoly N, hs, Multiset.sum_cons, zero_add]
  set T := ∑ x : Q, (A.filter (fun a => a • x = x)).card with hT
  have hTle : T ≤ h := by
    calc T ≤ ∑ x : Q, 1 := Finset.sum_le_sum (fun x _ => hfix x)
      _ = h := by simp [h]
  have htrN : N.trace = (T : ℂ) - m := by
    simp only [N, M, J, Matrix.trace, Matrix.diag, hT]
    push_cast
    simp
    field_simp
    rw [hh_def]
    ring
  have hs_ne : s.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    intro hc; rw [hc] at hcard; simp at hcard; omega
  obtain ⟨μ, hμs, hμmax⟩ := Finset.exists_max_image s.toFinset (fun z : ℂ => ‖z‖) hs_ne
  rw [Multiset.mem_toFinset] at hμs
  have hbound : ((m : ℝ) - h) ≤ ((h : ℝ) - 1) * ‖μ‖ := by
    have h1 : ‖N.trace‖ ≤ ((h : ℝ) - 1) * ‖μ‖ := by
      rw [htr]
      refine (norm_multiset_sum_le s).trans ?_
      have := Multiset.sum_le_card_nsmul (s.map fun x => ‖x‖) ‖μ‖ (by
        intro y hy
        rw [Multiset.mem_map] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        exact hμmax z (Multiset.mem_toFinset.mpr hz))
      rw [Multiset.card_map, hcard, nsmul_eq_mul] at this
      have hc1 : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hc1] at this
      exact this
    have h2 : ‖N.trace‖ = (m : ℝ) - T := by
      rw [htrN]
      have : ((T : ℂ) - m) = (((T : ℝ) - m : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos]
      · ring
      · have : (T : ℝ) ≤ m := by exact_mod_cast (show T ≤ m by omega)
        linarith
    have h3 : (T : ℝ) ≤ h := by exact_mod_cast hTle
    linarith
  have hh1 : (0 : ℝ) < (h : ℝ) - 1 := by
    have : (2 : ℝ) ≤ h := by exact_mod_cast hQ
    linarith
  have hνpos : 0 < ((m : ℝ) - h) / ((h : ℝ) - 1) := by
    apply div_pos _ hh1
    have : (h : ℝ) < m := by exact_mod_cast hmQ
    linarith
  have hμbound : ((m : ℝ) - h) / ((h : ℝ) - 1) ≤ ‖μ‖ := by
    rw [div_le_iff₀ hh1]; linarith
  have hμ0 : μ ≠ 0 := by
    intro hc; rw [hc, norm_zero] at hμbound; linarith
  have hroot : N.charpoly.IsRoot μ := by
    have : μ ∈ N.charpoly.roots := by rw [hs]; exact Multiset.mem_cons_of_mem hμs
    exact (Polynomial.mem_roots N.charpoly_monic.ne_zero).mp this
  rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hroot
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hroot
  have hNv : N *ᵥ v = μ • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hv
    rw [← hv]
    funext x
    simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  have hsum : ∑ x, v x = 0 := by
    have e1 : (fun _ => (1 : ℂ)) ⬝ᵥ (N *ᵥ v) = ((fun _ => (1 : ℂ)) ᵥ* N) ⬝ᵥ v :=
      Matrix.dotProduct_mulVec _ _ _
    rw [h1N, hNv] at e1
    have e2 : μ * ∑ x, v x = 0 := by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, one_mul, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero] at e1
      rw [Finset.mul_sum]; exact e1
    exact (mul_eq_zero.mp e2).resolve_left hμ0
  have hMv' : M *ᵥ v = μ • v := by
    have : M = N + ((m : ℂ) / h) • J := by simp [N]
    rw [this, Matrix.add_mulVec, hNv, Matrix.smul_mulVec, hJv, hsum]
    funext x
    simp
  refine ⟨μ, v, hv0, hsum, ?_, hμbound⟩
  intro x
  rw [← hMv v x, hMv']
  simp

theorem iterate {Γ : Type*} [Group Γ] {Q : Type*} [MulAction Γ Q]
    (A : Finset Γ) (μ : ℂ) (v : Q → ℂ) (hv : ∀ x, ∑ a ∈ A, v (a⁻¹ • x) = μ * v x) :
    ∀ k : ℕ, ∀ x, ∑ w : Fin k → A, v ((wordProduct A k w)⁻¹ • x) = μ ^ k * v x := by
  intro k
  induction k with
  | zero => intro x; simp [wordProduct]
  | succ n ih =>
    intro x
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ↥A)).sum_comp, Fintype.sum_prod_type]
    have e : ∀ (a : ↥A) (w : Fin n → ↥A),
        wordProduct A (n + 1) ((Fin.consEquiv fun _ : Fin (n+1) => ↥A) (a, w))
          = a.val * wordProduct A n w := fun a w => wp_cons A n a w
    simp_rw [e, _root_.mul_inv_rev, mul_smul, ih]
    rw [← Finset.mul_sum, Finset.sum_coe_sort A (fun a => v (a⁻¹ • x)), hv, pow_succ, mul_assoc]

theorem estimate {Γ : Type*} [Group Γ] {Q : Type*} [Fintype Q] [DecidableEq Q] [MulAction Γ Q]
    (A : Finset Γ) (k : ℕ) (K : ℕ) (μ : ℂ) (v : Q → ℂ) (hv0 : v ≠ 0) (hsum : ∑ x, v x = 0)
    (hit : ∀ x, ∑ w : Fin k → A, v ((wordProduct A k w)⁻¹ • x) = μ ^ k * v x)
    (hfib : ∀ x y : Q,
      (Finset.univ.filter (fun w : Fin k → A => (wordProduct A k w)⁻¹ • x = y)).card ≤ K) :
    ‖μ‖ ^ k + (A.card : ℝ) ^ k ≤ (Fintype.card Q : ℝ) * K := by
  have hne : (Finset.univ : Finset Q).Nonempty := by
    by_contra hc
    apply hv0
    funext x
    exact absurd ⟨x, Finset.mem_univ x⟩ hc
  obtain ⟨x0, -, hx0⟩ := Finset.exists_max_image Finset.univ (fun x => ‖v x‖) hne
  set c : Q → ℕ := fun y =>
    (Finset.univ.filter (fun w : Fin k → A => (wordProduct A k w)⁻¹ • x0 = y)).card with hc
  have hc_sum : ∑ y, (c y : ℝ) = (A.card : ℝ) ^ k := by
    have h1 : ∑ y, c y = Fintype.card (Fin k → A) := by
      simp only [c]
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun w : Fin k → A =>
        (wordProduct A k w)⁻¹ • x0) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have h2 : ∑ y, (c y : ℝ) = ((∑ y, c y : ℕ) : ℝ) := by push_cast; rfl
    rw [h2, h1]
    simp
  have hrepr : μ ^ k * v x0 = ∑ y, (c y : ℂ) * v y := by
    rw [← hit x0]
    rw [← Finset.sum_fiberwise Finset.univ (fun w => (wordProduct A k w)⁻¹ • x0)
      (fun w => v ((wordProduct A k w)⁻¹ • x0))]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_congr rfl (fun w hw => by rw [(Finset.mem_filter.mp hw).2])]
    simp [c]
  have hrepr2 : μ ^ k * v x0 = ∑ y, ((c y : ℂ) - K) * v y := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_zero, sub_zero]
    exact hrepr
  have hle : ‖μ‖ ^ k * ‖v x0‖ ≤ ((Fintype.card Q : ℝ) * K - (A.card : ℝ) ^ k) * ‖v x0‖ := by
    calc ‖μ‖ ^ k * ‖v x0‖ = ‖μ ^ k * v x0‖ := by rw [norm_mul, norm_pow]
      _ = ‖∑ y, ((c y : ℂ) - K) * v y‖ := by rw [hrepr2]
      _ ≤ ∑ y, ‖((c y : ℂ) - K) * v y‖ := norm_sum_le _ _
      _ = ∑ y, ((K : ℝ) - c y) * ‖v y‖ := by
          apply Finset.sum_congr rfl; intro y _
          rw [norm_mul]
          congr 1
          have : (c y : ℝ) ≤ K := by exact_mod_cast hfib x0 y
          rw [show ((c y : ℂ) - K) = (((c y : ℝ) - K : ℝ) : ℂ) by push_cast; ring]
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
          ring
      _ ≤ ∑ y, ((K : ℝ) - c y) * ‖v x0‖ := by
          apply Finset.sum_le_sum; intro y _
          have : (c y : ℝ) ≤ K := by exact_mod_cast hfib x0 y
          exact mul_le_mul_of_nonneg_left (hx0 y (Finset.mem_univ y)) (by linarith)
      _ = ((Fintype.card Q : ℝ) * K - (A.card : ℝ) ^ k) * ‖v x0‖ := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, hc_sum]; simp
  have hpos : 0 < ‖v x0‖ := by
    rcases (norm_nonneg (v x0)).lt_or_eq with h | h
    · exact h
    · exfalso; apply hv0; funext x
      have := hx0 x (Finset.mem_univ x)
      rw [← h] at this
      exact norm_le_zero_iff.mp this
  have := le_of_mul_le_mul_right hle hpos
  linarith

theorem stab_le_one {Γ : Type*} [Group Γ] (H : Subgroup Γ)
    (hAbl : ∀ a b : H, a*b=b*a) (k : ℕ) (hk : 2 ≤ k) (A : Finset Γ) (hS : Sidon A k)
    [DecidableEq (Γ ⧸ H)] (x : Γ ⧸ H) :
    (A.filter (fun a => a • x = x)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_filter] at ha hb
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have conj : ∀ c : Γ, c • (g : Γ ⧸ H) = (g : Γ ⧸ H) → g⁻¹ * c * g ∈ H := by
    intro c hc
    rw [MulAction.Quotient.smul_mk, QuotientGroup.eq] at hc
    have := H.inv_mem hc
    simpa [mul_assoc] using this
  have hga := conj a ha.2
  have hgb := conj b hb.2
  have hc := congrArg Subtype.val (hAbl ⟨_, hga⟩ ⟨_, hgb⟩)
  simp only [Subgroup.coe_mul] at hc
  have hab : a * b = b * a := by
    have := congrArg (fun z => g * z * g⁻¹) hc
    simpa [mul_assoc] using this
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  let r : Fin j → {x : Γ // x ∈ A} := fun _ => ⟨a, ha.1⟩
  have heq : wordProduct A (j + 2) (Fin.cons ⟨a, ha.1⟩ (Fin.cons ⟨b, hb.1⟩ r))
      = wordProduct A (j + 2) (Fin.cons ⟨b, hb.1⟩ (Fin.cons ⟨a, ha.1⟩ r)) := by
    rw [wp_cons, wp_cons, wp_cons, wp_cons]
    simp only
    rw [← mul_assoc, hab, mul_assoc]
  have := congrFun (hS heq) 0
  simp only [Fin.cons_zero, Subtype.mk.injEq] at this
  exact this

theorem fiber_le {Γ : Type*} [Group Γ] [Fintype Γ] (H : Subgroup Γ)
    (k : ℕ) (A : Finset Γ) (hS : Sidon A k) [DecidableEq (Γ ⧸ H)] (x y : Γ ⧸ H) :
    (Finset.univ.filter (fun w : Fin k → A => (wordProduct A k w)⁻¹ • x = y)).card
      ≤ Nat.card H := by
  classical
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective y
  have key : (Finset.univ.filter (fun w : Fin k → A =>
      (wordProduct A k w)⁻¹ • (g : Γ ⧸ H) = (g' : Γ ⧸ H))).card
      ≤ (Finset.univ.filter (fun z : Γ => z ∈ H)).card := by
    apply Finset.card_le_card_of_injOn (fun w => g⁻¹ * wordProduct A k w * g')
    · intro w hw
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
      rw [MulAction.Quotient.smul_mk, QuotientGroup.eq] at hw
      simpa [mul_assoc] using hw
    · intro w1 _ w2 _ heq
      apply hS
      simpa using heq
  have hcard : (Finset.univ.filter (fun z : Γ => z ∈ H)).card = Nat.card H := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  omega

theorem core {Γ : Type*} [Group Γ] [Fintype Γ] (H : Subgroup Γ)
    (hAbl : ∀ a b : H, a*b=b*a) (k : ℕ) (hk : 2 ≤ k) (A : Finset Γ)
    (hh : 2 ≤ H.index) (hm : H.index < A.card) (hS : Sidon A k) :
    (A.card : ℝ)^k + (((A.card : ℝ) - H.index)/((H.index : ℝ) - 1))^k ≤ Fintype.card Γ := by
  classical
  have hQ : Fintype.card (Γ ⧸ H) = H.index := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  obtain ⟨μ, v, hv0, hsum, hv, hμ⟩ := spectral (Q := Γ ⧸ H) A (by rw [hQ]; exact hh)
    (stab_le_one H hAbl k hk A hS) (by rw [hQ]; exact hm)
  have hit := iterate A μ v hv k
  have hest := estimate A k (Nat.card H) μ v hv0 hsum hit (fiber_le H k A hS)
  rw [hQ] at hμ hest
  have hcardΓ : (Fintype.card Γ : ℝ) = (H.index : ℝ) * (Nat.card H : ℝ) := by
    have := Subgroup.index_mul_card H
    rw [Nat.card_eq_fintype_card (α := Γ)] at this
    exact_mod_cast this.symm
  have hν0 : 0 ≤ ((A.card : ℝ) - H.index)/((H.index : ℝ) - 1) := by
    apply div_nonneg
    · have : (H.index : ℝ) < A.card := by exact_mod_cast hm
      linarith
    · have : (2 : ℝ) ≤ H.index := by exact_mod_cast hh
      linarith
  have hpow : (((A.card : ℝ) - H.index)/((H.index : ℝ) - 1))^k ≤ ‖μ‖^k :=
    pow_le_pow_left₀ hν0 hμ k
  rw [hcardΓ]
  linarith

end P2M_66067a49

theorem solution {Γ : Type*} [Group Γ] [Fintype Γ] (H : Subgroup Γ)
    (hAbl : ∀ a b : H, a*b=b*a) (k : ℕ) (hk : 2 ≤ k) (A : Finset Γ)
    (hh : 2 ≤ H.index) (hΓ : 2*(2*H.index)^k ≤ Fintype.card Γ) (hS : Sidon A k) :
    let h := (H.index : ℝ)
    (A.card : ℝ) ≤ (1+((2*(h-1))^k)⁻¹)^(-(1 : ℝ)/k)*
      (Fintype.card Γ : ℝ)^((1 : ℝ)/k) := by
  intro h
  have h2 : (2 : ℝ) ≤ h := by show (2 : ℝ) ≤ (H.index : ℝ); exact_mod_cast hh
  have hh1 : 0 < h - 1 := by linarith
  have hm0 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hΓ' : 2 * (2 * h)^k ≤ (Fintype.card Γ : ℝ) := by
    show 2 * (2 * (H.index : ℝ))^k ≤ (Fintype.card Γ : ℝ); exact_mod_cast hΓ
  have hd : 0 < (2 * (h - 1))^k := by positivity
  have key : (A.card : ℝ)^k + ((A.card : ℝ) / (2*(h-1)))^k ≤ (Fintype.card Γ : ℝ) := by
    by_cases hcase : A.card ≤ 2 * H.index
    · have hm2 : (A.card : ℝ) ≤ 2 * h := by
        show (A.card : ℝ) ≤ 2 * (H.index : ℝ); exact_mod_cast hcase
      have e1 : (A.card : ℝ)^k ≤ (2*h)^k := pow_le_pow_left₀ hm0 hm2 k
      have e2 : (A.card : ℝ) / (2*(h-1)) ≤ 2 * h := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have e3 : ((A.card : ℝ) / (2*(h-1)))^k ≤ (2*h)^k := pow_le_pow_left₀ (by positivity) e2 k
      linarith
    · replace hcase := not_le.mp hcase
      have hm' : H.index < A.card := by omega
      have hcore := P2M_66067a49.core H hAbl k hk A hh hm' hS
      have hm2 : 2 * h < (A.card : ℝ) := by
        show 2 * (H.index : ℝ) < (A.card : ℝ); exact_mod_cast hcase
      have e2 : (A.card : ℝ) / (2*(h-1)) ≤ ((A.card : ℝ) - h)/(h-1) := by
        rw [div_le_div_iff₀ (by positivity) hh1]
        nlinarith
      have e3 : ((A.card : ℝ) / (2*(h-1)))^k ≤ (((A.card : ℝ) - h)/(h-1))^k :=
        pow_le_pow_left₀ (by positivity) e2 k
      have hcore' : (A.card : ℝ)^k + (((A.card : ℝ) - h)/(h-1))^k ≤ (Fintype.card Γ : ℝ) := hcore
      linarith
  have hc0 : 0 < 1 + ((2*(h-1))^k)⁻¹ := by positivity
  have key2 : (A.card : ℝ)^k * (1 + ((2*(h-1))^k)⁻¹) ≤ (Fintype.card Γ : ℝ) := by
    have : (A.card : ℝ)^k * (1 + ((2*(h-1))^k)⁻¹)
        = (A.card : ℝ)^k + ((A.card : ℝ) / (2*(h-1)))^k := by
      rw [div_pow]; field_simp
    linarith
  have hk0 : k ≠ 0 := by omega
  have hmk : (A.card : ℝ)^k ≤ (Fintype.card Γ : ℝ) / (1 + ((2*(h-1))^k)⁻¹) := by
    rw [le_div_iff₀ hc0]; exact key2
  have hrhs : (1 + ((2*(h-1))^k)⁻¹)^(-(1:ℝ)/k) * (Fintype.card Γ : ℝ)^((1:ℝ)/k)
      = ((Fintype.card Γ : ℝ) / (1 + ((2*(h-1))^k)⁻¹))^((1:ℝ)/k) := by
    rw [Real.div_rpow (by positivity) hc0.le, neg_div, Real.rpow_neg hc0.le]
    ring
  rw [hrhs]
  calc (A.card : ℝ) = ((A.card : ℝ)^k)^((1:ℝ)/k) := by
        rw [one_div, Real.pow_rpow_inv_natCast hm0 hk0]
    _ ≤ ((Fintype.card Γ : ℝ) / (1 + ((2*(h-1))^k)⁻¹))^((1:ℝ)/k) := by
        apply Real.rpow_le_rpow (by positivity) hmk (by positivity)
