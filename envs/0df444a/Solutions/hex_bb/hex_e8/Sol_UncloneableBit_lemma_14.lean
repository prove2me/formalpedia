-- Prove2me | solution 1 for UncloneableBit.lemma_14
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:41:21.030091+00:00
-- url     : https://prove2.me/submissions/2dfaaae0-f816-415a-b120-9b6b1825b4d0

import Mathlib
import Definitions.hex_bf.hex_90.Def_UncloneableBit_Quantum

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MeasureTheory QAdvFew.PoQOracle.Supplement

open UncloneableBit
private lemma mulVec_normsq_le' {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ)
    (hX : opNorm X ≤ 1) (v : ι → ℂ) : ∑ i, ‖(X *ᵥ v) i‖ ^ 2 ≤ ∑ i, ‖v i‖ ^ 2 := by
  have h := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X).le_opNorm (WithLp.toLp 2 v)
  rw [Matrix.toEuclideanCLM_toLp] at h
  have h1 : ‖(WithLp.toLp 2 (X *ᵥ v) : EuclideanSpace ℂ ι)‖ ≤
      ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ := by
    calc _ ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X‖ *
          ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ := h
      _ ≤ 1 * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ := by
          gcongr
          exact hX
      _ = _ := one_mul _
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h1
  simp only [PiLp.toLp_apply] at h1
  exact (Real.sqrt_le_sqrt_iff (by positivity)).1 h1


private lemma collapse' (k : ℕ) {B' C' : Type} [Fintype B'] [DecidableEq B'] [Fintype C']
    [DecidableEq C'] (ψ : B' × (Fin 2 × Fin k) × C' → ℂ) (ψ' : (Fin 2 × Fin k) × B' × C' → ℂ)
    (P : Matrix ((Fin 2 × Fin k) × B') ((Fin 2 × Fin k) × B') ℂ)
    (Q : Matrix ((Fin 2 × Fin k) × C') ((Fin 2 × Fin k) × C') ℂ)
    (b : Fin 2) (c : ℂ)
    (hphi : ∀ a x : Fin 2 × Fin k, phiPlus (Fin 2 × Fin k) (a, x) = if a = x then c else 0) :
    (∑ a : Fin 2 × Fin k, ∑ xB : Fin 2 × Fin k, ∑ xB' : B', ∑ xC : Fin 2 × Fin k, ∑ xC' : C',
      ∑ a' : Fin 2 × Fin k, ∑ yB : Fin 2 × Fin k, ∑ yB' : B', ∑ yC : Fin 2 × Fin k, ∑ yC' : C',
        star (phiPlus (Fin 2 × Fin k) (a, xB) * ψ (xB', xC, xC')) *
          (Abit k b a a' * P (xB, xB') (yB, yB') * Q (xC, xC') (yC, yC')) *
          (phiPlus (Fin 2 × Fin k) (a', yC) * ψ' (yB, yB', yC'))) =
    ∑ a : Fin 2 × Fin k, (if a.1 = b then star c * c else 0) *
      ∑ xB' : B', ∑ xC : Fin 2 × Fin k, ∑ xC' : C', ∑ yB : Fin 2 × Fin k, ∑ yB' : B', ∑ yC' : C',
        star (ψ (xB', xC, xC')) * P (a, xB') (yB, yB') * Q (xC, xC') (a, yC') *
          ψ' (yB, yB', yC') := by
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single a]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro xB' _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro xC _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro xC' _
    rw [Finset.sum_eq_single a]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro yB _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro yB' _
      rw [Finset.sum_eq_single a]
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro yC' _
        have hAa : Abit k b a a = if a.1 = b then 1 else 0 := by
          unfold Abit
          by_cases h : a.1 = b <;> simp [h]
        rw [hphi, if_pos rfl, hAa]
        by_cases hab : a.1 = b
        · simp only [hab, if_true, star_mul']
          ring
        · simp [hab]
      · intro yC _ hyC
        apply Finset.sum_eq_zero
        intro yC' _
        rw [hphi a yC, if_neg (Ne.symm hyC)]
        ring
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro a' _ ha'
      have hA0 : Abit k b a a' = 0 := by
        unfold Abit
        rw [if_neg]
        rintro ⟨h1, h2, h3⟩
        exact ha' (Prod.ext (h2.trans h1.symm) h3.symm)
      simp [hA0]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro xB _ hxB
    have h0 : phiPlus (Fin 2 × Fin k) (a, xB) = 0 := by
      rw [hphi, if_neg (Ne.symm hxB)]
    simp [h0]
  · intro h
    exact absurd (Finset.mem_univ _) h


private lemma reorder5' {α β γ δ ε : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype ε] (f : α → β → γ → δ → ε → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ e, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d e := by
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm]

private lemma reorder3' {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]

/-- Lemma 14, arXiv:2603.08916v2, p. 13: let `H_A, H_B, H_C` be `d`-dimensional (`d = 2k`, each the
register `{0,1} × [k]`), `H_{B'}`, `H_{C'}` arbitrary finite-dimensional, `|ψ⟩ ∈ H_{B'CC'}` and
`|ψ'⟩ ∈ H_{BB'C'}` unit vectors, `P ∈ B(H_{BB'})`, `Q ∈ B(H_{CC'})` positive semidefinite of
operator norm `≤ 1`, and `A_b = |b⟩⟨b| ⊗ I`. Then
`|(⟨ϕ⁺|_{AB} ⊗ ⟨ψ|_{B'CC'})(A_b ⊗ P ⊗ Q)(|ϕ⁺⟩_{AC} ⊗ |ψ'⟩_{BB'C'})| ≤ 1/d`. The matrix element is
written out over the computational bases of `A, B, B', C, C'`. -/
theorem solution (k : ℕ) (hk : 1 ≤ k) {B' C' : Type} [Fintype B'] [DecidableEq B'] [Fintype C']
    [DecidableEq C'] (ψ : B' × (Fin 2 × Fin k) × C' → ℂ) (ψ' : (Fin 2 × Fin k) × B' × C' → ℂ)
    (hψ : IsUnitVec ψ) (hψ' : IsUnitVec ψ')
    (P : Matrix ((Fin 2 × Fin k) × B') ((Fin 2 × Fin k) × B') ℂ)
    (Q : Matrix ((Fin 2 × Fin k) × C') ((Fin 2 × Fin k) × C') ℂ)
    (hP : P.PosSemidef) (hPn : opNorm P ≤ 1) (hQ : Q.PosSemidef) (hQn : opNorm Q ≤ 1)
    (b : Fin 2) :
    ‖∑ a : Fin 2 × Fin k, ∑ xB : Fin 2 × Fin k, ∑ xB' : B', ∑ xC : Fin 2 × Fin k, ∑ xC' : C',
      ∑ a' : Fin 2 × Fin k, ∑ yB : Fin 2 × Fin k, ∑ yB' : B', ∑ yC : Fin 2 × Fin k, ∑ yC' : C',
        star (phiPlus (Fin 2 × Fin k) (a, xB) * ψ (xB', xC, xC')) *
          (Abit k b a a' * P (xB, xB') (yB, yB') * Q (xC, xC') (yC, yC')) *
          (phiPlus (Fin 2 × Fin k) (a', yC) * ψ' (yB, yB', yC'))‖ ≤
      1 / ((2 * k : ℕ) : ℝ)  := by
  classical
  set c : ℂ := (((Real.sqrt (Fintype.card (Fin 2 × Fin k) : ℝ))⁻¹ : ℝ) : ℂ) with hc
  have hphi : ∀ a x : Fin 2 × Fin k, phiPlus (Fin 2 × Fin k) (a, x) = if a = x then c else 0 := by
    intro a x
    simp only [phiPlus, hc]
  have hcard : (Fintype.card (Fin 2 × Fin k) : ℝ) = ((2 * k : ℕ) : ℝ) := by simp
  have hkpos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by
    have : 0 < 2 * k := by omega
    exact_mod_cast this
  have hcc : star c * c = ((1 / ((2 * k : ℕ) : ℝ) : ℝ) : ℂ) := by
    rw [hc, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    rw [hcard, ← mul_inv, Real.mul_self_sqrt hkpos.le, one_div]
  rw [collapse' k ψ ψ' P Q b c hphi]
  -- the contracted vectors
  set z : (Fin 2 × Fin k) → C' → B' → ℂ := fun a yC' xB' =>
    ∑ xC : Fin 2 × Fin k, ∑ xC' : C', star (Q (xC, xC') (a, yC')) * ψ (xB', xC, xC') with hz
  set w : (Fin 2 × Fin k) → B' → C' → ℂ := fun a xB' yC' =>
    ∑ yB : Fin 2 × Fin k, ∑ yB' : B', P (a, xB') (yB, yB') * ψ' (yB, yB', yC') with hw
  have hQh : ∀ i j, star (Q i j) = Q j i := fun i j => hQ.1.apply j i
  have hT : ∀ a, (∑ xB' : B', ∑ xC : Fin 2 × Fin k, ∑ xC' : C', ∑ yB : Fin 2 × Fin k,
      ∑ yB' : B', ∑ yC' : C', star (ψ (xB', xC, xC')) * P (a, xB') (yB, yB') *
        Q (xC, xC') (a, yC') * ψ' (yB, yB', yC')) =
      ∑ xB' : B', ∑ yC' : C', star (z a yC' xB') * w a xB' yC' := by
    intro a
    apply Finset.sum_congr rfl
    intro xB' _
    rw [reorder5']
    apply Finset.sum_congr rfl
    intro yC' _
    simp only [hz, hw, star_sum, star_mul', star_star]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro xC _
    apply Finset.sum_congr rfl
    intro xC' _
    apply Finset.sum_congr rfl
    intro yB _
    apply Finset.sum_congr rfl
    intro yB' _
    ring
  simp_rw [hT]
  -- the norm bounds for the contracted vectors
  have hw2 : ∑ a : Fin 2 × Fin k, ∑ xB' : B', ∑ yC' : C', ‖w a xB' yC'‖ ^ 2 ≤ 1 := by
    rw [reorder3']
    have h1 : ∀ yC' : C', ∑ a : Fin 2 × Fin k, ∑ xB' : B', ‖w a xB' yC'‖ ^ 2 ≤
        ∑ q : (Fin 2 × Fin k) × B', ‖ψ' (q.1, q.2, yC')‖ ^ 2 := by
      intro yC'
      have := mulVec_normsq_le' P hPn (fun p : (Fin 2 × Fin k) × B' => ψ' (p.1, p.2, yC'))
      rw [Fintype.sum_prod_type (f := fun i : (Fin 2 × Fin k) × B' =>
        ‖(P *ᵥ fun p : (Fin 2 × Fin k) × B' => ψ' (p.1, p.2, yC')) i‖ ^ 2)] at this
      refine le_trans (le_of_eq ?_) this
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro xB' _
      congr 2
      simp only [hw, Matrix.mulVec, dotProduct]
      rw [Fintype.sum_prod_type (f := fun q : (Fin 2 × Fin k) × B' =>
        P (a, xB') q * ψ' (q.1, q.2, yC'))]
    have e1 : ∑ x : (Fin 2 × Fin k) × B' × C', ‖ψ' x‖ ^ 2 =
        ∑ q : (Fin 2 × Fin k) × B', ∑ yC' : C', ‖ψ' (q.1, q.2, yC')‖ ^ 2 := by
      rw [← Fintype.sum_prod_type' (f := fun (q : (Fin 2 × Fin k) × B') (yC' : C') =>
        ‖ψ' (q.1, q.2, yC')‖ ^ 2)]
      exact Fintype.sum_equiv (Equiv.prodAssoc _ _ _).symm _ _ (fun x => rfl)
    calc ∑ yC' : C', ∑ a : Fin 2 × Fin k, ∑ xB' : B', ‖w a xB' yC'‖ ^ 2
        ≤ ∑ yC' : C', ∑ q : (Fin 2 × Fin k) × B', ‖ψ' (q.1, q.2, yC')‖ ^ 2 :=
          Finset.sum_le_sum (fun yC' _ => h1 yC')
      _ = ∑ x : (Fin 2 × Fin k) × B' × C', ‖ψ' x‖ ^ 2 := by
          rw [e1, Finset.sum_comm]
      _ = 1 := hψ'
  have hz2 : ∑ a : Fin 2 × Fin k, ∑ xB' : B', ∑ yC' : C', ‖z a yC' xB'‖ ^ 2 ≤ 1 := by
    rw [Finset.sum_comm]
    have h1 : ∀ xB' : B', ∑ a : Fin 2 × Fin k, ∑ yC' : C', ‖z a yC' xB'‖ ^ 2 ≤
        ∑ q : (Fin 2 × Fin k) × C', ‖ψ (xB', q.1, q.2)‖ ^ 2 := by
      intro xB'
      have := mulVec_normsq_le' Q hQn (fun p : (Fin 2 × Fin k) × C' => ψ (xB', p.1, p.2))
      rw [Fintype.sum_prod_type (f := fun i : (Fin 2 × Fin k) × C' =>
        ‖(Q *ᵥ fun p : (Fin 2 × Fin k) × C' => ψ (xB', p.1, p.2)) i‖ ^ 2)] at this
      refine le_trans (le_of_eq ?_) this
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro yC' _
      congr 2
      simp only [hz, Matrix.mulVec, dotProduct]
      rw [Fintype.sum_prod_type (f := fun q : (Fin 2 × Fin k) × C' =>
        Q (a, yC') q * ψ (xB', q.1, q.2))]
      apply Finset.sum_congr rfl
      intro xC _
      apply Finset.sum_congr rfl
      intro xC' _
      rw [hQh]
    have e1 : ∑ x : B' × (Fin 2 × Fin k) × C', ‖ψ x‖ ^ 2 =
        ∑ xB' : B', ∑ q : (Fin 2 × Fin k) × C', ‖ψ (xB', q.1, q.2)‖ ^ 2 := by
      rw [Fintype.sum_prod_type (f := fun x : B' × (Fin 2 × Fin k) × C' => ‖ψ x‖ ^ 2)]
    calc ∑ xB' : B', ∑ a : Fin 2 × Fin k, ∑ yC' : C', ‖z a yC' xB'‖ ^ 2
        ≤ ∑ xB' : B', ∑ q : (Fin 2 × Fin k) × C', ‖ψ (xB', q.1, q.2)‖ ^ 2 :=
          Finset.sum_le_sum (fun xB' _ => h1 xB')
      _ = ∑ x : B' × (Fin 2 × Fin k) × C', ‖ψ x‖ ^ 2 := e1.symm
      _ = 1 := hψ
  -- Cauchy–Schwarz
  have hCS : ∑ a : Fin 2 × Fin k, ∑ xB' : B', ∑ yC' : C', ‖z a yC' xB'‖ * ‖w a xB' yC'‖ ≤ 1 := by
    have hflat : ∀ g : (Fin 2 × Fin k) → B' → C' → ℝ,
        ∑ a, ∑ xB', ∑ yC', g a xB' yC' = ∑ p : (Fin 2 × Fin k) × B' × C', g p.1 p.2.1 p.2.2 := by
      intro g
      rw [Fintype.sum_prod_type (f := fun p : (Fin 2 × Fin k) × B' × C' => g p.1 p.2.1 p.2.2)]
      apply Finset.sum_congr rfl
      intro a _
      rw [Fintype.sum_prod_type (f := fun r : B' × C' => g a r.1 r.2)]
    have key := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ((Fin 2 × Fin k) × B' × C'))
      (fun p => ‖z p.1 p.2.2 p.2.1‖) (fun p => ‖w p.1 p.2.1 p.2.2‖)
    rw [← hflat (fun a xB' yC' => ‖z a yC' xB'‖ * ‖w a xB' yC'‖),
      ← hflat (fun a xB' yC' => ‖z a yC' xB'‖ ^ 2),
      ← hflat (fun a xB' yC' => ‖w a xB' yC'‖ ^ 2)] at key
    have hprod : (∑ a : Fin 2 × Fin k, ∑ xB' : B', ∑ yC' : C', ‖z a yC' xB'‖ ^ 2) *
        (∑ a : Fin 2 × Fin k, ∑ xB' : B', ∑ yC' : C', ‖w a xB' yC'‖ ^ 2) ≤ 1 := by
      have h0 : 0 ≤ ∑ a : Fin 2 × Fin k, ∑ xB' : B', ∑ yC' : C', ‖w a xB' yC'‖ ^ 2 := by
        positivity
      calc _ ≤ 1 * (∑ a : Fin 2 × Fin k, ∑ xB' : B', ∑ yC' : C', ‖w a xB' yC'‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hz2 h0
        _ ≤ 1 := by linarith
    have hnn : 0 ≤ ∑ a : Fin 2 × Fin k, ∑ xB' : B', ∑ yC' : C', ‖z a yC' xB'‖ * ‖w a xB' yC'‖ := by
      positivity
    nlinarith [key, hprod, hnn]
  -- the final estimate
  have hterm : ∀ a : Fin 2 × Fin k,
      ‖(if a.1 = b then star c * c else 0) * ∑ xB' : B', ∑ yC' : C', star (z a yC' xB') * w a xB' yC'‖
        ≤ 1 / ((2 * k : ℕ) : ℝ) * ∑ xB' : B', ∑ yC' : C', ‖z a yC' xB'‖ * ‖w a xB' yC'‖ := by
    intro a
    rw [norm_mul]
    have h1 : ‖(if a.1 = b then star c * c else 0)‖ ≤ 1 / ((2 * k : ℕ) : ℝ) := by
      split_ifs
      · rw [hcc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      · simp only [norm_zero]
        positivity
    have h2 : ‖∑ xB' : B', ∑ yC' : C', star (z a yC' xB') * w a xB' yC'‖ ≤
        ∑ xB' : B', ∑ yC' : C', ‖z a yC' xB'‖ * ‖w a xB' yC'‖ := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun xB' _ => ?_))
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun yC' _ => ?_))
      rw [norm_mul, norm_star]
    exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  calc ‖∑ a : Fin 2 × Fin k, (if a.1 = b then star c * c else 0) *
        ∑ xB' : B', ∑ yC' : C', star (z a yC' xB') * w a xB' yC'‖
      ≤ ∑ a : Fin 2 × Fin k, ‖(if a.1 = b then star c * c else 0) *
        ∑ xB' : B', ∑ yC' : C', star (z a yC' xB') * w a xB' yC'‖ := norm_sum_le _ _
    _ ≤ ∑ a : Fin 2 × Fin k, 1 / ((2 * k : ℕ) : ℝ) *
        ∑ xB' : B', ∑ yC' : C', ‖z a yC' xB'‖ * ‖w a xB' yC'‖ :=
        Finset.sum_le_sum (fun a _ => hterm a)
    _ = 1 / ((2 * k : ℕ) : ℝ) *
        ∑ a : Fin 2 × Fin k, ∑ xB' : B', ∑ yC' : C', ‖z a yC' xB'‖ * ‖w a xB' yC'‖ := by
        rw [Finset.mul_sum]
    _ ≤ 1 / ((2 * k : ℕ) : ℝ) * 1 := by gcongr
    _ = 1 / ((2 * k : ℕ) : ℝ) := mul_one _
