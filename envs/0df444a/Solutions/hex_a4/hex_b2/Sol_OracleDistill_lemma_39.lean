-- Prove2me | solution 1 for OracleDistill.lemma_39
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:42:39.512773+00:00
-- url     : https://prove2.me/submissions/3831ff24-42ed-4ae9-bdd3-a68a3edc4845

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol
import Theorems.hex_a1.hex_21.Thm_OracleDistill_lemma_36

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable

namespace L39

lemma piOn_mulVec {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] (x : Bits n)
    (ψ : Bits n × E → ℂ) :
    piOn x *ᵥ ψ = fun p => if p.1 = x then ψ p else 0 := by
  funext p
  obtain ⟨x1, e1⟩ := p
  simp only [piOn, proj, ket, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  by_cases hx : x1 = x
  · subst hx
    simp
  · simp [hx]

/-- `‖ψ(x,·)‖² ≤ Λ_C(x)` for a unit vector of the codespace (from Lemma 36). -/
lemma slice_le {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] (r : ℕ)
    (P : Matrix (Bits n × E) (Bits n × E) ℂ) (hP : IsProj P) (C : Matrix (Kr n r) (Kr n r) ℂ)
    (hK : KLC r P C) (ψ : Bits n × E → ℂ) (hψ : IsUnitVec ψ) (hr : P *ᵥ ψ = ψ) (x : Bits n) :
    ∑ e : E, ‖ψ (x, e)‖ ^ 2 ≤ christoffel C x := by
  have h36 := lemma_36 r P hP C hK x
  have h := h36.dotProduct_mulVec_nonneg ψ
  have e1 : ((christoffel C x : ℂ) • P - P * piOn x * P) *ᵥ ψ =
      (christoffel C x : ℂ) • ψ - P *ᵥ (piOn x *ᵥ ψ) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hr, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hr]
  rw [e1] at h
  have hsP : star ψ ᵥ* P = star ψ := by
    conv_lhs => rw [← hP.1]
    rw [← Matrix.star_mulVec, hr]
  have e2 : star ψ ⬝ᵥ ((christoffel C x : ℂ) • ψ - P *ᵥ (piOn x *ᵥ ψ)) =
      (christoffel C x : ℂ) * (star ψ ⬝ᵥ ψ) - star ψ ⬝ᵥ (piOn x *ᵥ ψ) := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec, hsP]
  rw [e2] at h
  have e3 : star ψ ⬝ᵥ ψ = 1 := by
    unfold IsUnitVec at hψ
    simp only [dotProduct, Pi.star_apply]
    have : ∀ i, star (ψ i) * ψ i = ((‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
      intro i
      rw [Complex.star_def, Complex.conj_mul']
      push_cast; ring
    simp_rw [this]
    rw [← Complex.ofReal_sum, hψ, Complex.ofReal_one]
  have e4 : star ψ ⬝ᵥ (piOn x *ᵥ ψ) = ((∑ e : E, ‖ψ (x, e)‖ ^ 2 : ℝ) : ℂ) := by
    rw [piOn_mulVec]
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · simp only [if_true]
      push_cast
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Complex.star_def, Complex.conj_mul']
    · intro b _ hb
      simp [hb]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  rw [e3, e4, mul_one] at h
  have h' := (Complex.nonneg_iff.mp h).1
  simp only [Complex.sub_re, Complex.ofReal_re] at h'
  linarith

lemma sgn_norm {k : ℕ} (a z : Bits k) : ‖sgn a z‖ = 1 := by
  unfold sgn; rw [norm_pow, norm_neg, norm_one, one_pow]

lemma sgn_self {k : ℕ} (a z : Bits k) : star (sgn a z) * sgn a z = 1 := by
  unfold sgn
  rw [star_pow, star_neg, star_one, ← mul_pow]
  norm_num

end L39

/-- **Lemma 39** (Change in overlap from a single query; arXiv:2609.31596v1, Lemma 39, p. 83). Let
`P₁`, `P₂` be projectors onto two codespaces on a system containing the `n` designated qubits and the
`m`-qubit response register, each satisfying the KLC for `r` errors, with KL matrices `C₁`, `C₂`.
Then for any `|ψ₁⟩` in the range of `P₁`, any `|ψ₂⟩` in the range of `P₂`, and any Boolean oracles
`O_f`, `O_g`: `|⟨ψ₁|ψ₂⟩ − ⟨ψ₁|O_f† O_g|ψ₂⟩| ≤ 2 ∑_{x: f(x)≠g(x)} √(Λ_{C₁}(x) Λ_{C₂}(x))` (F20).
Reading: `|ψ₁⟩`, `|ψ₂⟩` are unit vectors (states). The system is `Bits n × (Bits m × A)`. -/
theorem solution {n m : ℕ} {A : Type} [Fintype A] [DecidableEq A] (r : ℕ)
    (P₁ P₂ : Matrix (Bits n × (Bits m × A)) (Bits n × (Bits m × A)) ℂ) (h₁ : IsProj P₁)
    (h₂ : IsProj P₂) (C₁ C₂ : Matrix (Kr n r) (Kr n r) ℂ) (hK₁ : KLC r P₁ C₁) (hK₂ : KLC r P₂ C₂)
    (ψ₁ ψ₂ : Bits n × (Bits m × A) → ℂ) (hψ₁ : IsUnitVec ψ₁) (hψ₂ : IsUnitVec ψ₂)
    (hr₁ : P₁ *ᵥ ψ₁ = ψ₁) (hr₂ : P₂ *ᵥ ψ₂ = ψ₂) (f g : Bits n → Bits m) :
    ‖ip ψ₁ ψ₂ - ip ψ₁ ((reindex (regroup n m A) (regroup n m A)
        (((boolOracleU f)ᴴ * boolOracleU g) ⊗ₖ (1 : Matrix A A ℂ))) *ᵥ ψ₂)‖ ≤
      2 * ∑ x : Bits n, if f x ≠ g x then
        Real.sqrt (christoffel C₁ x * christoffel C₂ x) else 0 := by
  set d : Bits n × (Bits m × A) → ℂ := fun p => star (sgn (f p.1) p.2.1) * sgn (g p.1) p.2.1
    with hd
  have hW : reindex (regroup n m A) (regroup n m A)
      (((boolOracleU f)ᴴ * boolOracleU g) ⊗ₖ (1 : Matrix A A ℂ)) = diagonal d := by
    unfold boolOracleU
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one,
      Matrix.diagonal_kronecker_diagonal, Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv]
    congr 1
    funext p
    obtain ⟨x, y, e⟩ := p
    simp [hd, regroup]
  have hWv : diagonal d *ᵥ ψ₂ = fun p => d p * ψ₂ p := by
    funext p; exact Matrix.mulVec_diagonal _ _ _
  rw [hW, hWv]
  have e1 : ip ψ₁ ψ₂ - ip ψ₁ (fun p => d p * ψ₂ p) =
      ∑ x : Bits n, ∑ q : Bits m × A, star (ψ₁ (x, q)) * ((1 - d (x, q)) * ψ₂ (x, q)) := by
    unfold ip
    rw [← Finset.sum_sub_distrib, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [e1]
  have hx : ∀ x : Bits n, ‖∑ q : Bits m × A, star (ψ₁ (x, q)) * ((1 - d (x, q)) * ψ₂ (x, q))‖ ≤
      2 * (if f x ≠ g x then Real.sqrt (christoffel C₁ x * christoffel C₂ x) else 0) := by
    intro x
    by_cases hfg : f x = g x
    · have : ∀ q : Bits m × A, star (ψ₁ (x, q)) * ((1 - d (x, q)) * ψ₂ (x, q)) = 0 := by
        intro q
        have : d (x, q) = 1 := by simp only [hd]; rw [hfg]; exact L39.sgn_self _ _
        rw [this, sub_self, zero_mul, mul_zero]
      rw [Finset.sum_eq_zero (fun q _ => this q), norm_zero, if_neg (not_not.mpr hfg), mul_zero]
    · rw [if_pos hfg]
      have hd1 : ∀ q, ‖1 - d (x, q)‖ ≤ 2 := by
        intro q
        have : ‖d (x, q)‖ = 1 := by
          simp only [hd, norm_mul, norm_star, L39.sgn_norm, mul_one]
        calc ‖1 - d (x, q)‖ ≤ ‖(1 : ℂ)‖ + ‖d (x, q)‖ := norm_sub_le _ _
          _ = 2 := by rw [this, norm_one]; norm_num
      have hs1 := L39.slice_le r P₁ h₁ C₁ hK₁ ψ₁ hψ₁ hr₁ x
      have hs2 := L39.slice_le r P₂ h₂ C₂ hK₂ ψ₂ hψ₂ hr₂ x
      have hCS := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun q : Bits m × A => ‖ψ₁ (x, q)‖)
        (fun q => ‖ψ₂ (x, q)‖)
      have hΛ1 : 0 ≤ christoffel C₁ x := le_trans (by positivity) hs1
      calc ‖∑ q : Bits m × A, star (ψ₁ (x, q)) * ((1 - d (x, q)) * ψ₂ (x, q))‖
          ≤ ∑ q : Bits m × A, ‖star (ψ₁ (x, q)) * ((1 - d (x, q)) * ψ₂ (x, q))‖ := norm_sum_le _ _
        _ ≤ ∑ q : Bits m × A, 2 * (‖ψ₁ (x, q)‖ * ‖ψ₂ (x, q)‖) := by
          apply Finset.sum_le_sum
          intro q _
          rw [norm_mul, norm_mul, norm_star]
          have := hd1 q
          have h0 : 0 ≤ ‖ψ₁ (x, q)‖ := norm_nonneg _
          have h0' : 0 ≤ ‖ψ₂ (x, q)‖ := norm_nonneg _
          nlinarith [mul_nonneg h0 h0']
        _ = 2 * ∑ q : Bits m × A, ‖ψ₁ (x, q)‖ * ‖ψ₂ (x, q)‖ := by rw [Finset.mul_sum]
        _ ≤ 2 * (Real.sqrt (∑ q : Bits m × A, ‖ψ₁ (x, q)‖ ^ 2) *
              Real.sqrt (∑ q : Bits m × A, ‖ψ₂ (x, q)‖ ^ 2)) := by linarith
        _ ≤ 2 * (Real.sqrt (christoffel C₁ x) * Real.sqrt (christoffel C₂ x)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul (Real.sqrt_le_sqrt hs1) (Real.sqrt_le_sqrt hs2) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
        _ = 2 * Real.sqrt (christoffel C₁ x * christoffel C₂ x) := by
          rw [Real.sqrt_mul hΛ1]
  calc ‖∑ x : Bits n, ∑ q : Bits m × A, star (ψ₁ (x, q)) * ((1 - d (x, q)) * ψ₂ (x, q))‖
      ≤ ∑ x : Bits n, ‖∑ q : Bits m × A, star (ψ₁ (x, q)) * ((1 - d (x, q)) * ψ₂ (x, q))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ x : Bits n, 2 * (if f x ≠ g x then
          Real.sqrt (christoffel C₁ x * christoffel C₂ x) else 0) := Finset.sum_le_sum fun x _ => hx x
    _ = _ := by rw [Finset.mul_sum]

