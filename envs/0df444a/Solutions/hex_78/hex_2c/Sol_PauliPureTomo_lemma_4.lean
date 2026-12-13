-- Prove2me | solution 1 for PauliPureTomo.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-13T21:17:51.867979+00:00
-- url     : https://prove2.me/submissions/a04c3147-5625-4e64-b1de-4ad37ae7c369

import Mathlib
import Definitions.hex_73.hex_15.Def_PauliPureTomo_condState
open scoped BigOperators ComplexConjugate Matrix ComplexOrder
noncomputable section
open LindbladTolerant.Testing PauliPureTomo

private lemma p4_norm_proj {n : ℕ} (x : Vec n) (hx : IsUnitVec x) :
    (∑ i, ∑ j, Complex.normSq (proj x i j)) = 1 := by
  unfold IsUnitVec at hx
  simp only [proj, Complex.star_def, map_mul, Complex.normSq_conj, ← Finset.mul_sum, hx, mul_one]

-- The cross term factors into an inner product and its conjugate.
private lemma p4_cross {n : ℕ} (x y : Vec n) :
    (∑ i, ∑ j, (proj x i j * conj (proj y i j)).re) = fidelity x y := by
  have h : (∑ i, ∑ j, proj x i j * conj (proj y i j)) =
      (fidelity x y : ℂ) := by
    rw [fidelity, ← Complex.mul_conj]
    simp only [PauliPureTomo.inner, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    simp only [proj, Complex.star_def, map_mul, starRingEnd_self_apply]
    ring
  simpa only [Complex.re_sum, Complex.ofReal_re] using congrArg Complex.re h

private lemma p4_dist {n : ℕ} (x y : Vec n) (hx : IsUnitVec x) (hy : IsUnitVec y) :
    dF x y ^ 2 = 2 - 2 * fidelity x y := by
  unfold dF hsNorm
  rw [Real.sq_sqrt]
  swap
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  simp only [Matrix.sub_apply, Complex.normSq_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, p4_norm_proj x hx, p4_norm_proj y hy, p4_cross]
  ring

private lemma p4_split {m : ℕ} {α : Type*} [AddCommMonoid α] (f : Qubits (m + 1) → α) :
    ∑ z, f z = (∑ z : Qubits m, f (Fin.cons false z)) +
      ∑ z : Qubits m, f (Fin.cons true z) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp f,
    Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

private lemma p4_weights {m : ℕ} (ψ : Vec (m + 1)) (hψ : IsUnitVec ψ) :
    branchWeight ψ false + branchWeight ψ true = 1 := by
  unfold IsUnitVec at hψ
  rw [p4_split] at hψ
  exact hψ

private lemma p4_glue_unit {m : ℕ} (x y : Vec m) (hx : IsUnitVec x) (hy : IsUnitVec y)
    (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1) :
    IsUnitVec (glue a b x y) := by
  unfold IsUnitVec at *
  rw [p4_split]
  simpa [glue, map_mul, ← Finset.mul_sum, hx, hy] using h

private lemma p4_glue_inner {m : ℕ} (x y : Vec m) (a b : ℂ) (ψ : Vec (m + 1)) :
    PauliPureTomo.inner (glue a b x y) ψ =
      conj a * PauliPureTomo.inner x (branchVec ψ false) +
      conj b * PauliPureTomo.inner y (branchVec ψ true) := by
  unfold PauliPureTomo.inner
  rw [p4_split]
  simp [glue, branchVec, Finset.mul_sum, mul_assoc]

private lemma p4_branch_unit {m : ℕ} (ψ : Vec (m + 1)) (b : Bool)
    (hw : 0 < branchWeight ψ b) : IsUnitVec (branchState ψ b) := by
  unfold IsUnitVec branchState
  simp only [Complex.normSq_div, Complex.normSq_ofReal, ← sq,
    Real.sq_sqrt hw.le, ← Finset.sum_div]
  exact div_self hw.ne'

private lemma p4_branch_fid {m : ℕ} (ψ : Vec (m + 1)) (b : Bool) (x : Vec m)
    (hw : 0 < branchWeight ψ b) :
    fidelity x (branchState ψ b) = fidelity x (branchVec ψ b) / branchWeight ψ b := by
  unfold fidelity PauliPureTomo.inner branchState
  rw [show (∑ z, star (x z) * (branchVec ψ b z / (Real.sqrt (branchWeight ψ b) : ℂ))) =
      (∑ z, star (x z) * branchVec ψ b z) / (Real.sqrt (branchWeight ψ b) : ℂ) by
        simp only [Finset.sum_div, mul_div_assoc]]
  rw [Complex.normSq_div, Complex.normSq_ofReal, ← sq, Real.sq_sqrt hw.le]

-- Weighting the distance estimate removes the normalization denominator.
private lemma p4_branch_est {m : ℕ} (ψ : Vec (m + 1)) (b : Bool) (x : Vec m)
    (hx : IsUnitVec x) (a : ℝ) (ha : 0 ≤ a)
    (hd : 0 < branchWeight ψ b → dF x (branchState ψ b) ≤ Real.sqrt a) :
    2 * branchWeight ψ b - 2 * fidelity x (branchVec ψ b) ≤ branchWeight ψ b * a := by
  by_cases hw : 0 < branchWeight ψ b
  · have hn : 0 ≤ dF x (branchState ψ b) := Real.sqrt_nonneg _
    have hd' := pow_le_pow_left₀ hn (hd hw) 2
    rw [p4_dist _ _ hx (p4_branch_unit _ _ hw), Real.sq_sqrt ha,
      p4_branch_fid ψ b x hw] at hd'
    have h := mul_le_mul_of_nonneg_left hd' hw.le
    rw [mul_sub, mul_left_comm _ 2 (_ / _), mul_div_cancel₀ _ hw.ne'] at h
    linarith
  · have hwn : 0 ≤ branchWeight ψ b :=
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hwz := le_antisymm (le_of_not_gt hw) hwn
    rw [hwz, zero_mul, mul_zero]
    have hf : 0 ≤ fidelity x (branchVec ψ b) := Complex.normSq_nonneg _
    linarith

-- Normalize the pair of overlaps when possible. If both vanish, any unit pair works.
private lemma p4_coeffs (u v : ℂ) :
    ∃ a b : ℂ, Complex.normSq a + Complex.normSq b = 1 ∧
      Complex.normSq u + Complex.normSq v ≤ Complex.normSq (conj a * u + conj b * v) := by
  let w := Complex.normSq u + Complex.normSq v
  by_cases hw : 0 < w
  · let r : ℂ := (Real.sqrt w : ℂ)
    have hr : Complex.normSq r = w := by
      rw [show r = (Real.sqrt w : ℂ) from rfl, Complex.normSq_ofReal, ← sq, Real.sq_sqrt hw.le]
    refine ⟨u / r, v / r, ?_, ?_⟩
    · rw [Complex.normSq_div, Complex.normSq_div, hr, ← add_div]
      exact div_self hw.ne'
    · have he : conj (u / r) * u + conj (v / r) * v = (w : ℂ) / conj r := by
        rw [map_div₀, map_div₀, div_mul_eq_mul_div, div_mul_eq_mul_div,
          mul_comm (conj u), mul_comm (conj v), Complex.mul_conj, Complex.mul_conj,
          ← add_div, ← Complex.ofReal_add]
      rw [he, Complex.normSq_div, Complex.normSq_conj, hr, Complex.normSq_ofReal,
        mul_div_cancel_right₀ _ hw.ne']
  · refine ⟨1, 0, by simp, ?_⟩
    exact le_trans (le_of_not_gt hw) (Complex.normSq_nonneg _)

theorem solution {m : ℕ} (ψ : Vec (m + 1)) (hψ : IsUnitVec ψ) (φ₀ φ₁ : Vec m)
    (hφ₀ : IsUnitVec φ₀) (hφ₁ : IsUnitVec φ₁) (a₀ a₁ : ℝ) (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (h₀ : 0 < branchWeight ψ false → dF φ₀ (branchState ψ false) ≤ Real.sqrt a₀)
    (h₁ : 0 < branchWeight ψ true → dF φ₁ (branchState ψ true) ≤ Real.sqrt a₁) :
    ∃ c₀ c₁ : ℂ, Complex.normSq c₀ + Complex.normSq c₁ = 1 ∧
      dF (glue c₀ c₁ φ₀ φ₁) ψ ≤
        Real.sqrt (branchWeight ψ false * a₀ + branchWeight ψ true * a₁) := by
  have h₀' := p4_branch_est ψ false φ₀ hφ₀ a₀ ha₀ h₀
  have h₁' := p4_branch_est ψ true φ₁ hφ₁ a₁ ha₁ h₁
  obtain ⟨c₀, c₁, hc, hc'⟩ := p4_coeffs (PauliPureTomo.inner φ₀ (branchVec ψ false))
    (PauliPureTomo.inner φ₁ (branchVec ψ true))
  refine ⟨c₀, c₁, hc, Real.le_sqrt_of_sq_le ?_⟩
  rw [p4_dist _ _ (p4_glue_unit _ _ hφ₀ hφ₁ _ _ hc) hψ, fidelity, p4_glue_inner]
  unfold fidelity at h₀' h₁'
  linarith only [h₀', h₁', hc', p4_weights ψ hψ]
