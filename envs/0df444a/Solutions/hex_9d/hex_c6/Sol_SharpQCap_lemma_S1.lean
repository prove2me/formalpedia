-- Prove2me | solution 1 for SharpQCap.lemma_S1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:14:20.663669+00:00
-- url     : https://prove2.me/submissions/828f15ae-f400-4dff-9fd7-0db98c3f3a1b

import Mathlib
import Definitions.hex_4c.hex_de.Def_SharpQCap_Boolean

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Matrix
open scoped InnerProductSpace ComplexOrder

namespace SharpQCap
namespace S1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma sp_inner (P : H →L[ℂ] H) (hP : IsStarProjection P) (a b : H) :
    ⟪P a, b⟫_ℂ = ⟪a, P b⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left]
  congr 1
  rw [← ContinuousLinearMap.star_eq_adjoint, hP.isSelfAdjoint.star_eq]

lemma sp_idem (P : H →L[ℂ] H) (hP : IsStarProjection P) (a : H) : P (P a) = P a := by
  have h := hP.isIdempotentElem
  have h2 : (P * P) a = P a := by rw [h]
  simpa using h2

lemma gram_bound (P Q : H →L[ℂ] H) (hP : IsStarProjection P) (hQ : IsStarProjection Q) (ψ : H) :
    ‖⟪P ψ, Q ψ⟫_ℂ‖ ≤ ‖P * Q‖ * ‖P ψ‖ * ‖Q ψ‖ := by
  have h1 : ⟪P ψ, Q ψ⟫_ℂ = ⟪P ψ, (P * Q) (Q ψ)⟫_ℂ := by
    rw [ContinuousLinearMap.mul_apply, sp_idem Q hQ, ← sp_inner P hP, sp_idem P hP]
  rw [h1]
  calc ‖⟪P ψ, (P * Q) (Q ψ)⟫_ℂ‖ ≤ ‖P ψ‖ * ‖(P * Q) (Q ψ)‖ := norm_inner_le_norm _ _
    _ ≤ ‖P ψ‖ * (‖P * Q‖ * ‖Q ψ‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖P * Q‖ * ‖P ψ‖ * ‖Q ψ‖ := by ring

lemma rot3 {α β γ M : Type*} [AddCommMonoid M] [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → M) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm

/-- a positive semidefinite real matrix gives a nonnegative Gram form -/
lemma psd_form {X : Type} [Fintype X] [DecidableEq X] (N : Matrix X X ℝ) (hN : N.PosSemidef)
    (u : X → H) : 0 ≤ (∑ x, ∑ y, ((N x y : ℝ) : ℂ) * ⟪u x, u y⟫_ℂ).re := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hN
  have hN' : ∀ x y, N x y = ∑ i, v i x * v i y := by
    intro x y
    rw [hv]
    simp [Matrix.sum_apply, vecMulVec_apply]
  have e1 : ∀ i, ⟪∑ x, ((v i x : ℝ) : ℂ) • u x, ∑ y, ((v i y : ℝ) : ℂ) • u y⟫_ℂ =
      ∑ y, ∑ x, ((v i x * v i y : ℝ) : ℂ) * ⟪u x, u y⟫_ℂ := by
    intro i
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => ?_))
    push_cast
    ring
  have key : ∑ x, ∑ y, ((N x y : ℝ) : ℂ) * ⟪u x, u y⟫_ℂ =
      ∑ i, ⟪∑ x, ((v i x : ℝ) : ℂ) • u x, ∑ y, ((v i y : ℝ) : ℂ) • u y⟫_ℂ := by
    calc ∑ x, ∑ y, ((N x y : ℝ) : ℂ) * ⟪u x, u y⟫_ℂ
        = ∑ y, ∑ x, ((N x y : ℝ) : ℂ) * ⟪u x, u y⟫_ℂ := Finset.sum_comm
      _ = ∑ y, ∑ x, ∑ i, ((v i x * v i y : ℝ) : ℂ) * ⟪u x, u y⟫_ℂ := by
          refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => ?_))
          rw [hN' x y]
          push_cast
          rw [Finset.sum_mul]
      _ = ∑ i, ∑ y, ∑ x, ((v i x * v i y : ℝ) : ℂ) * ⟪u x, u y⟫_ℂ :=
          rot3 (fun y x i => ((v i x * v i y : ℝ) : ℂ) * ⟪u x, u y⟫_ℂ)
      _ = ∑ i, ⟪∑ x, ((v i x : ℝ) : ℂ) • u x, ∑ y, ((v i y : ℝ) : ℂ) • u y⟫_ℂ :=
          Finset.sum_congr rfl (fun i _ => (e1 i).symm)
  rw [key, Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  have := inner_self_eq_norm_sq (𝕜 := ℂ) (∑ x, ((v i x : ℝ) : ℂ) • u x)
  rw [RCLike.re_to_complex] at this
  rw [this]
  positivity

lemma quad_le {X : Type} [Fintype X] [DecidableEq X] (M : Matrix X X ℝ) (v : X → ℝ) :
    |v ⬝ᵥ (M *ᵥ v)| ≤ opNormR M * (v ⬝ᵥ v) := by
  set ev : EuclideanSpace ℝ X := WithLp.toLp 2 v
  have h1 : v ⬝ᵥ (M *ᵥ v) = inner ℝ ev (Matrix.toEuclideanCLM (𝕜 := ℝ) M ev) := by
    rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_eq_star_dotProduct]
    simp [ev, dotProduct_comm]
  have h2 : v ⬝ᵥ v = ‖ev‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [ev]
  rw [h1, h2]
  calc |inner ℝ ev (Matrix.toEuclideanCLM (𝕜 := ℝ) M ev)|
      ≤ ‖ev‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M ev‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖ev‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖ev‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = opNormR M * ‖ev‖ ^ 2 := by
        unfold opNormR
        ring

lemma shift_psd {X : Type} [Fintype X] [DecidableEq X] (M : Matrix X X ℝ) (hM : Mᵀ = M)
    (ζ : ℝ) (hζ : opNormR M ≤ ζ) : (ζ • (1 : Matrix X X ℝ) + M).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    rw [show Mᴴ = Mᵀ from rfl, hM]
    simp
  · intro v
    simp only [star_trivial]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    have h1 := quad_le M v
    have h2 : 0 ≤ v ⬝ᵥ v := by
      simp only [dotProduct]
      exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    have h3 := neg_abs_le (v ⬝ᵥ (M *ᵥ v))
    nlinarith

lemma umat_apply (n : ℕ) (x y : Fin n → Bool) : Umat n x y = ((2 : ℝ) ^ n)⁻¹ := by
  simp only [Umat, Matrix.of_apply]
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]

theorem main (n : ℕ) (P : (Fin n → Bool) → H →L[ℂ] H) (hP : ∀ x, IsStarProjection (P x))
    (W : Matrix (Fin n → Bool) (Fin n → Bool) ℝ) (ζ L η : ℝ) (hWsymm : W.IsSymm)
    (hW1 : W *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1) (hζ : opNormR (W - Umat n) ≤ ζ)
    (hL : ∀ x, ∑ y, |W x y| ≤ L) (hη : ∀ x y, W x y ≠ 0 → ‖P x * P y‖ ≤ η) :
    ‖((2 : ℂ) ^ n)⁻¹ • ∑ x, P x‖ ≤ ζ + Real.sqrt (L * η) := by
  set A := ((2 : ℂ) ^ n)⁻¹ • ∑ x, P x with hAdef
  set x0 : Fin n → Bool := fun _ => false
  have hζ0 : 0 ≤ ζ := (norm_nonneg _).trans hζ
  have hL0 : 0 ≤ L := (Finset.sum_nonneg (fun y _ => abs_nonneg _)).trans (hL x0)
  have hη0 : 0 ≤ η := by
    have h1 := congrFun hW1 x0
    simp only [mulVec, dotProduct, mul_one] at h1
    have : ∃ y, W x0 y ≠ 0 := by
      by_contra hc
      push Not at hc
      rw [Finset.sum_eq_zero (fun y _ => hc y)] at h1
      norm_num at h1
    obtain ⟨y, hy⟩ := this
    exact (norm_nonneg _).trans (hη x0 y hy)
  have hsymm : ∀ x y, W x y = W y x := by
    intro x y
    have := congrFun (congrFun hWsymm y) x
    rw [Matrix.transpose_apply] at this
    exact this
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hcard : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
  -- `‖A‖ ≤ 1`
  have hA1 : ‖A‖ ≤ 1 := by
    rw [hAdef]
    refine (norm_smul_le _ _).trans ?_
    have h1 : ‖∑ x, P x‖ ≤ ∑ x : Fin n → Bool, (1 : ℝ) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun x _ => (hP x).norm_le))
    simp only [Finset.sum_const, hcard, nsmul_eq_mul, mul_one] at h1
    have h2 : ‖((2 : ℂ) ^ n)⁻¹‖ = ((2 : ℝ) ^ n)⁻¹ := by
      rw [norm_inv, norm_pow]
      simp
    rw [h2]
    calc ((2 : ℝ) ^ n)⁻¹ * ‖∑ x, P x‖ ≤ ((2 : ℝ) ^ n)⁻¹ * (2 ^ n : ℕ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 := by
          push_cast
          field_simp
  -- the key quadratic inequality
  have hkey : ∀ ψ : H, ‖A ψ‖ ^ 2 ≤ (ζ + L * η) * (⟪ψ, A ψ⟫_ℂ).re := by
    intro ψ
    set u : (Fin n → Bool) → H := fun x => P x ψ with hu
    set S : ℝ := ∑ x, ‖u x‖ ^ 2 with hS
    have hAψ : A ψ = ((2 : ℂ) ^ n)⁻¹ • ∑ x, u x := by
      simp [hAdef, hu, ContinuousLinearMap.sum_apply]
    have hc : ((2 : ℂ) ^ n)⁻¹ = (((2 : ℝ) ^ n)⁻¹ : ℝ) := by push_cast; rfl
    have hnorm : ‖A ψ‖ ^ 2 = (((2 : ℝ) ^ n)⁻¹) ^ 2 * (∑ x, ∑ y, ⟪u x, u y⟫_ℂ).re := by
      rw [hAψ, norm_smul, mul_pow]
      congr 1
      · rw [norm_inv, norm_pow]
        simp
      · rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex, sum_inner]
        simp only [inner_sum]
    have hinner : (⟪ψ, A ψ⟫_ℂ).re = ((2 : ℝ) ^ n)⁻¹ * S := by
      rw [hAψ, inner_smul_right, inner_sum, hc, Complex.re_ofReal_mul, Complex.re_sum, hS]
      congr 1
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have : ⟪ψ, u x⟫_ℂ = ⟪u x, u x⟫_ℂ := by
        simp only [hu]
        conv_lhs => rw [← sp_idem (P x) (hP x) ψ]
        rw [← sp_inner (P x) (hP x)]
      rw [this, ← RCLike.re_to_complex, inner_self_eq_norm_sq]
    -- the `W` part
    have hWpart : (∑ x, ∑ y, ((W x y : ℝ) : ℂ) * ⟪u x, u y⟫_ℂ).re ≤ L * η * S := by
      rw [Complex.re_sum]
      have hterm : ∀ x y, (((W x y : ℝ) : ℂ) * ⟪u x, u y⟫_ℂ).re ≤
          η / 2 * (|W x y| * ‖u x‖ ^ 2 + |W x y| * ‖u y‖ ^ 2) := by
        intro x y
        by_cases hW0 : W x y = 0
        · rw [hW0]
          simp
        · have hg := gram_bound (P x) (P y) (hP x) (hP y) ψ
          have hb : ‖⟪u x, u y⟫_ℂ‖ ≤ η * ‖u x‖ * ‖u y‖ := by
            refine hg.trans ?_
            have := hη x y hW0
            have h5 : 0 ≤ ‖u x‖ * ‖u y‖ := by positivity
            nlinarith
          have h6 : (((W x y : ℝ) : ℂ) * ⟪u x, u y⟫_ℂ).re ≤ |W x y| * (η * ‖u x‖ * ‖u y‖) := by
            refine (Complex.re_le_norm _).trans ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
          have h7 : ‖u x‖ * ‖u y‖ ≤ (‖u x‖ ^ 2 + ‖u y‖ ^ 2) / 2 := by
            nlinarith [sq_nonneg (‖u x‖ - ‖u y‖)]
          have h8 : 0 ≤ |W x y| * η := by positivity
          nlinarith
      calc ∑ x, (∑ y, ((W x y : ℝ) : ℂ) * ⟪u x, u y⟫_ℂ).re
          = ∑ x, ∑ y, (((W x y : ℝ) : ℂ) * ⟪u x, u y⟫_ℂ).re := by
            simp only [Complex.re_sum]
        _ ≤ ∑ x, ∑ y, η / 2 * (|W x y| * ‖u x‖ ^ 2 + |W x y| * ‖u y‖ ^ 2) :=
            Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => hterm x y))
        _ = η / 2 * (∑ x, ‖u x‖ ^ 2 * ∑ y, |W x y| + ∑ y, ‖u y‖ ^ 2 * ∑ x, |W y x|) := by
            have hs0 : ∑ x, ∑ y, η / 2 * (|W x y| * ‖u x‖ ^ 2 + |W x y| * ‖u y‖ ^ 2) =
                ∑ x, ∑ y, η / 2 * (|W x y| * ‖u x‖ ^ 2) +
                  ∑ x, ∑ y, η / 2 * (|W x y| * ‖u y‖ ^ 2) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun x _ => ?_)
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun y _ => ?_)
              ring
            have hs1 : ∑ x, ∑ y, η / 2 * (|W x y| * ‖u x‖ ^ 2) =
                η / 2 * ∑ x, ‖u x‖ ^ 2 * ∑ y, |W x y| := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun x _ => ?_)
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun y _ => ?_)
              ring
            have hs2 : ∑ x, ∑ y, η / 2 * (|W x y| * ‖u y‖ ^ 2) =
                η / 2 * ∑ y, ‖u y‖ ^ 2 * ∑ x, |W y x| := by
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun y _ => ?_)
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun x _ => ?_)
              rw [hsymm x y]
              ring
            rw [hs0, hs1, hs2]
            ring
        _ ≤ η / 2 * (∑ x, ‖u x‖ ^ 2 * L + ∑ y, ‖u y‖ ^ 2 * L) := by
            have hη2 : 0 ≤ η / 2 := by positivity
            apply mul_le_mul_of_nonneg_left _ hη2
            apply add_le_add
            · exact Finset.sum_le_sum (fun x _ =>
                mul_le_mul_of_nonneg_left (hL x) (sq_nonneg _))
            · exact Finset.sum_le_sum (fun y _ =>
                mul_le_mul_of_nonneg_left (hL y) (sq_nonneg _))
        _ = L * η * S := by
            rw [hS, ← Finset.sum_mul]
            ring
    -- the `W - U` part
    have hMpart : -(∑ x, ∑ y, (((W - Umat n) x y : ℝ) : ℂ) * ⟪u x, u y⟫_ℂ).re ≤ ζ * S := by
      have hMs : (W - Umat n)ᵀ = W - Umat n := by
        ext x y
        simp only [Matrix.transpose_apply, Matrix.sub_apply, umat_apply]
        rw [hsymm y x]
      have hpsd := shift_psd (W - Umat n) hMs ζ hζ
      have h0 := psd_form _ hpsd u
      have hexp : ∑ x, ∑ y, ((((ζ • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℝ) + (W - Umat n))
          x y) : ℝ) : ℂ) * ⟪u x, u y⟫_ℂ =
          (ζ : ℂ) * ∑ x, ⟪u x, u x⟫_ℂ +
            ∑ x, ∑ y, (((W - Umat n) x y : ℝ) : ℂ) * ⟪u x, u y⟫_ℂ := by
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        push_cast
        simp only [add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul,
          zero_mul]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hy
          simp [Ne.symm hy]
        · simp
      rw [hexp, Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum] at h0
      have hSS : ∑ x, (⟪u x, u x⟫_ℂ).re = S := by
        rw [hS]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]
      rw [hSS] at h0
      linarith
    -- assemble
    have hsplit : (∑ x, ∑ y, ⟪u x, u y⟫_ℂ).re = (2 : ℝ) ^ n *
        ((∑ x, ∑ y, ((W x y : ℝ) : ℂ) * ⟪u x, u y⟫_ℂ).re -
          (∑ x, ∑ y, (((W - Umat n) x y : ℝ) : ℂ) * ⟪u x, u y⟫_ℂ).re) := by
      rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
      simp only [← Finset.sum_sub_distrib, ← sub_mul]
      have h1 : ∀ x y, (((W x y : ℝ) : ℂ) - (((W - Umat n) x y : ℝ) : ℂ)) =
          (((2 : ℝ) ^ n)⁻¹ : ℝ) := by
        intro x y
        rw [Matrix.sub_apply, umat_apply]
        push_cast
        ring
      simp only [h1, ← Finset.mul_sum, Complex.re_ofReal_mul]
      field_simp
    rw [hnorm, hinner, hsplit]
    have e1 : (((2 : ℝ) ^ n)⁻¹) ^ 2 * ((2 : ℝ) ^ n * ((∑ x, ∑ y, ((W x y : ℝ) : ℂ) *
        ⟪u x, u y⟫_ℂ).re - (∑ x, ∑ y, (((W - Umat n) x y : ℝ) : ℂ) * ⟪u x, u y⟫_ℂ).re)) =
        ((2 : ℝ) ^ n)⁻¹ * ((∑ x, ∑ y, ((W x y : ℝ) : ℂ) * ⟪u x, u y⟫_ℂ).re -
          (∑ x, ∑ y, (((W - Umat n) x y : ℝ) : ℂ) * ⟪u x, u y⟫_ℂ).re) := by
      field_simp
    rw [e1]
    have hinv : 0 < ((2 : ℝ) ^ n)⁻¹ := by positivity
    nlinarith [hWpart, hMpart, hinv]
  -- operator norm bound
  have hbound : ‖A‖ ≤ ζ + L * η := by
    have hc0 : 0 ≤ ζ + L * η := by positivity
    refine ContinuousLinearMap.opNorm_le_bound _ hc0 (fun ψ => ?_)
    rcases eq_or_lt_of_le (norm_nonneg (A ψ)) with h0 | hpos
    · rw [← h0]
      positivity
    · have h1 := hkey ψ
      have h2 : (⟪ψ, A ψ⟫_ℂ).re ≤ ‖ψ‖ * ‖A ψ‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      have h3 : ‖A ψ‖ ^ 2 ≤ (ζ + L * η) * (‖ψ‖ * ‖A ψ‖) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 hc0)
      have h4 : ‖A ψ‖ * ‖A ψ‖ ≤ ((ζ + L * η) * ‖ψ‖) * ‖A ψ‖ := by nlinarith
      exact le_of_mul_le_mul_right h4 hpos
  by_cases hLη : L * η ≤ 1
  · have hle : L * η ≤ Real.sqrt (L * η) := by
      have hnn : 0 ≤ L * η := by positivity
      rw [Real.le_sqrt hnn hnn]
      nlinarith
    linarith
  · push Not at hLη
    have h1 : 1 < Real.sqrt (L * η) := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    linarith

end S1
end SharpQCap

open Matrix

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (n : ℕ) (P : (Fin n → Bool) → H →L[ℂ] H) (hP : ∀ x, IsStarProjection (P x))
    (W : Matrix (Fin n → Bool) (Fin n → Bool) ℝ) (ζ L η : ℝ) (hWsymm : W.IsSymm)
    (hW1 : W *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1) (hζ : SharpQCap.opNormR (W - SharpQCap.Umat n) ≤ ζ)
    (hL : ∀ x, ∑ y, |W x y| ≤ L) (hη : ∀ x y, W x y ≠ 0 → ‖P x * P y‖ ≤ η) :
    ‖((2 : ℂ) ^ n)⁻¹ • ∑ x, P x‖ ≤ ζ + Real.sqrt (L * η) :=
  SharpQCap.S1.main n P hP W ζ L η hWsymm hW1 hζ hL hη
