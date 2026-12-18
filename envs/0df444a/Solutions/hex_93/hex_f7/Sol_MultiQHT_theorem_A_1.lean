-- Prove2me | solution 1 for MultiQHT.theorem_A_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:40:23.122491+00:00
-- url     : https://prove2.me/submissions/c236a6a9-48c6-4092-be34-aac4851c6f04

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02
import Definitions.hex_db.hex_3b.Def_MultiQHT_UnionBound

open QAlgorithms.Papers.Independent.Next46.P02
open MultiQHT
open scoped InnerProductSpace

namespace UnionBoundA1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma proj_mul_self {P : H →L[ℂ] H} (hP : IsStarProjection P) : P * P = P :=
  hP.isIdempotentElem.eq

lemma proj_adjoint {P : H →L[ℂ] H} (hP : IsStarProjection P) :
    ContinuousLinearMap.adjoint P = P := by
  rw [← ContinuousLinearMap.star_eq_adjoint]; exact hP.isSelfAdjoint.star_eq

lemma proj_apply_apply {P : H →L[ℂ] H} (hP : IsStarProjection P) (x : H) : P (P x) = P x := by
  have := congrArg (fun T : H →L[ℂ] H => T x) (proj_mul_self hP)
  simpa [ContinuousLinearMap.mul_apply] using this

lemma proj_inner_symm {P : H →L[ℂ] H} (hP : IsStarProjection P) (x y : H) :
    ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, proj_adjoint hP]

/-- complement projection facts -/
lemma compl_isStarProjection {P : H →L[ℂ] H} (hP : IsStarProjection P) :
    IsStarProjection (1 - P) := hP.one_sub

lemma inner_compl_orth {P : H →L[ℂ] H} (hP : IsStarProjection P) (x : H) :
    ⟪P x, (1 - P) x⟫_ℂ = 0 := by
  rw [proj_inner_symm hP]
  simp [ContinuousLinearMap.sub_apply, proj_apply_apply hP]

lemma norm_sq_split {P : H →L[ℂ] H} (hP : IsStarProjection P) (x : H) :
    ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖(1 - P) x‖ ^ 2 := by
  have hx : x = P x + (1 - P) x := by simp
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P x) ((1 - P) x)
    (inner_compl_orth hP x)
  rw [← hx] at h
  nlinarith [h]

lemma norm_proj_le {P : H →L[ℂ] H} (hP : IsStarProjection P) (x : H) : ‖P x‖ ≤ ‖x‖ := by
  have h := norm_sq_split hP x
  have h0 : 0 ≤ ‖(1 - P) x‖ ^ 2 := by positivity
  nlinarith [norm_nonneg (P x), norm_nonneg x]

lemma re_inner_compl (P : H →L[ℂ] H) (hP : IsStarProjection P) (ψ φ : H) :
    RCLike.re ⟪ψ, φ - P φ⟫_ℂ ≤ ‖(1 - P) ψ‖ * ‖(1 - P) φ‖ := by
  have h1 : φ - P φ = (1 - P) φ := by simp
  have h2 : ⟪ψ, (1 - P) φ⟫_ℂ = ⟪(1 - P) ψ, (1 - P) φ⟫_ℂ := by
    rw [proj_inner_symm (compl_isStarProjection hP), proj_apply_apply (compl_isStarProjection hP)]
  rw [h1, h2]
  exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)

/-- `K(L) = L.reverse.prod` (first element of `L` applied first). -/
lemma reverse_prod_cons (P : H →L[ℂ] H) (L : List (H →L[ℂ] H)) (φ : H) :
    ((P :: L).reverse.prod) φ = (L.reverse.prod) (P φ) := by
  simp [List.reverse_cons, List.prod_append, ContinuousLinearMap.mul_apply]

lemma cs_two {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a * b + c * d ≤ Real.sqrt (a ^ 2 + c ^ 2) * Real.sqrt (b ^ 2 + d ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (a * d - b * c), mul_nonneg ha hb, mul_nonneg hc hd]

/-- The O'Donnell–Venkateswaran invariant, by induction on the list of projections. -/
lemma odv_invariant (ψ : H) : ∀ (L : List (H →L[ℂ] H)), (∀ P ∈ L, IsStarProjection P) →
    ∀ φ : H, ‖(L.reverse.prod) φ‖ ≤ ‖φ‖ ∧
      RCLike.re ⟪ψ, φ - (L.reverse.prod) φ⟫_ℂ ≤
        Real.sqrt ((L.map fun P => ‖(1 - P) ψ‖ ^ 2).sum) *
          Real.sqrt (‖φ‖ ^ 2 - ‖(L.reverse.prod) φ‖ ^ 2) := by
  intro L
  induction L with
  | nil =>
    intro _ φ
    simp
  | cons P L ih =>
    intro hL φ
    have hP : IsStarProjection P := hL P (by simp)
    have hL' : ∀ Q ∈ L, IsStarProjection Q := fun Q hQ => hL Q (by simp [hQ])
    obtain ⟨ih1, ih2⟩ := ih hL' (P φ)
    rw [reverse_prod_cons]
    set K := L.reverse.prod
    refine ⟨ih1.trans (norm_proj_le hP φ), ?_⟩
    have hsplit : φ - K (P φ) = (φ - P φ) + (P φ - K (P φ)) := by abel
    rw [hsplit, inner_add_right, map_add]
    have h1 := re_inner_compl P hP ψ φ
    have hsum : ((P :: L).map fun Q => ‖(1 - Q) ψ‖ ^ 2).sum =
        ‖(1 - P) ψ‖ ^ 2 + (L.map fun Q => ‖(1 - Q) ψ‖ ^ 2).sum := by simp
    rw [hsum]
    have hA : 0 ≤ (L.map fun Q => ‖(1 - Q) ψ‖ ^ 2).sum :=
      List.sum_nonneg (by intro x hx; simp at hx; obtain ⟨Q, _, rfl⟩ := hx; positivity)
    have hd : 0 ≤ ‖P φ‖ ^ 2 - ‖K (P φ)‖ ^ 2 := by
      nlinarith [norm_nonneg (K (P φ)), norm_nonneg (P φ)]
    have hcs := cs_two (norm_nonneg ((1 - P) ψ)) (norm_nonneg ((1 - P) φ))
      (Real.sqrt_nonneg ((L.map fun Q => ‖(1 - Q) ψ‖ ^ 2).sum))
      (Real.sqrt_nonneg (‖P φ‖ ^ 2 - ‖K (P φ)‖ ^ 2))
    rw [Real.sq_sqrt hA, Real.sq_sqrt hd] at hcs
    have hφ := norm_sq_split hP φ
    have heq : ‖(1 - P) φ‖ ^ 2 + (‖P φ‖ ^ 2 - ‖K (P φ)‖ ^ 2) = ‖φ‖ ^ 2 - ‖K (P φ)‖ ^ 2 := by
      linarith
    rw [heq] at hcs
    linarith

/-- The vector form of the quantum union bound: `‖ψ‖² − ‖K ψ‖² ≤ 4 ∑ ‖(1−Π)ψ‖²`. -/
lemma vector_union_bound (L : List (H →L[ℂ] H)) (hL : ∀ P ∈ L, IsStarProjection P) (ψ : H) :
    ‖ψ‖ ^ 2 - ‖(L.reverse.prod) ψ‖ ^ 2 ≤ 4 * (L.map fun P => ‖(1 - P) ψ‖ ^ 2).sum := by
  obtain ⟨hc, hi⟩ := odv_invariant ψ L hL ψ
  set K := L.reverse.prod
  set A := (L.map fun P => ‖(1 - P) ψ‖ ^ 2).sum
  set F := ‖ψ‖ ^ 2 - ‖K ψ‖ ^ 2
  have hA : 0 ≤ A :=
    List.sum_nonneg (by intro x hx; simp at hx; obtain ⟨Q, _, rfl⟩ := hx; positivity)
  have hF : 0 ≤ F := by
    simp only [F]; nlinarith [norm_nonneg (K ψ), norm_nonneg ψ]
  -- ‖ψ‖² = Re⟪ψ, ψ - Kψ⟫ + Re⟪ψ, Kψ⟫
  have hnorm : ‖ψ‖ ^ 2 = RCLike.re ⟪ψ, ψ - K ψ⟫_ℂ + RCLike.re ⟪ψ, K ψ⟫_ℂ := by
    rw [← map_add, ← inner_add_right, sub_add_cancel]
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have hK : RCLike.re ⟪ψ, K ψ⟫_ℂ ≤ ‖ψ‖ * ‖K ψ‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hamgm : ‖ψ‖ * ‖K ψ‖ ≤ (‖ψ‖ ^ 2 + ‖K ψ‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖ψ‖ - ‖K ψ‖)]
  -- F / 2 ≤ √A √F
  have hkey : F / 2 ≤ Real.sqrt A * Real.sqrt F := by
    simp only [F] at hi ⊢
    nlinarith [hi, hK, hamgm, hnorm]
  rcases hF.lt_or_eq with hFpos | hF0
  · have hsF : 0 < Real.sqrt F := Real.sqrt_pos.mpr hFpos
    have h2 : Real.sqrt F * Real.sqrt F / 2 ≤ Real.sqrt A * Real.sqrt F := by
      rw [Real.mul_self_sqrt hF]; exact hkey
    have h3 : Real.sqrt F / 2 ≤ Real.sqrt A := by
      by_contra hcon
      have hcon' : Real.sqrt A < Real.sqrt F / 2 := not_le.mp hcon
      nlinarith [mul_lt_mul_of_pos_right hcon' hsF]
    have h4 : F / 4 ≤ A := by
      have := mul_le_mul h3 h3 (by positivity) (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt hA] at this
      nlinarith [Real.mul_self_sqrt hF]
    linarith
  · rw [← hF0]; positivity

/-! ## Hilbert–Schmidt swap and Parseval -/

lemma parseval_hasSum {ι : Type*} (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have hs := Complex.hasSum_re (b.hasSum_inner_mul_inner x x)
  have h1 : (fun i => (⟪x, b i⟫_ℂ * ⟪b i, x⟫_ℂ).re) = fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
    funext i
    rw [← inner_conj_symm x (b i)]
    rw [show (starRingEnd ℂ) ⟪b i, x⟫_ℂ * ⟪b i, x⟫_ℂ = ((‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) by
      rw [Complex.conj_mul']; push_cast; ring]
    norm_cast
  have h2 : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h1, h2] at hs
  exact hs

lemma parseval_enn {ι : Type*} (b : HilbertBasis ι ℂ H) (x : H) :
    ((‖x‖₊ ^ 2 : NNReal) : ENNReal) = ∑' i, ((‖⟪b i, x⟫_ℂ‖₊ ^ 2 : NNReal) : ENNReal) := by
  have hs : HasSum (fun i => (‖⟪b i, x⟫_ℂ‖₊ ^ 2 : NNReal)) (‖x‖₊ ^ 2) := by
    rw [← NNReal.hasSum_coe]
    simpa using parseval_hasSum b x
  rw [← ENNReal.coe_tsum hs.summable, hs.tsum_eq]

lemma hs_swap {ι : Type*} (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) :
    ∑' i, ((‖A (b i)‖₊ ^ 2 : NNReal) : ENNReal) =
      ∑' i, ((‖(star A) (b i)‖₊ ^ 2 : NNReal) : ENNReal) := by
  have e1 : ∀ i, ((‖A (b i)‖₊ ^ 2 : NNReal) : ENNReal) =
      ∑' j, ((‖⟪b j, A (b i)⟫_ℂ‖₊ ^ 2 : NNReal) : ENNReal) := fun i => parseval_enn b _
  have e2 : ∀ i, ((‖(star A) (b i)‖₊ ^ 2 : NNReal) : ENNReal) =
      ∑' j, ((‖⟪b j, (star A) (b i)⟫_ℂ‖₊ ^ 2 : NNReal) : ENNReal) := fun i => parseval_enn b _
  rw [tsum_congr e1, tsum_congr e2, ENNReal.tsum_comm]
  refine tsum_congr fun j => tsum_congr fun i => ?_
  congr 2
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact NNReal.eq (by simpa using norm_inner_symm (b j) (A (b i)))

lemma hs_swap_real {ι : Type*} (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H)
    (h : Summable fun i => ‖A (b i)‖ ^ 2) :
    Summable (fun i => ‖(star A) (b i)‖ ^ 2) ∧
      ∑' i, ‖A (b i)‖ ^ 2 = ∑' i, ‖(star A) (b i)‖ ^ 2 := by
  have hf : Summable fun i => (‖A (b i)‖₊ ^ 2 : NNReal) := by
    rw [← NNReal.summable_coe]; simpa using h
  have hfe := ENNReal.tsum_coe_ne_top_iff_summable.mpr hf
  rw [hs_swap b A] at hfe
  have hg : Summable fun i => (‖(star A) (b i)‖₊ ^ 2 : NNReal) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp hfe
  have heq := hs_swap b A
  rw [← ENNReal.coe_tsum hf, ← ENNReal.coe_tsum hg] at heq
  have heq' : (∑' i, (‖A (b i)‖₊ ^ 2 : NNReal)) = ∑' i, (‖(star A) (b i)‖₊ ^ 2 : NNReal) :=
    ENNReal.coe_injective heq
  refine ⟨?_, ?_⟩
  · have := NNReal.summable_coe.mpr hg
    simpa using this
  · have := congrArg (fun r : NNReal => (r : ℝ)) heq'
    simpa [NNReal.coe_tsum] using this

/-! ## Polarized swap -/

lemma sq_norm_add_le' (x y : H) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have := norm_add_le x y
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg (x + y), norm_nonneg x, norm_nonneg y]

lemma sq_norm_sub_le' (x y : H) : ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have := norm_sub_le x y
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg (x - y), norm_nonneg x, norm_nonneg y]

lemma summable_add_sq {ι : Type*} (b : HilbertBasis ι ℂ H) (X Y : H →L[ℂ] H)
    (hX : Summable fun i => ‖X (b i)‖ ^ 2) (hY : Summable fun i => ‖Y (b i)‖ ^ 2) :
    Summable fun i => ‖(X + Y) (b i)‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun i => by positivity)
    (fun i => by simpa using sq_norm_add_le' (X (b i)) (Y (b i)))
    ((hX.mul_left 2).add (hY.mul_left 2))

lemma summable_sub_sq {ι : Type*} (b : HilbertBasis ι ℂ H) (X Y : H →L[ℂ] H)
    (hX : Summable fun i => ‖X (b i)‖ ^ 2) (hY : Summable fun i => ‖Y (b i)‖ ^ 2) :
    Summable fun i => ‖(X - Y) (b i)‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun i => by positivity)
    (fun i => by simpa using sq_norm_sub_le' (X (b i)) (Y (b i)))
    ((hX.mul_left 2).add (hY.mul_left 2))

lemma pol_re (u v : H) : (⟪u, v⟫_ℂ).re = (‖u + v‖ ^ 2 - ‖u - v‖ ^ 2) / 4 := by
  have := re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four (𝕜 := ℂ) u v
  rw [RCLike.re_to_complex] at this
  rw [this]; ring

lemma hs_swap_re {ι : Type*} (b : HilbertBasis ι ℂ H) (X Y : H →L[ℂ] H)
    (hX : Summable fun i => ‖X (b i)‖ ^ 2) (hY : Summable fun i => ‖Y (b i)‖ ^ 2) :
    ∑' i, (⟪X (b i), Y (b i)⟫_ℂ).re = ∑' i, (⟪(star X) (b i), (star Y) (b i)⟫_ℂ).re := by
  have hp := summable_add_sq b X Y hX hY
  have hm := summable_sub_sq b X Y hX hY
  obtain ⟨hp', ep⟩ := hs_swap_real b (X + Y) hp
  obtain ⟨hm', em⟩ := hs_swap_real b (X - Y) hm
  have lhs : ∑' i, (⟪X (b i), Y (b i)⟫_ℂ).re =
      (∑' i, ‖(X + Y) (b i)‖ ^ 2 - ∑' i, ‖(X - Y) (b i)‖ ^ 2) / 4 := by
    rw [← hp.tsum_sub hm, ← tsum_div_const]
    refine tsum_congr fun i => ?_
    rw [pol_re]; simp
  have rhs : ∑' i, (⟪(star X) (b i), (star Y) (b i)⟫_ℂ).re =
      (∑' i, ‖(star (X + Y)) (b i)‖ ^ 2 - ∑' i, ‖(star (X - Y)) (b i)‖ ^ 2) / 4 := by
    rw [← hp'.tsum_sub hm', ← tsum_div_const]
    refine tsum_congr fun i => ?_
    rw [pol_re]; simp [star_add, star_sub]
  rw [lhs, rhs, ep, em]

/-! ## Diagonal entries -/

lemma inner_B {B : H →L[ℂ] H} (hBs : star B = B) (x y : H) : ⟪x, B y⟫_ℂ = ⟪B x, y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hBs]

lemma diag_rho {ι : Type*} (b : HilbertBasis ι ℂ H) {B ρ : H →L[ℂ] H} (hBB : B * B = ρ)
    (hBs : star B = B) (i : ι) : basisDiagonal b ρ i = ((‖B (b i)‖ ^ 2 : ℝ) : ℂ) := by
  unfold basisDiagonal
  rw [← hBB, ContinuousLinearMap.mul_apply, inner_B hBs, inner_self_eq_norm_sq_to_K]
  norm_cast

lemma diag_conj {ι : Type*} (b : HilbertBasis ι ℂ H) {B ρ : H →L[ℂ] H} (hBB : B * B = ρ)
    (hBs : star B = B) (C : H →L[ℂ] H) (i : ι) :
    basisDiagonal b (C * ρ * star C) i = ((‖(B * star C) (b i)‖ ^ 2 : ℝ) : ℂ) := by
  unfold basisDiagonal
  rw [← hBB]
  simp only [ContinuousLinearMap.mul_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    inner_B hBs, inner_self_eq_norm_sq_to_K]
  norm_cast

lemma diag_compl {ι : Type*} (b : HilbertBasis ι ℂ H) {B ρ : H →L[ℂ] H} (hBB : B * B = ρ)
    (hBs : star B = B) {P : H →L[ℂ] H} (hP : IsStarProjection P) (i : ι) :
    basisDiagonal b ((1 - P) * ρ) i = ⟪(B * (1 - P)) (b i), B (b i)⟫_ℂ := by
  unfold basisDiagonal
  rw [← hBB]
  simp only [ContinuousLinearMap.mul_apply]
  rw [← proj_inner_symm (compl_isStarProjection hP), inner_B hBs]

/-! ## The modulus of a positive operator -/

lemma modulus_eq_self {ρ : H →L[ℂ] H} (hρ : 0 ≤ ρ) : hilbertOperatorModulus ρ = ρ := by
  have hsa : ContinuousLinearMap.adjoint ρ = ρ := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact (IsSelfAdjoint.of_nonneg hρ).star_eq
  unfold hilbertOperatorModulus hilbertPositiveSqrt
  rw [hsa]
  have hsq : CFC.sqrt (ρ * ρ) = ρ := CFC.sqrt_mul_self ρ hρ
  by_cases h0 : ρ.comp ρ = 0
  · rw [if_pos h0]
    have h0' : ρ * ρ = 0 := h0
    rw [h0', CFC.sqrt_zero] at hsq
    exact hsq
  · rw [if_neg h0]
    have hex : ∃ B : H →L[ℂ] H, B.IsPositive ∧ B.comp B = ρ.comp ρ :=
      ⟨ρ, (ContinuousLinearMap.nonneg_iff_isPositive ρ).mp hρ, rfl⟩
    rw [dif_pos hex]
    obtain ⟨hpos, hsq'⟩ := Classical.choose_spec hex
    have hB : 0 ≤ Classical.choose hex := (ContinuousLinearMap.nonneg_iff_isPositive _).mpr hpos
    have hmul : Classical.choose hex * Classical.choose hex = ρ * ρ := hsq'
    have := CFC.sqrt_unique hmul hB
    rw [← this, hsq]

lemma re_inner_proj_self {Q : H →L[ℂ] H} (hQ : IsStarProjection Q) (x : H) :
    (⟪Q x, x⟫_ℂ).re = ‖Q x‖ ^ 2 := by
  have h : ⟪Q x, x⟫_ℂ = ⟪Q x, Q x⟫_ℂ := by
    conv_lhs => rw [← proj_apply_apply hQ x]
    rw [proj_inner_symm hQ]
  rw [h, inner_self_eq_norm_sq_to_K]; norm_cast

/-! ## Main inequality over an arbitrary Hilbert basis -/

theorem main_core {ι : Type*} (b : HilbertBasis ι ℂ H) {B ρ : H →L[ℂ] H} (hBB : B * B = ρ)
    (hBs : star B = B) (hS : Summable fun i => ‖B (b i)‖ ^ 2)
    (K : H →L[ℂ] H) (hKc : ∀ ψ : H, ‖K ψ‖ ≤ ‖ψ‖)
    {m : ℕ} (proj : Fin m → H →L[ℂ] H) (hproj : ∀ t, IsStarProjection (proj t))
    (hv : ∀ ψ : H, ‖ψ‖ ^ 2 - ‖K ψ‖ ^ 2 ≤ 4 * ∑ t, ‖(1 - proj t) ψ‖ ^ 2) :
    (∑' i, basisDiagonal b ρ i).re - 4 * ∑ t, (∑' i, basisDiagonal b ((1 - proj t) * ρ) i).re ≤
      (∑' i, basisDiagonal b (K * ρ * star K) i).re := by
  -- ρ
  have h1 : (∑' i, basisDiagonal b ρ i).re = ∑' i, ‖B (b i)‖ ^ 2 := by
    rw [tsum_congr (diag_rho b hBB hBs), ← Complex.ofReal_tsum, Complex.ofReal_re]
  -- K ρ K†
  have hSK : Summable fun i => ‖(K * B) (b i)‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) hS
    simp only [ContinuousLinearMap.mul_apply]
    have := hKc (B (b i))
    nlinarith [norm_nonneg (K (B (b i)))]
  have hSK' : Summable fun i => ‖K (B (b i))‖ ^ 2 := by
    simpa [ContinuousLinearMap.mul_apply] using hSK
  have h2 : (∑' i, basisDiagonal b (K * ρ * star K) i).re = ∑' i, ‖K (B (b i))‖ ^ 2 := by
    rw [tsum_congr (diag_conj b hBB hBs K), ← Complex.ofReal_tsum, Complex.ofReal_re]
    obtain ⟨_, heq⟩ := hs_swap_real b (K * B) hSK
    have hst : star (K * B) = B * star K := by rw [star_mul, hBs]
    rw [hst] at heq
    rw [← heq]
    simp [ContinuousLinearMap.mul_apply]
  -- (1 - Π) ρ
  have h3 : ∀ t, (∑' i, basisDiagonal b ((1 - proj t) * ρ) i).re =
      ∑' i, ‖(1 - proj t) (B (b i))‖ ^ 2 := by
    intro t
    have hP := hproj t
    have hQ := compl_isStarProjection hP
    have hSQ : Summable fun i => ‖((1 - proj t) * B) (b i)‖ ^ 2 := by
      refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) hS
      simp only [ContinuousLinearMap.mul_apply]
      have := norm_proj_le hQ (B (b i))
      nlinarith [norm_nonneg ((1 - proj t) (B (b i)))]
    obtain ⟨hSQ', _⟩ := hs_swap_real b ((1 - proj t) * B) hSQ
    have hst : star ((1 - proj t) * B) = B * (1 - proj t) := by
      rw [star_mul, hBs, hQ.isSelfAdjoint.star_eq]
    rw [hst] at hSQ'
    have hsumC : Summable fun i => basisDiagonal b ((1 - proj t) * ρ) i := by
      refine Summable.of_norm_bounded (hSQ'.add hS) (fun i => ?_)
      rw [diag_compl b hBB hBs hP]
      refine (norm_inner_le_norm _ _).trans ?_
      nlinarith [norm_nonneg ((B * (1 - proj t)) (b i)), norm_nonneg (B (b i)),
        sq_nonneg (‖(B * (1 - proj t)) (b i)‖ - ‖B (b i)‖)]
    rw [Complex.re_tsum hsumC, tsum_congr (fun i => by rw [diag_compl b hBB hBs hP])]
    rw [hs_swap_re b (B * (1 - proj t)) B hSQ' hS]
    rw [star_mul, hBs, hQ.isSelfAdjoint.star_eq]
    refine tsum_congr fun i => ?_
    simp only [ContinuousLinearMap.mul_apply]
    exact re_inner_proj_self hQ (B (b i))
  rw [h1, h2, Finset.sum_congr rfl (fun t _ => h3 t)]
  have hsumt : ∀ t ∈ (Finset.univ : Finset (Fin m)),
      Summable fun i => ‖(1 - proj t) (B (b i))‖ ^ 2 := by
    intro t _
    refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) hS
    have := norm_proj_le (compl_isStarProjection (hproj t)) (B (b i))
    nlinarith [norm_nonneg ((1 - proj t) (B (b i)))]
  rw [← Summable.tsum_finsetSum hsumt, ← (summable_sum hsumt).tsum_mul_left,
    ← hS.tsum_sub ((summable_sum hsumt).mul_left 4)]
  refine Summable.tsum_le_tsum (fun i => ?_) (hS.sub ((summable_sum hsumt).mul_left 4)) hSK'
  have := hv (B (b i))
  linarith

theorem main_ineq (ρ : H →L[ℂ] H) (hρ : 0 ≤ ρ) (hρtr : IsModulusTraceClass ρ)
    {m : ℕ} (proj : Fin m → H →L[ℂ] H) (hproj : ∀ t, IsStarProjection (proj t)) :
    (basisOperatorTrace ρ).re - 4 * ∑ t, (basisOperatorTrace ((1 - proj t) * ρ)).re ≤
      (basisOperatorTrace (krausZero proj * ρ * star (krausZero proj))).re := by
  have hB0 : 0 ≤ CFC.sqrt ρ := CFC.sqrt_nonneg ρ
  have hBB : CFC.sqrt ρ * CFC.sqrt ρ = ρ := CFC.sqrt_mul_sqrt_self ρ hρ
  have hBs : star (CFC.sqrt ρ) = CFC.sqrt ρ := (IsSelfAdjoint.of_nonneg hB0).star_eq
  have hLproj : ∀ P ∈ List.ofFn proj, IsStarProjection P := by
    intro P hP; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hP; exact hproj i
  have hKc : ∀ ψ : H, ‖krausZero proj ψ‖ ≤ ‖ψ‖ :=
    fun ψ => (odv_invariant ψ (List.ofFn proj) hLproj ψ).1
  have hv : ∀ ψ : H, ‖ψ‖ ^ 2 - ‖krausZero proj ψ‖ ^ 2 ≤ 4 * ∑ t, ‖(1 - proj t) ψ‖ ^ 2 := by
    intro ψ
    have := vector_union_bound (List.ofFn proj) hLproj ψ
    simpa [krausZero, List.map_ofFn, List.sum_ofFn] using this
  have hS : Summable fun i => ‖CFC.sqrt ρ ((referenceBasis (F := ℂ) (H := H)) i)‖ ^ 2 := by
    have h := hρtr
    unfold IsModulusTraceClass at h
    rw [modulus_eq_self hρ] at h
    refine h.congr (fun i => ?_)
    rw [diag_rho _ hBB hBs, RCLike.re_to_complex, Complex.ofReal_re]
  exact main_core (referenceBasis (F := ℂ) (H := H)) hBB hBs hS (krausZero proj) hKc proj hproj hv

end UnionBoundA1

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (ρ : H →L[ℂ] H) (hρ : 0 ≤ ρ) (hρtr : IsModulusTraceClass ρ)
    {m : ℕ} (proj : Fin m → H →L[ℂ] H) (hproj : ∀ t, IsStarProjection (proj t)) :
    (basisOperatorTrace ρ).re - 4 * ∑ t, (basisOperatorTrace ((1 - proj t) * ρ)).re ≤
      (basisOperatorTrace (krausZero proj * ρ * star (krausZero proj))).re :=
  UnionBoundA1.main_ineq ρ hρ hρtr proj hproj
