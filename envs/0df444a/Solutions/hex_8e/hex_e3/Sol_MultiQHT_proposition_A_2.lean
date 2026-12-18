-- Prove2me | solution 1 for MultiQHT.proposition_A_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:55:17.141639+00:00
-- url     : https://prove2.me/submissions/eab1ae86-8fc1-495d-99cc-2695e92a560e

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02
import Definitions.hex_ee.hex_20.Def_HayashiHoeffding_IsDensityOp
import Definitions.hex_db.hex_3b.Def_MultiQHT_UnionBound

open QAlgorithms.Papers.Independent.Next46.P02
open MultiQHT
open scoped InnerProductSpace

namespace UnionBoundA2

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


/-! ## More diagonal identities -/

lemma diag_rho_compl {ι : Type*} (b : HilbertBasis ι ℂ H) {B ρ : H →L[ℂ] H} (hBB : B * B = ρ)
    (hBs : star B = B) (P : H →L[ℂ] H) (i : ι) :
    basisDiagonal b (ρ * (1 - P)) i = ⟪B (b i), (B * (1 - P)) (b i)⟫_ℂ := by
  unfold basisDiagonal
  rw [← hBB]
  simp only [ContinuousLinearMap.mul_apply]
  rw [inner_B hBs]

lemma diag_M_rho {ι : Type*} (b : HilbertBasis ι ℂ H) {B ρ : H →L[ℂ] H} (hBB : B * B = ρ)
    (hBs : star B = B) {M : H →L[ℂ] H} (hMs : star M = M) (i : ι) :
    basisDiagonal b (M * ρ) i = ⟪(B * M) (b i), B (b i)⟫_ℂ := by
  unfold basisDiagonal
  rw [← hBB]
  simp only [ContinuousLinearMap.mul_apply]
  rw [inner_B hMs, inner_B hBs]

lemma diag_M_conj {ι : Type*} (b : HilbertBasis ι ℂ H) {B ρ : H →L[ℂ] H} (hBB : B * B = ρ)
    (hBs : star B = B) (K : H →L[ℂ] H) {M : H →L[ℂ] H} (hMs : star M = M) (i : ι) :
    basisDiagonal b (M * (K * ρ * star K)) i = ⟪(B * star K * M) (b i), (B * star K) (b i)⟫_ℂ := by
  unfold basisDiagonal
  rw [← hBB]
  simp only [ContinuousLinearMap.mul_apply]
  rw [inner_B hMs (b i) (K (B (B ((star K) (b i)))))]
  rw [← ContinuousLinearMap.adjoint_inner_left K (B (B ((star K) (b i)))) (M (b i))]
  rw [← ContinuousLinearMap.star_eq_adjoint]
  rw [inner_B hBs]

lemma re_inner_self_proj {Q : H →L[ℂ] H} (hQ : IsStarProjection Q) (x : H) :
    (⟪x, Q x⟫_ℂ).re = ‖Q x‖ ^ 2 := by
  rw [← proj_inner_symm hQ]; exact re_inner_proj_self hQ x

lemma re_inner_M_self {M : H →L[ℂ] H} (hM : 0 ≤ M) (x : H) :
    (⟪M x, x⟫_ℂ).re = ‖CFC.sqrt M x‖ ^ 2 := by
  have hC0 : 0 ≤ CFC.sqrt M := CFC.sqrt_nonneg M
  have hCs : star (CFC.sqrt M) = CFC.sqrt M := (IsSelfAdjoint.of_nonneg hC0).star_eq
  have hCC : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM
  have hx : M x = CFC.sqrt M (CFC.sqrt M x) := by
    rw [← ContinuousLinearMap.mul_apply, hCC]
  rw [hx, ← inner_B hCs, inner_self_eq_norm_sq_to_K]
  norm_cast

lemma norm_op_sq_le (M : H →L[ℂ] H) (x : H) : ‖M x‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖x‖ ^ 2 := by
  have h := M.le_opNorm x
  have h0 : 0 ≤ ‖M x‖ := norm_nonneg _
  rw [← mul_pow]
  exact pow_le_pow_left₀ h0 h 2

/-! ## The traces as sums over `ψᵢ = B eᵢ` -/

section Traces

variable {ι : Type*} (b : HilbertBasis ι ℂ H) {B ρ : H →L[ℂ] H} (hBB : B * B = ρ)
  (hBs : star B = B) (hS : Summable fun i => ‖B (b i)‖ ^ 2)
include hBB hBs hS

lemma summable_op_left (M : H →L[ℂ] H) : Summable fun i => ‖(M * B) (b i)‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) (hS.mul_left (‖M‖ ^ 2))
  simp only [ContinuousLinearMap.mul_apply]
  exact norm_op_sq_le M (B (b i))

lemma re_tr_rho : (∑' i, basisDiagonal b ρ i).re = ∑' i, ‖B (b i)‖ ^ 2 := by
  rw [tsum_congr (diag_rho b hBB hBs), ← Complex.ofReal_tsum, Complex.ofReal_re]

lemma re_tr_rho_compl {P : H →L[ℂ] H} (hP : IsStarProjection P) :
    (∑' i, basisDiagonal b (ρ * (1 - P)) i).re = ∑' i, ‖(1 - P) (B (b i))‖ ^ 2 := by
  have hQ := compl_isStarProjection hP
  obtain ⟨hSQ', _⟩ := hs_swap_real b ((1 - P) * B) (summable_op_left b hBB hBs hS (1 - P))
  have hst : star ((1 - P) * B) = B * (1 - P) := by
    rw [star_mul, hBs, hQ.isSelfAdjoint.star_eq]
  rw [hst] at hSQ'
  have hsumC : Summable fun i => basisDiagonal b (ρ * (1 - P)) i := by
    refine Summable.of_norm_bounded (hS.add hSQ') (fun i => ?_)
    rw [diag_rho_compl b hBB hBs P]
    refine (norm_inner_le_norm _ _).trans ?_
    nlinarith [norm_nonneg ((B * (1 - P)) (b i)), norm_nonneg (B (b i)),
      sq_nonneg (‖(B * (1 - P)) (b i)‖ - ‖B (b i)‖)]
  rw [Complex.re_tsum hsumC, tsum_congr (fun i => by rw [diag_rho_compl b hBB hBs P])]
  rw [hs_swap_re b B (B * (1 - P)) hS hSQ']
  rw [star_mul, hBs, hQ.isSelfAdjoint.star_eq]
  refine tsum_congr fun i => ?_
  simp only [ContinuousLinearMap.mul_apply]
  exact re_inner_self_proj hQ (B (b i))

lemma re_tr_M_rho {M : H →L[ℂ] H} (hM : 0 ≤ M) :
    (∑' i, basisDiagonal b (M * ρ) i).re = ∑' i, ‖CFC.sqrt M (B (b i))‖ ^ 2 := by
  have hMs : star M = M := (IsSelfAdjoint.of_nonneg hM).star_eq
  obtain ⟨hX, _⟩ := hs_swap_real b (M * B) (summable_op_left b hBB hBs hS M)
  have hst : star (M * B) = B * M := by rw [star_mul, hBs, hMs]
  rw [hst] at hX
  have hsumC : Summable fun i => basisDiagonal b (M * ρ) i := by
    refine Summable.of_norm_bounded (hX.add hS) (fun i => ?_)
    rw [diag_M_rho b hBB hBs hMs]
    refine (norm_inner_le_norm _ _).trans ?_
    nlinarith [norm_nonneg ((B * M) (b i)), norm_nonneg (B (b i)),
      sq_nonneg (‖(B * M) (b i)‖ - ‖B (b i)‖)]
  rw [Complex.re_tsum hsumC, tsum_congr (fun i => by rw [diag_M_rho b hBB hBs hMs])]
  rw [hs_swap_re b (B * M) B hX hS]
  rw [star_mul, hBs, hMs]
  refine tsum_congr fun i => ?_
  simp only [ContinuousLinearMap.mul_apply]
  exact re_inner_M_self hM (B (b i))

lemma re_tr_M_conj (K : H →L[ℂ] H) {M : H →L[ℂ] H} (hM : 0 ≤ M) :
    (∑' i, basisDiagonal b (M * (K * ρ * star K)) i).re =
      ∑' i, ‖CFC.sqrt M (K (B (b i)))‖ ^ 2 := by
  have hMs : star M = M := (IsSelfAdjoint.of_nonneg hM).star_eq
  have hA : Summable fun i => ‖((M * K) * B) (b i)‖ ^ 2 := summable_op_left b hBB hBs hS (M * K)
  obtain ⟨hX, _⟩ := hs_swap_real b ((M * K) * B) hA
  have hst : star ((M * K) * B) = B * star K * M := by
    rw [star_mul, star_mul, hBs, hMs, mul_assoc]
  rw [hst] at hX
  obtain ⟨hY, _⟩ := hs_swap_real b (K * B) (summable_op_left b hBB hBs hS K)
  have hst2 : star (K * B) = B * star K := by rw [star_mul, hBs]
  rw [hst2] at hY
  have hsumC : Summable fun i => basisDiagonal b (M * (K * ρ * star K)) i := by
    refine Summable.of_norm_bounded (hX.add hY) (fun i => ?_)
    rw [diag_M_conj b hBB hBs K hMs]
    refine (norm_inner_le_norm _ _).trans ?_
    nlinarith [norm_nonneg ((B * star K * M) (b i)), norm_nonneg ((B * star K) (b i)),
      sq_nonneg (‖(B * star K * M) (b i)‖ - ‖(B * star K) (b i)‖)]
  rw [Complex.re_tsum hsumC, tsum_congr (fun i => by rw [diag_M_conj b hBB hBs K hMs])]
  rw [hs_swap_re b (B * star K * M) (B * star K) hX hY]
  rw [star_mul, star_mul, hBs, hMs, star_star]
  refine tsum_congr fun i => ?_
  simp only [ContinuousLinearMap.mul_apply]
  exact re_inner_M_self hM (K (B (b i)))

lemma re_tr_conj (K : H →L[ℂ] H) :
    (∑' i, basisDiagonal b (K * ρ * star K) i).re = ∑' i, ‖K (B (b i))‖ ^ 2 := by
  rw [tsum_congr (diag_conj b hBB hBs K), ← Complex.ofReal_tsum, Complex.ofReal_re]
  obtain ⟨_, heq⟩ := hs_swap_real b (K * B) (summable_op_left b hBB hBs hS K)
  have hst : star (K * B) = B * star K := by rw [star_mul, hBs]
  rw [hst] at heq
  rw [← heq]
  simp [ContinuousLinearMap.mul_apply]

end Traces

/-! ## POVM facts and the pointwise fidelity inequality -/

lemma povm_norm_sum {N : ℕ} (Mz : Fin N → H →L[ℂ] H) (hM : ∀ z, 0 ≤ Mz z)
    (hsum : ∑ z, Mz z = 1) (v : H) : ∑ z, ‖CFC.sqrt (Mz z) v‖ ^ 2 = ‖v‖ ^ 2 := by
  have h1 : ∀ z, ‖CFC.sqrt (Mz z) v‖ ^ 2 = (⟪Mz z v, v⟫_ℂ).re :=
    fun z => (re_inner_M_self (hM z) v).symm
  rw [Finset.sum_congr rfl (fun z _ => h1 z), ← Complex.re_sum, ← sum_inner,
    ← ContinuousLinearMap.sum_apply, hsum, ContinuousLinearMap.one_apply,
    inner_self_eq_norm_sq_to_K]
  norm_cast

lemma povm_norm_le {N : ℕ} (Mz : Fin N → H →L[ℂ] H) (hM : ∀ z, 0 ≤ Mz z)
    (hsum : ∑ z, Mz z = 1) (z : Fin N) (v : H) : ‖CFC.sqrt (Mz z) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [← povm_norm_sum Mz hM hsum v]
  exact Finset.single_le_sum (f := fun z => ‖CFC.sqrt (Mz z) v‖ ^ 2)
    (fun z _ => by positivity) (Finset.mem_univ z)

lemma re_inner_povm {N : ℕ} (Mz : Fin N → H →L[ℂ] H) (hM : ∀ z, 0 ≤ Mz z)
    (hsum : ∑ z, Mz z = 1) (ψ v : H) :
    (⟪ψ, v⟫_ℂ).re = ∑ z, (⟪CFC.sqrt (Mz z) ψ, CFC.sqrt (Mz z) v⟫_ℂ).re := by
  have hv : v = ∑ z, Mz z v := by
    rw [← ContinuousLinearMap.sum_apply, hsum, ContinuousLinearMap.one_apply]
  conv_lhs => rw [hv]
  rw [inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  have hC0 : 0 ≤ CFC.sqrt (Mz z) := CFC.sqrt_nonneg (Mz z)
  have hCs : star (CFC.sqrt (Mz z)) = CFC.sqrt (Mz z) := (IsSelfAdjoint.of_nonneg hC0).star_eq
  have hCC : CFC.sqrt (Mz z) * CFC.sqrt (Mz z) = Mz z := CFC.sqrt_mul_sqrt_self (Mz z) (hM z)
  have hx : Mz z v = CFC.sqrt (Mz z) (CFC.sqrt (Mz z) v) := by
    rw [← ContinuousLinearMap.mul_apply, hCC]
  rw [hx, inner_B hCs]

lemma vec_fid (ψ : H) (L : List (H →L[ℂ] H)) (hL : ∀ P ∈ L, IsStarProjection P) {N : ℕ}
    (Mz : Fin N → H →L[ℂ] H) (hM : ∀ z, 0 ≤ Mz z) (hsum : ∑ z, Mz z = 1) :
    ‖ψ‖ ^ 2 ≤ ∑ z, ‖CFC.sqrt (Mz z) ψ‖ * ‖CFC.sqrt (Mz z) ((L.reverse.prod) ψ)‖ +
      Real.sqrt ((L.map fun P => ‖(1 - P) ψ‖ ^ 2).sum) *
        Real.sqrt (‖ψ‖ ^ 2 - ‖(L.reverse.prod) ψ‖ ^ 2) := by
  obtain ⟨_, hi⟩ := odv_invariant ψ L hL ψ
  set K := L.reverse.prod
  have hnorm : ‖ψ‖ ^ 2 = (⟪ψ, ψ - K ψ⟫_ℂ).re + (⟪ψ, K ψ⟫_ℂ).re := by
    rw [← Complex.add_re, ← inner_add_right, sub_add_cancel, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hK : (⟪ψ, K ψ⟫_ℂ).re ≤ ∑ z, ‖CFC.sqrt (Mz z) ψ‖ * ‖CFC.sqrt (Mz z) (K ψ)‖ := by
    rw [re_inner_povm Mz hM hsum]
    exact Finset.sum_le_sum (fun z _ => (Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
  have hi' : (⟪ψ, ψ - K ψ⟫_ℂ).re ≤ Real.sqrt ((L.map fun P => ‖(1 - P) ψ‖ ^ 2).sum) *
        Real.sqrt (‖ψ‖ ^ 2 - ‖K ψ‖ ^ 2) := hi
  linarith

/-! ## Cauchy–Schwarz for series and the geometric Hölder inequality -/

lemma cs_tsum {ι : Type*} (a c : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, 0 ≤ c i)
    (hsa : Summable fun i => a i ^ 2) (hsc : Summable fun i => c i ^ 2) :
    Summable (fun i => a i * c i) ∧
      ∑' i, a i * c i ≤ Real.sqrt (∑' i, a i ^ 2) * Real.sqrt (∑' i, c i ^ 2) := by
  have hsa' : Summable fun i => a i ^ (2 : ℝ) := by simpa [Real.rpow_two] using hsa
  have hsc' : Summable fun i => c i ^ (2 : ℝ) := by simpa [Real.rpow_two] using hsc
  have h := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
    ha hc hsa' hsc'
  refine ⟨h.1, ?_⟩
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have e : ∀ f : ι → ℝ, (fun i => f i ^ (2 : ℝ)) = fun i => f i ^ 2 := by
    intro f; funext i; exact Real.rpow_two (f i)
  have h2 := h.2
  rw [e a, e c] at h2
  convert h2 using 2 <;> norm_num

lemma holder_geom {n : ℕ} (a c : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, 0 ≤ c i)
    (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) :
    ∑ i, a i ^ l * c i ^ (1 - l) ≤ (∑ i, a i) ^ l * (∑ i, c i) ^ (1 - l) := by
  have hA : 0 ≤ ∑ i, a i := Finset.sum_nonneg (fun i _ => ha i)
  have hC : 0 ≤ ∑ i, c i := Finset.sum_nonneg (fun i _ => hc i)
  rcases hA.lt_or_eq with hA' | hA'
  · rcases hC.lt_or_eq with hC' | hC'
    · set A := ∑ i, a i with hAdef
      set C := ∑ i, c i with hCdef
      have hAl : 0 < A ^ l := Real.rpow_pos_of_pos hA' l
      have hCl : 0 < C ^ (1 - l) := Real.rpow_pos_of_pos hC' _
      have key : ∀ i, a i ^ l * c i ^ (1 - l) ≤
          A ^ l * C ^ (1 - l) * (l * (a i / A) + (1 - l) * (c i / C)) := by
        intro i
        have h := Real.geom_mean_le_arith_mean2_weighted (le_of_lt hl0) (by linarith)
          (div_nonneg (ha i) hA) (div_nonneg (hc i) hC) (by ring : l + (1 - l) = 1)
        rw [Real.div_rpow (ha i) hA, Real.div_rpow (hc i) hC] at h
        calc a i ^ l * c i ^ (1 - l)
            = A ^ l * C ^ (1 - l) * (a i ^ l / A ^ l * (c i ^ (1 - l) / C ^ (1 - l))) := by
              field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
      calc ∑ i, a i ^ l * c i ^ (1 - l)
          ≤ ∑ i, A ^ l * C ^ (1 - l) * (l * (a i / A) + (1 - l) * (c i / C)) :=
            Finset.sum_le_sum (fun i _ => key i)
        _ = A ^ l * C ^ (1 - l) * (l * ((∑ i, a i) / A) + (1 - l) * ((∑ i, c i) / C)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              Finset.sum_div, Finset.sum_div]
        _ = A ^ l * C ^ (1 - l) := by
            rw [← hAdef, ← hCdef, div_self (ne_of_gt hA'), div_self (ne_of_gt hC')]; ring
    · have hci : ∀ i, c i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hc j)).mp hC'.symm i (Finset.mem_univ i)
      rw [← hC', Real.zero_rpow (by linarith : (1 - l) ≠ 0), mul_zero]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro i _
      rw [hci i, Real.zero_rpow (by linarith : (1 - l) ≠ 0), mul_zero]
  · have hai : ∀ i, a i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => ha j)).mp hA'.symm i (Finset.mem_univ i)
    rw [← hA', Real.zero_rpow (ne_of_gt hl0), zero_mul]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro i _
    rw [hai i, Real.zero_rpow (ne_of_gt hl0), zero_mul]

/-! ## From the fidelity bound to `L_α` -/

lemma holder_core {n : ℕ} (x y : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxs : ∑ i, x i = 1) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (hys : ∑ i, y i = 1 + ℓ)
    (hfid : 1 ≤ ∑ i, Real.sqrt (x i) * Real.sqrt (y i)) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    LFun α ℓ ≤ ∑ i, x i ^ α * y i ^ (1 - α) := by
  unfold LFun
  set f := ∑ i, x i ^ α * y i ^ (1 - α) with hfdef
  have hf0 : 0 ≤ f := Finset.sum_nonneg (fun i _ =>
    mul_nonneg (Real.rpow_nonneg (hx i) _) (Real.rpow_nonneg (hy i) _))
  have hg : ∀ i, 0 ≤ x i ^ α * y i ^ (1 - α) := fun i =>
    mul_nonneg (Real.rpow_nonneg (hx i) _) (Real.rpow_nonneg (hy i) _)
  split_ifs with hα
  · rcases hα.lt_or_eq with hlt | heq
    · set l := 1 / (2 * (1 - α)) with hldef
      have h2 : 0 < 2 * (1 - α) := by linarith
      have hl0 : 0 < l := by positivity
      have hl1 : l < 1 := by
        rw [hldef, div_lt_one h2]; linarith
      have hterm : ∀ i, (x i ^ α * y i ^ (1 - α)) ^ l * x i ^ (1 - l) =
          Real.sqrt (x i) * Real.sqrt (y i) := by
        intro i
        rw [Real.mul_rpow (Real.rpow_nonneg (hx i) _) (Real.rpow_nonneg (hy i) _),
          ← Real.rpow_mul (hx i), ← Real.rpow_mul (hy i)]
        have hne : (1 - α) ≠ 0 := by linarith
        have e1 : (1 - α) * l = 1 / 2 := by rw [hldef]; field_simp
        have e2 : α * l + (1 - l) = 1 / 2 := by rw [hldef]; field_simp; ring
        rw [e1, mul_comm (x i ^ (α * l)) _, mul_assoc, ← Real.rpow_add' (hx i) (by rw [e2]; norm_num),
          e2, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
        ring
      have hh := holder_geom (fun i => x i ^ α * y i ^ (1 - α)) x hg hx l hl0 hl1
      simp only [hterm] at hh
      rw [hxs, Real.one_rpow, mul_one] at hh
      have h1 : 1 ≤ f ^ l := hfid.trans hh
      by_contra hcon
      have hcon' : f < 1 := not_le.mp hcon
      have : f ^ l < 1 := Real.rpow_lt_one hf0 hcon' hl0
      linarith
    · have hterm : ∀ i, x i ^ α * y i ^ (1 - α) = Real.sqrt (x i) * Real.sqrt (y i) := by
        intro i
        rw [heq, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]; norm_num
      rw [hfdef, Finset.sum_congr rfl (fun i _ => hterm i)]
      exact hfid
  · have hα' : 1 / 2 < α := not_le.mp hα
    set μ := 1 / (2 * α) with hμdef
    have h2 : 0 < 2 * α := by linarith
    have hμ0 : 0 < μ := by positivity
    have hμ1 : μ < 1 := by rw [hμdef, div_lt_one h2]; linarith
    have hterm : ∀ i, (x i ^ α * y i ^ (1 - α)) ^ μ * y i ^ (1 - μ) =
        Real.sqrt (x i) * Real.sqrt (y i) := by
      intro i
      rw [Real.mul_rpow (Real.rpow_nonneg (hx i) _) (Real.rpow_nonneg (hy i) _),
        ← Real.rpow_mul (hx i), ← Real.rpow_mul (hy i)]
      have hne : α ≠ 0 := by linarith
      have e1 : α * μ = 1 / 2 := by rw [hμdef]; field_simp
      have e2 : (1 - α) * μ + (1 - μ) = 1 / 2 := by rw [hμdef]; field_simp; ring
      rw [e1, mul_assoc, ← Real.rpow_add' (hy i) (by rw [e2]; norm_num), e2,
        Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    have hh := holder_geom (fun i => x i ^ α * y i ^ (1 - α)) y hg hy μ hμ0 hμ1
    simp only [hterm] at hh
    rw [hys] at hh
    have h1 : 1 ≤ f ^ μ * (1 + ℓ) ^ (1 - μ) := hfid.trans hh
    have hpos : 0 < 1 + ℓ := by linarith
    have h3 : 1 ≤ f * (1 + ℓ) ^ (2 * α - 1) := by
      have := Real.rpow_le_rpow zero_le_one h1 (le_of_lt h2)
      rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg hf0 _) (Real.rpow_nonneg hpos.le _),
        ← Real.rpow_mul hf0, ← Real.rpow_mul hpos.le] at this
      have hne : α ≠ 0 := by linarith
      have e3 : μ * (2 * α) = 1 := by rw [hμdef]; field_simp
      have e4 : (1 - μ) * (2 * α) = 2 * α - 1 := by rw [hμdef]; field_simp
      rw [e3, e4, Real.rpow_one] at this
      exact this
    have h4 : (1 + ℓ) ^ (1 - 2 * α) * (1 + ℓ) ^ (2 * α - 1) = 1 := by
      rw [← Real.rpow_add hpos]; norm_num
    have h5 : 0 ≤ (1 + ℓ) ^ (1 - 2 * α) := Real.rpow_nonneg hpos.le _
    calc (1 + ℓ) ^ (1 - 2 * α) = (1 + ℓ) ^ (1 - 2 * α) * 1 := by ring
      _ ≤ (1 + ℓ) ^ (1 - 2 * α) * (f * (1 + ℓ) ^ (2 * α - 1)) :=
          mul_le_mul_of_nonneg_left h3 h5
      _ = f * ((1 + ℓ) ^ (1 - 2 * α) * (1 + ℓ) ^ (2 * α - 1)) := by ring
      _ = f := by rw [h4, mul_one]

lemma holder_L {N : ℕ} (p q : Fin N → ℝ) (p0 q0 : ℝ) (hp : ∀ z, 0 ≤ p z) (hq : ∀ z, 0 ≤ q z)
    (hp0 : 0 ≤ p0) (hq0 : 0 ≤ q0) (hps : ∑ z, p z + p0 = 1) (hqs : ∑ z, q z = 1)
    (hfid : 1 ≤ ∑ z, Real.sqrt (p z) * Real.sqrt (q z) + Real.sqrt p0 * Real.sqrt q0)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    LFun α q0 ≤ ∑ z, p z ^ α * q z ^ (1 - α) + p0 ^ α * q0 ^ (1 - α) := by
  have h := holder_core (Fin.cons p0 p : Fin (N + 1) → ℝ) (Fin.cons q0 q : Fin (N + 1) → ℝ)
    (fun i => Fin.cases hp0 hp i) (fun i => Fin.cases hq0 hq i)
    (by rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; linarith)
    q0 hq0
    (by rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; linarith)
    (by rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; linarith)
    α hα0 hα1
  rw [Fin.sum_univ_succ] at h
  simp only [Fin.cons_zero, Fin.cons_succ] at h
  linarith

/-! ## Trace of a scalar multiple -/

lemma tr_smul (c : ℂ) (X : H →L[ℂ] H) : basisOperatorTrace (c • X) = c * basisOperatorTrace X := by
  unfold basisOperatorTrace basisDiagonal
  simp only [ContinuousLinearMap.smul_apply, inner_smul_right]
  exact tsum_mul_left

/-! ## The main statement -/

theorem main_A2 (ρ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ)
    {m : ℕ} (proj : Fin m → H →L[ℂ] H) (hproj : ∀ t, IsStarProjection (proj t))
    (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    LFun α (lossSum ρ proj) ≤
        succProb ρ proj ^ α * measuredQ α (postState ρ proj) ρ +
          failProb ρ proj ^ α * lossSum ρ proj ^ (1 - α) ∧
      (0 < succProb ρ proj →
        LFun α (lossSum ρ proj) ≤
          (1 - failProb ρ proj) ^ α *
              (EReal.exp (((α - 1 : ℝ) : EReal) * measuredD α (postState ρ proj) ρ)).toReal +
            failProb ρ proj ^ α * lossSum ρ proj ^ (1 - α)) := by
  obtain ⟨hα0, hα1⟩ := hα
  obtain ⟨hρ0, hρtr, hρ1⟩ := hρ
  have hB0 : 0 ≤ CFC.sqrt ρ := CFC.sqrt_nonneg ρ
  have hBB : CFC.sqrt ρ * CFC.sqrt ρ = ρ := CFC.sqrt_mul_sqrt_self ρ hρ0
  have hBs : star (CFC.sqrt ρ) = CFC.sqrt ρ := (IsSelfAdjoint.of_nonneg hB0).star_eq
  set B := CFC.sqrt ρ with hBdef
  obtain ⟨b, hb⟩ : ∃ b : HilbertBasis (basisIndex ℂ H) ℂ H, b = referenceBasis := ⟨_, rfl⟩
  have htr : ∀ T : H →L[ℂ] H, basisOperatorTrace T = ∑' i, basisDiagonal b T i := by
    intro T; rw [hb]; rfl
  have hS : Summable fun i => ‖B (b i)‖ ^ 2 := by
    have h := hρtr
    unfold IsModulusTraceClass at h
    rw [modulus_eq_self hρ0, ← hb] at h
    refine h.congr (fun i => ?_)
    rw [diag_rho _ hBB hBs, RCLike.re_to_complex, Complex.ofReal_re]
  have hLproj : ∀ P ∈ List.ofFn proj, IsStarProjection P := by
    intro P hP; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hP; exact hproj i
  set K := krausZero proj with hKdef
  have hKc : ∀ ψ : H, ‖K ψ‖ ≤ ‖ψ‖ :=
    fun ψ => (odv_invariant ψ (List.ofFn proj) hLproj ψ).1
  -- basic quantities
  have hTr1 : ∑' i, ‖B (b i)‖ ^ 2 = 1 := by
    rw [← re_tr_rho b hBB hBs hS, ← htr, hρ1]; simp
  have hsucc : succProb ρ proj = ∑' i, ‖K (B (b i))‖ ^ 2 := by
    unfold succProb; rw [htr]; exact re_tr_conj b hBB hBs hS K
  have hloss : lossSum ρ proj = ∑ t, ∑' i, ‖(1 - proj t) (B (b i))‖ ^ 2 := by
    unfold lossSum
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [htr]; exact re_tr_rho_compl b hBB hBs hS (hproj t)
  have hfail : failProb ρ proj = 1 - succProb ρ proj := rfl
  have hSK : Summable fun i => ‖K (B (b i))‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) hS
    have := hKc (B (b i)); nlinarith [norm_nonneg (K (B (b i)))]
  have hSQ : ∀ t ∈ (Finset.univ : Finset (Fin m)),
      Summable fun i => ‖(1 - proj t) (B (b i))‖ ^ 2 := by
    intro t _
    refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) hS
    have := norm_proj_le (compl_isStarProjection (hproj t)) (B (b i))
    nlinarith [norm_nonneg ((1 - proj t) (B (b i)))]
  have hsucc_le : succProb ρ proj ≤ 1 := by
    rw [hsucc, ← hTr1]
    refine Summable.tsum_le_tsum (fun i => ?_) hSK hS
    have := hKc (B (b i)); nlinarith [norm_nonneg (K (B (b i)))]
  have hsucc0 : 0 ≤ succProb ρ proj := by
    rw [hsucc]; exact tsum_nonneg (fun i => by positivity)
  have hloss0 : 0 ≤ lossSum ρ proj := by
    rw [hloss]; exact Finset.sum_nonneg (fun t _ => tsum_nonneg (fun i => by positivity))
  have hfail0 : 0 ≤ failProb ρ proj := by rw [hfail]; linarith
  -- the fidelity bound for every finite POVM
  have hfid : ∀ (N : ℕ) (Mz : Fin N → H →L[ℂ] H), (∀ z, 0 ≤ Mz z) → ∑ z, Mz z = 1 →
      1 ≤ ∑ z, Real.sqrt (∑' i, ‖CFC.sqrt (Mz z) (K (B (b i)))‖ ^ 2) *
            Real.sqrt (∑' i, ‖CFC.sqrt (Mz z) (B (b i))‖ ^ 2) +
          Real.sqrt (failProb ρ proj) * Real.sqrt (lossSum ρ proj) := by
    intro N Mz hM hsum
    have hpt : ∀ i, ‖B (b i)‖ ^ 2 ≤ ∑ z, ‖CFC.sqrt (Mz z) (B (b i))‖ *
          ‖CFC.sqrt (Mz z) (K (B (b i)))‖ +
        Real.sqrt (∑ t, ‖(1 - proj t) (B (b i))‖ ^ 2) *
          Real.sqrt (‖B (b i)‖ ^ 2 - ‖K (B (b i))‖ ^ 2) := by
      intro i
      have := vec_fid (B (b i)) (List.ofFn proj) hLproj Mz hM hsum
      simpa [hKdef, krausZero, List.map_ofFn, List.sum_ofFn] using this
    -- Cauchy–Schwarz for each outcome
    have hcs : ∀ z, Summable (fun i => ‖CFC.sqrt (Mz z) (B (b i))‖ *
          ‖CFC.sqrt (Mz z) (K (B (b i)))‖) ∧
        ∑' i, ‖CFC.sqrt (Mz z) (B (b i))‖ * ‖CFC.sqrt (Mz z) (K (B (b i)))‖ ≤
          Real.sqrt (∑' i, ‖CFC.sqrt (Mz z) (B (b i))‖ ^ 2) *
            Real.sqrt (∑' i, ‖CFC.sqrt (Mz z) (K (B (b i)))‖ ^ 2) := by
      intro z
      refine cs_tsum _ _ (fun i => norm_nonneg _) (fun i => norm_nonneg _) ?_ ?_
      · exact Summable.of_nonneg_of_le (fun i => by positivity)
          (fun i => povm_norm_le Mz hM hsum z _) hS
      · exact Summable.of_nonneg_of_le (fun i => by positivity)
          (fun i => povm_norm_le Mz hM hsum z _) hSK
    -- Cauchy–Schwarz for the loss/fail part
    have hLi : ∀ i, 0 ≤ ∑ t, ‖(1 - proj t) (B (b i))‖ ^ 2 :=
      fun i => Finset.sum_nonneg (fun t _ => by positivity)
    have hFi : ∀ i, 0 ≤ ‖B (b i)‖ ^ 2 - ‖K (B (b i))‖ ^ 2 := by
      intro i; have := hKc (B (b i)); nlinarith [norm_nonneg (K (B (b i)))]
    have hsL : Summable fun i => ∑ t, ‖(1 - proj t) (B (b i))‖ ^ 2 := summable_sum hSQ
    have hsF : Summable fun i => ‖B (b i)‖ ^ 2 - ‖K (B (b i))‖ ^ 2 := hS.sub hSK
    have hcs2 := cs_tsum (fun i => Real.sqrt (∑ t, ‖(1 - proj t) (B (b i))‖ ^ 2))
      (fun i => Real.sqrt (‖B (b i)‖ ^ 2 - ‖K (B (b i))‖ ^ 2))
      (fun i => Real.sqrt_nonneg _) (fun i => Real.sqrt_nonneg _)
      (hsL.congr (fun i => (Real.sq_sqrt (hLi i)).symm))
      (hsF.congr (fun i => (Real.sq_sqrt (hFi i)).symm))
    simp only [Real.sq_sqrt (hLi _), Real.sq_sqrt (hFi _)] at hcs2
    have hsumL : ∑' i, ∑ t, ‖(1 - proj t) (B (b i))‖ ^ 2 = lossSum ρ proj := by
      rw [hloss, Summable.tsum_finsetSum hSQ]
    have hsumF : ∑' i, (‖B (b i)‖ ^ 2 - ‖K (B (b i))‖ ^ 2) = failProb ρ proj := by
      rw [hfail, hsucc, hS.tsum_sub hSK, hTr1]
    rw [hsumL, hsumF] at hcs2
    -- sum the pointwise inequality
    have hsumR : Summable fun i => ∑ z, ‖CFC.sqrt (Mz z) (B (b i))‖ *
          ‖CFC.sqrt (Mz z) (K (B (b i)))‖ +
        Real.sqrt (∑ t, ‖(1 - proj t) (B (b i))‖ ^ 2) *
          Real.sqrt (‖B (b i)‖ ^ 2 - ‖K (B (b i))‖ ^ 2) :=
      (summable_sum (fun z _ => (hcs z).1)).add hcs2.1
    have h1 := Summable.tsum_le_tsum hpt hS hsumR
    rw [hTr1, (summable_sum (fun z _ => (hcs z).1)).tsum_add hcs2.1,
      Summable.tsum_finsetSum (fun z _ => (hcs z).1)] at h1
    have h2 : ∑ z, ∑' i, ‖CFC.sqrt (Mz z) (B (b i))‖ * ‖CFC.sqrt (Mz z) (K (B (b i)))‖ ≤
        ∑ z, Real.sqrt (∑' i, ‖CFC.sqrt (Mz z) (K (B (b i)))‖ ^ 2) *
          Real.sqrt (∑' i, ‖CFC.sqrt (Mz z) (B (b i))‖ ^ 2) := by
      refine Finset.sum_le_sum (fun z _ => ?_)
      rw [mul_comm (Real.sqrt _) (Real.sqrt _)]
      exact (hcs z).2
    have h3 := hcs2.2
    rw [mul_comm (Real.sqrt (lossSum ρ proj))] at h3
    linarith
  -- every element of the measured set
  have helem : ∀ q ∈ {q : ℝ | ∃ (N : ℕ) (Mz : Fin N → H →L[ℂ] H), (∀ z, 0 ≤ Mz z) ∧
      ∑ z, Mz z = 1 ∧ q = ∑ z, (basisOperatorTrace (Mz z * postState ρ proj)).re ^ α *
        (basisOperatorTrace (Mz z * ρ)).re ^ (1 - α)},
      LFun α (lossSum ρ proj) - failProb ρ proj ^ α * lossSum ρ proj ^ (1 - α) ≤
        succProb ρ proj ^ α * q ∧ 0 ≤ q := by
    rintro q ⟨N, Mz, hM, hsum, rfl⟩
    set pz : Fin N → ℝ := fun z => ∑' i, ‖CFC.sqrt (Mz z) (K (B (b i)))‖ ^ 2 with hpzdef
    set qz : Fin N → ℝ := fun z => ∑' i, ‖CFC.sqrt (Mz z) (B (b i))‖ ^ 2 with hqzdef
    have hpz0 : ∀ z, 0 ≤ pz z := fun z => tsum_nonneg (fun i => by positivity)
    have hqz0 : ∀ z, 0 ≤ qz z := fun z => tsum_nonneg (fun i => by positivity)
    have hTq : ∀ z, (basisOperatorTrace (Mz z * ρ)).re = qz z := by
      intro z; rw [htr]; exact re_tr_M_rho b hBB hBs hS (hM z)
    have hTp : ∀ z, (basisOperatorTrace (Mz z * postState ρ proj)).re =
        (succProb ρ proj)⁻¹ * pz z := by
      intro z
      unfold postState
      rw [mul_smul_comm, tr_smul, htr (Mz z * (krausZero proj * ρ * star (krausZero proj)))]
      rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
      congr 1
      exact re_tr_M_conj b hBB hBs hS K (hM z)
    have hsp : ∀ z ∈ (Finset.univ : Finset (Fin N)),
        Summable fun i => ‖CFC.sqrt (Mz z) (K (B (b i)))‖ ^ 2 := fun z _ =>
      Summable.of_nonneg_of_le (fun i => by positivity) (fun i => povm_norm_le Mz hM hsum z _) hSK
    have hsq : ∀ z ∈ (Finset.univ : Finset (Fin N)),
        Summable fun i => ‖CFC.sqrt (Mz z) (B (b i))‖ ^ 2 := fun z _ =>
      Summable.of_nonneg_of_le (fun i => by positivity) (fun i => povm_norm_le Mz hM hsum z _) hS
    have hsum_p : ∑ z, pz z = succProb ρ proj := by
      rw [hsucc, hpzdef]
      simp only
      rw [← Summable.tsum_finsetSum hsp]
      exact tsum_congr (fun i => povm_norm_sum Mz hM hsum _)
    have hsum_q : ∑ z, qz z = 1 := by
      rw [← hTr1, hqzdef]
      simp only
      rw [← Summable.tsum_finsetSum hsq]
      exact tsum_congr (fun i => povm_norm_sum Mz hM hsum _)
    have hH := holder_L pz qz (failProb ρ proj) (lossSum ρ proj) hpz0 hqz0 hfail0 hloss0
      (by rw [hsum_p, hfail]; ring) hsum_q (hfid N Mz hM hsum) α hα0 hα1
    simp only [hTp, hTq]
    have hkey : succProb ρ proj ^ α * ∑ z, ((succProb ρ proj)⁻¹ * pz z) ^ α * qz z ^ (1 - α) =
        ∑ z, pz z ^ α * qz z ^ (1 - α) := by
      rcases hsucc0.lt_or_eq with hs | hs
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        rw [← mul_assoc, ← Real.mul_rpow hsucc0 (mul_nonneg (inv_nonneg.mpr hsucc0) (hpz0 z)),
          ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hs), one_mul]
      · have hp0 : ∀ z, pz z = 0 := fun z =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hpz0 z)).mp (hsum_p.trans hs.symm) z
            (Finset.mem_univ z)
        rw [← hs, Real.zero_rpow (ne_of_gt hα0), zero_mul]
        symm
        apply Finset.sum_eq_zero
        intro z _
        rw [hp0 z, Real.zero_rpow (ne_of_gt hα0), zero_mul]
    refine ⟨by rw [hkey]; linarith, ?_⟩
    exact Finset.sum_nonneg (fun z _ => mul_nonneg
      (Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr hsucc0) (hpz0 z)) _)
      (Real.rpow_nonneg (hqz0 z) _))
  have hne : {q : ℝ | ∃ (N : ℕ) (Mz : Fin N → H →L[ℂ] H), (∀ z, 0 ≤ Mz z) ∧
      ∑ z, Mz z = 1 ∧ q = ∑ z, (basisOperatorTrace (Mz z * postState ρ proj)).re ^ α *
        (basisOperatorTrace (Mz z * ρ)).re ^ (1 - α)}.Nonempty :=
    ⟨_, 1, fun _ => 1, fun _ => zero_le_one, by simp, rfl⟩
  have hQdef : measuredQ α (postState ρ proj) ρ = sInf {q : ℝ | ∃ (N : ℕ)
      (Mz : Fin N → H →L[ℂ] H), (∀ z, 0 ≤ Mz z) ∧
      ∑ z, Mz z = 1 ∧ q = ∑ z, (basisOperatorTrace (Mz z * postState ρ proj)).re ^ α *
        (basisOperatorTrace (Mz z * ρ)).re ^ (1 - α)} := rfl
  have hQ0 : 0 ≤ measuredQ α (postState ρ proj) ρ := by
    rw [hQdef]; exact le_csInf hne (fun q hq => (helem q hq).2)
  have hclause1 : LFun α (lossSum ρ proj) ≤
      succProb ρ proj ^ α * measuredQ α (postState ρ proj) ρ +
        failProb ρ proj ^ α * lossSum ρ proj ^ (1 - α) := by
    rcases hsucc0.lt_or_eq with hs | hs
    · have hsα : 0 < succProb ρ proj ^ α := Real.rpow_pos_of_pos hs α
      have h1 : (LFun α (lossSum ρ proj) - failProb ρ proj ^ α * lossSum ρ proj ^ (1 - α)) /
          succProb ρ proj ^ α ≤ measuredQ α (postState ρ proj) ρ := by
        rw [hQdef]
        apply le_csInf hne
        intro q hq
        rw [div_le_iff₀ hsα]
        have := (helem q hq).1
        linarith [mul_comm (succProb ρ proj ^ α) q]
      rw [div_le_iff₀ hsα] at h1
      linarith [mul_comm (succProb ρ proj ^ α) (measuredQ α (postState ρ proj) ρ)]
    · obtain ⟨q0, hq0⟩ := hne
      have h := (helem q0 hq0).1
      rw [← hs, Real.zero_rpow (ne_of_gt hα0), zero_mul] at h ⊢
      linarith
  refine ⟨hclause1, fun hpos => ?_⟩
  have h1f : 1 - failProb ρ proj = succProb ρ proj := by rw [hfail]; ring
  have hne1 : α - 1 ≠ 0 := by linarith
  have hexp : (EReal.exp (((α - 1 : ℝ) : EReal) * measuredD α (postState ρ proj) ρ)).toReal =
      measuredQ α (postState ρ proj) ρ := by
    unfold measuredD
    split_ifs with hQ
    · have hQ' : measuredQ α (postState ρ proj) ρ = 0 := le_antisymm hQ hQ0
      rw [hQ', EReal.coe_mul_top_of_neg (by linarith : α - 1 < 0), EReal.exp_bot]
      simp
    · have hQpos : 0 < measuredQ α (postState ρ proj) ρ := lt_of_not_ge hQ
      rw [← EReal.coe_mul, EReal.exp_coe]
      have e : (α - 1) * (Real.log (measuredQ α (postState ρ proj) ρ) / (α - 1)) =
          Real.log (measuredQ α (postState ρ proj) ρ) := by
        field_simp
      rw [e, Real.exp_log hQpos, ENNReal.toReal_ofReal hQpos.le]
  rw [h1f, hexp]
  exact hclause1

end UnionBoundA2

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (ρ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ)
    {m : ℕ} (proj : Fin m → H →L[ℂ] H) (hproj : ∀ t, IsStarProjection (proj t))
    (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    LFun α (lossSum ρ proj) ≤
        succProb ρ proj ^ α * measuredQ α (postState ρ proj) ρ +
          failProb ρ proj ^ α * lossSum ρ proj ^ (1 - α) ∧
      (0 < succProb ρ proj →
        LFun α (lossSum ρ proj) ≤
          (1 - failProb ρ proj) ^ α *
              (EReal.exp (((α - 1 : ℝ) : EReal) * measuredD α (postState ρ proj) ρ)).toReal +
            failProb ρ proj ^ α * lossSum ρ proj ^ (1 - α)) :=
  UnionBoundA2.main_A2 ρ hρ proj hproj α hα
