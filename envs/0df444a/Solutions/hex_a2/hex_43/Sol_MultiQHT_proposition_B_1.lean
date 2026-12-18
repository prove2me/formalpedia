-- Prove2me | solution 1 for MultiQHT.proposition_B_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:13:18.090481+00:00
-- url     : https://prove2.me/submissions/99a4a133-482b-4079-8af8-9a6f9c24a0dd

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02
import Definitions.hex_10.hex_74.Def_QChernoff_Trace_Power
import Definitions.hex_cf.hex_ef.Def_MultiQHT_Operators

open QAlgorithms.Papers.Independent.Next46.P02
open MultiQHT
open scoped InnerProductSpace ComplexOrder

namespace NSBoundB1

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

/-! ## Two-basis Hilbert–Schmidt swap -/

lemma hs_swap2 {ι κ : Type*} (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H) (X : H →L[ℂ] H) :
    ∑' i, ((‖X (b i)‖₊ ^ 2 : NNReal) : ENNReal) =
      ∑' k, ((‖(star X) (c k)‖₊ ^ 2 : NNReal) : ENNReal) := by
  have e1 : ∀ i, ((‖X (b i)‖₊ ^ 2 : NNReal) : ENNReal) =
      ∑' k, ((‖⟪c k, X (b i)⟫_ℂ‖₊ ^ 2 : NNReal) : ENNReal) := fun i => parseval_enn c _
  have e2 : ∀ k, ((‖(star X) (c k)‖₊ ^ 2 : NNReal) : ENNReal) =
      ∑' i, ((‖⟪b i, (star X) (c k)⟫_ℂ‖₊ ^ 2 : NNReal) : ENNReal) := fun k => parseval_enn b _
  rw [tsum_congr e1, tsum_congr e2, ENNReal.tsum_comm]
  refine tsum_congr fun k => tsum_congr fun i => ?_
  congr 2
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact NNReal.eq (by simpa using norm_inner_symm (c k) (X (b i)))

lemma enn_to_real {α β : Type*} (f : α → H) (g : β → H)
    (heq : ∑' a, ((‖f a‖₊ ^ 2 : NNReal) : ENNReal) = ∑' b, ((‖g b‖₊ ^ 2 : NNReal) : ENNReal))
    (h : Summable fun a => ‖f a‖ ^ 2) :
    Summable (fun b => ‖g b‖ ^ 2) ∧ ∑' a, ‖f a‖ ^ 2 = ∑' b, ‖g b‖ ^ 2 := by
  have hf : Summable fun a => (‖f a‖₊ ^ 2 : NNReal) := by
    rw [← NNReal.summable_coe]; simpa using h
  have hfe := ENNReal.tsum_coe_ne_top_iff_summable.mpr hf
  rw [heq] at hfe
  have hg : Summable fun b => (‖g b‖₊ ^ 2 : NNReal) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp hfe
  rw [← ENNReal.coe_tsum hf, ← ENNReal.coe_tsum hg] at heq
  have heq' := ENNReal.coe_injective heq
  refine ⟨?_, ?_⟩
  · have := NNReal.summable_coe.mpr hg
    simpa using this
  · have := congrArg (fun r : NNReal => (r : ℝ)) heq'
    simpa [NNReal.coe_tsum] using this

lemma hs_swap2_real {ι κ : Type*} (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H)
    (X : H →L[ℂ] H) (h : Summable fun i => ‖X (b i)‖ ^ 2) :
    Summable (fun k => ‖(star X) (c k)‖ ^ 2) ∧
      ∑' i, ‖X (b i)‖ ^ 2 = ∑' k, ‖(star X) (c k)‖ ^ 2 :=
  enn_to_real _ _ (hs_swap2 b c X) h

lemma basis_change_real {ι κ : Type*} (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H)
    (X : H →L[ℂ] H) (h : Summable fun i => ‖X (b i)‖ ^ 2) :
    Summable (fun k => ‖X (c k)‖ ^ 2) ∧ ∑' i, ‖X (b i)‖ ^ 2 = ∑' k, ‖X (c k)‖ ^ 2 := by
  have heq : ∑' i, ((‖X (b i)‖₊ ^ 2 : NNReal) : ENNReal) =
      ∑' k, ((‖X (c k)‖₊ ^ 2 : NNReal) : ENNReal) := by
    rw [hs_swap2 b c X, hs_swap2 c c X]
  exact enn_to_real _ _ heq h

/-! ## Eigenvectors -/

lemma eigen_nonneg {A : H →L[ℂ] H} (hA : 0 ≤ A) {x : H} (hx1 : ‖x‖ = 1) {a : ℝ}
    (hx : A x = (a : ℂ) • x) : 0 ≤ a := by
  have hpos := (ContinuousLinearMap.nonneg_iff_isPositive A).mp hA
  have h := hpos.inner_nonneg_left x
  rw [hx, inner_smul_left, inner_self_eq_norm_sq_to_K, hx1] at h
  simpa using h

lemma sqrt_eigen {A : H →L[ℂ] H} (hA : 0 ≤ A) {x : H} {a : ℝ} (ha : 0 ≤ a)
    (hx : A x = (a : ℂ) • x) : CFC.sqrt A x = (Real.sqrt a : ℂ) • x := by
  set C := CFC.sqrt A with hC
  have hC0 : 0 ≤ C := CFC.sqrt_nonneg A
  have hCC : C * C = A := CFC.sqrt_mul_sqrt_self A hA
  have hCs : star C = C := (IsSelfAdjoint.of_nonneg hC0).star_eq
  have hCpos := (ContinuousLinearMap.nonneg_iff_isPositive C).mp hC0
  rcases ha.lt_or_eq with hapos | ha0
  · set w := C x - (Real.sqrt a : ℂ) • x with hw
    have hsa : (Real.sqrt a : ℂ) * (Real.sqrt a : ℂ) = (a : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt ha]
    have hCw : C w = -((Real.sqrt a : ℂ) • w) := by
      have hCCx : C (C x) = (a : ℂ) • x := by rw [← ContinuousLinearMap.mul_apply, hCC, hx]
      rw [hw, map_sub, map_smul, hCCx, smul_sub, smul_smul, hsa]
      abel
    have h1 := hCpos.inner_nonneg_left w
    rw [hCw, inner_neg_left, inner_smul_left, inner_self_eq_norm_sq_to_K] at h1
    have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr hapos
    have h2 : ‖w‖ ^ 2 ≤ 0 := by
      have h3 : (0 : ℂ) ≤ -((Real.sqrt a : ℂ) * ((‖w‖ : ℂ) ^ 2)) := by
        simpa [Complex.conj_ofReal] using h1
      have h4 : (0 : ℝ) ≤ -(Real.sqrt a * ‖w‖ ^ 2) := by exact_mod_cast h3
      nlinarith [sq_nonneg ‖w‖]
    have hw0 : w = 0 := by
      have : ‖w‖ = 0 := by nlinarith [norm_nonneg w, sq_nonneg ‖w‖]
      exact norm_eq_zero.mp this
    rw [hw, sub_eq_zero] at hw0
    exact hw0
  · subst ha0
    have hAx : A x = 0 := by rw [hx]; simp
    have h1 : ‖C x‖ ^ 2 = 0 := by
      rw [hC, ← re_inner_M_self hA x, hAx, inner_zero_left]; simp
    have : C x = 0 := by
      have : ‖C x‖ = 0 := by nlinarith [norm_nonneg (C x)]
      exact norm_eq_zero.mp this
    rw [this]; simp

/-! ## Scalar inequalities for the harmonic mean -/

lemma hmean_nonneg (s x y : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ hmean s x y := by
  unfold hmean
  split_ifs
  · exact le_refl 0
  · apply div_nonneg (mul_nonneg hx hy)
    nlinarith

lemma min_le_hmean (s x y : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min x y ≤ hmean s x y := by
  unfold hmean
  split_ifs with h
  · rcases mul_eq_zero.mp h with h | h
    · rw [h]; exact min_le_left _ _
    · rw [h]; exact min_le_right _ _
  · have hx' : 0 < x := lt_of_le_of_ne hx (fun h' => h (by rw [← h']; ring))
    have hy' : 0 < y := lt_of_le_of_ne hy (fun h' => h (by rw [← h']; ring))
    have hden : 0 < s * x + (1 - s) * y := by nlinarith
    rw [le_div_iff₀ hden]
    have h1s : 0 < 1 - s := by linarith
    rcases le_total x y with hxy | hxy
    · rw [min_eq_left hxy]
      nlinarith [mul_nonneg (mul_nonneg hs0.le hx'.le) (sub_nonneg.mpr hxy)]
    · rw [min_eq_right hxy]
      nlinarith [mul_nonneg (mul_nonneg h1s.le hy'.le) (sub_nonneg.mpr hxy)]

lemma hmean_le_quad (s a b : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (γ ξ : ℂ) :
    hmean s (a * ‖γ‖ ^ 2) (b * ‖γ‖ ^ 2) ≤ a * ‖γ - ξ‖ ^ 2 / (1 - s) + b * ‖ξ‖ ^ 2 / s := by
  have h1s : 0 < 1 - s := by linarith
  have hR : 0 ≤ a * ‖γ - ξ‖ ^ 2 / (1 - s) + b * ‖ξ‖ ^ 2 / s := by positivity
  unfold hmean
  split_ifs with h
  · exact hR
  · have ha' : 0 < a := lt_of_le_of_ne ha (fun h' => h (by rw [← h']; ring))
    have hb' : 0 < b := lt_of_le_of_ne hb (fun h' => h (by rw [← h']; ring))
    have hg : 0 < ‖γ‖ ^ 2 := by
      rcases (sq_nonneg ‖γ‖).lt_or_eq with h' | h'
      · exact h'
      · exfalso; apply h; rw [← h']; ring
    set x := ‖γ - ξ‖ with hxdef
    set y := ‖ξ‖ with hydef
    set g := ‖γ‖ with hgdef
    have htri : g ≤ x + y := by
      have := norm_add_le (γ - ξ) ξ
      simpa [hxdef, hydef, hgdef] using this
    have hx0 : 0 ≤ x := norm_nonneg _
    have hy0 : 0 ≤ y := norm_nonneg _
    have hg0 : 0 ≤ g := norm_nonneg _
    have hden : 0 < s * (a * g ^ 2) + (1 - s) * (b * g ^ 2) := by positivity
    rw [div_le_iff₀ hden]
    -- key AM-GM: 2abxy ≤ s/(1-s) a²x² + (1-s)/s b²y²
    have hsq : 0 ≤ (s * a * x - (1 - s) * b * y) ^ 2 := sq_nonneg _
    have key : 2 * a * b * x * y * (s * (1 - s)) ≤ s ^ 2 * a ^ 2 * x ^ 2 + (1 - s) ^ 2 * b ^ 2 * y ^ 2 := by
      nlinarith [hsq]
    have hgxy : g ^ 2 ≤ (x + y) ^ 2 := pow_le_pow_left₀ hg0 htri 2
    have e : (a * x ^ 2 / (1 - s) + b * y ^ 2 / s) * (s * (a * g ^ 2) + (1 - s) * (b * g ^ 2)) =
        g ^ 2 * ((s * a + (1 - s) * b) * (a * x ^ 2 / (1 - s) + b * y ^ 2 / s)) := by ring
    rw [e]
    have hexp : (s * a + (1 - s) * b) * (a * x ^ 2 / (1 - s) + b * y ^ 2 / s) =
        (s ^ 2 * a ^ 2 * x ^ 2 + (1 - s) ^ 2 * b ^ 2 * y ^ 2) / (s * (1 - s)) +
          a * b * x ^ 2 + a * b * y ^ 2 := by
      field_simp
      ring
    rw [hexp]
    have hss : 0 < s * (1 - s) := by positivity
    have hk2 : 2 * a * b * x * y ≤ (s ^ 2 * a ^ 2 * x ^ 2 + (1 - s) ^ 2 * b ^ 2 * y ^ 2) /
        (s * (1 - s)) := by
      rw [le_div_iff₀ hss]; linarith
    have hab : 0 < a * b := mul_pos ha' hb'
    have : a * b * g ^ 2 ≤ (s ^ 2 * a ^ 2 * x ^ 2 + (1 - s) ^ 2 * b ^ 2 * y ^ 2) /
        (s * (1 - s)) + a * b * x ^ 2 + a * b * y ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hgxy hab.le]
    have hlhs : a * g ^ 2 * (b * g ^ 2) = g ^ 2 * (a * b * g ^ 2) := by ring
    rw [hlhs]
    exact mul_le_mul_of_nonneg_left this (by positivity)

/-! ## The projection onto the support of `D⁺` -/

lemma exists_proj_posPart (D : H →L[ℂ] H) (hD : IsSelfAdjoint D) :
    ∃ P : H →L[ℂ] H, IsStarProjection P ∧ P * D⁺ = D⁺ ∧ P * D⁻ = 0 := by
  set K : Submodule ℂ H := (LinearMap.range ((D⁺ : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure with hK
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  refine ⟨K.starProjection, isStarProjection_starProjection, ?_, ?_⟩
  · ext x
    simp only [ContinuousLinearMap.mul_apply]
    exact Submodule.starProjection_eq_self_iff.mpr
      (Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ x))
  · ext x
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.zero_apply]
    apply (Submodule.starProjection_apply_eq_zero_iff K).mpr
    have hsa : star (D⁺ : H →L[ℂ] H) = D⁺ :=
      (IsSelfAdjoint.of_nonneg (CFC.posPart_nonneg D)).star_eq
    have hle : K ≤ (ℂ ∙ (D⁻ x))ᗮ := by
      apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_orthogonal _)
      rintro y ⟨z, rfl⟩
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      change ⟪D⁻ x, D⁺ z⟫_ℂ = 0
      rw [inner_B hsa, ← ContinuousLinearMap.mul_apply, CFC.posPart_mul_negPart]
      simp
    rw [Submodule.mem_orthogonal]
    intro w hw
    have := hle hw
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
    rw [inner_eq_zero_symm]
    exact this

lemma inner_sq_root {M : H →L[ℂ] H} (hM : 0 ≤ M) (x : H) :
    ⟪x, M x⟫_ℂ = ((‖CFC.sqrt M x‖ ^ 2 : ℝ) : ℂ) := by
  have hC0 : 0 ≤ CFC.sqrt M := CFC.sqrt_nonneg M
  have hCs : star (CFC.sqrt M) = CFC.sqrt M := (IsSelfAdjoint.of_nonneg hC0).star_eq
  have hCC : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM
  have hx : M x = CFC.sqrt M (CFC.sqrt M x) := by
    rw [← ContinuousLinearMap.mul_apply, hCC]
  rw [hx, inner_B hCs, inner_self_eq_norm_sq_to_K]
  norm_cast

lemma summable_root {M : H →L[ℂ] H} (hM : 0 ≤ M) (hMtr : IsModulusTraceClass M) :
    Summable fun k => ‖CFC.sqrt M ((referenceBasis (F := ℂ) (H := H)) k)‖ ^ 2 := by
  have h := hMtr
  unfold IsModulusTraceClass at h
  rw [modulus_eq_self hM] at h
  refine h.congr (fun k => ?_)
  unfold basisDiagonal
  rw [inner_sq_root hM, RCLike.re_to_complex, Complex.ofReal_re]

/-! ## The harmonic-mean bound in the eigenbases -/

lemma hm_bound {ι κ : Type*} (u : HilbertBasis ι ℂ H) (v : HilbertBasis κ ℂ H) (a : ι → ℝ)
    (b : κ → ℝ) (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ j, 0 ≤ b j) (P : H →L[ℂ] H)
    (hP : IsStarProjection P) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hS1 : Summable fun i => a i * ‖(1 - P) (u i)‖ ^ 2)
    (hS2 : Summable fun j => b j * ‖P (v j)‖ ^ 2) :
    Summable (fun p : ι × κ => hmean s (nsP a u v p) (nsQ u b v p)) ∧
      classicalHM s (nsP a u v) (nsQ u b v) ≤
        (∑' i, a i * ‖(1 - P) (u i)‖ ^ 2) / (1 - s) + (∑' j, b j * ‖P (v j)‖ ^ 2) / s := by
  set F1 : ι × κ → ℝ := fun p => a p.1 * ‖⟪v p.2, (1 - P) (u p.1)⟫_ℂ‖ ^ 2 with hF1def
  set G2 : κ × ι → ℝ := fun q => b q.1 * ‖⟪u q.2, P (v q.1)⟫_ℂ‖ ^ 2 with hG2def
  have hF1fib : ∀ i, HasSum (fun j => F1 (i, j)) (a i * ‖(1 - P) (u i)‖ ^ 2) := by
    intro i
    have h := (parseval_hasSum v ((1 - P) (u i))).mul_left (a i)
    exact h
  have hG2fib : ∀ j, HasSum (fun i => G2 (j, i)) (b j * ‖P (v j)‖ ^ 2) := by
    intro j
    have h := (parseval_hasSum u (P (v j))).mul_left (b j)
    exact h
  have hF1 : Summable F1 := by
    refine (summable_prod_of_nonneg (fun p => ?_)).mpr ⟨fun i => (hF1fib i).summable, ?_⟩
    · have := ha0 p.1; simp only [hF1def]; positivity
    · exact hS1.congr (fun i => ((hF1fib i).tsum_eq).symm)
  have hG2 : Summable G2 := by
    refine (summable_prod_of_nonneg (fun q => ?_)).mpr ⟨fun j => (hG2fib j).summable, ?_⟩
    · have := hb0 q.1; simp only [hG2def]; positivity
    · exact hS2.congr (fun j => ((hG2fib j).tsum_eq).symm)
  have hF1sum : ∑' p, F1 p = ∑' i, a i * ‖(1 - P) (u i)‖ ^ 2 := by
    rw [hF1.tsum_prod' (fun i => (hF1fib i).summable)]
    exact tsum_congr (fun i => (hF1fib i).tsum_eq)
  have hG2sum : ∑' q, G2 q = ∑' j, b j * ‖P (v j)‖ ^ 2 := by
    rw [hG2.tsum_prod' (fun j => (hG2fib j).summable)]
    exact tsum_congr (fun j => (hG2fib j).tsum_eq)
  set F2 : ι × κ → ℝ := fun p => G2 (Equiv.prodComm ι κ p) with hF2def
  have hF2 : Summable F2 := (Equiv.prodComm ι κ).summable_iff.mpr hG2
  have hF2sum : ∑' p, F2 p = ∑' j, b j * ‖P (v j)‖ ^ 2 := by
    rw [hF2def, Equiv.tsum_eq (Equiv.prodComm ι κ) G2, hG2sum]
  have hpoint : ∀ p : ι × κ, hmean s (nsP a u v p) (nsQ u b v p) ≤ F1 p / (1 - s) + F2 p / s := by
    rintro ⟨i, j⟩
    have e1 : nsP a u v (i, j) = a i * ‖⟪v j, u i⟫_ℂ‖ ^ 2 := by
      simp only [nsP, overlap]; rw [norm_inner_symm]
    have e2 : nsQ u b v (i, j) = b j * ‖⟪v j, u i⟫_ℂ‖ ^ 2 := by
      simp only [nsQ, overlap]; rw [norm_inner_symm]
    have e3 : ⟪v j, (1 - P) (u i)⟫_ℂ = ⟪v j, u i⟫_ℂ - ⟪v j, P (u i)⟫_ℂ := by
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_right]
    have e4 : ‖⟪u i, P (v j)⟫_ℂ‖ = ‖⟪v j, P (u i)⟫_ℂ‖ := by
      rw [← proj_inner_symm hP, norm_inner_symm]
    rw [e1, e2]
    simp only [hF1def, hF2def, hG2def, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [e3, e4]
    exact hmean_le_quad s (a i) (b j) hs0 hs1 (ha0 i) (hb0 j) _ _
  have hH0 : ∀ p : ι × κ, 0 ≤ hmean s (nsP a u v p) (nsQ u b v p) := by
    rintro ⟨i, j⟩
    apply hmean_nonneg s _ _ hs0 hs1
    · simp only [nsP, overlap]; have := ha0 i; positivity
    · simp only [nsQ, overlap]; have := hb0 j; positivity
  have hsumR : Summable (fun p => F1 p / (1 - s) + F2 p / s) :=
    (hF1.div_const _).add (hF2.div_const _)
  have hHs : Summable (fun p : ι × κ => hmean s (nsP a u v p) (nsQ u b v p)) :=
    Summable.of_nonneg_of_le hH0 hpoint hsumR
  refine ⟨hHs, ?_⟩
  unfold classicalHM
  calc ∑' p, hmean s (nsP a u v p) (nsQ u b v p) ≤ ∑' p, (F1 p / (1 - s) + F2 p / s) :=
        Summable.tsum_le_tsum hpoint hHs hsumR
    _ = (∑' p, F1 p) / (1 - s) + (∑' p, F2 p) / s := by
        rw [Summable.tsum_add (hF1.div_const _) (hF2.div_const _), tsum_div_const, tsum_div_const]
    _ = _ := by rw [hF1sum, hF2sum]

/-! ## Main statement -/

theorem main_B1 (A B : H →L[ℂ] H) (hA : 0 ≤ A) (hAtr : IsModulusTraceClass A)
    (hB : 0 ≤ B) (hBtr : IsModulusTraceClass B)
    {ι κ : Type*} (u : HilbertBasis ι ℂ H) (a : ι → ℝ) (hu : IsEigenbasis A u a)
    (v : HilbertBasis κ ℂ H) (b : κ → ℝ) (hv : IsEigenbasis B v b)
    (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    min s (1 - s) * classicalMinErr (nsP a u v) (nsQ u b v) ≤
        min s (1 - s) * classicalHM s (nsP a u v) (nsQ u b v) ∧
      min s (1 - s) * classicalHM s (nsP a u v) (nsQ u b v) ≤
        (basisOperatorTrace (opMin A B)).re := by
  obtain ⟨hs0, hs1⟩ := hs
  have h1s : 0 < 1 - s := by linarith
  have ha0 : ∀ i, 0 ≤ a i := fun i => eigen_nonneg hA (u.orthonormal.1 i) (hu i)
  have hb0 : ∀ j, 0 ≤ b j := fun j => eigen_nonneg hB (v.orthonormal.1 j) (hv j)
  have hRA0 : 0 ≤ CFC.sqrt A := CFC.sqrt_nonneg A
  have hRB0 : 0 ≤ CFC.sqrt B := CFC.sqrt_nonneg B
  have hRAu : ∀ i, CFC.sqrt A (u i) = (Real.sqrt (a i) : ℂ) • u i :=
    fun i => sqrt_eigen hA (ha0 i) (hu i)
  have hRBv : ∀ j, CFC.sqrt B (v j) = (Real.sqrt (b j) : ℂ) • v j :=
    fun j => sqrt_eigen hB (hb0 j) (hv j)
  have hSA0 := summable_root hA hAtr
  have hSB0 := summable_root hB hBtr
  set RA := CFC.sqrt A with hRAdef
  set RB := CFC.sqrt B with hRBdef
  obtain ⟨e, he⟩ : ∃ e : HilbertBasis (basisIndex ℂ H) ℂ H, e = referenceBasis := ⟨_, rfl⟩
  have hSA : Summable fun k => ‖RA (e k)‖ ^ 2 := by rw [he]; exact hSA0
  have hSB : Summable fun k => ‖RB (e k)‖ ^ 2 := by rw [he]; exact hSB0
  have htr : ∀ T : H →L[ℂ] H, basisOperatorTrace T = ∑' k, basisDiagonal e T k := by
    intro T; rw [he]; rfl
  -- the positive part of `A - B` and the projection onto its support
  have hAsa : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg hA
  have hBsa : IsSelfAdjoint B := IsSelfAdjoint.of_nonneg hB
  have hDsa : IsSelfAdjoint (A - B) := hAsa.sub hBsa
  obtain ⟨P, hP, hPDp, hPDn⟩ := exists_proj_posPart (A - B) hDsa
  have hPs : star P = P := hP.isSelfAdjoint.star_eq
  have hDps : star (A - B)⁺ = (A - B)⁺ :=
    (IsSelfAdjoint.of_nonneg (CFC.posPart_nonneg (A - B))).star_eq
  have hDns : star (A - B)⁻ = (A - B)⁻ :=
    (IsSelfAdjoint.of_nonneg (CFC.negPart_nonneg (A - B))).star_eq
  have hDpP : (A - B)⁺ * P = (A - B)⁺ := by
    have := congrArg star hPDp; rwa [star_mul, hPs, hDps] at this
  have hDnP : (A - B)⁻ * P = 0 := by
    have := congrArg star hPDn; rwa [star_mul, hPs, hDns, star_zero] at this
  have hD : (A - B)⁺ - (A - B)⁻ = A - B := CFC.posPart_sub_negPart (A - B) hDsa
  have hPDP : P * (A - B) * P = (A - B)⁺ := by
    calc P * (A - B) * P = P * ((A - B)⁺ - (A - B)⁻) * P := by rw [hD]
      _ = (A - B)⁺ := by rw [mul_sub, sub_mul, hPDp, hPDn, hDpP, zero_mul, sub_zero]
  -- `A ∧ B = A - (A - B)⁺`
  have hmin : opMin A B = A - (A - B)⁺ := by
    unfold opMin
    have h := CFC.abs_add_self (A - B) hDsa
    have habs : CFC.abs (A - B) = 2 • (A - B)⁺ - (A - B) := by rw [← h]; abel
    rw [habs]
    have h2 : A + B - (2 • (A - B)⁺ - (A - B)) = (2 : ℂ) • (A - (A - B)⁺) := by
      rw [two_smul, two_smul]; abel
    rw [h2, smul_smul]; norm_num
  -- the trace of `A ∧ B` in the reference basis
  have hdiag : ∀ k, basisDiagonal e (opMin A B) k =
      ((‖RA (e k)‖ ^ 2 - ‖RA (P (e k))‖ ^ 2 + ‖RB (P (e k))‖ ^ 2 : ℝ) : ℂ) := by
    intro k
    rw [hmin]
    unfold basisDiagonal
    rw [ContinuousLinearMap.sub_apply, inner_sub_right, inner_sq_root hA]
    have h1 : ⟪e k, (A - B)⁺ (e k)⟫_ℂ = ⟪P (e k), (A - B) (P (e k))⟫_ℂ := by
      rw [← hPDP]
      simp only [ContinuousLinearMap.mul_apply]
      rw [← proj_inner_symm hP]
    rw [h1, ContinuousLinearMap.sub_apply, inner_sub_right, inner_sq_root hA, inner_sq_root hB]
    push_cast
    ring
  have hTrmin : (basisOperatorTrace (opMin A B)).re =
      ∑' k, (‖RA (e k)‖ ^ 2 - ‖RA (P (e k))‖ ^ 2 + ‖RB (P (e k))‖ ^ 2) := by
    rw [htr, tsum_congr hdiag, ← Complex.ofReal_tsum, Complex.ofReal_re]
  -- summabilities and swaps
  have hQ := compl_isStarProjection hP
  have hS1e : Summable fun k => ‖((1 - P) * RA) (e k)‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hSA
    simp only [ContinuousLinearMap.mul_apply]
    have := norm_proj_le hQ (RA (e k)); nlinarith [norm_nonneg ((1 - P) (RA (e k)))]
  have hSPA : Summable fun k => ‖(P * RA) (e k)‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hSA
    simp only [ContinuousLinearMap.mul_apply]
    have := norm_proj_le hP (RA (e k)); nlinarith [norm_nonneg (P (RA (e k)))]
  have hSPB : Summable fun k => ‖(P * RB) (e k)‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hSB
    simp only [ContinuousLinearMap.mul_apply]
    have := norm_proj_le hP (RB (e k)); nlinarith [norm_nonneg (P (RB (e k)))]
  obtain ⟨hS1u, hL1eq⟩ := basis_change_real e u ((1 - P) * RA) hS1e
  obtain ⟨hS2v, hL2eq⟩ := basis_change_real e v (P * RB) hSPB
  obtain ⟨hSAP, hswapA⟩ := hs_swap2_real e e (P * RA) hSPA
  obtain ⟨hSBP, hswapB⟩ := hs_swap2_real e e (P * RB) hSPB
  have hstA : star (P * RA) = RA * P := by
    rw [star_mul, hPs, (IsSelfAdjoint.of_nonneg hRA0).star_eq]
  have hstB : star (P * RB) = RB * P := by
    rw [star_mul, hPs, (IsSelfAdjoint.of_nonneg hRB0).star_eq]
  rw [hstA] at hSAP hswapA
  rw [hstB] at hSBP hswapB
  -- the eigenbasis sums
  have hL1term : ∀ i, a i * ‖(1 - P) (u i)‖ ^ 2 = ‖((1 - P) * RA) (u i)‖ ^ 2 := by
    intro i
    rw [ContinuousLinearMap.mul_apply, hRAu i, map_smul, norm_smul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt (ha0 i)]
  have hL2term : ∀ j, b j * ‖P (v j)‖ ^ 2 = ‖(P * RB) (v j)‖ ^ 2 := by
    intro j
    rw [ContinuousLinearMap.mul_apply, hRBv j, map_smul, norm_smul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hb0 j)]
  have hS1 : Summable fun i => a i * ‖(1 - P) (u i)‖ ^ 2 := hS1u.congr (fun i => (hL1term i).symm)
  have hS2 : Summable fun j => b j * ‖P (v j)‖ ^ 2 := hS2v.congr (fun j => (hL2term j).symm)
  obtain ⟨hHs, hHM⟩ := hm_bound u v a b ha0 hb0 P hP s hs0 hs1 hS1 hS2
  have hL10 : 0 ≤ ∑' i, a i * ‖(1 - P) (u i)‖ ^ 2 :=
    tsum_nonneg (fun i => by have := ha0 i; positivity)
  have hL20 : 0 ≤ ∑' j, b j * ‖P (v j)‖ ^ 2 :=
    tsum_nonneg (fun j => by have := hb0 j; positivity)
  have hLsum : (∑' i, a i * ‖(1 - P) (u i)‖ ^ 2) + (∑' j, b j * ‖P (v j)‖ ^ 2) =
      (basisOperatorTrace (opMin A B)).re := by
    rw [hTrmin, tsum_congr hL1term, tsum_congr hL2term, ← hL1eq, ← hL2eq, hswapB]
    have hterm : ∀ k, ‖RA (e k)‖ ^ 2 - ‖RA (P (e k))‖ ^ 2 + ‖RB (P (e k))‖ ^ 2 =
        (‖((1 - P) * RA) (e k)‖ ^ 2 + ‖(RB * P) (e k)‖ ^ 2) +
          (‖(P * RA) (e k)‖ ^ 2 - ‖(RA * P) (e k)‖ ^ 2) := by
      intro k
      have := norm_sq_split hP (RA (e k))
      simp only [ContinuousLinearMap.mul_apply]
      linarith
    rw [tsum_congr hterm, Summable.tsum_add (hS1e.add hSBP) (hSPA.sub hSAP),
      Summable.tsum_add hS1e hSBP, Summable.tsum_sub hSPA hSAP, hswapA, sub_self, add_zero]
  have hnsP : ∀ p : ι × κ, 0 ≤ nsP a u v p := by
    rintro ⟨i, j⟩; simp only [nsP, overlap]; have := ha0 i; positivity
  have hnsQ : ∀ p : ι × κ, 0 ≤ nsQ u b v p := by
    rintro ⟨i, j⟩; simp only [nsQ, overlap]; have := hb0 j; positivity
  have hm0 : 0 ≤ min s (1 - s) := le_min hs0.le h1s.le
  refine ⟨?_, ?_⟩
  · apply mul_le_mul_of_nonneg_left _ hm0
    unfold classicalMinErr classicalHM
    have hmin_le : ∀ p : ι × κ, min (nsP a u v p) (nsQ u b v p) ≤
        hmean s (nsP a u v p) (nsQ u b v p) :=
      fun p => min_le_hmean s _ _ hs0 hs1 (hnsP p) (hnsQ p)
    have hmin0 : ∀ p : ι × κ, 0 ≤ min (nsP a u v p) (nsQ u b v p) :=
      fun p => le_min (hnsP p) (hnsQ p)
    exact Summable.tsum_le_tsum hmin_le (Summable.of_nonneg_of_le hmin0 hmin_le hHs) hHs
  · rw [← hLsum]
    calc min s (1 - s) * classicalHM s (nsP a u v) (nsQ u b v)
        ≤ min s (1 - s) * ((∑' i, a i * ‖(1 - P) (u i)‖ ^ 2) / (1 - s) +
            (∑' j, b j * ‖P (v j)‖ ^ 2) / s) := mul_le_mul_of_nonneg_left hHM hm0
      _ = min s (1 - s) / (1 - s) * (∑' i, a i * ‖(1 - P) (u i)‖ ^ 2) +
            min s (1 - s) / s * (∑' j, b j * ‖P (v j)‖ ^ 2) := by ring
      _ ≤ 1 * (∑' i, a i * ‖(1 - P) (u i)‖ ^ 2) + 1 * (∑' j, b j * ‖P (v j)‖ ^ 2) := by
          have c1 : min s (1 - s) / (1 - s) ≤ 1 := by
            rw [div_le_one h1s]; exact min_le_right _ _
          have c2 : min s (1 - s) / s ≤ 1 := by
            rw [div_le_one hs0]; exact min_le_left _ _
          exact add_le_add (mul_le_mul_of_nonneg_right c1 hL10) (mul_le_mul_of_nonneg_right c2 hL20)
      _ = _ := by ring

end NSBoundB1

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (A B : H →L[ℂ] H) (hA : 0 ≤ A) (hAtr : IsModulusTraceClass A)
    (hB : 0 ≤ B) (hBtr : IsModulusTraceClass B)
    {ι κ : Type*} (u : HilbertBasis ι ℂ H) (a : ι → ℝ) (hu : IsEigenbasis A u a)
    (v : HilbertBasis κ ℂ H) (b : κ → ℝ) (hv : IsEigenbasis B v b)
    (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    min s (1 - s) * classicalMinErr (nsP a u v) (nsQ u b v) ≤
        min s (1 - s) * classicalHM s (nsP a u v) (nsQ u b v) ∧
      min s (1 - s) * classicalHM s (nsP a u v) (nsQ u b v) ≤
        (basisOperatorTrace (opMin A B)).re :=
  NSBoundB1.main_B1 A B hA hAtr hB hBtr u a hu v b hv s hs
