-- Prove2me | solution 1 for PairwiseQHT.proposition_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:53:59.77541+00:00
-- url     : https://prove2.me/submissions/1ce5e830-1e36-4592-a772-b09c9575c69f

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02
import Definitions.hex_45.hex_c6.Def_PairwiseQHT_Errors
import Theorems.hex_ba.hex_21.Thm_QAlgorithms_Papers_Independent_Next46_P02_hilbertSchmidt_inner_product
import Theorems.hex_28.hex_58.Thm_QAlgorithms_Papers_Independent_Next46_P02_hilbertSchmidt_norm_ideal

open QAlgorithms.Papers.Independent.Next46.P02
open Filter Topology
open scoped ComplexOrder

open PairwiseQHT

set_option autoImplicit false

namespace PQ5

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Hilbert–Schmidt facts (platform theorems, specialised to `ℂ`) -/

lemma hs_ideal_left (S T : H →L[ℂ] H) (hT : IsHilbertSchmidt T) :
    IsHilbertSchmidt (S * T) ∧ hilbertSchmidtNorm (S * T) ≤ ‖S‖ * hilbertSchmidtNorm T := by
  obtain ⟨-, h2, -, -⟩ := hilbertSchmidt_norm_ideal (F := ℂ) (H := H)
  obtain ⟨h1, -, h3⟩ := h2 S T hT
  exact ⟨h1, le_trans (le_max_left _ _) h3⟩

lemma hs_ideal_right (S T : H →L[ℂ] H) (hT : IsHilbertSchmidt T) :
    IsHilbertSchmidt (T * S) ∧ hilbertSchmidtNorm (T * S) ≤ ‖S‖ * hilbertSchmidtNorm T := by
  obtain ⟨-, h2, -, -⟩ := hilbertSchmidt_norm_ideal (F := ℂ) (H := H)
  obtain ⟨-, h1, h3⟩ := h2 S T hT
  exact ⟨h1, le_trans (le_max_right _ _) h3⟩

lemma hs_adj (T : H →L[ℂ] H) (hT : IsHilbertSchmidt T) :
    hilbertSchmidtNorm T = hilbertSchmidtNorm (ContinuousLinearMap.adjoint T) := by
  obtain ⟨-, -, -, h4⟩ := hilbertSchmidt_norm_ideal (F := ℂ) (H := H)
  exact (h4 T).2 hT

lemma hs_inner (S T : H →L[ℂ] H) (hS : IsHilbertSchmidt S) (hT : IsHilbertSchmidt T) :
    HasSum (fun i => inner ℂ (S (referenceBasis (F := ℂ) (H := H) i))
      (T (referenceBasis (F := ℂ) (H := H) i))) (hilbertSchmidtInner S T) ∧
    ‖hilbertSchmidtInner S T‖ ≤ hilbertSchmidtNorm S * hilbertSchmidtNorm T := by
  obtain ⟨-, h2, -⟩ := hilbertSchmidt_inner_product (F := ℂ) (H := H)
  exact h2 (referenceBasis (F := ℂ) (H := H)) S T hS hT

lemma hsn_nonneg (T : H →L[ℂ] H) : 0 ≤ hilbertSchmidtNorm T := Real.sqrt_nonneg _

/-! ### Square roots and the modulus of a positive operator -/

lemma sqrt_sa (A : H →L[ℂ] H) : ContinuousLinearMap.adjoint (CFC.sqrt A) = CFC.sqrt A := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  exact (CFC.sqrt_nonneg A).isSelfAdjoint

lemma inner_sqrt (A : H →L[ℂ] H) (hA : 0 ≤ A) (x y : H) :
    inner ℂ x (A y) = inner ℂ (CFC.sqrt A x) (CFC.sqrt A y) := by
  conv_lhs => rw [← CFC.sqrt_mul_sqrt_self A hA]
  rw [ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.adjoint_inner_left, sqrt_sa]

lemma modulus_eq (A : H →L[ℂ] H) (hA : 0 ≤ A) : hilbertOperatorModulus A = A := by
  have hsa : ContinuousLinearMap.adjoint A = A := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact hA.isSelfAdjoint
  unfold hilbertOperatorModulus hilbertPositiveSqrt
  rw [hsa]
  by_cases h0 : A.comp A = 0
  · rw [if_pos h0]
    have hx : ∀ x, A x = 0 := by
      intro x
      have h1 : inner ℂ (A x) (A x) = inner ℂ x ((A.comp A) x) := by
        calc inner ℂ (A x) (A x) = inner ℂ (ContinuousLinearMap.adjoint A x) (A x) := by rw [hsa]
          _ = inner ℂ x (A (A x)) := ContinuousLinearMap.adjoint_inner_left _ _ _
          _ = inner ℂ x ((A.comp A) x) := rfl
      rw [h0, ContinuousLinearMap.zero_apply, inner_zero_right] at h1
      exact inner_self_eq_zero.mp h1
    ext x; simp [hx x]
  · rw [if_neg h0]
    have hex : ∃ B : H →L[ℂ] H, B.IsPositive ∧ B.comp B = A.comp A :=
      ⟨A, (ContinuousLinearMap.nonneg_iff_isPositive A).1 hA, rfl⟩
    rw [dif_pos hex]
    obtain ⟨hB1, hB2⟩ := Classical.choose_spec hex
    have e1 : CFC.sqrt (A * A) = Classical.choose hex :=
      CFC.sqrt_unique hB2 ((ContinuousLinearMap.nonneg_iff_isPositive _).2 hB1)
    have e2 : CFC.sqrt (A * A) = A := CFC.sqrt_unique rfl hA
    rw [← e1, e2]

lemma sqrt_hs (A : H →L[ℂ] H) (hA : 0 ≤ A) (htc : IsModulusTraceClass A) :
    IsHilbertSchmidt (CFC.sqrt A) := by
  unfold IsModulusTraceClass at htc
  rw [modulus_eq A hA] at htc
  unfold IsHilbertSchmidt
  convert htc using 1
  ext i
  simp only [basisDiagonal]
  rw [inner_sqrt A hA]
  have := inner_self_eq_norm_sq (𝕜 := ℂ) (CFC.sqrt A (referenceBasis (F := ℂ) (H := H) i))
  exact this.symm

/-! ### The cutoff projections -/

lemma cut_apply (b : HilbertBasis ℕ ℂ H) (m : ℕ) (x : H) :
    cutoffProj b m x = ∑ k ∈ Finset.range (m + 1), inner ℂ (b k) x • b k := by
  simp [cutoffProj, ContinuousLinearMap.sum_apply]

lemma cut_sa (b : HilbertBasis ℕ ℂ H) (m : ℕ) :
    ContinuousLinearMap.adjoint (cutoffProj b m) = cutoffProj b m := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp only [cut_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  apply Finset.sum_congr rfl; intro k _
  rw [inner_conj_symm]
  ring

lemma cut_idem (b : HilbertBasis ℕ ℂ H) (m : ℕ) (x : H) :
    cutoffProj b m (cutoffProj b m x) = cutoffProj b m x := by
  conv_lhs => rw [cut_apply b m (cutoffProj b m x)]
  conv_rhs => rw [cut_apply b m x]
  apply Finset.sum_congr rfl; intro k hk
  congr 1
  rw [cut_apply, inner_sum]
  simp only [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, hk, if_true]

lemma proj_norm_le (Q : H →L[ℂ] H) (hsa : ContinuousLinearMap.adjoint Q = Q)
    (hid : ∀ x, Q (Q x) = Q x) (x : H) : ‖Q x‖ ≤ ‖x‖ := by
  have h1 : inner ℂ (Q x) (Q x) = inner ℂ x (Q x) := by
    calc inner ℂ (Q x) (Q x) = inner ℂ (ContinuousLinearMap.adjoint Q x) (Q x) := by rw [hsa]
      _ = inner ℂ x (Q (Q x)) := ContinuousLinearMap.adjoint_inner_left _ _ _
      _ = inner ℂ x (Q x) := by rw [hid]
  have h2 : ‖Q x‖ ^ 2 ≤ ‖x‖ * ‖Q x‖ := by
    have h3 := norm_inner_le_norm (𝕜 := ℂ) x (Q x)
    rw [← h1, inner_self_eq_norm_sq_to_K, norm_pow] at h3
    simpa using h3
  nlinarith [norm_nonneg (Q x), norm_nonneg x]

lemma cut_norm_le (b : HilbertBasis ℕ ℂ H) (m : ℕ) (x : H) : ‖cutoffProj b m x‖ ≤ ‖x‖ :=
  proj_norm_le _ (cut_sa b m) (cut_idem b m) x

lemma cocut_norm_le (b : HilbertBasis ℕ ℂ H) (m : ℕ) (x : H) :
    ‖(1 - cutoffProj b m) x‖ ≤ ‖x‖ := by
  apply proj_norm_le
  · rw [map_sub, cut_sa, ContinuousLinearMap.adjoint_one]
  · intro y
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, map_sub, cut_idem,
      sub_self, sub_zero]

lemma cut_opnorm (b : HilbertBasis ℕ ℂ H) (m : ℕ) : ‖cutoffProj b m‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by
    rw [one_mul]; exact cut_norm_le b m x)

lemma cut_tendsto (b : HilbertBasis ℕ ℂ H) (x : H) :
    Tendsto (fun m => cutoffProj b m x) atTop (𝓝 x) := by
  have h := (b.hasSum_repr x).tendsto_sum_nat
  have h2 := h.comp (tendsto_add_atTop_nat 1)
  refine h2.congr (fun m => ?_)
  simp only [Function.comp_apply, cut_apply, b.repr_apply_apply]

/-- `‖(1 - Π^m) R‖₂ → 0` for a Hilbert–Schmidt `R`. -/
lemma tail_tendsto (b : HilbertBasis ℕ ℂ H) (R : H →L[ℂ] H) (hR : IsHilbertSchmidt R) :
    Tendsto (fun m => hilbertSchmidtNorm ((1 - cutoffProj b m) * R)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun m => ∑' i : basisIndex ℂ H,
      ‖((1 - cutoffProj b m) * R) (referenceBasis (F := ℂ) (H := H) i)‖ ^ 2) atTop
      (𝓝 (∑' _ : basisIndex ℂ H, (0 : ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence (bound := fun i =>
      ‖R (referenceBasis (F := ℂ) (H := H) i)‖ ^ 2) hR
    · intro i
      have h1 : Tendsto (fun m => (1 - cutoffProj b m) (R (referenceBasis (F := ℂ) (H := H) i)))
          atTop (𝓝 0) := by
        have := (cut_tendsto b (R (referenceBasis (F := ℂ) (H := H) i))).const_sub
          (R (referenceBasis (F := ℂ) (H := H) i))
        simpa using this
      have h2 := (h1.norm).pow 2
      simpa using h2
    · refine Eventually.of_forall (fun m i => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      gcongr
      exact cocut_norm_le b m _
  have h3 := (Real.continuous_sqrt.tendsto _).comp hsum
  simp only [tsum_zero, Real.sqrt_zero] at h3
  exact h3

/-! ### Traces against bounded operators -/

lemma tr_eq_tsum (T : H →L[ℂ] H) :
    tr T = ∑' i : basisIndex ℂ H, inner ℂ (referenceBasis (F := ℂ) (H := H) i)
      (T (referenceBasis (F := ℂ) (H := H) i)) := rfl

lemma tr_AK (A K : H →L[ℂ] H) (hA : 0 ≤ A) (hR : IsHilbertSchmidt (CFC.sqrt A)) :
    tr (A * K) = hilbertSchmidtInner (CFC.sqrt A) (CFC.sqrt A * K) := by
  have hRK : IsHilbertSchmidt (CFC.sqrt A * K) := (hs_ideal_right K _ hR).1
  rw [← (hs_inner _ _ hR hRK).1.tsum_eq, tr_eq_tsum]
  apply tsum_congr; intro i
  rw [ContinuousLinearMap.mul_apply, inner_sqrt A hA, ContinuousLinearMap.mul_apply]

lemma tr_PAPK (A K P : H →L[ℂ] H) (hA : 0 ≤ A) (hR : IsHilbertSchmidt (CFC.sqrt A))
    (hP : ContinuousLinearMap.adjoint P = P) :
    tr (P * A * P * K) = hilbertSchmidtInner (CFC.sqrt A * P) (CFC.sqrt A * P * K) := by
  have hRP : IsHilbertSchmidt (CFC.sqrt A * P) := (hs_ideal_right P _ hR).1
  have hRPK : IsHilbertSchmidt (CFC.sqrt A * P * K) := (hs_ideal_right K _ hRP).1
  rw [← (hs_inner _ _ hRP hRPK).1.tsum_eq, tr_eq_tsum]
  apply tsum_congr; intro i
  set e := referenceBasis (F := ℂ) (H := H) i
  have h1 : inner ℂ e ((P * A * P * K) e) = inner ℂ (P e) (A (P (K e))) := by
    calc inner ℂ e ((P * A * P * K) e) = inner ℂ e (P (A (P (K e)))) := rfl
      _ = inner ℂ (ContinuousLinearMap.adjoint P e) (A (P (K e))) :=
          (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
      _ = inner ℂ (P e) (A (P (K e))) := by rw [hP]
  rw [h1, inner_sqrt A hA]
  rfl

lemma tr_AK_le (A K : H →L[ℂ] H) (hA : 0 ≤ A) (hR : IsHilbertSchmidt (CFC.sqrt A))
    (hK : ‖K‖ ≤ 1) : ‖tr (A * K)‖ ≤ hilbertSchmidtNorm (CFC.sqrt A) ^ 2 := by
  rw [tr_AK A K hA hR]
  have hRK := hs_ideal_right K _ hR
  have hb := (hs_inner _ _ hR hRK.1).2
  have h2 : hilbertSchmidtNorm (CFC.sqrt A * K) ≤ hilbertSchmidtNorm (CFC.sqrt A) := by
    have := hRK.2
    have h0 := hsn_nonneg (CFC.sqrt A)
    nlinarith
  have h0 := hsn_nonneg (CFC.sqrt A)
  calc _ ≤ _ := hb
    _ ≤ hilbertSchmidtNorm (CFC.sqrt A) * hilbertSchmidtNorm (CFC.sqrt A) :=
        mul_le_mul_of_nonneg_left h2 h0
    _ = _ := (sq _).symm

lemma tr_diff (A K P : H →L[ℂ] H) (hA : 0 ≤ A) (hR : IsHilbertSchmidt (CFC.sqrt A))
    (hP : ContinuousLinearMap.adjoint P = P) (hPn : ‖P‖ ≤ 1) (hK : ‖K‖ ≤ 1) :
    ‖tr (P * A * P * K) - tr (A * K)‖ ≤
      2 * hilbertSchmidtNorm (CFC.sqrt A) * hilbertSchmidtNorm ((1 - P) * CFC.sqrt A) := by
  set R := CFC.sqrt A with hRdef
  have hRP : IsHilbertSchmidt (R * P) := (hs_ideal_right P _ hR).1
  have hRQ : IsHilbertSchmidt (R * (1 - P)) := (hs_ideal_right (1 - P) _ hR).1
  have hRPK : IsHilbertSchmidt (R * P * K) := (hs_ideal_right K _ hRP).1
  have hRQK : IsHilbertSchmidt (R * (1 - P) * K) := (hs_ideal_right K _ hRQ).1
  have hRK : IsHilbertSchmidt (R * K) := (hs_ideal_right K _ hR).1
  obtain ⟨s1, b1⟩ := hs_inner R (R * (1 - P) * K) hR hRQK
  obtain ⟨s2, b2⟩ := hs_inner (R * (1 - P)) (R * P * K) hRQ hRPK
  obtain ⟨s3, -⟩ := hs_inner R (R * K) hR hRK
  obtain ⟨s4, -⟩ := hs_inner (R * P) (R * P * K) hRP hRPK
  have key : tr (A * K) - tr (P * A * P * K) =
      hilbertSchmidtInner R (R * (1 - P) * K) + hilbertSchmidtInner (R * (1 - P)) (R * P * K) := by
    rw [tr_AK A K hA hR, tr_PAPK A K P hA hR hP]
    have h := s3.sub s4
    have h' := s1.add s2
    have hf : (fun i => inner ℂ (R (referenceBasis (F := ℂ) (H := H) i))
          ((R * K) (referenceBasis (F := ℂ) (H := H) i)) -
        inner ℂ ((R * P) (referenceBasis (F := ℂ) (H := H) i))
          ((R * P * K) (referenceBasis (F := ℂ) (H := H) i))) =
        (fun i => inner ℂ (R (referenceBasis (F := ℂ) (H := H) i))
          ((R * (1 - P) * K) (referenceBasis (F := ℂ) (H := H) i)) +
        inner ℂ ((R * (1 - P)) (referenceBasis (F := ℂ) (H := H) i))
          ((R * P * K) (referenceBasis (F := ℂ) (H := H) i))) := by
      funext i
      simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.one_apply, map_sub, inner_sub_left, inner_sub_right]
      ring
    rw [hf] at h
    exact h.unique h'
  have hQsa : ContinuousLinearMap.adjoint (1 - P) = 1 - P := by
    rw [map_sub, hP, ContinuousLinearMap.adjoint_one]
  have hadj : ContinuousLinearMap.adjoint (R * (1 - P)) = (1 - P) * R := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp, hQsa, hRdef, sqrt_sa]
    rfl
  have eQ : hilbertSchmidtNorm (R * (1 - P)) = hilbertSchmidtNorm ((1 - P) * R) := by
    rw [hs_adj _ hRQ, hadj]
  have c1 : hilbertSchmidtNorm (R * (1 - P) * K) ≤ hilbertSchmidtNorm ((1 - P) * R) := by
    have := (hs_ideal_right K _ hRQ).2
    have h0 := hsn_nonneg (R * (1 - P))
    rw [← eQ]; nlinarith
  have c2 : hilbertSchmidtNorm (R * P * K) ≤ hilbertSchmidtNorm R := by
    have h3 := (hs_ideal_right K _ hRP).2
    have h4 := (hs_ideal_right P _ hR).2
    have h0 := hsn_nonneg (R * P)
    have h0' := hsn_nonneg R
    have h5 : ‖K‖ * hilbertSchmidtNorm (R * P) ≤ hilbertSchmidtNorm (R * P) := by nlinarith
    have h6 : ‖P‖ * hilbertSchmidtNorm R ≤ hilbertSchmidtNorm R := by nlinarith
    linarith
  have n0 := hsn_nonneg R
  have n1 := hsn_nonneg ((1 - P) * R)
  rw [norm_sub_rev, key]
  calc ‖hilbertSchmidtInner R (R * (1 - P) * K) + hilbertSchmidtInner (R * (1 - P)) (R * P * K)‖
      ≤ ‖hilbertSchmidtInner R (R * (1 - P) * K)‖ +
        ‖hilbertSchmidtInner (R * (1 - P)) (R * P * K)‖ := norm_add_le _ _
    _ ≤ hilbertSchmidtNorm R * hilbertSchmidtNorm ((1 - P) * R) +
        hilbertSchmidtNorm ((1 - P) * R) * hilbertSchmidtNorm R := by
        gcongr
        · exact b1.trans (mul_le_mul_of_nonneg_left c1 n0)
        · rw [← eQ]
          exact b2.trans (mul_le_mul_of_nonneg_left c2 (hsn_nonneg _))
    _ = _ := by ring

/-! ### POVMs, errors and the infimum -/

lemma povm_norm {N : ℕ} (M : Fin N → H →L[ℂ] H) (hM : IsPOVM M) (i : Fin N) :
    ‖1 - M i‖ ≤ 1 := by
  obtain ⟨hM0, hM1⟩ := hM
  have h0 : 0 ≤ 1 - M i := by
    have e : 1 - M i = ∑ j ∈ Finset.univ.erase i, M j := by
      rw [← hM1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      abel
    rw [e]
    exact Finset.sum_nonneg (fun j _ => hM0 j)
  rw [CStarAlgebra.norm_le_one_iff_of_nonneg _ h0]
  exact sub_le_self 1 (hM0 i)

lemma errOf_close (b : HilbertBasis ℕ ℂ H) {N : ℕ} (A : Fin N → H →L[ℂ] H)
    (hA : ∀ i, 0 ≤ A i) (hR : ∀ i, IsHilbertSchmidt (CFC.sqrt (A i))) (m : ℕ)
    (M : Fin N → H →L[ℂ] H) (hM : IsPOVM M) :
    |errOf (fun i => cutoffProj b m * A i * cutoffProj b m) M - errOf A M| ≤
      ∑ i, 2 * hilbertSchmidtNorm (CFC.sqrt (A i)) *
        hilbertSchmidtNorm ((1 - cutoffProj b m) * CFC.sqrt (A i)) := by
  unfold errOf
  rw [← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun i _ => ?_))
  rw [← Complex.sub_re]
  refine le_trans (Complex.abs_re_le_norm _) ?_
  exact tr_diff (A i) (1 - M i) (cutoffProj b m) (hA i) (hR i) (cut_sa b m) (cut_opnorm b m)
    (povm_norm M hM i)

lemma errOf_lower {N : ℕ} (A : Fin N → H →L[ℂ] H) (hA : ∀ i, 0 ≤ A i)
    (hR : ∀ i, IsHilbertSchmidt (CFC.sqrt (A i))) (M : Fin N → H →L[ℂ] H) (hM : IsPOVM M) :
    -(∑ i, hilbertSchmidtNorm (CFC.sqrt (A i)) ^ 2) ≤ errOf A M := by
  unfold errOf
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum; intro i _
  have h1 := tr_AK_le (A i) (1 - M i) (hA i) (hR i) (povm_norm M hM i)
  have h2 := Complex.abs_re_le_norm (tr (A i * (1 - M i)))
  have h3 := neg_abs_le (tr (A i * (1 - M i))).re
  linarith

lemma iInf_close {ι : Type*} (f g : ι → ℝ) (C δ : ℝ) (hδ : 0 ≤ δ) (hf : ∀ i, -C ≤ f i)
    (hfg : ∀ i, |g i - f i| ≤ δ) : |iInf g - iInf f| ≤ δ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Real.iInf_of_isEmpty, hδ]
  · have bf : BddBelow (Set.range f) := ⟨-C, by rintro _ ⟨i, rfl⟩; exact hf i⟩
    have bg : BddBelow (Set.range g) := ⟨-C - δ, by
      rintro _ ⟨i, rfl⟩
      have := hf i; have := (abs_le.mp (hfg i)).1; linarith⟩
    rw [abs_le]
    constructor
    · have : iInf f - δ ≤ iInf g := le_ciInf (fun i => by
        have := ciInf_le bf i; have := (abs_le.mp (hfg i)).1; linarith)
      linarith
    · have : iInf g - δ ≤ iInf f := le_ciInf (fun i => by
        have := ciInf_le bg i; have := (abs_le.mp (hfg i)).2; linarith)
      linarith

theorem prop5 (b : HilbertBasis ℕ ℂ H) {N : ℕ} (A : Fin N → H →L[ℂ] H)
    (hA : ∀ i, 0 ≤ A i) (htc : ∀ i, IsModulusTraceClass (A i)) :
    Tendsto (fun m : ℕ => errOpt (fun i => cutoffProj b m * A i * cutoffProj b m)) atTop
      (𝓝 (errOpt A)) := by
  have hR : ∀ i, IsHilbertSchmidt (CFC.sqrt (A i)) := fun i => sqrt_hs (A i) (hA i) (htc i)
  set δ : ℕ → ℝ := fun m => ∑ i, 2 * hilbertSchmidtNorm (CFC.sqrt (A i)) *
    hilbertSchmidtNorm ((1 - cutoffProj b m) * CFC.sqrt (A i)) with hδdef
  have hδnn : ∀ m, 0 ≤ δ m := fun m => Finset.sum_nonneg (fun i _ =>
    mul_nonneg (mul_nonneg zero_le_two (hsn_nonneg _)) (hsn_nonneg _))
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have h := tendsto_finset_sum (Finset.univ : Finset (Fin N)) (fun i _ =>
      ((tail_tendsto b (CFC.sqrt (A i)) (hR i)).const_mul
        (2 * hilbertSchmidtNorm (CFC.sqrt (A i)))))
    simpa using h
  have hclose : ∀ m, |errOpt (fun i => cutoffProj b m * A i * cutoffProj b m) - errOpt A| ≤
      δ m := by
    intro m
    unfold errOpt
    exact iInf_close (fun M : {M : Fin N → H →L[ℂ] H // IsPOVM M} => errOf A M.1)
      (fun M => errOf (fun i => cutoffProj b m * A i * cutoffProj b m) M.1)
      (∑ i, hilbertSchmidtNorm (CFC.sqrt (A i)) ^ 2) (δ m) (hδnn m)
      (fun M => errOf_lower A hA hR M.1 M.2)
      (fun M => errOf_close b A hA hR m M.1 M.2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun m => norm_nonneg _) (fun m => by rw [Real.norm_eq_abs]; exact hclose m)
    hδ0

end PQ5

/-- Lee–Lami, arXiv:2609.28440v1, Proposition 5 (trace-class extension), p. 5: in a separable
infinite-dimensional Hilbert space with orthonormal basis `(|k⟩)_{k ∈ ℕ}` and cutoff projectors
`Π^m = Σ_{k=0}^m |k⟩⟨k|`, for positive trace-class `A_1, …, A_N`,
`lim_{m→∞} Err★(Π^m A_1 Π^m, …, Π^m A_N Π^m) = Err★(A_1, …, A_N)`. -/
theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ℕ ℂ H) {N : ℕ} (A : Fin N → H →L[ℂ] H)
    (hA : ∀ i, 0 ≤ A i) (htc : ∀ i, IsModulusTraceClass (A i)) :
    Tendsto (fun m : ℕ => errOpt (fun i => cutoffProj b m * A i * cutoffProj b m)) atTop
      (𝓝 (errOpt A)) :=
  PQ5.prop5 b A hA htc
