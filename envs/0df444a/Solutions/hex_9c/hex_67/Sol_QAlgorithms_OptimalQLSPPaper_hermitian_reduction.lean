-- Prove2me | solution 1 for QAlgorithms.OptimalQLSPPaper.hermitian_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-11T21:24:35.787816+00:00
-- url     : https://prove2.me/submissions/a378885a-ae37-499b-b5a1-61b6d7cc93e0

import Mathlib
import Definitions.hex_c4.hex_ad.Def_QAlgorithms_OptimalQLSPPaper_QueryInterfaces

set_option autoImplicit false

noncomputable section

open scoped Matrix ComplexConjugate ENNReal ComplexOrder MatrixOrder

namespace HermitianReductionProof

open QAlgorithms QAlgorithms.OptimalQLSPPaper
open scoped Matrix.Norms.L2Operator

/-! ## Section 1: Trace-Norm Helpers and CPTP Contraction under `traceLeft` -/

private lemma unitary_mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    U * Uᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU

private lemma unitary_conjTranspose_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Uᴴ * U = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU

private lemma unitary_conjTranspose_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  exact unitary_conjTranspose_mul hU

private lemma submatrix_mem_unitary {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {M : Matrix κ κ ℂ}
    (hM : M ∈ Matrix.unitaryGroup κ ℂ) :
    M.submatrix e e ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hM ⊢
  rw [Matrix.star_eq_conjTranspose, show (M.submatrix e e)ᴴ = Mᴴ.submatrix e e from rfl,
    Matrix.submatrix_mul_equiv M Mᴴ e e e, ← Matrix.star_eq_conjTranspose, hM,
    Matrix.submatrix_one_equiv]

private lemma controlled_mem_unitary {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : Matrix κ κ ℂ} (hU : U ∈ Matrix.unitaryGroup κ ℂ) :
    controlled U ∈ Matrix.unitaryGroup (Bool × κ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  rcases p with ⟨a, x⟩
  rcases q with ⟨b, y⟩
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · cases a
      · simp [controlled, Matrix.star_apply, Matrix.one_apply]
      · have hU' : (U * star U) x y = (1 : Matrix κ κ ℂ) x y := by rw [hU]
        simpa [controlled, Matrix.star_apply, Matrix.mul_apply, Matrix.one_apply] using hU'
    · intro c _ hca
      refine Finset.sum_eq_zero fun z _ => ?_
      simp [controlled, Matrix.star_apply, hca.symm]
    · intro ha
      exact False.elim (ha (Finset.mem_univ _))
  · simp only [Prod.mk.injEq, hab, false_and, if_false]
    refine Finset.sum_eq_zero fun c _ => ?_
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hca : a = c
    · subst hca
      have hbc : b ≠ a := Ne.symm hab
      simp [controlled, Matrix.star_apply, hbc]
    · simp [controlled, hca]

private lemma kronecker_mem_unitary {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {U : Matrix ι ι ℂ} {V : Matrix κ κ ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hV : V ∈ Matrix.unitaryGroup κ ℂ) :
    Matrix.kronecker U V ∈ Matrix.unitaryGroup (ι × κ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU hV ⊢
  have hstar : star (Matrix.kronecker U V) = Matrix.kronecker (star U) (star V) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp [Matrix.star_apply]
  have hmul : Matrix.kronecker U V * Matrix.kronecker (star U) (star V) =
      Matrix.kronecker (U * star U) (V * star V) :=
    (Matrix.mul_kronecker_mul U (star U) V (star V)).symm
  rw [hstar, hmul, hU, hV]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [Matrix.one_apply, ha, hb]

private lemma kronecker_mul_one {α γ : Type*} [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] (X Y : Matrix α α ℂ) :
    Matrix.kronecker (X * Y) (1 : Matrix γ γ ℂ) =
      Matrix.kronecker X (1 : Matrix γ γ ℂ) * Matrix.kronecker Y (1 : Matrix γ γ ℂ) := by
  simpa [Matrix.one_mul] using
    Matrix.mul_kronecker_mul X Y (1 : Matrix γ γ ℂ) (1 : Matrix γ γ ℂ)

private lemma trace_conj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (D : Matrix ι ι ℂ) :
    (U * D * Uᴴ).trace = D.trace := by
  rw [Matrix.trace_mul_cycle, unitary_conjTranspose_mul hU, one_mul]

private lemma hermitian_spectral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    X = (hX.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) *
      (hX.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  conv_lhs => rw [hX.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  rfl

private lemma conj_diag_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (s : ι → ℂ)
    (hs : ∀ i, s i * star (s i) = 1) :
    U * Matrix.diagonal s * Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
  have hs_diag : Matrix.diagonal s * (Matrix.diagonal s)ᴴ = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    simp only [Pi.star_apply, hs i]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc (U * Matrix.diagonal s * Uᴴ) * (U * ((Matrix.diagonal s)ᴴ * Uᴴ))
      = U * (Matrix.diagonal s * (Uᴴ * U) * (Matrix.diagonal s)ᴴ) * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal s * (Matrix.diagonal s)ᴴ) * Uᴴ := by
          rw [unitary_conjTranspose_mul hU, Matrix.mul_one]
    _ = U * Uᴴ := by rw [hs_diag, Matrix.mul_one]
    _ = 1 := unitary_mul_conjTranspose hU

private lemma conj_diag_mul_conj_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (d₁ d₂ : ι → ℂ) :
    (U * Matrix.diagonal d₁ * Uᴴ) * (U * Matrix.diagonal d₂ * Uᴴ) =
      U * Matrix.diagonal (fun i => d₁ i * d₂ i) * Uᴴ := by
  calc (U * Matrix.diagonal d₁ * Uᴴ) * (U * Matrix.diagonal d₂ * Uᴴ)
      = U * (Matrix.diagonal d₁ * (Uᴴ * U) * Matrix.diagonal d₂) * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * Uᴴ := by
          rw [unitary_conjTranspose_mul hU, Matrix.mul_one]
    _ = U * Matrix.diagonal (fun i => d₁ i * d₂ i) * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]

private lemma cfc_sqrt_conjTranspose_mul_self_of_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    cfc Real.sqrt (Xᴴ * X) = CFC.abs X := by
  have h1 : Xᴴ * X = cfc (fun r : ℝ => r * r) X := by
    have hmul : X * X = cfc (fun r : ℝ => r * r) X := by
      have hid : cfc (fun r : ℝ => r) X = X := cfc_id ℝ X
      calc X * X = cfc (fun r : ℝ => r) X * cfc (fun r : ℝ => r) X := by rw [hid]
        _ = cfc (fun r : ℝ => r * r) X := (cfc_mul (fun r : ℝ => r) (fun r : ℝ => r) X).symm
    rw [hX.eq, hmul]
  have h2 : cfc Real.sqrt (cfc (fun r : ℝ => r * r) X) = cfc (fun r : ℝ => Real.sqrt (r * r)) X :=
    (cfc_comp Real.sqrt (fun r : ℝ => r * r) X).symm
  have h3 : cfc (fun r : ℝ => Real.sqrt (r * r)) X = cfc (fun r : ℝ => ‖r‖) X := by
    refine cfc_congr fun r _ => ?_
    rw [Real.sqrt_mul_self_eq_abs, Real.norm_eq_abs]
  rw [h1, h2, h3, ← CFC.abs_eq_cfc_norm X (Matrix.isHermitian_iff_isSelfAdjoint.mp hX)]

private lemma traceNorm_eq_sum_abs_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    traceNorm X = ∑ i : ι, |hX.eigenvalues i| := by
  have h1 : cfc Real.sqrt (Xᴴ * X) = CFC.abs X :=
    cfc_sqrt_conjTranspose_mul_self_of_hermitian hX
  have h2 : CFC.abs X = cfc (fun r : ℝ => ‖r‖) X :=
    CFC.abs_eq_cfc_norm X (Matrix.isHermitian_iff_isSelfAdjoint.mp hX)
  have h3 : cfc (fun r : ℝ => ‖r‖) X = hX.cfc (fun r : ℝ => ‖r‖) :=
    Matrix.IsHermitian.cfc_eq hX _
  have h4 : (hX.cfc (fun r : ℝ => ‖r‖)).trace = ∑ i : ι, ((|hX.eigenvalues i| : ℝ) : ℂ) := by
    unfold Matrix.IsHermitian.cfc
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    rw [trace_conj_unitary hX.eigenvectorUnitary.prop, Matrix.trace_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, Real.norm_eq_abs]
    rfl
  unfold traceNorm
  rw [h1, h2, h3, h4, Complex.re_sum]
  simp only [Complex.ofReal_re]

private lemma unitary_entry_norm_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) (i j : ι) :
    ‖W i j‖ ≤ 1 := by
  have h1 : (Wᴴ * W) j j = 1 := by
    rw [unitary_conjTranspose_mul hW, Matrix.one_apply_eq]
  have h2 : ∑ k : ι, ‖W k j‖ ^ 2 = 1 := by
    have h1' : (∑ k : ι, star (W k j) * W k j).re = (1 : ℂ).re := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrArg Complex.re h1
    simp only [Complex.one_re] at h1'
    rw [← h1', Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmul : star (W k j) * W k j = ((‖W k j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hmul, Complex.ofReal_re]
  have hsq : ‖W i j‖ ^ 2 ≤ 1 := by
    calc ‖W i j‖ ^ 2 ≤ ∑ k : ι, ‖W k j‖ ^ 2 :=
          Finset.single_le_sum (f := fun k => ‖W k j‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
      _ = 1 := h2
  nlinarith [norm_nonneg (W i j)]

private lemma norm_trace_unitary_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian)
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) :
    ‖Matrix.trace (W * X)‖ ≤ traceNorm X := by
  let U : Matrix ι ι ℂ := hX.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := hX.eigenvectorUnitary.prop
  let W' : Matrix ι ι ℂ := Uᴴ * W * U
  have hW' : W' ∈ Matrix.unitaryGroup ι ℂ :=
    mul_mem (mul_mem (unitary_conjTranspose_mem hU) hW) hU
  have htr : Matrix.trace (W * X) = ∑ i : ι, W' i i * (hX.eigenvalues i : ℂ) := by
    calc Matrix.trace (W * X)
        = Matrix.trace (W * (U * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * Uᴴ)) := by
            conv_lhs => rw [hermitian_spectral hX]
      _ = Matrix.trace ((W * U) * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * Uᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Uᴴ * (W * U) * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ))) := by
            rw [Matrix.trace_mul_cycle]
      _ = Matrix.trace (W' * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ))) := by
            simp only [W', Matrix.mul_assoc]
      _ = ∑ i : ι, W' i i * (hX.eigenvalues i : ℂ) := by
            simp [Matrix.trace, Matrix.mul_diagonal]
  rw [htr, traceNorm_eq_sum_abs_eigenvalues hX]
  calc ‖∑ i : ι, W' i i * (hX.eigenvalues i : ℂ)‖
      ≤ ∑ i : ι, ‖W' i i * (hX.eigenvalues i : ℂ)‖ := norm_sum_le _ _
    _ = ∑ i : ι, ‖W' i i‖ * |hX.eigenvalues i| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ i : ι, 1 * |hX.eigenvalues i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_right (unitary_entry_norm_le_one hW' i i) (abs_nonneg _)
    _ = ∑ i : ι, |hX.eigenvalues i| := by simp

private lemma re_trace_unitary_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian)
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) :
    (Matrix.trace (W * X)).re ≤ traceNorm X :=
  (Complex.re_le_norm _).trans (norm_trace_unitary_mul_le hX hW)

private lemma traceNorm_eq_trace_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    ∃ S ∈ Matrix.unitaryGroup ι ℂ, traceNorm X = (Matrix.trace (S * X)).re := by
  let s : ι → ℂ := fun i => if 0 ≤ hX.eigenvalues i then 1 else -1
  let U : Matrix ι ι ℂ := hX.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := hX.eigenvectorUnitary.prop
  have hS : U * Matrix.diagonal s * Uᴴ ∈ Matrix.unitaryGroup ι ℂ :=
    conj_diag_unitary U hU s fun i => by dsimp [s]; split_ifs <;> simp
  refine ⟨U * Matrix.diagonal s * Uᴴ, hS, ?_⟩
  have hdiag : (fun i => s i * (hX.eigenvalues i : ℂ)) =
      (fun i => ((|hX.eigenvalues i| : ℝ) : ℂ)) := by
    ext i
    dsimp [s]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]; push_cast; ring
  have hSX : (U * Matrix.diagonal s * Uᴴ) * X =
      U * Matrix.diagonal (fun i => ((|hX.eigenvalues i| : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rhs; rw [hermitian_spectral hX]
    rw [conj_diag_mul_conj_diag U hU s (fun i => (hX.eigenvalues i : ℂ)), hdiag]
  rw [hSX, trace_conj_unitary hU, Matrix.trace_diagonal,
    traceNorm_eq_sum_abs_eigenvalues hX, Complex.re_sum]
  simp only [Complex.ofReal_re]

private lemma traceNorm_neg {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    traceNorm (-A) = traceNorm A := by
  simp [traceNorm]

private lemma traceNorm_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    traceNorm A = A.trace.re := by
  have h1 : cfc Real.sqrt (Aᴴ * A) = CFC.abs A :=
    cfc_sqrt_conjTranspose_mul_self_of_hermitian hA.isHermitian
  unfold traceNorm
  rw [h1, CFC.abs_of_nonneg A hA.nonneg]

private lemma traceNorm_add_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    traceNorm (X + Y) ≤ traceNorm X + traceNorm Y := by
  obtain ⟨S, hS, hnorm⟩ := traceNorm_eq_trace_unitary (hX.add hY)
  rw [hnorm, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  exact add_le_add (re_trace_unitary_mul_le hX hS) (re_trace_unitary_mul_le hY hS)

private lemma posSemidef_list_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {l : List (Matrix ι ι ℂ)} (hl : ∀ M ∈ l, M.PosSemidef) :
    l.sum.PosSemidef := by
  induction l with
  | nil => simpa using Matrix.PosSemidef.zero
  | cons M ms ih =>
      simp only [List.sum_cons]
      exact (hl M (by simp)).add (ih fun N hN => hl N (by simp [hN]))

private lemma list_map_kraus_sub {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (ks : List (Matrix κ ι ℂ)) (A B : Matrix ι ι ℂ) :
    (ks.map fun K => K * (A - B) * Kᴴ).sum =
      (ks.map fun K => K * A * Kᴴ).sum - (ks.map fun K => K * B * Kᴴ).sum := by
  induction ks with
  | nil => simp
  | cons K ks ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [Matrix.mul_sub, Matrix.sub_mul]
      abel

private lemma trace_list_map_kraus {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (ks : List (Matrix κ ι ℂ)) (A : Matrix ι ι ℂ) :
    (ks.map fun K => K * A * Kᴴ).sum.trace =
      ((ks.map fun K => Kᴴ * K).sum * A).trace := by
  induction ks with
  | nil => simp
  | cons K ks ih =>
      simp only [List.map_cons, List.sum_cons, Matrix.trace_add, Matrix.add_mul, ih]
      congr 1
      rw [Matrix.trace_mul_cycle]

private lemma cptp_traceNorm_le_rect {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (ks : List (Matrix κ ι ℂ)) (hks : (ks.map fun K => Kᴴ * K).sum = 1)
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    traceNorm ((ks.map fun K => K * X * Kᴴ).sum) ≤ traceNorm X := by
  have hXsa : IsSelfAdjoint X := Matrix.isHermitian_iff_isSelfAdjoint.mp hX
  let Xp : Matrix ι ι ℂ := X⁺
  let Xm : Matrix ι ι ℂ := X⁻
  have hXp : Xp.PosSemidef := Matrix.LE.le.posSemidef (CFC.posPart_nonneg X)
  have hXm : Xm.PosSemidef := Matrix.LE.le.posSemidef (CFC.negPart_nonneg X)
  have hsub : Xp - Xm = X := CFC.posPart_sub_negPart X hXsa
  have hadd : Xp + Xm = CFC.abs X := CFC.posPart_add_negPart X hXsa
  let Yp : Matrix κ κ ℂ := (ks.map fun K => K * Xp * Kᴴ).sum
  let Ym : Matrix κ κ ℂ := (ks.map fun K => K * Xm * Kᴴ).sum
  have hYp : Yp.PosSemidef := posSemidef_list_sum fun M hM => by
    rcases List.mem_map.mp hM with ⟨K, _, rfl⟩
    exact hXp.mul_mul_conjTranspose_same K
  have hYm : Ym.PosSemidef := posSemidef_list_sum fun M hM => by
    rcases List.mem_map.mp hM with ⟨K, _, rfl⟩
    exact hXm.mul_mul_conjTranspose_same K
  have hsum : (ks.map fun K => K * X * Kᴴ).sum = Yp + (-Ym) := by
    rw [← hsub, list_map_kraus_sub, sub_eq_add_neg]
  have htr_p : Yp.trace = Xp.trace := by
    dsimp [Yp]
    rw [trace_list_map_kraus, hks, one_mul]
  have htr_m : Ym.trace = Xm.trace := by
    dsimp [Ym]
    rw [trace_list_map_kraus, hks, one_mul]
  have hX_norm : traceNorm X = Xp.trace.re + Xm.trace.re := by
    have h1 : cfc Real.sqrt (Xᴴ * X) = CFC.abs X :=
      cfc_sqrt_conjTranspose_mul_self_of_hermitian hX
    unfold traceNorm
    rw [h1, ← hadd, Matrix.trace_add, Complex.add_re]
  rw [hsum]
  calc traceNorm (Yp + -Ym)
      ≤ traceNorm Yp + traceNorm (-Ym) := traceNorm_add_le hYp.isHermitian hYm.isHermitian.neg
    _ = traceNorm Yp + traceNorm Ym := by rw [traceNorm_neg]
    _ = Yp.trace.re + Ym.trace.re := by
          rw [traceNorm_of_posSemidef hYp, traceNorm_of_posSemidef hYm]
    _ = Xp.trace.re + Xm.trace.re := by rw [htr_p, htr_m]
    _ = traceNorm X := hX_norm.symm

/-! ## Section 2: Dilation `Ã = [[0, A], [Aᴴ, 0]]` and `b̃ = (bvec, 0)` -/

private def e2N (N : ℕ) : Fin (2 * N) ≃ Bool × Fin N where
  toFun x := if h : x.val < N then (false, ⟨x.val, h⟩) else (true, ⟨x.val - N, by omega⟩)
  invFun p := match p with
    | (false, i) => ⟨i.val, by omega⟩
    | (true, i) => ⟨N + i.val, by omega⟩
  left_inv x := by
    dsimp
    by_cases h : x.val < N
    · rw [dif_pos h]
    · rw [dif_neg h]; exact Fin.ext (by dsimp; omega)
  right_inv p := by
    rcases p with ⟨b, i⟩
    cases b <;> dsimp
    · rw [dif_pos i.isLt]
    · rw [dif_neg (by omega)]; exact Prod.ext rfl (Fin.ext (by dsimp; omega))

private def traceLeftKraus {N : ℕ} (e : Fin (2 * N) ≃ Bool × Fin N) :
    List (Matrix (Fin N) (Fin (2 * N)) ℂ) :=
  [Matrix.of fun i x => if x = e.symm (false, i) then 1 else 0,
   Matrix.of fun i x => if x = e.symm (true, i) then 1 else 0]

private lemma traceLeftKraus_complete {N : ℕ} (e : Fin (2 * N) ≃ Bool × Fin N) :
    ((traceLeftKraus e).map fun K => Kᴴ * K).sum = 1 := by
  ext x y
  simp only [traceLeftKraus, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  have hsum : ∀ b : Bool,
      (∑ i : Fin N, star (if x = e.symm (b, i) then (1 : ℂ) else 0) *
          (if y = e.symm (b, i) then (1 : ℂ) else 0)) =
        if x = y ∧ (e x).1 = b then 1 else 0 := by
    intro b
    by_cases hxb : (e x).1 = b
    · have hx : x = e.symm (b, (e x).2) := by
        rw [← hxb, Prod.mk.eta, Equiv.symm_apply_apply]
      rw [Finset.sum_eq_single (e x).2]
      · simp only [← hx, if_true, star_one, one_mul]
        by_cases hxy : x = y
        · subst hxy; simp [hxb]
        · simp [hxy, eq_comm]
      · intro i _ hne
        have hxi : x ≠ e.symm (b, i) := by
          intro h
          apply hne
          have h' := congrArg e h
          rw [Equiv.apply_symm_apply] at h'
          exact (congrArg Prod.snd h').symm
        simp [hxi]
      · intro hi
        exact False.elim (hi (Finset.mem_univ _))
    · simp only [hxb, and_false, if_false]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hxi : x ≠ e.symm (b, i) := by
        intro h
        apply hxb
        have h' := congrArg (fun u => (e u).1) h
        simpa using h'
      simp [hxi]
  rw [hsum false, hsum true]
  cases (e x).1 <;> by_cases hxy : x = y <;> simp [hxy]

private lemma traceLeftKraus_apply {N : ℕ} (e : Fin (2 * N) ≃ Bool × Fin N)
    (M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ) :
    ((traceLeftKraus e).map fun K => K * M * Kᴴ).sum = traceLeft (M.submatrix e.symm e.symm) := by
  ext i j
  simp only [traceLeftKraus, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, traceLeft,
    Matrix.submatrix_apply, Fintype.sum_bool]
  have hterm : ∀ b : Bool,
      (∑ x : Fin (2 * N), (∑ y : Fin (2 * N),
          (if y = e.symm (b, i) then (1 : ℂ) else 0) * M y x) *
          star (if x = e.symm (b, j) then (1 : ℂ) else 0)) =
        M (e.symm (b, i)) (e.symm (b, j)) := by
    intro b
    rw [Finset.sum_eq_single (e.symm (b, j))]
    · rw [Finset.sum_eq_single (e.symm (b, i))]
      · simp
      · intro y _ hy
        simp [hy]
      · intro hi
        exact False.elim (hi (Finset.mem_univ _))
    · intro x _ hx
      simp [hx]
    · intro hj
      exact False.elim (hj (Finset.mem_univ _))
  rw [hterm false, hterm true, add_comm]

private lemma traceLeft_submatrix_posSemidef {N : ℕ} (e : Fin (2 * N) ≃ Bool × Fin N)
    {M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ} (hM : M.PosSemidef) :
    (traceLeft (M.submatrix e.symm e.symm)).PosSemidef := by
  rw [← traceLeftKraus_apply e M]
  refine posSemidef_list_sum fun X hX => ?_
  rcases List.mem_map.mp hX with ⟨K, _, rfl⟩
  exact hM.mul_mul_conjTranspose_same K

private lemma traceLeft_submatrix_trace {N : ℕ} (e : Fin (2 * N) ≃ Bool × Fin N)
    (M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ) :
    (traceLeft (M.submatrix e.symm e.symm)).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, traceLeft, Matrix.of_apply, Matrix.submatrix_apply]
  rw [Finset.sum_comm]
  rw [← Fintype.sum_prod_type (f := fun p : Bool × Fin N => M (e.symm p) (e.symm p))]
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

private lemma traceLeft_submatrix_traceDistance_le {N : ℕ} (e : Fin (2 * N) ≃ Bool × Fin N)
    {ρ σ : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    traceDistance (traceLeft (ρ.submatrix e.symm e.symm)) (traceLeft (σ.submatrix e.symm e.symm)) ≤
      traceDistance ρ σ := by
  unfold traceDistance
  have hsub : traceLeft (ρ.submatrix e.symm e.symm) - traceLeft (σ.submatrix e.symm e.symm) =
      ((traceLeftKraus e).map fun K => K * (ρ - σ) * Kᴴ).sum := by
    rw [← traceLeftKraus_apply e ρ, ← traceLeftKraus_apply e σ, list_map_kraus_sub]
  rw [hsub]
  exact mul_le_mul_of_nonneg_left
    (cptp_traceNorm_le_rect (traceLeftKraus e) (traceLeftKraus_complete e) (hρ.sub hσ))
    (by norm_num)

private def dilatedBlock2 {N : ℕ} (M₁ M₂ : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Bool × Fin N) (Bool × Fin N) ℂ :=
  Matrix.of fun p q => match p.1, q.1 with
    | false, true => M₁ p.2 q.2
    | true, false => M₂ p.2 q.2
    | _, _ => 0

private def dilatedMat {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
  (dilatedBlock2 A Aᴴ).submatrix (e2N N) (e2N N)

private lemma dilatedMat_isHermitian {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    (dilatedMat A).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, dilatedMat, Matrix.submatrix_apply, dilatedBlock2,
    Matrix.of_apply]
  cases (e2N N x).1 <;> cases (e2N N y).1 <;> simp

private lemma dilatedBlock2_mul {N : ℕ} (M₁ M₂ L₁ L₂ : Matrix (Fin N) (Fin N) ℂ) :
    dilatedBlock2 M₁ M₂ * dilatedBlock2 L₁ L₂ =
      Matrix.of fun p q => match p.1, q.1 with
        | false, false => (M₁ * L₂) p.2 q.2
        | true, true => (M₂ * L₁) p.2 q.2
        | _, _ => 0 := by
  ext p q
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  rcases p with ⟨a, i⟩
  rcases q with ⟨b, j⟩
  cases a <;> cases b <;> simp [dilatedBlock2, Matrix.mul_apply]

private lemma dilatedMat_isUnit_and_inv {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : IsUnit A) :
    IsUnit (dilatedMat A) ∧ (dilatedMat A)⁻¹ = (dilatedBlock2 (A⁻¹)ᴴ A⁻¹).submatrix (e2N N) (e2N N) := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hAdag1 : Aᴴ * (A⁻¹)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hAinvA, Matrix.conjTranspose_one]
  have hAdag2 : (A⁻¹)ᴴ * Aᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hAAinv, Matrix.conjTranspose_one]
  let B := (dilatedBlock2 (A⁻¹)ᴴ A⁻¹).submatrix (e2N N) (e2N N)
  have hmulR : dilatedMat A * B = 1 := by
    dsimp [dilatedMat, B]
    rw [Matrix.submatrix_mul_equiv (dilatedBlock2 A Aᴴ) (dilatedBlock2 (A⁻¹)ᴴ A⁻¹)
      (e2N N) (e2N N) (e2N N), dilatedBlock2_mul, hAAinv, hAdag1]
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; cases (e2N N x).1 <;> simp
    · have hne : e2N N x ≠ e2N N y := fun h => hxy ((e2N N).injective h)
      cases h1 : (e2N N x).1 <;> cases h2 : (e2N N y).1
      · have hij : (e2N N x).2 ≠ (e2N N y).2 := fun h => hne (Prod.ext (h1.trans h2.symm) h)
        simp [hxy, h1, h2, hij]
      · simp [hxy, h1, h2]
      · simp [hxy, h1, h2]
      · have hij : (e2N N x).2 ≠ (e2N N y).2 := fun h => hne (Prod.ext (h1.trans h2.symm) h)
        simp [hxy, h1, h2, hij]
  have hmulL : B * dilatedMat A = 1 := by
    dsimp [dilatedMat, B]
    rw [Matrix.submatrix_mul_equiv (dilatedBlock2 (A⁻¹)ᴴ A⁻¹) (dilatedBlock2 A Aᴴ)
      (e2N N) (e2N N) (e2N N), dilatedBlock2_mul, hAdag2, hAinvA]
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; cases (e2N N x).1 <;> simp
    · have hne : e2N N x ≠ e2N N y := fun h => hxy ((e2N N).injective h)
      cases h1 : (e2N N x).1 <;> cases h2 : (e2N N y).1
      · have hij : (e2N N x).2 ≠ (e2N N y).2 := fun h => hne (Prod.ext (h1.trans h2.symm) h)
        simp [hxy, h1, h2, hij]
      · simp [hxy, h1, h2]
      · simp [hxy, h1, h2]
      · have hij : (e2N N x).2 ≠ (e2N N y).2 := fun h => hne (Prod.ext (h1.trans h2.symm) h)
        simp [hxy, h1, h2, hij]
  have hu : IsUnit (dilatedMat A) := ⟨⟨dilatedMat A, B, hmulR, hmulL⟩, rfl⟩
  refine ⟨hu, Matrix.inv_eq_right_inv hmulR⟩

private lemma dilatedMat_isSparse {N d : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hsp : IsSparse A d) :
    IsSparse (dilatedMat A) d := by
  constructor
  · intro r
    rcases hp : e2N N r with ⟨a, i⟩
    let f : Fin N → Fin (2 * N) := fun j => (e2N N).symm (!a, j)
    cases a
    · have hsub : (Finset.univ.filter fun c => dilatedMat A r c ≠ 0) ⊆
          (Finset.univ.filter fun j => A i j ≠ 0).image f := by
        intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, dilatedMat,
          Matrix.submatrix_apply, hp, dilatedBlock2, Matrix.of_apply] at hc
        rcases hcq : e2N N c with ⟨b, j⟩
        rw [hcq] at hc
        cases b
        · simp at hc
        · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨j, hc, ?_⟩
          simp [f, ← hcq]
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hsp.1 i))
    · have hsub : (Finset.univ.filter fun c => dilatedMat A r c ≠ 0) ⊆
          (Finset.univ.filter fun j => A j i ≠ 0).image f := by
        intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, dilatedMat,
          Matrix.submatrix_apply, hp, dilatedBlock2, Matrix.of_apply] at hc
        rcases hcq : e2N N c with ⟨b, j⟩
        rw [hcq] at hc
        cases b
        · simp only [Matrix.conjTranspose_apply, star_ne_zero] at hc
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨j, hc, ?_⟩
          simp [f, ← hcq]
        · simp at hc
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hsp.2 i))
  · intro c
    rcases hcq : e2N N c with ⟨b, j⟩
    let f : Fin N → Fin (2 * N) := fun i => (e2N N).symm (!b, i)
    cases b
    · have hsub : (Finset.univ.filter fun r => dilatedMat A r c ≠ 0) ⊆
          (Finset.univ.filter fun i => A j i ≠ 0).image f := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, dilatedMat,
          Matrix.submatrix_apply, hcq, dilatedBlock2, Matrix.of_apply] at hr
        rcases hp : e2N N r with ⟨a, i⟩
        rw [hp] at hr
        cases a
        · simp at hr
        · simp only [Matrix.conjTranspose_apply, star_ne_zero] at hr
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨i, hr, ?_⟩
          simp [f, ← hp]
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hsp.1 j))
    · have hsub : (Finset.univ.filter fun r => dilatedMat A r c ≠ 0) ⊆
          (Finset.univ.filter fun i => A i j ≠ 0).image f := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, dilatedMat,
          Matrix.submatrix_apply, hcq, dilatedBlock2, Matrix.of_apply] at hr
        rcases hp : e2N N r with ⟨a, i⟩
        rw [hp] at hr
        cases a
        · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨i, hr, ?_⟩
          simp [f, ← hp]
        · simp at hr
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hsp.2 j))

private lemma specNorm_dilatedBlock2_submatrix_le {N : ℕ}
    (M₁ M₂ : Matrix (Fin N) (Fin N) ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h1 : specNorm M₁ ≤ C) (h2 : specNorm M₂ ≤ C) :
    specNorm ((dilatedBlock2 M₁ M₂).submatrix (e2N N) (e2N N)) ≤ C := by
  change ‖(dilatedBlock2 M₁ M₂).submatrix (e2N N) (e2N N)‖ ≤ C
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  set xF : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 fun i => x ((e2N N).symm (false, i))
  set xT : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 fun i => x ((e2N N).symm (true, i))
  have hx_sq : ‖x‖ ^ 2 = ‖xF‖ ^ 2 + ‖xT‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq]
    rw [← Fintype.sum_equiv (e2N N).symm
        (fun p : Bool × Fin N => ‖x ((e2N N).symm p)‖ ^ 2)
        (fun q : Fin (2 * N) => ‖x q‖ ^ 2) (fun _ => rfl),
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  set y : EuclideanSpace ℂ (Fin (2 * N)) :=
    (EuclideanSpace.equiv (Fin (2 * N)) ℂ).symm
      ((dilatedBlock2 M₁ M₂).submatrix (e2N N) (e2N N) *ᵥ x.ofLp)
  have hyF : ∀ i : Fin N, y ((e2N N).symm (false, i)) =
      ((EuclideanSpace.equiv (Fin N) ℂ).symm (M₁ *ᵥ xT.ofLp)) i := by
    intro i
    change ((dilatedBlock2 M₁ M₂).submatrix (e2N N) (e2N N) *ᵥ x.ofLp) ((e2N N).symm (false, i)) =
      (M₁ *ᵥ xT.ofLp) i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.apply_symm_apply]
    rw [← Fintype.sum_equiv (e2N N).symm
        (fun p : Bool × Fin N =>
          dilatedBlock2 M₁ M₂ (false, i) (e2N N ((e2N N).symm p)) * x.ofLp ((e2N N).symm p))
        (fun q : Fin (2 * N) => dilatedBlock2 M₁ M₂ (false, i) (e2N N q) * x.ofLp q)
        (fun _ => rfl),
      Fintype.sum_prod_type, Fintype.sum_bool]
    have hzero : (∑ j : Fin N, dilatedBlock2 M₁ M₂ (false, i) (e2N N ((e2N N).symm (false, j))) *
        x.ofLp ((e2N N).symm (false, j))) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [dilatedBlock2]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [dilatedBlock2, xT]
  have hyT : ∀ i : Fin N, y ((e2N N).symm (true, i)) =
      ((EuclideanSpace.equiv (Fin N) ℂ).symm (M₂ *ᵥ xF.ofLp)) i := by
    intro i
    change ((dilatedBlock2 M₁ M₂).submatrix (e2N N) (e2N N) *ᵥ x.ofLp) ((e2N N).symm (true, i)) =
      (M₂ *ᵥ xF.ofLp) i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.apply_symm_apply]
    rw [← Fintype.sum_equiv (e2N N).symm
        (fun p : Bool × Fin N =>
          dilatedBlock2 M₁ M₂ (true, i) (e2N N ((e2N N).symm p)) * x.ofLp ((e2N N).symm p))
        (fun q : Fin (2 * N) => dilatedBlock2 M₁ M₂ (true, i) (e2N N q) * x.ofLp q)
        (fun _ => rfl),
      Fintype.sum_prod_type, Fintype.sum_bool]
    have hzero : (∑ j : Fin N, dilatedBlock2 M₁ M₂ (true, i) (e2N N ((e2N N).symm (true, j))) *
        x.ofLp ((e2N N).symm (true, j))) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [dilatedBlock2]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [dilatedBlock2, xF]
  have hy_sq : ‖y‖ ^ 2 =
      ‖(EuclideanSpace.equiv (Fin N) ℂ).symm (M₁ *ᵥ xT.ofLp)‖ ^ 2 +
      ‖(EuclideanSpace.equiv (Fin N) ℂ).symm (M₂ *ᵥ xF.ofLp)‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq]
    rw [← Fintype.sum_equiv (e2N N).symm
        (fun p : Bool × Fin N => ‖y ((e2N N).symm p)‖ ^ 2)
        (fun q : Fin (2 * N) => ‖y q‖ ^ 2) (fun _ => rfl),
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_; rw [hyF]
    · refine Finset.sum_congr rfl fun i _ => ?_; rw [hyT]
  have hb1 : ‖(EuclideanSpace.equiv (Fin N) ℂ).symm (M₁ *ᵥ xT.ofLp)‖ ≤ C * ‖xT‖ :=
    (M₁.l2_opNorm_mulVec xT).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  have hb2 : ‖(EuclideanSpace.equiv (Fin N) ℂ).symm (M₂ *ᵥ xF.ofLp)‖ ≤ C * ‖xF‖ :=
    (M₂.l2_opNorm_mulVec xF).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  have hsq1 : ‖(EuclideanSpace.equiv (Fin N) ℂ).symm (M₁ *ᵥ xT.ofLp)‖ ^ 2 ≤ C ^ 2 * ‖xT‖ ^ 2 := by
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin N) ℂ).symm (M₁ *ᵥ xT.ofLp))]
  have hsq2 : ‖(EuclideanSpace.equiv (Fin N) ℂ).symm (M₂ *ᵥ xF.ofLp)‖ ^ 2 ≤ C ^ 2 * ‖xF‖ ^ 2 := by
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin N) ℂ).symm (M₂ *ᵥ xF.ofLp))]
  have hysq_le : ‖y‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    nlinarith [hy_sq, hx_sq]
  change ‖y‖ ≤ C * ‖x‖
  nlinarith [norm_nonneg y, mul_nonneg hC (norm_nonneg x)]

private lemma dilatedMat_specNorm_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : specNorm A ≤ 1) : specNorm (dilatedMat A) ≤ 1 := by
  refine specNorm_dilatedBlock2_submatrix_le A Aᴴ zero_le_one hA ?_
  simpa [specNorm, Matrix.l2_opNorm_conjTranspose] using hA

private lemma dilatedMat_inv_specNorm_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : IsUnit A) {kappa : ℝ} (hk : 1 ≤ kappa) (hinv : specNorm A⁻¹ ≤ kappa) :
    specNorm (dilatedMat A)⁻¹ ≤ kappa := by
  rw [(dilatedMat_isUnit_and_inv hA).2]
  refine specNorm_dilatedBlock2_submatrix_le (A⁻¹)ᴴ A⁻¹ (by linarith) ?_ hinv
  simpa [specNorm, Matrix.l2_opNorm_conjTranspose] using hinv

private def dilatedVec {N : ℕ} (bvec : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin (2 * N)) :=
  WithLp.toLp 2 fun x => if (e2N N x).1 = false then bvec (e2N N x).2 else 0

private lemma dilatedVec_norm {N : ℕ} (bvec : EuclideanSpace ℂ (Fin N)) :
    ‖dilatedVec bvec‖ = ‖bvec‖ := by
  have hsq : ‖dilatedVec bvec‖ ^ 2 = ‖bvec‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq]
    rw [← Fintype.sum_equiv (e2N N).symm
        (fun p : Bool × Fin N => ‖dilatedVec bvec ((e2N N).symm p)‖ ^ 2)
        (fun q : Fin (2 * N) => ‖dilatedVec bvec q‖ ^ 2) (fun _ => rfl),
      Fintype.sum_prod_type, Fintype.sum_bool]
    simp [dilatedVec]
  nlinarith [norm_nonneg (dilatedVec bvec), norm_nonneg bvec]

private lemma dilatedVec_ne_zero {N : ℕ} {bvec : EuclideanSpace ℂ (Fin N)} (hb : bvec ≠ 0) :
    dilatedVec bvec ≠ 0 := by
  intro h
  apply hb
  rw [← norm_eq_zero, ← dilatedVec_norm, h, norm_zero]

private lemma dilated_linearSystemSolution {N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) ℂ) (hA : IsUnit A)
    (bvec : EuclideanSpace ℂ (Fin N)) (hb : bvec ≠ 0) :
    let hN' : 0 < 2 * N := by omega
    let hA_dil : IsUnit (dilatedMat A) := (dilatedMat_isUnit_and_inv hA).1
    let hb_dil : dilatedVec bvec ≠ 0 := dilatedVec_ne_zero hb
    ∀ x : Fin (2 * N),
      linearSystemSolution hN' (dilatedMat A) hA_dil (dilatedVec bvec) hb_dil x =
        if (e2N N x).1 = true then linearSystemSolution hN A hA bvec hb (e2N N x).2 else 0 := by
  intro hN' hA_dil hb_dil x
  have hinv : act (dilatedMat A)⁻¹ (dilatedVec bvec) =
      WithLp.toLp 2 fun y : Fin (2 * N) =>
        if (e2N N y).1 = true then act A⁻¹ bvec (e2N N y).2 else 0 := by
    ext y
    change ((dilatedMat A)⁻¹ *ᵥ (dilatedVec bvec).ofLp) y = _
    rw [(dilatedMat_isUnit_and_inv hA).2]
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    rw [← Fintype.sum_equiv (e2N N).symm
        (fun p : Bool × Fin N =>
          dilatedBlock2 A⁻¹ᴴ A⁻¹ (e2N N y) (e2N N ((e2N N).symm p)) *
            (dilatedVec bvec).ofLp ((e2N N).symm p))
        (fun q : Fin (2 * N) =>
          dilatedBlock2 A⁻¹ᴴ A⁻¹ (e2N N y) (e2N N q) * (dilatedVec bvec).ofLp q)
        (fun _ => rfl),
      Fintype.sum_prod_type, Fintype.sum_bool]
    cases hy : (e2N N y).1
    · simp only [hy, Bool.false_eq_true, if_false, Equiv.apply_symm_apply, dilatedBlock2,
        Matrix.of_apply, dilatedVec, Bool.true_eq_false, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
    · simp only [hy, if_true, Equiv.apply_symm_apply, dilatedBlock2, Matrix.of_apply, dilatedVec,
        Bool.true_eq_false, if_false, mul_zero, Finset.sum_const_zero, zero_add]
      rfl
  have hnorm : ‖act (dilatedMat A)⁻¹ (dilatedVec bvec)‖ = ‖act A⁻¹ bvec‖ := by
    have hsq : ‖act (dilatedMat A)⁻¹ (dilatedVec bvec)‖ ^ 2 = ‖act A⁻¹ bvec‖ ^ 2 := by
      rw [hinv, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [← Fintype.sum_equiv (e2N N).symm
          (fun p : Bool × Fin N =>
            ‖(if p.1 = true then act A⁻¹ bvec p.2 else 0)‖ ^ 2)
          (fun y : Fin (2 * N) =>
            ‖(if (e2N N y).1 = true then act A⁻¹ bvec (e2N N y).2 else 0)‖ ^ 2)
          (fun p => by simp),
        Fintype.sum_prod_type, Fintype.sum_bool]
      simp
    nlinarith [norm_nonneg (act (dilatedMat A)⁻¹ (dilatedVec bvec)), norm_nonneg (act A⁻¹ bvec)]
  simp only [linearSystemSolution, normalizedVec, PiLp.smul_apply, smul_eq_mul]
  rw [hnorm, hinv]
  cases hx : (e2N N x).1 <;> simp [hx]

private lemma traceLeft_pureDensity_dilated_solution {N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) ℂ) (hA : IsUnit A)
    (bvec : EuclideanSpace ℂ (Fin N)) (hb : bvec ≠ 0) :
    let hN' : 0 < 2 * N := by omega
    let hA_dil : IsUnit (dilatedMat A) := (dilatedMat_isUnit_and_inv hA).1
    let hb_dil : dilatedVec bvec ≠ 0 := dilatedVec_ne_zero hb
    traceLeft ((pureDensity (linearSystemSolution hN' (dilatedMat A) hA_dil (dilatedVec bvec) hb_dil)).submatrix
        (e2N N).symm (e2N N).symm) =
      pureDensity (linearSystemSolution hN A hA bvec hb) := by
  intro hN' hA_dil hb_dil
  ext i j
  simp only [traceLeft, Matrix.of_apply, Matrix.submatrix_apply, pureDensity, Fintype.sum_bool,
    dilated_linearSystemSolution hN A hA bvec hb, Equiv.apply_symm_apply]
  simp

/-! ## Section 3: Bit Bijections and Oracle Construction `simO` -/

private lemma clog_two_mul (N : ℕ) (hN : 0 < N) : Nat.clog 2 (2 * N) = Nat.clog 2 N + 1 := by
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by norm_num)]
    have h := Nat.le_pow_clog (by norm_num : 1 < 2) N
    rw [pow_succ']
    omega
  · change Nat.clog 2 N < Nat.clog 2 (2 * N)
    rw [Nat.lt_clog_iff_pow_lt (by norm_num)]
    by_cases h1 : N = 1
    · subst h1; norm_num
    · have hlt : 1 ≤ Nat.clog 2 N := by
        by_contra h0
        have h0' : Nat.clog 2 N = 0 := by omega
        have hle := Nat.le_pow_clog (by norm_num : 1 < 2) N
        rw [h0', pow_zero] at hle
        omega
      have hprev : Nat.clog 2 N - 1 < Nat.clog 2 N := by omega
      have hp := (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp hprev
      have hpow : 2 ^ Nat.clog 2 N = 2 * 2 ^ (Nat.clog 2 N - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hlt]
      omega

private def qCast {a b : ℕ} (h : a = b) : Qubits a ≃ Qubits b :=
  Equiv.piCongrLeft' (fun _ => Bool) (finCongr h)

private lemma bitsToNat_qCast {a b : ℕ} (h : a = b) (z : Qubits a) :
    bitsToNat (qCast h z) = bitsToNat z := by
  subst h
  rfl

private lemma bitsToNat_natToBits {m k : ℕ} (hk : k < 2 ^ m) :
    bitsToNat (natToBits m k) = k := by
  rw [← bitsEquivFin_apply, natToBits, Equiv.apply_symm_apply]
  exact Nat.mod_eq_of_lt hk

private lemma bitsEquivFin_qCast_natToBits {a b k : ℕ} (h : a = b) (hk : k < 2 ^ b) :
    bitsEquivFin b (qCast h (natToBits a k)) = ⟨k, hk⟩ := by
  apply Fin.ext
  rw [bitsEquivFin_apply, bitsToNat_qCast, bitsToNat_natToBits (h ▸ hk)]

private def perm2NToFun (N n : ℕ) (hN_le : N ≤ 2 ^ n) (x : Fin (2 ^ (n + 1))) : Bool × Fin (2 ^ n) :=
  have hx : x.val < 2 * 2 ^ n := by simpa [pow_succ'] using x.isLt
  if h1 : x.val < N then (false, ⟨x.val, by omega⟩)
  else if h2 : x.val < 2 * N then (true, ⟨x.val - N, by omega⟩)
  else if h3 : x.val - 2 * N < 2 ^ n - N then (false, ⟨N + (x.val - 2 * N), by omega⟩)
  else (true, ⟨N + ((x.val - 2 * N) - (2 ^ n - N)), by omega⟩)

private def perm2NInvFun (N n : ℕ) (hN_le : N ≤ 2 ^ n) (p : Bool × Fin (2 ^ n)) : Fin (2 ^ (n + 1)) :=
  have hpow : 2 * 2 ^ n = 2 ^ (n + 1) := (pow_succ' 2 n).symm
  have hp : p.2.val < 2 ^ n := p.2.isLt
  if h : p.2.val < N then
    if p.1 then ⟨N + p.2.val, by omega⟩ else ⟨p.2.val, by omega⟩
  else
    if p.1 then ⟨2 * N + (2 ^ n - N) + (p.2.val - N), by omega⟩ else ⟨2 * N + (p.2.val - N), by omega⟩

private def perm2N (N n : ℕ) (hN_le : N ≤ 2 ^ n) : Fin (2 ^ (n + 1)) ≃ Bool × Fin (2 ^ n) where
  toFun := perm2NToFun N n hN_le
  invFun := perm2NInvFun N n hN_le
  left_inv x := by
    rcases x with ⟨xv, hxv⟩
    have hx : xv < 2 * 2 ^ n := by simpa [pow_succ'] using hxv
    dsimp [perm2NToFun, perm2NInvFun]
    by_cases h1 : xv < N
    · rw [dif_pos h1]; simp [h1]
    · rw [dif_neg h1]
      by_cases h2 : xv < 2 * N
      · rw [dif_pos h2]; simp [show xv - N < N by omega]; omega
      · rw [dif_neg h2]
        by_cases h3 : xv - 2 * N < 2 ^ n - N
        · rw [dif_pos h3]; simp [show ¬ N + (xv - 2 * N) < N by omega]; omega
        · rw [dif_neg h3]; simp [show ¬ N + (xv - 2 * N - (2 ^ n - N)) < N by omega]; omega
  right_inv p := by
    rcases p with ⟨b, ⟨yv, hyv⟩⟩
    dsimp [perm2NToFun, perm2NInvFun]
    by_cases h1 : yv < N
    · rw [dif_pos h1]
      cases b <;> dsimp
      · rw [dif_pos h1]
      · rw [dif_neg (by omega), dif_pos (by omega)]
        exact Prod.ext rfl (Fin.ext (by dsimp; omega))
    · rw [dif_neg h1]
      cases b <;> dsimp
      · rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
        exact Prod.ext rfl (Fin.ext (by dsimp; omega))
      · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
        exact Prod.ext rfl (Fin.ext (by dsimp; omega))

private def piHalf {N : ℕ} (hN : 0 < N) :
    Qubits (Nat.clog 2 (2 * N)) ≃ Bool × Qubits (Nat.clog 2 N) :=
  (qCast (clog_two_mul N hN)).trans
    ((bitsEquivFin (Nat.clog 2 N + 1)).trans
      ((perm2N N (Nat.clog 2 N) (Nat.le_pow_clog (by norm_num) N)).trans
        (Equiv.prodCongr (Equiv.refl Bool) (bitsEquivFin (Nat.clog 2 N)).symm)))

private lemma piHalf_natToBits {N : ℕ} (hN : 0 < N) (j : Fin (2 * N)) :
    piHalf hN (natToBits (Nat.clog 2 (2 * N)) j.val) =
      ((e2N N j).1, natToBits (Nat.clog 2 N) (e2N N j).2.val) := by
  have hN_pow : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by norm_num) N
  have hj_lt : j.val < 2 ^ (Nat.clog 2 N + 1) := by
    rw [pow_succ']
    omega
  simp only [piHalf, Equiv.trans_apply, Equiv.prodCongr_apply,
    bitsEquivFin_qCast_natToBits (clog_two_mul N hN) hj_lt]
  dsimp [perm2N, perm2NToFun, e2N]
  by_cases h : j.val < N
  · rw [dif_pos h, dif_pos h]
    simp [natToBits, Nat.mod_eq_of_lt (lt_of_lt_of_le h hN_pow)]
  · rw [dif_neg h, dif_pos j.isLt, dif_neg h]
    have hjN : j.val - N < 2 ^ Nat.clog 2 N := by omega
    simp [natToBits, Nat.mod_eq_of_lt hjN]

private def swapPairsEquiv (α₁ β₁ α₂ β₂ : Type*) :
    (α₁ × β₁) × (α₂ × β₂) ≃ (α₁ × α₂) × (β₁ × β₂) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private def e0Equiv {N : ℕ} (hN : 0 < N) :
    Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N)) ≃
      (Bool × Bool) × Qubits (Nat.clog 2 N + Nat.clog 2 N) :=
  (qubitsAppendEquiv (Nat.clog 2 (2 * N)) (Nat.clog 2 (2 * N))).trans
    ((Equiv.prodCongr (piHalf hN) (piHalf hN)).trans
      ((swapPairsEquiv Bool _ Bool _).trans
        (Equiv.prodCongr (Equiv.refl (Bool × Bool))
          (qubitsAppendEquiv (Nat.clog 2 N) (Nat.clog 2 N)).symm)))

private lemma e0Equiv_append_natToBits {N : ℕ} (hN : 0 < N) (r c : Fin (2 * N)) :
    e0Equiv hN (Fin.append (natToBits (Nat.clog 2 (2 * N)) r.val)
        (natToBits (Nat.clog 2 (2 * N)) c.val)) =
      (((e2N N r).1, (e2N N c).1),
        Fin.append (natToBits (Nat.clog 2 N) (e2N N r).2.val)
          (natToBits (Nat.clog 2 N) (e2N N c).2.val)) := by
  simp only [e0Equiv, Equiv.trans_apply, Equiv.prodCongr_apply, swapPairsEquiv]
  have h1 : qubitsAppendEquiv (Nat.clog 2 (2 * N)) (Nat.clog 2 (2 * N))
      (Fin.append (natToBits (Nat.clog 2 (2 * N)) r.val)
        (natToBits (Nat.clog 2 (2 * N)) c.val)) =
      (natToBits (Nat.clog 2 (2 * N)) r.val, natToBits (Nat.clog 2 (2 * N)) c.val) :=
    (qubitsAppendEquiv (Nat.clog 2 (2 * N)) (Nat.clog 2 (2 * N))).apply_symm_apply
      (natToBits (Nat.clog 2 (2 * N)) r.val, natToBits (Nat.clog 2 (2 * N)) c.val)
  rw [h1, Prod.map_apply]
  dsimp [swapPairsEquiv]
  rw [piHalf_natToBits hN r, piHalf_natToBits hN c]
  rfl

private def headTailBitEquiv (m : ℕ) : Qubits (m + 1) ≃ Bool × Qubits m where
  toFun z := (z 0, Fin.tail z)
  invFun p := Fin.cons p.1 p.2
  left_inv z := Fin.cons_self_tail z
  right_inv p := by rcases p with ⟨b, z⟩; ext <;> simp

private def e1Equiv {N : ℕ} (hN : 0 < N) (b : ℕ) :
    Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N) + (b + 1)) ≃
      (Bool × Bool × Bool) × Qubits (Nat.clog 2 N + Nat.clog 2 N + b) :=
  (qubitsAppendEquiv (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N)) (b + 1)).trans
    ((Equiv.prodCongr (e0Equiv hN) (headTailBitEquiv b)).trans
      ((swapPairsEquiv (Bool × Bool) _ Bool _).trans
        (Equiv.prodCongr
          ⟨fun p => (p.1.1, p.1.2, p.2), fun q => ((q.1, q.2.1), q.2.2),
            fun _ => rfl, fun _ => rfl⟩
          (qubitsAppendEquiv (Nat.clog 2 N + Nat.clog 2 N) b).symm)))

private lemma e1Equiv_append {N : ℕ} (hN : 0 < N) (b : ℕ) (r c : Fin (2 * N))
    (z₀ : Bool) (z : Qubits b) :
    e1Equiv hN b (Fin.append (Fin.append (natToBits (Nat.clog 2 (2 * N)) r.val)
        (natToBits (Nat.clog 2 (2 * N)) c.val)) (Fin.cons z₀ z)) =
      (((e2N N r).1, (e2N N c).1, z₀),
        Fin.append (Fin.append (natToBits (Nat.clog 2 N) (e2N N r).2.val)
          (natToBits (Nat.clog 2 N) (e2N N c).2.val)) z) := by
  simp only [e1Equiv, Equiv.trans_apply, Equiv.prodCongr_apply]
  have h1 : qubitsAppendEquiv (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N)) (b + 1)
      (Fin.append (Fin.append (natToBits (Nat.clog 2 (2 * N)) r.val)
        (natToBits (Nat.clog 2 (2 * N)) c.val)) (Fin.cons z₀ z)) =
      (Fin.append (natToBits (Nat.clog 2 (2 * N)) r.val)
        (natToBits (Nat.clog 2 (2 * N)) c.val), Fin.cons z₀ z) :=
    (qubitsAppendEquiv (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N)) (b + 1)).apply_symm_apply
      (Fin.append (natToBits (Nat.clog 2 (2 * N)) r.val) (natToBits (Nat.clog 2 (2 * N)) c.val),
        Fin.cons z₀ z)
  rw [h1]
  dsimp [swapPairsEquiv, headTailBitEquiv]
  rw [e0Equiv_append_natToBits hN r c, Fin.cons_zero, Fin.tail_cons]
  rfl

private def e4Equiv {N : ℕ} (hN : 0 < N) (w : ℕ) :
    Qubits (Nat.clog 2 (2 * N) + w) ≃ Bool × Qubits (Nat.clog 2 N + w) :=
  (qCast (by rw [clog_two_mul N hN]; omega :
      Nat.clog 2 (2 * N) + w = 1 + (Nat.clog 2 N + w))).trans
    ((qubitsAppendEquiv 1 (Nat.clog 2 N + w)).trans
      (Equiv.prodCongr (Equiv.funUnique (Fin 1) Bool) (Equiv.refl (Qubits (Nat.clog 2 N + w)))))

private lemma e4Equiv_zero {N : ℕ} (hN : 0 < N) (w : ℕ) :
    e4Equiv hN w (fun _ => false) = (false, fun _ => false) := by
  ext <;> rfl

private lemma e4Equiv_fst {N : ℕ} (hN : 0 < N) (w : ℕ) (z : Qubits (Nat.clog 2 (2 * N) + w)) :
    (e4Equiv hN w z).1 = z ⟨0, by have := clog_two_mul N hN; omega⟩ := rfl

private lemma e4Equiv_snd_lo {N : ℕ} (hN : 0 < N) (w : ℕ) (z : Qubits (Nat.clog 2 (2 * N) + w))
    (i : Fin (Nat.clog 2 N)) :
    (qubitsAppendEquiv (Nat.clog 2 N) w (e4Equiv hN w z).2).1 i =
      z ⟨1 + i.val, by have := clog_two_mul N hN; omega⟩ := rfl

private lemma e4Equiv_snd_hi {N : ℕ} (hN : 0 < N) (w : ℕ) (z : Qubits (Nat.clog 2 (2 * N) + w))
    (j : Fin w) :
    (qubitsAppendEquiv (Nat.clog 2 N) w (e4Equiv hN w z).2).2 j =
      (qubitsAppendEquiv (Nat.clog 2 (2 * N)) w z).2 j := by
  have := clog_two_mul N hN
  simp only [e4Equiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, id_eq, qCast, Equiv.piCongrLeft'_apply, qubitsAppendEquiv,
    Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  congr 1
  ext
  simp [finCongr]
  omega

private lemma bitsToNat_split_head {N : ℕ} (hN : 0 < N) (x : Qubits (Nat.clog 2 (2 * N))) :
    bitsToNat x =
      (if x ⟨0, by have := clog_two_mul N hN; omega⟩ then 2 ^ Nat.clog 2 N else 0) +
        bitsToNat (fun i : Fin (Nat.clog 2 N) =>
          x ⟨1 + i.val, by have := clog_two_mul N hN; omega⟩) := by
  have hn' := clog_two_mul N hN
  unfold bitsToNat
  rw [← Fintype.sum_equiv (finCongr hn').symm
      (fun k : Fin (Nat.clog 2 N + 1) =>
        if x (Fin.cast hn'.symm k) then 2 ^ (Nat.clog 2 (2 * N) - 1 - k.val) else 0)
      (fun i : Fin (Nat.clog 2 (2 * N)) =>
        if x i then 2 ^ (Nat.clog 2 (2 * N) - 1 - i.val) else 0)
      (fun k => by simp)]
  rw [Fin.sum_univ_succ]
  congr 1
  · have hpow : Nat.clog 2 (2 * N) - 1 - (0 : Fin (Nat.clog 2 N + 1)).val = Nat.clog 2 N := by
      dsimp; omega
    have hidx : Fin.cast hn'.symm 0 = (⟨0, by omega⟩ : Fin (Nat.clog 2 (2 * N))) :=
      Fin.ext rfl
    rw [hpow, hidx]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hpow : Nat.clog 2 (2 * N) - 1 - (i.succ : ℕ) = Nat.clog 2 N - 1 - i.val := by
      simp only [Fin.val_succ]; omega
    have hidx : Fin.cast hn'.symm i.succ =
        (⟨1 + i.val, by omega⟩ : Fin (Nat.clog 2 (2 * N))) := by
      apply Fin.ext; simp [Fin.val_succ]; omega
    rw [hpow, hidx]

private def condOp {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (cond : α → Bool) (U : Matrix ι ι ℂ) : Matrix (α × ι) (α × ι) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then (if cond p.1 then U p.2 q.2 else (1 : Matrix ι ι ℂ) p.2 q.2) else 0

private lemma condOp_mem_unitary {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] (cond : α → Bool) {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    condOp cond U ∈ Matrix.unitaryGroup (α × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  rcases p with ⟨a, x⟩
  rcases q with ⟨b, y⟩
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · by_cases hc : cond a
      · have hU' : (U * star U) x y = (1 : Matrix ι ι ℂ) x y := by rw [hU]
        simpa [condOp, Matrix.star_apply, Matrix.mul_apply, Matrix.one_apply, hc] using hU'
      · simp [condOp, Matrix.star_apply, Matrix.one_apply, hc]
    · intro c _ hca
      refine Finset.sum_eq_zero fun z _ => ?_
      simp [condOp, Matrix.star_apply, hca.symm]
    · intro ha
      exact False.elim (ha (Finset.mem_univ _))
  · simp only [Prod.mk.injEq, hab, false_and, if_false]
    refine Finset.sum_eq_zero fun c _ => ?_
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hca : a = c
    · subst hca
      have hbc : b ≠ a := Ne.symm hab
      simp [condOp, Matrix.star_apply, hbc]
    · simp [condOp, hca]

private lemma condOp_star {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (cond : α → Bool) (U : Matrix ι ι ℂ) :
    star (condOp cond U) = condOp cond (star U) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  by_cases hab : a = b
  · subst hab
    by_cases hc : cond a
    · simp [condOp, Matrix.star_apply, hc]
    · by_cases hxy : x = y
      · subst hxy; simp [condOp, Matrix.star_apply, hc]
      · simp [condOp, Matrix.star_apply, hc, Matrix.one_apply, hxy, Ne.symm hxy]
  · simp [condOp, Matrix.star_apply, hab, Ne.symm hab]

private lemma controlled_condOp {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (cond : α → Bool) (U : Matrix ι ι ℂ) :
    controlled (condOp cond U) =
      (condOp (fun p : Bool × α => p.1 && cond p.2) U).submatrix
        (Equiv.prodAssoc Bool α ι).symm (Equiv.prodAssoc Bool α ι).symm := by
  ext ⟨c₁, a₁, x₁⟩ ⟨c₂, a₂, x₂⟩
  by_cases hc : c₁ = c₂ <;> by_cases ha : a₁ = a₂
  · subst hc; subst ha
    cases c₁ <;> by_cases hca : cond a₁ <;>
      simp [controlled, condOp, Matrix.one_apply, hca]
  · subst hc; cases c₁ <;> simp [controlled, condOp, Matrix.one_apply, ha]
  · simp [controlled, condOp, hc]
  · simp [controlled, condOp, hc]

private lemma condOp_act_ket {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] (cond : α → Bool) (U : Matrix ι ι ℂ) (a : α) (x : ι) :
    act (condOp cond U) (ket (a, x)) =
      if cond a then WithLp.toLp 2 (fun p : α × ι => if p.1 = a then act U (ket x) p.2 else 0)
      else ket (a, x) := by
  ext ⟨b, y⟩
  simp only [act, Matrix.mulVec, dotProduct, ket, PiLp.ofLp_single]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · by_cases hc : cond a <;> by_cases hba : b = a
    · subst hba
      simp only [hc, ↓reduceIte, PiLp.single_apply, Prod.mk.injEq, true_and, condOp,
        Matrix.of_apply]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single x]
        · simp
        · intro z _ hz; simp [hz]
        · intro hx; exact False.elim (hx (Finset.mem_univ _))
      · intro z _ hz; simp [hz]
      · intro hx; exact False.elim (hx (Finset.mem_univ _))
    · simp only [hc, ↓reduceIte, hba, condOp, Matrix.of_apply, if_false, zero_mul,
        Finset.sum_const_zero]
    · subst hba
      simp only [hc, Bool.false_eq_true, ↓reduceIte, PiLp.single_apply, Prod.mk.injEq, true_and,
        condOp, Matrix.of_apply]
      rw [Finset.sum_eq_single x]
      · by_cases hy : y = x <;> simp [Matrix.one_apply, hy]
      · intro z _ hz; simp [hz]
      · intro hx; exact False.elim (hx (Finset.mem_univ _))
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, PiLp.single_apply, Prod.mk.injEq, hba,
        false_and, condOp, Matrix.of_apply, if_false, zero_mul, Finset.sum_const_zero]
  · intro c _ hca
    refine Finset.sum_eq_zero fun z _ => ?_
    simp [PiLp.single_apply, hca]
  · intro ha
    exact False.elim (ha (Finset.mem_univ _))

private def permMat {α : Type*} [DecidableEq α] (f : α → α) : Matrix α α ℂ :=
  Matrix.of fun y x => if y = f x then 1 else 0

private lemma permMat_mem_unitary {α : Type*} [Fintype α] [DecidableEq α]
    (e : Equiv.Perm α) : permMat e ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y₁ y₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (e.symm y₁)]
  · by_cases h : y₁ = y₂
    · subst h; simp [permMat, Matrix.star_apply]
    · simp [permMat, Matrix.star_apply, h, Ne.symm h]
  · intro x _ hx
    have hne : y₁ ≠ e x := fun h => hx (by rw [h, e.symm_apply_apply])
    simp [permMat, hne]
  · intro hx
    exact False.elim (hx (Finset.mem_univ _))

private lemma permMat_act_ket {α : Type*} [Fintype α] [DecidableEq α] (f : α → α) (x : α) :
    act (permMat f) (ket x) = ket (f x) := by
  ext y
  simp only [act, Matrix.mulVec, dotProduct, ket, PiLp.ofLp_single, PiLp.single_apply,
    permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro z _ hz
    simp [hz]
  · intro hx
    exact False.elim (hx (Finset.mem_univ _))

private def swapTagEquiv : Equiv.Perm (Bool × Bool) where
  toFun p := (p.1, if p.1 then p.2 else !p.2)
  invFun p := (p.1, if p.1 then p.2 else !p.2)
  left_inv p := by rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl

private def flipZ0Equiv : Equiv.Perm (Bool × Bool × Bool) where
  toFun p := (p.1, p.2.1, xor p.2.2 (xor p.1 p.2.1))
  invFun p := (p.1, p.2.1, xor p.2.2 (xor p.1 p.2.1))
  left_inv p := by rcases p with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> rfl
  right_inv p := by rcases p with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> rfl

private def simO0 {N : ℕ} (hN : 0 < N)
    (O0 O2 : Matrix (Qubits (Nat.clog 2 N + Nat.clog 2 N))
      (Qubits (Nat.clog 2 N + Nat.clog 2 N)) ℂ) :
    Matrix (Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N)))
      (Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N))) ℂ :=
  ((Matrix.kronecker (permMat swapTagEquiv) (1 : Matrix (Qubits (Nat.clog 2 N + Nat.clog 2 N)) _ ℂ)) *
    condOp (fun p : Bool × Bool => p.1 && !p.2) O2 *
    condOp (fun p : Bool × Bool => !p.1 && !p.2) O0).submatrix (e0Equiv hN) (e0Equiv hN)

private def simO1 {N b : ℕ} (hN : 0 < N)
    (O1 O3 : Matrix (Qubits (Nat.clog 2 N + Nat.clog 2 N + b))
      (Qubits (Nat.clog 2 N + Nat.clog 2 N + b)) ℂ) :
    Matrix (Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N) + (b + 1)))
      (Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N) + (b + 1))) ℂ :=
  ((Matrix.kronecker (permMat flipZ0Equiv) (1 : Matrix (Qubits (Nat.clog 2 N + Nat.clog 2 N + b)) _ ℂ)) *
    condOp (fun p : Bool × Bool × Bool => p.1 && !p.2.1) O3 *
    condOp (fun p : Bool × Bool × Bool => !p.1 && p.2.1) O1).submatrix (e1Equiv hN b) (e1Equiv hN b)

private def simO4 {N w : ℕ} (hN : 0 < N)
    (O4 : Matrix (Qubits (Nat.clog 2 N + w)) (Qubits (Nat.clog 2 N + w)) ℂ) :
    Matrix (Qubits (Nat.clog 2 (2 * N) + w)) (Qubits (Nat.clog 2 (2 * N) + w)) ℂ :=
  (Matrix.kronecker (1 : Matrix Bool Bool ℂ) O4).submatrix (e4Equiv hN w) (e4Equiv hN w)

private def simO {N b w : ℕ} (hN : 0 < N)
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ) :
    (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters (2 * N) (b + 1) w k)
      (OptimalQLSP.OracleRegisters (2 * N) (b + 1) w k) ℂ
  | 0 => simO0 hN (O 0) (O 2)
  | 1 => simO1 hN (O 1) (O 3)
  | 2 => simO0 hN (O 0) (O 2)
  | 3 => simO1 hN (O 1) (O 3)
  | 4 => simO4 hN (O 4)

private lemma act_submatrix {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (M : Matrix κ κ ℂ) (ψ : EuclideanSpace ℂ ι) (y : ι) :
    act (M.submatrix e e) ψ y =
      act M (WithLp.toLp 2 fun k => ψ (e.symm k)) (e y) := by
  simp only [act, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp

private lemma act_submatrix_ket {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (M : Matrix κ κ ℂ) (x₁ x₂ : ι)
    (h : act M (ket (e x₁)) = ket (e x₂)) :
    act (M.submatrix e e) (ket x₁) = ket x₂ := by
  ext y
  rw [act_submatrix]
  have hket : (WithLp.toLp 2 fun k : κ => (ket x₁ : EuclideanSpace ℂ ι) (e.symm k)) =
      ket (e x₁) := by
    ext k
    simp only [ket, PiLp.single_apply]
    by_cases hk : e.symm k = x₁
    · have hk' : k = e x₁ := by rw [← hk, Equiv.apply_symm_apply]
      simp [hk, hk']
    · have hk' : k ≠ e x₁ := fun h => hk (by rw [h, Equiv.symm_apply_apply])
      simp [hk, hk']
  rw [hket, h]
  simp only [ket, PiLp.single_apply]
  by_cases hy : y = x₂
  · subst hy; simp
  · have hy' : e y ≠ e x₂ := fun h => hy (e.injective h)
    simp [hy, hy']

private lemma act_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    act (A * B) ψ = act A (act B ψ) := by
  ext i
  simp [act, Matrix.mulVec_mulVec]

private lemma act_kronecker_ket {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (U : Matrix α α ℂ) (V : Matrix β β ℂ) (a : α) (b : β)
    (a' : α) (hU : act U (ket a) = ket a') (Vket : β) (hV : act V (ket b) = ket Vket) :
    act (Matrix.kronecker U V) (ket (a, b)) = ket (a', Vket) := by
  ext ⟨x, y⟩
  simp only [act, Matrix.mulVec, dotProduct, ket, PiLp.ofLp_single, PiLp.single_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · have h1 : U x a = if x = a' then 1 else 0 := by
        have := congrArg (fun v : EuclideanSpace ℂ α => v x) hU
        simpa [act, Matrix.mulVec, dotProduct, ket] using this
      have h2 : V y b = if y = Vket then 1 else 0 := by
        have := congrArg (fun v : EuclideanSpace ℂ β => v y) hV
        simpa [act, Matrix.mulVec, dotProduct, ket] using this
      change U x a * V y b * (if (a, b) = (a, b) then 1 else 0) = _
      rw [h1, h2]
      by_cases hx : x = a' <;> by_cases hy : y = Vket <;> simp [hx, hy]
    · intro z _ hz; simp [hz]
    · intro hb; exact False.elim (hb (Finset.mem_univ _))
  · intro c _ hc; refine Finset.sum_eq_zero fun z _ => ?_; simp [hc]
  · intro ha; exact False.elim (ha (Finset.mem_univ _))

private lemma ket_pair_eq {α β : Type*} [DecidableEq α] [DecidableEq β] (a : α) (b : β)
    (v : EuclideanSpace ℂ β) (h : v = ket b) :
    WithLp.toLp 2 (fun p : α × β => if p.1 = a then v p.2 else 0) = ket (a, b) := by
  ext ⟨x, y⟩
  rw [h]
  simp only [ket, PiLp.single_apply, Prod.mk.injEq]
  by_cases hx : x = a <;> by_cases hy : y = b <;> simp [hx, hy]

private lemma simO0_isColumnOracle {N d : ℕ} (hN : 0 < N) (hdN : d ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ}
    {O0 O2 : Matrix (Qubits (Nat.clog 2 N + Nat.clog 2 N))
      (Qubits (Nat.clog 2 N + Nat.clog 2 N)) ℂ}
    (hO0 : IsColumnOracle A.transpose d O0)
    (hO2 : IsColumnOracle A.conjTranspose.transpose d O2) :
    IsColumnOracle (dilatedMat A).transpose d (simO0 hN O0 O2) := by
  rcases hO0 with ⟨hU0, ν0, hν0_inj, hν0_cov, hν0_act⟩
  rcases hO2 with ⟨hU2, ν2, hν2_inj, hν2_cov, hν2_act⟩
  refine ⟨?_, ?_⟩
  · refine submatrix_mem_unitary _ ?_
    exact mul_mem (mul_mem (kronecker_mem_unitary (permMat_mem_unitary swapTagEquiv) (one_mem _))
      (condOp_mem_unitary _ hU2)) (condOp_mem_unitary _ hU0)
  · let ν' : Fin (2 * N) → Fin d → Fin (2 * N) := fun r l =>
      match e2N N r with
      | (false, i) => (e2N N).symm (true, ν0 i l)
      | (true, i) => (e2N N).symm (false, ν2 i l)
    refine ⟨ν', ?_, ?_, ?_⟩
    · intro r l₁ l₂ hl
      cases hr : e2N N r with
      | mk b i =>
        cases b <;> simp only [ν', hr] at hl
        · exact hν0_inj i (congrArg Prod.snd ((e2N N).symm.injective hl))
        · exact hν2_inj i (congrArg Prod.snd ((e2N N).symm.injective hl))
    · intro r c hrc
      simp only [Matrix.transpose_apply, dilatedMat, Matrix.submatrix_apply, dilatedBlock2,
        Matrix.of_apply] at hrc
      rcases hr : e2N N r with ⟨a, i⟩
      rcases hc : e2N N c with ⟨b, j⟩
      rw [hr, hc] at hrc
      cases a <;> cases b
      · simp at hrc
      · obtain ⟨l, hl⟩ := hν0_cov i j (by simpa using hrc)
        refine ⟨l, ?_⟩
        simp only [ν', hr, hl]
        rw [← hc, Equiv.symm_apply_apply]
      · obtain ⟨l, hl⟩ := hν2_cov i j (by simpa using hrc)
        refine ⟨l, ?_⟩
        simp only [ν', hr, hl]
        rw [← hc, Equiv.symm_apply_apply]
      · simp at hrc
    · intro r l
      have hl_lt : l.val < N := lt_of_lt_of_le l.isLt hdN
      let lN : Fin N := ⟨l.val, hl_lt⟩
      have hl_e2N : e2N N ⟨l.val, by omega⟩ = (false, lN) := by
        dsimp [e2N]; rw [dif_pos hl_lt]
      unfold ket2
      refine act_submatrix_ket (e0Equiv hN) _ _ _ ?_
      rw [e0Equiv_append_natToBits hN r ⟨l.val, by omega⟩, hl_e2N]
      have hν_e0 : e0Equiv hN (Fin.append (natToBits (Nat.clog 2 (2 * N)) r.val)
          (natToBits (Nat.clog 2 (2 * N)) (ν' r l).val)) =
          (((e2N N r).1, (e2N N (ν' r l)).1),
            Fin.append (natToBits (Nat.clog 2 N) (e2N N r).2.val)
              (natToBits (Nat.clog 2 N) (e2N N (ν' r l)).2.val)) :=
        e0Equiv_append_natToBits hN r (ν' r l)
      rw [hν_e0]
      rw [act_mul, act_mul]
      cases hr : e2N N r with
      | mk b i =>
        cases b
        · have hν_val : e2N N (ν' r l) = (true, ν0 i l) := by
            simp [ν', hr]
          rw [hν_val]
          have h1 : act (condOp (fun p : Bool × Bool => !p.1 && !p.2) O0)
              (ket ((false, false), Fin.append (natToBits (Nat.clog 2 N) i.val)
                (natToBits (Nat.clog 2 N) lN.val))) =
              ket ((false, false), Fin.append (natToBits (Nat.clog 2 N) i.val)
                (natToBits (Nat.clog 2 N) (ν0 i l).val)) := by
            rw [condOp_act_ket]
            simp only [Bool.not_false, Bool.and_self, if_true]
            refine ket_pair_eq (false, false) _ _ ?_
            exact hν0_act i l
          rw [h1, condOp_act_ket]
          simp only [Bool.not_false, Bool.and_true, Bool.false_eq_true, if_false]
          refine act_kronecker_ket (permMat swapTagEquiv) 1 (false, false) _ (false, true) ?_ _
            (by simp [act])
          rw [permMat_act_ket]
          rfl
        · have hν_val : e2N N (ν' r l) = (false, ν2 i l) := by
            simp [ν', hr]
          rw [hν_val]
          have h1 : act (condOp (fun p : Bool × Bool => !p.1 && !p.2) O0)
              (ket ((true, false), Fin.append (natToBits (Nat.clog 2 N) i.val)
                (natToBits (Nat.clog 2 N) lN.val))) =
              ket ((true, false), Fin.append (natToBits (Nat.clog 2 N) i.val)
                (natToBits (Nat.clog 2 N) lN.val)) := by
            rw [condOp_act_ket]
            simp
          rw [h1, condOp_act_ket]
          simp only [Bool.not_false, Bool.and_self, if_true]
          have h2 : WithLp.toLp 2 (fun p : (Bool × Bool) × Qubits (Nat.clog 2 N + Nat.clog 2 N) =>
              if p.1 = (true, false) then
                act O2 (ket (Fin.append (natToBits (Nat.clog 2 N) i.val)
                  (natToBits (Nat.clog 2 N) lN.val))) p.2
              else 0) =
              ket ((true, false), Fin.append (natToBits (Nat.clog 2 N) i.val)
                (natToBits (Nat.clog 2 N) (ν2 i l).val)) :=
            ket_pair_eq (true, false) _ _ (hν2_act i l)
          rw [h2]
          refine act_kronecker_ket (permMat swapTagEquiv) 1 (true, false) _ (true, false) ?_ _
            (by simp [act])
          rw [permMat_act_ket]
          rfl

private lemma fin_cons_add_fin_cons {b : ℕ} (z₀ c₀ : Bool) (z c : Qubits b) :
    Fin.cons (α := fun _ => Bool) z₀ z + Fin.cons (α := fun _ => Bool) c₀ c =
      Fin.cons (α := fun _ => Bool) (xor z₀ c₀) (z + c) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · cases z₀ <;> cases c₀ <;> rfl
  · intro j
    simp [Fin.cons_succ]

private lemma simO1_isEntryOracle {N b : ℕ} (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) ℂ) (decode : Qubits b → ℂ)
    {O1 O3 : Matrix (Qubits (Nat.clog 2 N + Nat.clog 2 N + b))
      (Qubits (Nat.clog 2 N + Nat.clog 2 N + b)) ℂ}
    (hO1 : IsEntryOracle A decode O1)
    (hO3 : IsEntryOracle A.conjTranspose decode O3) :
    IsEntryOracle (dilatedMat A)
      (fun z : Qubits (b + 1) => if z 0 then decode (Fin.tail z) else 0) (simO1 hN O1 O3) := by
  rcases hO1 with ⟨hU1, code1, hdec1, hact1⟩
  rcases hO3 with ⟨hU3, code3, hdec3, hact3⟩
  let decode' : Qubits (b + 1) → ℂ := fun z => if z 0 then decode (Fin.tail z) else 0
  refine ⟨?_, ?_⟩
  · refine submatrix_mem_unitary _ ?_
    exact mul_mem (mul_mem (kronecker_mem_unitary (permMat_mem_unitary flipZ0Equiv) (one_mem _))
      (condOp_mem_unitary _ hU3)) (condOp_mem_unitary _ hU1)
  · let code' : Fin (2 * N) → Fin (2 * N) → Qubits (b + 1) := fun r c =>
      match e2N N r, e2N N c with
      | (false, i), (true, j) => Fin.cons true (code1 i j)
      | (true, i), (false, j) => Fin.cons true (code3 i j)
      | _, _ => 0
    refine ⟨code', ?_, ?_⟩
    · intro r c
      simp only [dilatedMat, Matrix.submatrix_apply, dilatedBlock2, Matrix.of_apply]
      rcases hr : e2N N r with ⟨a, i⟩
      rcases hc : e2N N c with ⟨b', j⟩
      cases a <;> cases b' <;> simp [code', hr, hc, hdec1, hdec3]
    · intro r c z'
      let z₀ := z' 0
      let z := Fin.tail z'
      have hz_eq : z' = Fin.cons z₀ z := (Fin.cons_self_tail z').symm
      rw [hz_eq]
      refine act_submatrix_ket (e1Equiv hN b) _ _ _ ?_
      rw [e1Equiv_append hN b r c z₀ z]
      rw [act_mul, act_mul]
      rcases hr : e2N N r with ⟨a, i⟩
      rcases hc : e2N N c with ⟨b', j⟩
      cases a <;> cases b'
      · have hcode : code' r c = 0 := by simp [code', hr, hc]
        rw [hcode, add_zero, e1Equiv_append hN b r c z₀ z, hr, hc]
        rw [condOp_act_ket]
        simp only [Bool.not_false, Bool.not_true, Bool.false_and, Bool.and_false,
          Bool.true_and, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        rw [condOp_act_ket]
        simp only [Bool.not_false, Bool.not_true, Bool.false_and, Bool.and_false,
          Bool.true_and, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        refine act_kronecker_ket (permMat flipZ0Equiv) 1 (false, false, z₀) _ (false, false, z₀)
          ?_ _ (by simp [act])
        rw [permMat_act_ket]
        simp [flipZ0Equiv]
      · have hcode : code' r c = Fin.cons true (code1 i j) := by simp [code', hr, hc]
        rw [hcode, fin_cons_add_fin_cons, e1Equiv_append hN b r c (xor z₀ true) (z + code1 i j),
          hr, hc]
        have h1 : act (condOp (fun p : Bool × Bool × Bool => !p.1 && p.2.1) O1)
            (ket ((false, true, z₀), Fin.append (Fin.append (natToBits (Nat.clog 2 N) i.val)
              (natToBits (Nat.clog 2 N) j.val)) z)) =
            ket ((false, true, z₀), Fin.append (Fin.append (natToBits (Nat.clog 2 N) i.val)
              (natToBits (Nat.clog 2 N) j.val)) (z + code1 i j)) := by
          rw [condOp_act_ket]
          simp only [Bool.not_false, Bool.not_true, Bool.false_and, Bool.and_false,
            Bool.true_and, Bool.and_true, ↓reduceIte]
          exact ket_pair_eq (false, true, z₀) _ _ (hact1 i j z)
        rw [h1, condOp_act_ket]
        simp only [Bool.not_false, Bool.not_true, Bool.false_and, Bool.and_false,
          Bool.true_and, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        refine act_kronecker_ket (permMat flipZ0Equiv) 1 (false, true, z₀) _
          (false, true, xor z₀ true) ?_ _ (by simp [act])
        rw [permMat_act_ket]
        simp [flipZ0Equiv]
      · have hcode : code' r c = Fin.cons true (code3 i j) := by simp [code', hr, hc]
        rw [hcode, fin_cons_add_fin_cons, e1Equiv_append hN b r c (xor z₀ true) (z + code3 i j),
          hr, hc]
        have h1 : act (condOp (fun p : Bool × Bool × Bool => !p.1 && p.2.1) O1)
            (ket ((true, false, z₀), Fin.append (Fin.append (natToBits (Nat.clog 2 N) i.val)
              (natToBits (Nat.clog 2 N) j.val)) z)) =
            ket ((true, false, z₀), Fin.append (Fin.append (natToBits (Nat.clog 2 N) i.val)
              (natToBits (Nat.clog 2 N) j.val)) z) := by
          rw [condOp_act_ket]
          simp only [Bool.not_false, Bool.not_true, Bool.false_and, Bool.and_false,
            Bool.true_and, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        rw [h1, condOp_act_ket]
        simp only [Bool.not_false, Bool.not_true, Bool.false_and, Bool.and_false,
          Bool.true_and, Bool.and_true, ↓reduceIte]
        have h2 : WithLp.toLp 2 (fun p : (Bool × Bool × Bool) × Qubits (Nat.clog 2 N + Nat.clog 2 N + b) =>
            if p.1 = (true, false, z₀) then
              act O3 (ket (Fin.append (Fin.append (natToBits (Nat.clog 2 N) i.val)
                (natToBits (Nat.clog 2 N) j.val)) z)) p.2
            else 0) =
            ket ((true, false, z₀), Fin.append (Fin.append (natToBits (Nat.clog 2 N) i.val)
              (natToBits (Nat.clog 2 N) j.val)) (z + code3 i j)) :=
          ket_pair_eq (true, false, z₀) _ _ (hact3 i j z)
        rw [h2]
        refine act_kronecker_ket (permMat flipZ0Equiv) 1 (true, false, z₀) _
          (true, false, xor z₀ true) ?_ _ (by simp [act])
        rw [permMat_act_ket]
        simp [flipZ0Equiv]
      · have hcode : code' r c = 0 := by simp [code', hr, hc]
        rw [hcode, add_zero, e1Equiv_append hN b r c z₀ z, hr, hc]
        rw [condOp_act_ket]
        simp only [Bool.not_false, Bool.not_true, Bool.false_and, Bool.and_false,
          Bool.true_and, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        rw [condOp_act_ket]
        simp only [Bool.not_false, Bool.not_true, Bool.false_and, Bool.and_false,
          Bool.true_and, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        refine act_kronecker_ket (permMat flipZ0Equiv) 1 (true, true, z₀) _ (true, true, z₀)
          ?_ _ (by simp [act])
        rw [permMat_act_ket]
        simp [flipZ0Equiv]

private lemma simO4_isWorkspaceStatePrep {N w : ℕ} (hN : 0 < N)
    {bvec : EuclideanSpace ℂ (Fin N)}
    {O4 : Matrix (Qubits (Nat.clog 2 N + w)) (Qubits (Nat.clog 2 N + w)) ℂ}
    (hO4 : LinearSystemAccess.IsWorkspaceStatePrep bvec O4) :
    LinearSystemAccess.IsWorkspaceStatePrep (dilatedVec bvec) (simO4 hN O4) := by
  rcases hO4 with ⟨_, hb, hU4, garbage, hgarb, hact4⟩
  refine ⟨by omega, dilatedVec_ne_zero hb, ?_, garbage, hgarb, ?_⟩
  · exact submatrix_mem_unitary _ (kronecker_mem_unitary (one_mem _) hU4)
  · intro z
    change act (simO4 hN O4) (zeroKet (Nat.clog 2 (2 * N) + w)) z = _
    rw [simO4, act_submatrix]
    have h0 : (WithLp.toLp 2 fun k : Bool × Qubits (Nat.clog 2 N + w) =>
        (zeroKet (Nat.clog 2 (2 * N) + w)) ((e4Equiv hN w).symm k)) =
        WithLp.toLp 2 fun k => if k.1 = false then (zeroKet (Nat.clog 2 N + w)) k.2 else 0 := by
      ext ⟨a, y⟩
      simp only [zeroKet, ket, PiLp.single_apply]
      have hiff : (e4Equiv hN w).symm (a, y) = (fun _ => false) ↔ a = false ∧ y = (fun _ => false) := by
        rw [Equiv.symm_apply_eq, e4Equiv_zero, Prod.ext_iff]
      cases a <;> simp [hiff]
    have hprod : act (Matrix.kronecker (1 : Matrix Bool Bool ℂ) O4)
        (WithLp.toLp 2 fun k : Bool × Qubits (Nat.clog 2 N + w) =>
          if k.1 = false then (zeroKet (Nat.clog 2 N + w)) k.2 else 0)
        (e4Equiv hN w z) =
        if (e4Equiv hN w z).1 = false then act O4 (zeroKet (Nat.clog 2 N + w)) (e4Equiv hN w z).2
        else 0 := by
      simp only [act, Matrix.mulVec, dotProduct]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      cases hfst : (e4Equiv hN w z).1 <;> simp [Matrix.one_apply, hfst]
    rw [h0, hprod]
    have hnorm : ‖dilatedVec bvec‖ = ‖bvec‖ := dilatedVec_norm bvec
    have hN_pow : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by norm_num) N
    cases hfst : (e4Equiv hN w z).1
    · simp only [↓reduceIte, hact4 (e4Equiv hN w z).2]
      have hgarb_eq : garbage ((qubitsAppendEquiv (Nat.clog 2 N) w) (e4Equiv hN w z).2).2 =
          garbage ((qubitsAppendEquiv (Nat.clog 2 (2 * N)) w) z).2 :=
        congrArg (fun x => (garbage : Qubits w → ℂ) x) (funext (e4Equiv_snd_hi hN w z))
      rw [hgarb_eq]
      congr 1
      have hz0 : (qubitsAppendEquiv (Nat.clog 2 (2 * N)) w z).1
          ⟨0, by have := clog_two_mul N hN; omega⟩ = false := hfst
      have hsub : (fun i : Fin (Nat.clog 2 N) =>
          (qubitsAppendEquiv (Nat.clog 2 (2 * N)) w z).1
            ⟨1 + i.val, by have := clog_two_mul N hN; omega⟩) =
          (qubitsAppendEquiv (Nat.clog 2 N) w (e4Equiv hN w z).2).1 := by
        funext i
        rw [e4Equiv_snd_lo hN w z i]
        rfl
      have hbits : bitsToNat (qubitsAppendEquiv (Nat.clog 2 (2 * N)) w z).1 =
          bitsToNat (qubitsAppendEquiv (Nat.clog 2 N) w (e4Equiv hN w z).2).1 := by
        rw [bitsToNat_split_head hN, hz0, if_neg (by decide), zero_add, hsub]
      simp only [padState, hbits]
      split_ifs with h1 h2 h2
      · simp only [normalizedVec, PiLp.smul_apply, smul_eq_mul, hnorm]
        have he2 : (e2N N ⟨bitsToNat (qubitsAppendEquiv (Nat.clog 2 N) w (e4Equiv hN w z).2).1, h2⟩) =
            (false, ⟨bitsToNat (qubitsAppendEquiv (Nat.clog 2 N) w (e4Equiv hN w z).2).1, h1⟩) := by
          dsimp [e2N]; rw [dif_pos h1]
        simp [dilatedVec, he2]
      · exfalso; omega
      · have he2 : (e2N N ⟨bitsToNat (qubitsAppendEquiv (Nat.clog 2 N) w (e4Equiv hN w z).2).1, h2⟩).1 =
            true := by
          dsimp [e2N]; rw [dif_neg (by omega)]
        simp [normalizedVec, dilatedVec, he2]
      · rfl
    · simp only [Bool.true_eq_false, ↓reduceIte]
      have hz0 : (qubitsAppendEquiv (Nat.clog 2 (2 * N)) w z).1
          ⟨0, by have := clog_two_mul N hN; omega⟩ = true := hfst
      have hbits : N ≤ bitsToNat (qubitsAppendEquiv (Nat.clog 2 (2 * N)) w z).1 := by
        rw [bitsToNat_split_head hN, hz0, if_pos rfl]
        omega
      have hpad : padState (Nat.clog 2 (2 * N)) (normalizedVec (dilatedVec bvec))
          (qubitsAppendEquiv (Nat.clog 2 (2 * N)) w z).1 = 0 := by
        simp only [padState]
        split_ifs with hlt
        · have he2 : (e2N N ⟨bitsToNat (qubitsAppendEquiv (Nat.clog 2 (2 * N)) w z).1, hlt⟩).1 =
              true := by
            dsimp [e2N]; rw [dif_neg (by omega)]
          simp [normalizedVec, dilatedVec, he2]
        · rfl
      rw [hpad, zero_mul]

/-! ## Section 4: `QueryProgram` Compilation and Verification -/

private def eIOf (I_H : ℕ) : Fin (I_H * 2) ≃ Fin I_H × Bool :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin I_H)) finTwoEquiv)

private def liftRho {I_H : ℕ} (ρ_H : Matrix (Fin I_H) (Fin I_H) ℂ) :
    Matrix (Fin (I_H * 2)) (Fin (I_H * 2)) ℂ :=
  (Matrix.kronecker ρ_H (pureDensity (ket false))).submatrix (eIOf I_H) (eIOf I_H)

private lemma liftRho_zero (I_H : ℕ) : liftRho (0 : Matrix (Fin I_H) (Fin I_H) ℂ) = 0 := by
  ext x y; simp [liftRho]

private lemma liftRho_add {I_H : ℕ} (A B : Matrix (Fin I_H) (Fin I_H) ℂ) :
    liftRho (A + B) = liftRho A + liftRho B := by
  ext x y; simp [liftRho, add_mul]

private lemma liftRho_list_sum {I_H : ℕ} (l : List (Matrix (Fin I_H) (Fin I_H) ℂ)) :
    (l.map liftRho).sum = liftRho l.sum := by
  induction l with
  | nil => simp [liftRho_zero]
  | cons a as ih => simp [liftRho_add, ih]

private lemma liftRho_trace {I_H : ℕ} (A : Matrix (Fin I_H) (Fin I_H) ℂ) :
    (liftRho A).trace = A.trace := by
  simp only [liftRho, Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  rw [← Fintype.sum_equiv (eIOf I_H).symm
      (fun p : Fin I_H × Bool =>
        (Matrix.kronecker A (pureDensity (ket false))) (eIOf I_H ((eIOf I_H).symm p))
          (eIOf I_H ((eIOf I_H).symm p)))
      (fun q : Fin (I_H * 2) =>
        (Matrix.kronecker A (pureDensity (ket false))) (eIOf I_H q) (eIOf I_H q))
      (fun _ => rfl),
    Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, Matrix.kronecker_apply, Fintype.sum_bool, pureDensity,
    Matrix.of_apply, ket, PiLp.single_apply]
  simp

private def PreservesFalseSlice {I_H : ℕ} (X : Matrix (Fin (I_H * 2)) (Fin (I_H * 2)) ℂ)
    (A : Matrix (Fin I_H) (Fin I_H) ℂ) : Prop :=
  ∀ s₁ a₁ s₂, (X.submatrix (eIOf I_H).symm (eIOf I_H).symm) (s₁, a₁) (s₂, false) =
    if a₁ = false then A s₁ s₂ else 0

private lemma preservesFalseSlice_one (I_H : ℕ) :
    PreservesFalseSlice (1 : Matrix (Fin (I_H * 2)) (Fin (I_H * 2)) ℂ) 1 := by
  intro s₁ a₁ s₂
  simp only [Matrix.submatrix_apply, Matrix.one_apply, Equiv.symm_apply_eq]
  cases a₁ <;> simp

private lemma preservesFalseSlice_mul {I_H : ℕ}
    {X Y : Matrix (Fin (I_H * 2)) (Fin (I_H * 2)) ℂ} {A B : Matrix (Fin I_H) (Fin I_H) ℂ}
    (hX : PreservesFalseSlice X A) (hY : PreservesFalseSlice Y B) :
    PreservesFalseSlice (X * Y) (A * B) := by
  intro s₁ a₁ s₂
  rw [show ((X * Y).submatrix (eIOf I_H).symm (eIOf I_H).symm) =
      X.submatrix (eIOf I_H).symm (eIOf I_H).symm *
      Y.submatrix (eIOf I_H).symm (eIOf I_H).symm from
    (Matrix.submatrix_mul_equiv X Y (eIOf I_H).symm (eIOf I_H).symm (eIOf I_H).symm).symm]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hcollapse : ∀ s' : Fin I_H,
      (∑ b : Bool, X.submatrix (eIOf I_H).symm (eIOf I_H).symm (s₁, a₁) (s', b) *
          Y.submatrix (eIOf I_H).symm (eIOf I_H).symm (s', b) (s₂, false)) =
        (if a₁ = false then A s₁ s' else 0) * B s' s₂ := by
    intro s'
    rw [Fintype.sum_bool, hY s' true s₂, hY s' false s₂, hX s₁ a₁ s']
    simp
  simp_rw [hcollapse]
  cases a₁
  · simp [Matrix.mul_apply]
  · simp

private lemma preservesFalseSlice_conjSuperop {I_H : ℕ}
    {X : Matrix (Fin (I_H * 2)) (Fin (I_H * 2)) ℂ} {A : Matrix (Fin I_H) (Fin I_H) ℂ}
    (hX : PreservesFalseSlice X A) (ρ_H : Matrix (Fin I_H) (Fin I_H) ℂ) :
    conjSuperop X (liftRho ρ_H) = liftRho (conjSuperop A ρ_H) := by
  apply Matrix.ext
  intro x y
  rcases hxe : eIOf I_H x with ⟨s₁, a₁⟩
  rcases hye : eIOf I_H y with ⟨s₂, a₂⟩
  have hx : x = (eIOf I_H).symm (s₁, a₁) := by rw [← hxe, Equiv.symm_apply_apply]
  have hy : y = (eIOf I_H).symm (s₂, a₂) := by rw [← hye, Equiv.symm_apply_apply]
  rw [hx, hy]
  change (X * liftRho ρ_H * Xᴴ).submatrix (eIOf I_H).symm (eIOf I_H).symm (s₁, a₁) (s₂, a₂) = _
  have hmul : (X * liftRho ρ_H * Xᴴ).submatrix (eIOf I_H).symm (eIOf I_H).symm =
      X.submatrix (eIOf I_H).symm (eIOf I_H).symm *
      (Matrix.kronecker ρ_H (pureDensity (ket false))) *
      (X.submatrix (eIOf I_H).symm (eIOf I_H).symm)ᴴ := by
    rw [← Matrix.submatrix_mul_equiv (X * liftRho ρ_H) Xᴴ
        (eIOf I_H).symm (eIOf I_H).symm (eIOf I_H).symm,
      ← Matrix.submatrix_mul_equiv X (liftRho ρ_H)
        (eIOf I_H).symm (eIOf I_H).symm (eIOf I_H).symm]
    simp only [liftRho, Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]
    rfl
  rw [hmul, Matrix.mul_apply, Fintype.sum_prod_type]
  have h1 : ∀ s' : Fin I_H,
      (∑ b' : Bool,
        (X.submatrix (eIOf I_H).symm (eIOf I_H).symm *
          Matrix.kronecker ρ_H (pureDensity (ket false))) (s₁, a₁) (s', b') *
        (X.submatrix (eIOf I_H).symm (eIOf I_H).symm)ᴴ (s', b') (s₂, a₂)) =
      (if a₁ = false then ∑ u : Fin I_H, A s₁ u * ρ_H u s' else 0) *
        (if a₂ = false then star (A s₂ s') else 0) := by
    intro s'
    rw [Fintype.sum_bool]
    have hL : ∀ b' : Bool,
        (X.submatrix (eIOf I_H).symm (eIOf I_H).symm *
          Matrix.kronecker ρ_H (pureDensity (ket false))) (s₁, a₁) (s', b') =
        if b' = false then (if a₁ = false then ∑ u : Fin I_H, A s₁ u * ρ_H u s' else 0) else 0 := by
      intro b'
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hterm : ∀ u : Fin I_H,
          (∑ c : Bool, X.submatrix (eIOf I_H).symm (eIOf I_H).symm (s₁, a₁) (u, c) *
            Matrix.kronecker ρ_H (pureDensity (ket false)) (u, c) (s', b')) =
          if b' = false then (if a₁ = false then A s₁ u * ρ_H u s' else 0) else 0 := by
        intro u
        rw [Fintype.sum_bool]
        have hXu : X.submatrix (eIOf I_H).symm (eIOf I_H).symm (s₁, a₁) (u, false) =
            if a₁ = false then A s₁ u else 0 := hX s₁ a₁ u
        cases b'
        · simp only [Matrix.kronecker_apply, pureDensity, Matrix.of_apply, ket, PiLp.single_apply,
            Bool.true_eq_false, ↓reduceIte, star_zero, mul_zero, zero_mul, star_one, mul_one,
            zero_add]
          rw [hXu]
          cases a₁ <;> simp
        · simp [pureDensity, ket, PiLp.single_apply]
      simp_rw [hterm]
      cases b' <;> cases a₁ <;> simp
    rw [hL false, hL true]
    simp_rw [Matrix.conjTranspose_apply]
    rw [hX s₂ a₂ s']
    cases a₁ <;> cases a₂ <;> simp
  simp_rw [h1]
  cases a₁ <;> cases a₂ <;>
    simp [liftRho, conjSuperop, Matrix.mul_apply, pureDensity, ket,
      PiLp.single_apply, Finset.sum_mul]

private def liftKnownU {I_H : ℕ} (U : Matrix (Fin I_H) (Fin I_H) ℂ) :
    Matrix (Fin (I_H * 2)) (Fin (I_H * 2)) ℂ :=
  (Matrix.kronecker U (1 : Matrix Bool Bool ℂ)).submatrix (eIOf I_H) (eIOf I_H)

private lemma liftKnownU_mem_unitary {I_H : ℕ} {U : Matrix (Fin I_H) (Fin I_H) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin I_H) ℂ) :
    liftKnownU U ∈ Matrix.unitaryGroup (Fin (I_H * 2)) ℂ :=
  submatrix_mem_unitary _ (kronecker_mem_unitary hU (one_mem _))

private lemma liftKnownU_preserves {I_H : ℕ} (U : Matrix (Fin I_H) (Fin I_H) ℂ) :
    PreservesFalseSlice (liftKnownU U) U := by
  intro s₁ a₁ s₂
  simp only [liftKnownU, Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.kronecker_apply]
  cases a₁ <;> simp

private def togMat {I_H : ℕ} (p : Fin I_H → Bool) :
    Matrix (Fin (I_H * 2)) (Fin (I_H * 2)) ℂ :=
  (Matrix.of fun q₁ q₂ : Fin I_H × Bool =>
    if q₁ = (q₂.1, xor q₂.2 (p q₂.1)) then 1 else 0).submatrix (eIOf I_H) (eIOf I_H)

private lemma togMat_mem_unitary {I_H : ℕ} (p : Fin I_H → Bool) :
    togMat p ∈ Matrix.unitaryGroup (Fin (I_H * 2)) ℂ := by
  refine submatrix_mem_unitary _ ?_
  let f : Equiv.Perm (Fin I_H × Bool) :=
    { toFun := fun q => (q.1, xor q.2 (p q.1))
      invFun := fun q => (q.1, xor q.2 (p q.1))
      left_inv := fun q => by
        rcases q with ⟨s, b⟩
        cases b <;> cases p s <;> simp
      right_inv := fun q => by
        rcases q with ⟨s, b⟩
        cases b <;> cases p s <;> simp }
  exact permMat_mem_unitary f

private def cqueryLayout {N b w I_H w_H m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (k_tgt : Fin 5)
    (e_step : Fin I_H ≃ α × (OptimalQLSP.OracleRegisters N b w k_tgt × Fin w_H))
    (eα : α ≃ Fin m) :
    Fin (I_H * 2) ≃ Bool × (OptimalQLSP.OracleRegisters N b w k_tgt × Fin (m * w_H)) :=
  (eIOf I_H).trans
    ((Equiv.prodCongr e_step (Equiv.refl Bool)).trans
      ⟨fun ⟨⟨a, r, wh⟩, anc⟩ => (anc, r, finProdFinEquiv (eα a, wh)),
       fun ⟨anc, r, mw⟩ =>
         let p := finProdFinEquiv.symm mw
         ((eα.symm p.1, r, p.2), anc),
       fun ⟨⟨a, r, wh⟩, anc⟩ => by simp,
       fun ⟨anc, r, mw⟩ => by
         dsimp
         rw [eα.apply_symm_apply, finProdFinEquiv.apply_symm_apply]⟩)

private def cqueryOnCond {N b w I_H w_H m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (k_tgt : Fin 5) (adj : Bool)
    (e_step : Fin I_H ≃ α × (OptimalQLSP.OracleRegisters N b w k_tgt × Fin w_H))
    (eα : α ≃ Fin m) (cond : α → Bool) :
    FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (Fin (I_H * 2)) :=
  let tog : Matrix.unitaryGroup (Fin (I_H * 2)) ℂ :=
    ⟨togMat (fun s => cond (e_step s).1), togMat_mem_unitary _⟩
  [.known tog, .controlledQuery k_tgt rfl adj (m * w_H) (cqueryLayout k_tgt e_step eα), .known tog]

private lemma cqueryOnCond_preserves {N b w I_H w_H m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (k_tgt : Fin 5) (adj : Bool)
    (e_step : Fin I_H ≃ α × (OptimalQLSP.OracleRegisters N b w k_tgt × Fin w_H))
    (eα : α ≃ Fin m) (cond : α → Bool) :
    PreservesFalseSlice
      ((cqueryOnCond k_tgt adj e_step eα cond).unitary O)
      ((condOp cond (Matrix.kronecker (if adj then star (O k_tgt) else O k_tgt)
        (1 : Matrix (Fin w_H) (Fin w_H) ℂ))).submatrix e_step e_step) := by
  intro s₁ a₁ s₂
  set U := (if adj then star (O k_tgt) else O k_tgt)
  set p : Fin I_H → Bool := fun s => cond (e_step s).1
  set layout_new := cqueryLayout k_tgt e_step eα
  set Q := (controlled (Matrix.kronecker U (1 : Matrix (Fin (m * w_H)) (Fin (m * w_H)) ℂ))).submatrix
    layout_new layout_new
  set T := togMat p
  have hunit : (cqueryOnCond k_tgt adj e_step eα cond).unitary O = T * Q * T := by
    simp [cqueryOnCond, FiniteOracleCircuit.unitary, FiniteOracleStep.mat, U, Q, T, p,
      layout_new, Matrix.mul_assoc]
  rw [hunit]
  have hsub : ((T * Q * T).submatrix (eIOf I_H).symm (eIOf I_H).symm) =
      T.submatrix (eIOf I_H).symm (eIOf I_H).symm *
      Q.submatrix (eIOf I_H).symm (eIOf I_H).symm *
      T.submatrix (eIOf I_H).symm (eIOf I_H).symm := by
    rw [← Matrix.submatrix_mul_equiv (T * Q) T (eIOf I_H).symm (eIOf I_H).symm (eIOf I_H).symm,
      ← Matrix.submatrix_mul_equiv T Q (eIOf I_H).symm (eIOf I_H).symm (eIOf I_H).symm]
  rw [hsub, Matrix.mul_apply, Fintype.sum_prod_type]
  have hright : ∀ u b',
      (T.submatrix (eIOf I_H).symm (eIOf I_H).symm) (u, b') (s₂, false) =
        if u = s₂ ∧ b' = p s₂ then 1 else 0 := by
    intro u b'
    simp [T, togMat, Matrix.submatrix_apply, Equiv.apply_symm_apply]
  have hmid : ∀ u,
      (∑ b' : Bool,
        (T.submatrix (eIOf I_H).symm (eIOf I_H).symm *
          Q.submatrix (eIOf I_H).symm (eIOf I_H).symm) (s₁, a₁) (u, b') *
        (T.submatrix (eIOf I_H).symm (eIOf I_H).symm) (u, b') (s₂, false)) =
      if u = s₂ then
        (T.submatrix (eIOf I_H).symm (eIOf I_H).symm *
          Q.submatrix (eIOf I_H).symm (eIOf I_H).symm) (s₁, a₁) (s₂, p s₂)
      else 0 := by
    intro u
    rw [Fintype.sum_bool]
    simp_rw [hright]
    by_cases hus : u = s₂
    · subst hus; cases p u <;> simp
    · simp [hus]
  simp_rw [hmid, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hleft : ∀ u b',
      (T.submatrix (eIOf I_H).symm (eIOf I_H).symm) (s₁, a₁) (u, b') =
        if u = s₁ ∧ b' = xor a₁ (p s₁) then 1 else 0 := by
    intro u b'
    simp only [T, togMat, Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.of_apply,
      Prod.mk.injEq]
    by_cases hus : s₁ = u
    · subst hus
      have hxor : a₁ = xor b' (p s₁) ↔ b' = xor a₁ (p s₁) := by
        cases a₁ <;> cases b' <;> cases p s₁ <;> decide
      simp [hxor]
    · simp [hus, eq_comm]
  have hmid2 : ∀ u,
      (∑ b' : Bool,
        (T.submatrix (eIOf I_H).symm (eIOf I_H).symm) (s₁, a₁) (u, b') *
        (Q.submatrix (eIOf I_H).symm (eIOf I_H).symm) (u, b') (s₂, p s₂)) =
      if u = s₁ then
        (Q.submatrix (eIOf I_H).symm (eIOf I_H).symm) (s₁, xor a₁ (p s₁)) (s₂, p s₂)
      else 0 := by
    intro u
    rw [Fintype.sum_bool]
    simp_rw [hleft]
    by_cases hus : u = s₁
    · subst hus; cases xor a₁ (p u) <;> simp
    · simp [hus]
  simp_rw [hmid2, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hQ_eval : (Q.submatrix (eIOf I_H).symm (eIOf I_H).symm) (s₁, xor a₁ (p s₁)) (s₂, p s₂) =
      if xor a₁ (p s₁) = p s₂ then
        (if p s₂ then
          if (e_step s₁).1 = (e_step s₂).1 ∧ (e_step s₁).2.2 = (e_step s₂).2.2 then
            U (e_step s₁).2.1 (e_step s₂).2.1 else 0
        else if (e_step s₁).1 = (e_step s₂).1 ∧ (e_step s₁).2.1 = (e_step s₂).2.1 ∧
            (e_step s₁).2.2 = (e_step s₂).2.2 then 1 else 0)
      else 0 := by
    simp only [Q, Matrix.submatrix_apply]
    have hl_eval : ∀ s b, layout_new ((eIOf I_H).symm (s, b)) =
        (b, (e_step s).2.1, finProdFinEquiv (eα (e_step s).1, (e_step s).2.2)) := by
      intro s b
      dsimp [layout_new, cqueryLayout]
      rw [(eIOf I_H).apply_symm_apply]
      rcases h : e_step s with ⟨a, r, wh⟩
      simp [h]
    rw [hl_eval s₁ (xor a₁ (p s₁)), hl_eval s₂ (p s₂)]
    simp only [controlled, Matrix.of_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
      Matrix.one_apply, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, eα.injective.eq_iff]
    by_cases hctrl : xor a₁ (p s₁) = p s₂
    · rw [if_pos hctrl, hctrl]
      by_cases hp : p s₂
      · rw [if_pos hp, if_pos hp]
        by_cases ha : (e_step s₁).1 = (e_step s₂).1 <;>
          by_cases hw : (e_step s₁).2.2 = (e_step s₂).2.2 <;> simp [ha, hw]
      · rw [if_neg hp, if_neg hp]
        by_cases ha : (e_step s₁).1 = (e_step s₂).1 <;>
          by_cases hr : (e_step s₁).2.1 = (e_step s₂).2.1 <;>
          by_cases hw : (e_step s₁).2.2 = (e_step s₂).2.2 <;> simp [ha, hr, hw]
    · simp [hctrl]
  rw [hQ_eval]
  simp only [Matrix.submatrix_apply, condOp, Matrix.of_apply, Matrix.one_apply]
  by_cases ha12 : (e_step s₁).1 = (e_step s₂).1
  · have hp_eq : p s₁ = p s₂ := by simp [p, ha12]
    rw [hp_eq]
    cases a₁
    · simp only [Bool.false_xor, if_true]
      cases hc : cond (e_step s₂).1
      · have hp2 : p s₂ = false := by simp [p, hc]
        simp only [ha12, hp2, hc, Bool.false_eq_true, if_false, true_and]
        by_cases hr : (e_step s₁).2.1 = (e_step s₂).2.1 <;>
          by_cases hw : (e_step s₁).2.2 = (e_step s₂).2.2 <;>
          simp [hr, hw, Prod.ext_iff]
      · have hp2 : p s₂ = true := by simp [p, hc]
        by_cases hw : (e_step s₁).2.2 = (e_step s₂).2.2 <;>
          simp [ha12, hp2, hc, hw, Matrix.one_apply]
    · simp
  · simp only [ha12, false_and, ↓reduceIte]
    split_ifs <;> rfl

private def stepWeight {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (weight : Fin r → ℕ) : FiniteOracleStep J ctl I → ℕ
  | .known _ => 0
  | .query k _ _ _ => weight k
  | .controlledQuery k _ _ _ _ => weight k

private lemma cqueryOnCond_weight {N b w I_H w_H m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (k_tgt : Fin 5) (adj : Bool)
    (e_step : Fin I_H ≃ α × (OptimalQLSP.OracleRegisters N b w k_tgt × Fin w_H))
    (eα : α ≃ Fin m) (cond : α → Bool) (weight : Fin 5 → ℕ) :
    ((cqueryOnCond k_tgt adj e_step eα cond).map (stepWeight weight)).sum = weight k_tgt := by
  simp [cqueryOnCond, stepWeight]

private def boolPairEquiv : Bool × Bool ≃ Fin 4 :=
  (Equiv.prodCongr finTwoEquiv.symm finTwoEquiv.symm).trans finProdFinEquiv

private def boolTripleEquiv : Bool × Bool × Bool ≃ Fin 8 :=
  (Equiv.prodCongr finTwoEquiv.symm boolPairEquiv).trans finProdFinEquiv

private def boolQuadEquiv : Bool × (Bool × Bool × Bool) ≃ Fin 16 :=
  (Equiv.prodCongr finTwoEquiv.symm boolTripleEquiv).trans finProdFinEquiv

private def compileTwoSlot {N b w I_H w_H m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (k₁ k₂ : Fin 5) (adj : Bool)
    (e_step₁ : Fin I_H ≃ α × (OptimalQLSP.OracleRegisters N b w k₁ × Fin w_H))
    (e_step₂ : Fin I_H ≃ α × (OptimalQLSP.OracleRegisters N b w k₂ × Fin w_H))
    (eα : α ≃ Fin m) (cond₁ cond₂ : α → Bool) (U_post : Matrix.unitaryGroup α ℂ) :
    FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (Fin (I_H * 2)) :=
  let U_H (M : Matrix α α ℂ) : Matrix (Fin I_H) (Fin I_H) ℂ :=
    (Matrix.kronecker M (1 : Matrix (OptimalQLSP.OracleRegisters N b w k₁ × Fin w_H) _ ℂ)).submatrix
      e_step₁ e_step₁
  if adj then
    let U_post_adj : Matrix.unitaryGroup (Fin (I_H * 2)) ℂ :=
      ⟨liftKnownU (U_H (star (U_post : Matrix α α ℂ))),
        liftKnownU_mem_unitary (submatrix_mem_unitary _
          (kronecker_mem_unitary (Unitary.star_mem U_post.prop) (one_mem _)))⟩
    [.known U_post_adj] ++
      cqueryOnCond k₂ true e_step₂ eα cond₂ ++
      cqueryOnCond k₁ true e_step₁ eα cond₁
  else
    let U_post_fwd : Matrix.unitaryGroup (Fin (I_H * 2)) ℂ :=
      ⟨liftKnownU (U_H (U_post : Matrix α α ℂ)),
        liftKnownU_mem_unitary (submatrix_mem_unitary _
          (kronecker_mem_unitary U_post.prop (one_mem _)))⟩
    cqueryOnCond k₁ false e_step₁ eα cond₁ ++
      cqueryOnCond k₂ false e_step₂ eα cond₂ ++
      [.known U_post_fwd]

private lemma finiteOracleCircuit_unitary_append {r : ℕ} {J : Fin r → Type}
    [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool}
    {I : Type} [Fintype I] [DecidableEq I]
    (c₁ c₂ : FiniteOracleCircuit J ctl I) (O : (k : Fin r) → Matrix (J k) (J k) ℂ) :
    (c₁ ++ c₂).unitary O = c₂.unitary O * c₁.unitary O := by
  simp [FiniteOracleCircuit.unitary, List.map_append, List.reverse_append, List.prod_append]

private lemma compileTwoSlot_weight {N b w I_H w_H m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (k₁ k₂ : Fin 5) (adj : Bool)
    (e_step₁ : Fin I_H ≃ α × (OptimalQLSP.OracleRegisters N b w k₁ × Fin w_H))
    (e_step₂ : Fin I_H ≃ α × (OptimalQLSP.OracleRegisters N b w k₂ × Fin w_H))
    (eα : α ≃ Fin m) (cond₁ cond₂ : α → Bool) (U_post : Matrix.unitaryGroup α ℂ)
    (weight : Fin 5 → ℕ) :
    ((compileTwoSlot k₁ k₂ adj e_step₁ e_step₂ eα cond₁ cond₂ U_post).map (stepWeight weight)).sum =
      weight k₁ + weight k₂ := by
  unfold compileTwoSlot
  cases adj <;>
    simp [stepWeight, cqueryOnCond_weight, add_comm, add_left_comm, add_assoc]

private lemma compileTwoSlot_preserves {N b w I_H w_H m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (k₁ k₂ : Fin 5) (adj : Bool)
    (e_step₁ : Fin I_H ≃ α × (OptimalQLSP.OracleRegisters N b w k₁ × Fin w_H))
    (e_step₂ : Fin I_H ≃ α × (OptimalQLSP.OracleRegisters N b w k₂ × Fin w_H))
    (eα : α ≃ Fin m) (cond₁ cond₂ : α → Bool) (U_post : Matrix.unitaryGroup α ℂ) :
    let U_H (M : Matrix α α ℂ) : Matrix (Fin I_H) (Fin I_H) ℂ :=
      (Matrix.kronecker M (1 : Matrix (OptimalQLSP.OracleRegisters N b w k₁ × Fin w_H) _ ℂ)).submatrix
        e_step₁ e_step₁
    let M₁ (U : Matrix (OptimalQLSP.OracleRegisters N b w k₁) _ ℂ) : Matrix (Fin I_H) (Fin I_H) ℂ :=
      (condOp cond₁ (Matrix.kronecker U (1 : Matrix (Fin w_H) (Fin w_H) ℂ))).submatrix e_step₁ e_step₁
    let M₂ (U : Matrix (OptimalQLSP.OracleRegisters N b w k₂) _ ℂ) : Matrix (Fin I_H) (Fin I_H) ℂ :=
      (condOp cond₂ (Matrix.kronecker U (1 : Matrix (Fin w_H) (Fin w_H) ℂ))).submatrix e_step₂ e_step₂
    PreservesFalseSlice
      ((compileTwoSlot k₁ k₂ adj e_step₁ e_step₂ eα cond₁ cond₂ U_post).unitary O)
      (if adj then M₁ (star (O k₁)) * M₂ (star (O k₂)) * U_H (star (U_post : Matrix α α ℂ))
       else U_H (U_post : Matrix α α ℂ) * M₂ (O k₂) * M₁ (O k₁)) := by
  intro U_H M₁ M₂
  cases adj
  · simp only [compileTwoSlot, Bool.false_eq_true, ↓reduceIte]
    rw [finiteOracleCircuit_unitary_append, finiteOracleCircuit_unitary_append, Matrix.mul_assoc]
    refine preservesFalseSlice_mul ?_ (preservesFalseSlice_mul ?_ ?_)
    · simpa only [FiniteOracleCircuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one,
        FiniteOracleStep.mat] using liftKnownU_preserves (U_H (U_post : Matrix α α ℂ))
    · exact cqueryOnCond_preserves O k₂ false e_step₂ eα cond₂
    · exact cqueryOnCond_preserves O k₁ false e_step₁ eα cond₁
  · simp only [compileTwoSlot, ↓reduceIte]
    rw [finiteOracleCircuit_unitary_append, finiteOracleCircuit_unitary_append, Matrix.mul_assoc]
    refine preservesFalseSlice_mul ?_ (preservesFalseSlice_mul ?_ ?_)
    · exact cqueryOnCond_preserves O k₁ true e_step₁ eα cond₁
    · exact cqueryOnCond_preserves O k₂ true e_step₂ eα cond₂
    · simpa only [FiniteOracleCircuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one,
        FiniteOracleStep.mat] using liftKnownU_preserves (U_H (star (U_post : Matrix α α ℂ)))

private lemma submatrix_kronecker_one {ι κ γ : Type*} (e : ι ≃ κ)
    (M : Matrix κ κ ℂ) (I : Matrix γ γ ℂ) :
    Matrix.kronecker (M.submatrix e e) I =
      (Matrix.kronecker M I).submatrix (Equiv.prodCongr e (Equiv.refl γ))
        (Equiv.prodCongr e (Equiv.refl γ)) := by
  ext ⟨i₁, g₁⟩ ⟨i₂, g₂⟩; rfl

private lemma kronecker_one_submatrix_twoSlot {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (U_post : Matrix α α ℂ) (cond₁ cond₂ : α → Bool) (O₁ O₂ : Matrix β β ℂ) :
    Matrix.kronecker
      (Matrix.kronecker U_post (1 : Matrix β β ℂ) * condOp cond₂ O₂ * condOp cond₁ O₁)
      (1 : Matrix γ γ ℂ) =
      (Matrix.kronecker U_post (1 : Matrix (β × γ) (β × γ) ℂ) *
        condOp cond₂ (Matrix.kronecker O₂ (1 : Matrix γ γ ℂ)) *
        condOp cond₁ (Matrix.kronecker O₁ (1 : Matrix γ γ ℂ))).submatrix
          (Equiv.prodAssoc α β γ) (Equiv.prodAssoc α β γ) := by
  have hmul : ∀ X Y : Matrix (α × β) (α × β) ℂ,
      Matrix.kronecker (X * Y) (1 : Matrix γ γ ℂ) =
        Matrix.kronecker X (1 : Matrix γ γ ℂ) * Matrix.kronecker Y (1 : Matrix γ γ ℂ) :=
    fun X Y => kronecker_mul_one X Y
  rw [hmul, hmul]
  rw [← Matrix.submatrix_mul_equiv _ _ (Equiv.prodAssoc α β γ) (Equiv.prodAssoc α β γ)
      (Equiv.prodAssoc α β γ),
    ← Matrix.submatrix_mul_equiv _ _ (Equiv.prodAssoc α β γ) (Equiv.prodAssoc α β γ)
      (Equiv.prodAssoc α β γ)]
  congr 1
  · congr 1
    · ext ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩
      by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> by_cases hc : c₁ = c₂ <;>
        simp [Matrix.kronecker_apply, Matrix.one_apply, ha, hb, hc]
    · ext ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩
      by_cases ha : a₁ = a₂
      · subst ha; by_cases hca : cond₂ a₁ <;> by_cases hc : c₁ = c₂ <;>
          simp [condOp, Matrix.kronecker_apply, Matrix.one_apply, hca, hc]
      · simp [condOp, Matrix.kronecker_apply, ha]
  · ext ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩
    by_cases ha : a₁ = a₂
    · subst ha; by_cases hca : cond₁ a₁ <;> by_cases hc : c₁ = c₂ <;>
        simp [condOp, Matrix.kronecker_apply, Matrix.one_apply, hca, hc]
    · simp [condOp, Matrix.kronecker_apply, ha]

private lemma kronecker_one_submatrix_twoSlot_adj {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (U_post' : Matrix α α ℂ) (cond₁ cond₂ : α → Bool) (O₁' O₂' : Matrix β β ℂ) :
    Matrix.kronecker
      (condOp cond₁ O₁' * condOp cond₂ O₂' * Matrix.kronecker U_post' (1 : Matrix β β ℂ))
      (1 : Matrix γ γ ℂ) =
      (condOp cond₁ (Matrix.kronecker O₁' (1 : Matrix γ γ ℂ)) *
        condOp cond₂ (Matrix.kronecker O₂' (1 : Matrix γ γ ℂ)) *
        Matrix.kronecker U_post' (1 : Matrix (β × γ) (β × γ) ℂ)).submatrix
          (Equiv.prodAssoc α β γ) (Equiv.prodAssoc α β γ) := by
  have hmul : ∀ X Y : Matrix (α × β) (α × β) ℂ,
      Matrix.kronecker (X * Y) (1 : Matrix γ γ ℂ) =
        Matrix.kronecker X (1 : Matrix γ γ ℂ) * Matrix.kronecker Y (1 : Matrix γ γ ℂ) :=
    fun X Y => kronecker_mul_one X Y
  rw [hmul, hmul]
  rw [← Matrix.submatrix_mul_equiv _ _ (Equiv.prodAssoc α β γ) (Equiv.prodAssoc α β γ)
      (Equiv.prodAssoc α β γ),
    ← Matrix.submatrix_mul_equiv _ _ (Equiv.prodAssoc α β γ) (Equiv.prodAssoc α β γ)
      (Equiv.prodAssoc α β γ)]
  congr 1
  · congr 1
    · ext ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩
      by_cases ha : a₁ = a₂
      · subst ha; by_cases hca : cond₁ a₁ <;> by_cases hc : c₁ = c₂ <;>
          simp [condOp, Matrix.kronecker_apply, Matrix.one_apply, hca, hc]
      · simp [condOp, Matrix.kronecker_apply, ha]
    · ext ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩
      by_cases ha : a₁ = a₂
      · subst ha; by_cases hca : cond₂ a₁ <;> by_cases hc : c₁ = c₂ <;>
          simp [condOp, Matrix.kronecker_apply, Matrix.one_apply, hca, hc]
      · simp [condOp, Matrix.kronecker_apply, ha]
  · ext ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> by_cases hc : c₁ = c₂ <;>
      simp [Matrix.kronecker_apply, Matrix.one_apply, ha, hb, hc]

private lemma controlled_mul_matrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X Y : Matrix κ κ ℂ) :
    controlled (X * Y) = controlled X * controlled Y := by
  ext ⟨a₁, p₁⟩ ⟨a₂, p₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases ha : a₁ = a₂
  · subst ha
    rw [Finset.sum_eq_single a₁]
    · cases a₁
      · simp [controlled, Matrix.mul_apply, Matrix.one_apply]
      · simp [controlled, Matrix.mul_apply]
    · intro b _ hba
      refine Finset.sum_eq_zero fun q _ => ?_
      simp [controlled, hba.symm]
    · intro ha1; exact False.elim (ha1 (Finset.mem_univ _))
  · simp only [controlled, Matrix.of_apply, ha, if_false]
    symm
    refine Finset.sum_eq_zero fun b _ => ?_
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hba : a₁ = b
    · subst hba; simp [ha]
    · simp [hba]

private lemma controlled_kronecker_one_submatrix_twoSlot {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (U_post : Matrix α α ℂ) (cond₁ cond₂ : α → Bool) (O₁ O₂ : Matrix β β ℂ) :
    controlled (Matrix.kronecker
      (Matrix.kronecker U_post (1 : Matrix β β ℂ) * condOp cond₂ O₂ * condOp cond₁ O₁)
      (1 : Matrix γ γ ℂ)) =
      (Matrix.kronecker (controlled U_post) (1 : Matrix (β × γ) (β × γ) ℂ) *
        condOp (fun p : Bool × α => p.1 && cond₂ p.2) (Matrix.kronecker O₂ (1 : Matrix γ γ ℂ)) *
        condOp (fun p : Bool × α => p.1 && cond₁ p.2) (Matrix.kronecker O₁ (1 : Matrix γ γ ℂ))).submatrix
          ((Equiv.prodCongr (Equiv.refl Bool) (Equiv.prodAssoc α β γ)).trans
            (Equiv.prodAssoc Bool α (β × γ)).symm)
          ((Equiv.prodCongr (Equiv.refl Bool) (Equiv.prodAssoc α β γ)).trans
            (Equiv.prodAssoc Bool α (β × γ)).symm) := by
  have h1 : Matrix.kronecker
      (Matrix.kronecker U_post (1 : Matrix β β ℂ) * condOp cond₂ O₂ * condOp cond₁ O₁)
      (1 : Matrix γ γ ℂ) =
      Matrix.kronecker (Matrix.kronecker U_post (1 : Matrix β β ℂ)) (1 : Matrix γ γ ℂ) *
      Matrix.kronecker (condOp cond₂ O₂) (1 : Matrix γ γ ℂ) *
      Matrix.kronecker (condOp cond₁ O₁) (1 : Matrix γ γ ℂ) := by
    rw [kronecker_mul_one, kronecker_mul_one]
  rw [h1, controlled_mul_matrix, controlled_mul_matrix]
  set E := (Equiv.prodCongr (Equiv.refl Bool) (Equiv.prodAssoc α β γ)).trans
    (Equiv.prodAssoc Bool α (β × γ)).symm
  rw [← Matrix.submatrix_mul_equiv _ _ E E E, ← Matrix.submatrix_mul_equiv _ _ E E E]
  congr 1
  · congr 1
    · ext ⟨c₁, ⟨a₁, b₁⟩, g₁⟩ ⟨c₂, ⟨a₂, b₂⟩, g₂⟩
      cases c₁ <;> cases c₂ <;>
        by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> by_cases hg : g₁ = g₂ <;>
        simp [E, controlled, Matrix.kronecker_apply, Matrix.one_apply, ha, hb, hg]
    · ext ⟨c₁, ⟨a₁, b₁⟩, g₁⟩ ⟨c₂, ⟨a₂, b₂⟩, g₂⟩
      cases c₁ <;> cases c₂ <;>
        by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> by_cases hg : g₁ = g₂ <;>
        by_cases hca : cond₂ a₂ <;>
        simp [E, controlled, condOp, Matrix.kronecker_apply, Matrix.one_apply, ha, hb, hg, hca]
  · ext ⟨c₁, ⟨a₁, b₁⟩, g₁⟩ ⟨c₂, ⟨a₂, b₂⟩, g₂⟩
    cases c₁ <;> cases c₂ <;>
      by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> by_cases hg : g₁ = g₂ <;>
      by_cases hca : cond₁ a₂ <;>
      simp [E, controlled, condOp, Matrix.kronecker_apply, Matrix.one_apply, ha, hb, hg, hca]

private lemma controlled_kronecker_one_submatrix_twoSlot_adj {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (U_post' : Matrix α α ℂ) (cond₁ cond₂ : α → Bool) (O₁' O₂' : Matrix β β ℂ) :
    controlled (Matrix.kronecker
      (condOp cond₁ O₁' * condOp cond₂ O₂' * Matrix.kronecker U_post' (1 : Matrix β β ℂ))
      (1 : Matrix γ γ ℂ)) =
      (condOp (fun p : Bool × α => p.1 && cond₁ p.2) (Matrix.kronecker O₁' (1 : Matrix γ γ ℂ)) *
        condOp (fun p : Bool × α => p.1 && cond₂ p.2) (Matrix.kronecker O₂' (1 : Matrix γ γ ℂ)) *
        Matrix.kronecker (controlled U_post') (1 : Matrix (β × γ) (β × γ) ℂ)).submatrix
          ((Equiv.prodCongr (Equiv.refl Bool) (Equiv.prodAssoc α β γ)).trans
            (Equiv.prodAssoc Bool α (β × γ)).symm)
          ((Equiv.prodCongr (Equiv.refl Bool) (Equiv.prodAssoc α β γ)).trans
            (Equiv.prodAssoc Bool α (β × γ)).symm) := by
  have h1 : Matrix.kronecker
      (condOp cond₁ O₁' * condOp cond₂ O₂' * Matrix.kronecker U_post' (1 : Matrix β β ℂ))
      (1 : Matrix γ γ ℂ) =
      Matrix.kronecker (condOp cond₁ O₁') (1 : Matrix γ γ ℂ) *
      Matrix.kronecker (condOp cond₂ O₂') (1 : Matrix γ γ ℂ) *
      Matrix.kronecker (Matrix.kronecker U_post' (1 : Matrix β β ℂ)) (1 : Matrix γ γ ℂ) := by
    rw [kronecker_mul_one, kronecker_mul_one]
  rw [h1, controlled_mul_matrix, controlled_mul_matrix]
  set E := (Equiv.prodCongr (Equiv.refl Bool) (Equiv.prodAssoc α β γ)).trans
    (Equiv.prodAssoc Bool α (β × γ)).symm
  rw [← Matrix.submatrix_mul_equiv _ _ E E E, ← Matrix.submatrix_mul_equiv _ _ E E E]
  congr 1
  · congr 1
    · ext ⟨c₁, ⟨a₁, b₁⟩, g₁⟩ ⟨c₂, ⟨a₂, b₂⟩, g₂⟩
      cases c₁ <;> cases c₂ <;>
        by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> by_cases hg : g₁ = g₂ <;>
        by_cases hca : cond₁ a₂ <;>
        simp [E, controlled, condOp, Matrix.kronecker_apply, Matrix.one_apply, ha, hb, hg, hca]
    · ext ⟨c₁, ⟨a₁, b₁⟩, g₁⟩ ⟨c₂, ⟨a₂, b₂⟩, g₂⟩
      cases c₁ <;> cases c₂ <;>
        by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> by_cases hg : g₁ = g₂ <;>
        by_cases hca : cond₂ a₂ <;>
        simp [E, controlled, condOp, Matrix.kronecker_apply, Matrix.one_apply, ha, hb, hg, hca]
  · ext ⟨c₁, ⟨a₁, b₁⟩, g₁⟩ ⟨c₂, ⟨a₂, b₂⟩, g₂⟩
    cases c₁ <;> cases c₂ <;>
      by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> by_cases hg : g₁ = g₂ <;>
      simp [E, controlled, Matrix.kronecker_apply, Matrix.one_apply, ha, hb, hg]

private lemma star_submatrix_twoSlot {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (U_post : Matrix α α ℂ) (cond₁ cond₂ : α → Bool) (O₁ O₂ : Matrix β β ℂ) :
    star (Matrix.kronecker U_post (1 : Matrix β β ℂ) * condOp cond₂ O₂ * condOp cond₁ O₁) =
      condOp cond₁ (star O₁) * condOp cond₂ (star O₂) *
        Matrix.kronecker (star U_post) (1 : Matrix β β ℂ) := by
  have hstar_kron : star (Matrix.kronecker U_post (1 : Matrix β β ℂ)) =
      Matrix.kronecker (star U_post) (1 : Matrix β β ℂ) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp [Matrix.star_apply]
    by_cases hb : b₁ = b₂
    · simp [Matrix.one_apply, hb]
    · simp [Matrix.one_apply, hb, Ne.symm hb]
  rw [StarMul.star_mul, StarMul.star_mul, condOp_star, condOp_star, hstar_kron, Matrix.mul_assoc]

private lemma controlled_star {κ : Type*} [DecidableEq κ] (M : Matrix κ κ ℂ) :
    controlled (star M) = star (controlled M) := by
  ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
  cases a₁ <;> cases a₂
  · by_cases hx : x₁ = x₂
    · simp [controlled, Matrix.star_apply, Matrix.one_apply, hx]
    · simp [controlled, Matrix.star_apply, Matrix.one_apply, hx, Ne.symm hx]
  · simp [controlled, Matrix.star_apply]
  · simp [controlled, Matrix.star_apply]
  · simp [controlled, Matrix.star_apply]

private lemma controlled_submatrix {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (M : Matrix κ κ ℂ) :
    controlled (M.submatrix e e) =
      (controlled M).submatrix (Equiv.prodCongr (Equiv.refl Bool) e)
        (Equiv.prodCongr (Equiv.refl Bool) e) := by
  ext ⟨a₁, i₁⟩ ⟨a₂, i₂⟩
  cases a₁ <;> cases a₂
  · simp [controlled, Matrix.one_apply, e.injective.eq_iff]
  · simp [controlled]
  · simp [controlled]
  · simp [controlled]

private lemma star_submatrix {ι κ : Type*} (e : ι ≃ κ) (M : Matrix κ κ ℂ) :
    star (M.submatrix e e) = (star M).submatrix e e := rfl

private def e0StepEquiv {N I_H w_H : ℕ} (hN : 0 < N) (b w : ℕ)
    (e_H : Fin I_H ≃ Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N)) × Fin w_H) :
    Fin I_H ≃ (Bool × Bool) × (OptimalQLSP.OracleRegisters N b w 0 × Fin w_H) :=
  e_H.trans ((Equiv.prodCongr (e0Equiv hN) (Equiv.refl (Fin w_H))).trans
    (Equiv.prodAssoc (Bool × Bool) (OptimalQLSP.OracleRegisters N b w 0) (Fin w_H)))

private def ec0StepEquiv {N I_H w_H : ℕ} (hN : 0 < N) (b w : ℕ)
    (e_H : Fin I_H ≃ Bool × (Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N)) × Fin w_H)) :
    Fin I_H ≃ (Bool × (Bool × Bool)) × (OptimalQLSP.OracleRegisters N b w 0 × Fin w_H) :=
  e_H.trans ((Equiv.prodCongr (Equiv.refl Bool)
    ((Equiv.prodCongr (e0Equiv hN) (Equiv.refl (Fin w_H))).trans
      (Equiv.prodAssoc (Bool × Bool) (OptimalQLSP.OracleRegisters N b w 0) (Fin w_H)))).trans
    (Equiv.prodAssoc Bool (Bool × Bool) (OptimalQLSP.OracleRegisters N b w 0 × Fin w_H)).symm)

private def e1StepEquiv {N b I_H w_H : ℕ} (hN : 0 < N) (w : ℕ)
    (e_H : Fin I_H ≃ Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N) + (b + 1)) × Fin w_H) :
    Fin I_H ≃ (Bool × Bool × Bool) × (OptimalQLSP.OracleRegisters N b w 1 × Fin w_H) :=
  e_H.trans ((Equiv.prodCongr (e1Equiv hN b) (Equiv.refl (Fin w_H))).trans
    (Equiv.prodAssoc (Bool × Bool × Bool) (OptimalQLSP.OracleRegisters N b w 1) (Fin w_H)))

private def ec1StepEquiv {N b I_H w_H : ℕ} (hN : 0 < N) (w : ℕ)
    (e_H : Fin I_H ≃ Bool × (Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N) + (b + 1)) × Fin w_H)) :
    Fin I_H ≃ (Bool × (Bool × Bool × Bool)) × (OptimalQLSP.OracleRegisters N b w 1 × Fin w_H) :=
  e_H.trans ((Equiv.prodCongr (Equiv.refl Bool)
    ((Equiv.prodCongr (e1Equiv hN b) (Equiv.refl (Fin w_H))).trans
      (Equiv.prodAssoc (Bool × Bool × Bool) (OptimalQLSP.OracleRegisters N b w 1) (Fin w_H)))).trans
    (Equiv.prodAssoc Bool (Bool × Bool × Bool) (OptimalQLSP.OracleRegisters N b w 1 × Fin w_H)).symm)

private def e4StepEquivClean {N w I_H w_H : ℕ} (hN : 0 < N) (b : ℕ)
    (e_H : Fin I_H ≃ Qubits (Nat.clog 2 (2 * N) + w) × Fin w_H) :
    Fin (I_H * 2) ≃ OptimalQLSP.OracleRegisters N b w 4 × Fin (4 * w_H) :=
  let e_H' : Fin I_H ≃ (Bool × OptimalQLSP.OracleRegisters N b w 4) × Fin w_H :=
    e_H.trans (Equiv.prodCongr (e4Equiv hN w) (Equiv.refl (Fin w_H)))
  (eIOf I_H).trans
    ((Equiv.prodCongr e_H' (Equiv.refl Bool)).trans
      ⟨fun ⟨⟨⟨b4, r⟩, wh⟩, anc⟩ =>
        (r, finProdFinEquiv (boolPairEquiv (b4, anc), wh)),
       fun ⟨r, fw⟩ =>
        let p := finProdFinEquiv.symm fw
        let ba := boolPairEquiv.symm p.1
        (((ba.1, r), p.2), ba.2),
       fun ⟨⟨⟨b4, r⟩, wh⟩, anc⟩ => by simp,
       fun ⟨r, fw⟩ => by
         dsimp
         rw [boolPairEquiv.apply_symm_apply, finProdFinEquiv.apply_symm_apply]⟩)

private def ec4StepEquivClean {N w I_H w_H : ℕ} (hN : 0 < N) (b : ℕ)
    (e_H : Fin I_H ≃ Bool × (Qubits (Nat.clog 2 (2 * N) + w) × Fin w_H)) :
    Fin (I_H * 2) ≃ Bool × (OptimalQLSP.OracleRegisters N b w 4 × Fin (4 * w_H)) :=
  let e_H' : Fin I_H ≃ Bool × ((Bool × OptimalQLSP.OracleRegisters N b w 4) × Fin w_H) :=
    e_H.trans (Equiv.prodCongr (Equiv.refl Bool)
      (Equiv.prodCongr (e4Equiv hN w) (Equiv.refl (Fin w_H))))
  (eIOf I_H).trans
    ((Equiv.prodCongr e_H' (Equiv.refl Bool)).trans
      ⟨fun ⟨⟨c, ⟨⟨b4, r⟩, wh⟩⟩, anc⟩ =>
        (c, r, finProdFinEquiv (boolPairEquiv (b4, anc), wh)),
       fun ⟨c, r, fw⟩ =>
        let p := finProdFinEquiv.symm fw
        let ba := boolPairEquiv.symm p.1
        ((c, ((ba.1, r), p.2)), ba.2),
       fun ⟨⟨c, ⟨⟨b4, r⟩, wh⟩⟩, anc⟩ => by simp,
       fun ⟨c, r, fw⟩ => by
         dsimp
         rw [boolPairEquiv.apply_symm_apply, finProdFinEquiv.apply_symm_apply]⟩)

private def compileQuery {N b w I_H : ℕ} (hN : 0 < N) (k : Fin 5) (adj : Bool) (w_H : ℕ)
    (layout_step : Fin I_H ≃ OptimalQLSP.OracleRegisters (2 * N) (b + 1) w k × Fin w_H) :
    FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (Fin (I_H * 2)) :=
  match k, layout_step with
  | ⟨0, _⟩, layout_step =>
      compileTwoSlot 0 2 adj (e0StepEquiv hN b w layout_step) (e0StepEquiv hN b w layout_step)
        boolPairEquiv (fun p => !p.1 && !p.2) (fun p => p.1 && !p.2)
        ⟨permMat swapTagEquiv, permMat_mem_unitary _⟩
  | ⟨1, _⟩, layout_step =>
      compileTwoSlot 1 3 adj (e1StepEquiv hN w layout_step) (e1StepEquiv hN w layout_step)
        boolTripleEquiv (fun p => !p.1 && p.2.1) (fun p => p.1 && !p.2.1)
        ⟨permMat flipZ0Equiv, permMat_mem_unitary _⟩
  | ⟨2, _⟩, layout_step =>
      compileTwoSlot 0 2 adj (e0StepEquiv hN b w layout_step) (e0StepEquiv hN b w layout_step)
        boolPairEquiv (fun p => !p.1 && !p.2) (fun p => p.1 && !p.2)
        ⟨permMat swapTagEquiv, permMat_mem_unitary _⟩
  | ⟨3, _⟩, layout_step =>
      compileTwoSlot 1 3 adj (e1StepEquiv hN w layout_step) (e1StepEquiv hN w layout_step)
        boolTripleEquiv (fun p => !p.1 && p.2.1) (fun p => p.1 && !p.2.1)
        ⟨permMat flipZ0Equiv, permMat_mem_unitary _⟩
  | ⟨4, _⟩, layout_step =>
      [.query 4 adj (4 * w_H) (e4StepEquivClean hN b layout_step)]
  | ⟨n + 5, hk⟩, _ => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 5 n) hk)

private def compileControlledQuery {N b w I_H : ℕ} (hN : 0 < N) (k : Fin 5) (adj : Bool) (w_H : ℕ)
    (layout_step : Fin I_H ≃ Bool × (OptimalQLSP.OracleRegisters (2 * N) (b + 1) w k × Fin w_H)) :
    FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (Fin (I_H * 2)) :=
  match k, layout_step with
  | ⟨0, _⟩, layout_step =>
      compileTwoSlot 0 2 adj (ec0StepEquiv hN b w layout_step) (ec0StepEquiv hN b w layout_step)
        boolTripleEquiv (fun p => p.1 && (!p.2.1 && !p.2.2)) (fun p => p.1 && (p.2.1 && !p.2.2))
        ⟨controlled (permMat swapTagEquiv), controlled_mem_unitary (permMat_mem_unitary _)⟩
  | ⟨1, _⟩, layout_step =>
      compileTwoSlot 1 3 adj (ec1StepEquiv hN w layout_step) (ec1StepEquiv hN w layout_step)
        boolQuadEquiv (fun p => p.1 && (!p.2.1 && p.2.2.1)) (fun p => p.1 && (p.2.1 && !p.2.2.1))
        ⟨controlled (permMat flipZ0Equiv), controlled_mem_unitary (permMat_mem_unitary _)⟩
  | ⟨2, _⟩, layout_step =>
      compileTwoSlot 0 2 adj (ec0StepEquiv hN b w layout_step) (ec0StepEquiv hN b w layout_step)
        boolTripleEquiv (fun p => p.1 && (!p.2.1 && !p.2.2)) (fun p => p.1 && (p.2.1 && !p.2.2))
        ⟨controlled (permMat swapTagEquiv), controlled_mem_unitary (permMat_mem_unitary _)⟩
  | ⟨3, _⟩, layout_step =>
      compileTwoSlot 1 3 adj (ec1StepEquiv hN w layout_step) (ec1StepEquiv hN w layout_step)
        boolQuadEquiv (fun p => p.1 && (!p.2.1 && p.2.2.1)) (fun p => p.1 && (p.2.1 && !p.2.2.1))
        ⟨controlled (permMat flipZ0Equiv), controlled_mem_unitary (permMat_mem_unitary _)⟩
  | ⟨4, _⟩, layout_step =>
      [.controlledQuery 4 rfl adj (4 * w_H) (ec4StepEquivClean hN b layout_step)]
  | ⟨n + 5, hk⟩, _ => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 5 n) hk)

private def compileStep {N b w I_H : ℕ} (hN : 0 < N) :
    FiniteOracleStep (OptimalQLSP.OracleRegisters (2 * N) (b + 1) w) (fun _ => true) (Fin I_H) →
    FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (Fin (I_H * 2))
  | .known U => [.known ⟨liftKnownU U, liftKnownU_mem_unitary U.prop⟩]
  | .query k adj w_H layout_step => compileQuery hN k adj w_H layout_step
  | .controlledQuery k _ adj w_H layout_step => compileControlledQuery hN k adj w_H layout_step

private lemma compileStep_weight {N b w I_H : ℕ} (hN : 0 < N)
    (step : FiniteOracleStep (OptimalQLSP.OracleRegisters (2 * N) (b + 1) w)
      (fun _ => true) (Fin I_H))
    (weight : Fin 5 → ℕ) (hw4 : weight 4 = 0)
    (hw02 : weight 0 + weight 2 = 2 * weight 0 ∧ weight 2 = weight 0)
    (hw13 : weight 1 + weight 3 = 2 * weight 1 ∧ weight 3 = weight 1) :
    ((compileStep hN step).map (stepWeight weight)).sum = 2 * stepWeight weight step := by
  cases step with
  | known U => simp [compileStep, stepWeight]
  | query k adj w_H layout_step =>
      rcases k with ⟨kval, hk⟩
      rcases (by omega : kval = 0 ∨ kval = 1 ∨ kval = 2 ∨ kval = 3 ∨ kval = 4) with
        rfl | rfl | rfl | rfl | rfl
      · dsimp only [compileStep, compileQuery, stepWeight]
        let layout' : Fin I_H ≃ Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N)) × Fin w_H :=
          layout_step
        exact (compileTwoSlot_weight 0 2 adj (e0StepEquiv hN b w layout')
          (e0StepEquiv hN b w layout') boolPairEquiv
          (fun p => !p.1 && !p.2) (fun p => p.1 && !p.2)
          ⟨permMat swapTagEquiv, permMat_mem_unitary _⟩ weight).trans
          (by rw [show (⟨0, hk⟩ : Fin 5) = 0 from rfl]; omega)
      · dsimp only [compileStep, compileQuery, stepWeight]
        let layout' : Fin I_H ≃
            Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N) + (b + 1)) × Fin w_H :=
          layout_step
        exact (compileTwoSlot_weight 1 3 adj (e1StepEquiv hN w layout')
          (e1StepEquiv hN w layout') boolTripleEquiv
          (fun p => !p.1 && p.2.1) (fun p => p.1 && !p.2.1)
          ⟨permMat flipZ0Equiv, permMat_mem_unitary _⟩ weight).trans
          (by rw [show (⟨1, hk⟩ : Fin 5) = 1 from rfl]; omega)
      · dsimp only [compileStep, compileQuery, stepWeight]
        let layout' : Fin I_H ≃ Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N)) × Fin w_H :=
          layout_step
        exact (compileTwoSlot_weight 0 2 adj (e0StepEquiv hN b w layout')
          (e0StepEquiv hN b w layout') boolPairEquiv
          (fun p => !p.1 && !p.2) (fun p => p.1 && !p.2)
          ⟨permMat swapTagEquiv, permMat_mem_unitary _⟩ weight).trans
          (by rw [show (⟨2, hk⟩ : Fin 5) = 2 from rfl]; omega)
      · dsimp only [compileStep, compileQuery, stepWeight]
        let layout' : Fin I_H ≃
            Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N) + (b + 1)) × Fin w_H :=
          layout_step
        exact (compileTwoSlot_weight 1 3 adj (e1StepEquiv hN w layout')
          (e1StepEquiv hN w layout') boolTripleEquiv
          (fun p => !p.1 && p.2.1) (fun p => p.1 && !p.2.1)
          ⟨permMat flipZ0Equiv, permMat_mem_unitary _⟩ weight).trans
          (by rw [show (⟨3, hk⟩ : Fin 5) = 3 from rfl]; omega)
      · dsimp only [compileStep, compileQuery]; simp [stepWeight, hw4]
  | controlledQuery k _ adj w_H layout_step =>
      rcases k with ⟨kval, hk⟩
      rcases (by omega : kval = 0 ∨ kval = 1 ∨ kval = 2 ∨ kval = 3 ∨ kval = 4) with
        rfl | rfl | rfl | rfl | rfl
      · dsimp only [compileStep, compileControlledQuery, stepWeight]
        let layout' : Fin I_H ≃
            Bool × (Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N)) × Fin w_H) :=
          layout_step
        exact (compileTwoSlot_weight 0 2 adj (ec0StepEquiv hN b w layout')
          (ec0StepEquiv hN b w layout') boolTripleEquiv
          (fun p => p.1 && (!p.2.1 && !p.2.2)) (fun p => p.1 && (p.2.1 && !p.2.2))
          ⟨controlled (permMat swapTagEquiv), controlled_mem_unitary (permMat_mem_unitary _)⟩
          weight).trans (by rw [show (⟨0, hk⟩ : Fin 5) = 0 from rfl]; omega)
      · dsimp only [compileStep, compileControlledQuery, stepWeight]
        let layout' : Fin I_H ≃
            Bool × (Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N) + (b + 1)) × Fin w_H) :=
          layout_step
        exact (compileTwoSlot_weight 1 3 adj (ec1StepEquiv hN w layout')
          (ec1StepEquiv hN w layout') boolQuadEquiv
          (fun p => p.1 && (!p.2.1 && p.2.2.1)) (fun p => p.1 && (p.2.1 && !p.2.2.1))
          ⟨controlled (permMat flipZ0Equiv), controlled_mem_unitary (permMat_mem_unitary _)⟩
          weight).trans (by rw [show (⟨1, hk⟩ : Fin 5) = 1 from rfl]; omega)
      · dsimp only [compileStep, compileControlledQuery, stepWeight]
        let layout' : Fin I_H ≃
            Bool × (Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N)) × Fin w_H) :=
          layout_step
        exact (compileTwoSlot_weight 0 2 adj (ec0StepEquiv hN b w layout')
          (ec0StepEquiv hN b w layout') boolTripleEquiv
          (fun p => p.1 && (!p.2.1 && !p.2.2)) (fun p => p.1 && (p.2.1 && !p.2.2))
          ⟨controlled (permMat swapTagEquiv), controlled_mem_unitary (permMat_mem_unitary _)⟩
          weight).trans (by rw [show (⟨2, hk⟩ : Fin 5) = 2 from rfl]; omega)
      · dsimp only [compileStep, compileControlledQuery, stepWeight]
        let layout' : Fin I_H ≃
            Bool × (Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N) + (b + 1)) × Fin w_H) :=
          layout_step
        exact (compileTwoSlot_weight 1 3 adj (ec1StepEquiv hN w layout')
          (ec1StepEquiv hN w layout') boolQuadEquiv
          (fun p => p.1 && (!p.2.1 && p.2.2.1)) (fun p => p.1 && (p.2.1 && !p.2.2.1))
          ⟨controlled (permMat flipZ0Equiv), controlled_mem_unitary (permMat_mem_unitary _)⟩
          weight).trans (by rw [show (⟨3, hk⟩ : Fin 5) = 3 from rfl]; omega)
      · dsimp only [compileStep, compileControlledQuery]; simp [stepWeight, hw4]

private lemma compileQuery_preserves_02 {N b w I_H w_H : ℕ} (hN : 0 < N)
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (adj : Bool)
    (layout_step : Fin I_H ≃ Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N)) × Fin w_H) :
    PreservesFalseSlice
      ((compileTwoSlot 0 2 adj (e0StepEquiv hN b w layout_step) (e0StepEquiv hN b w layout_step)
        boolPairEquiv (fun p => !p.1 && !p.2) (fun p => p.1 && !p.2)
        ⟨permMat swapTagEquiv, permMat_mem_unitary _⟩).unitary O)
      ((Matrix.kronecker (if adj then star (simO0 hN (O 0) (O 2)) else simO0 hN (O 0) (O 2))
        (1 : Matrix (Fin w_H) (Fin w_H) ℂ)).submatrix layout_step layout_step) := by
  let O0' : Matrix (Qubits (Nat.clog 2 N + Nat.clog 2 N))
      (Qubits (Nat.clog 2 N + Nat.clog 2 N)) ℂ := O 0
  let O2' : Matrix (Qubits (Nat.clog 2 N + Nat.clog 2 N))
      (Qubits (Nat.clog 2 N + Nat.clog 2 N)) ℂ := O 2
  let e_q : Fin I_H ≃ (Bool × Bool) × (Qubits (Nat.clog 2 N + Nat.clog 2 N) × Fin w_H) :=
    e0StepEquiv hN b w layout_step
  have hbase := compileTwoSlot_preserves O 0 2 adj (e0StepEquiv hN b w layout_step)
    (e0StepEquiv hN b w layout_step) boolPairEquiv
    (fun p => !p.1 && !p.2) (fun p => p.1 && !p.2)
    ⟨permMat swapTagEquiv, permMat_mem_unitary _⟩
  refine Eq.subst (motive := fun M => PreservesFalseSlice _ M) ?_ hbase
  have hsim0 : simO0 hN O0' O2' =
      (Matrix.kronecker (permMat swapTagEquiv)
          (1 : Matrix (Qubits (Nat.clog 2 N + Nat.clog 2 N))
            (Qubits (Nat.clog 2 N + Nat.clog 2 N)) ℂ) *
        condOp (fun p : Bool × Bool => p.1 && !p.2) O2' *
        condOp (fun p : Bool × Bool => !p.1 && !p.2) O0').submatrix
        (e0Equiv hN) (e0Equiv hN) := rfl
  cases adj
  · simp only [Bool.false_eq_true, ↓reduceIte]
    change (Matrix.kronecker (permMat swapTagEquiv)
          (1 : Matrix (Qubits (Nat.clog 2 N + Nat.clog 2 N) × Fin w_H) _ ℂ)).submatrix e_q e_q *
        (condOp (fun p : Bool × Bool => p.1 && !p.2)
          (Matrix.kronecker O2' (1 : Matrix (Fin w_H) (Fin w_H) ℂ))).submatrix e_q e_q *
        (condOp (fun p : Bool × Bool => !p.1 && !p.2)
          (Matrix.kronecker O0' (1 : Matrix (Fin w_H) (Fin w_H) ℂ))).submatrix e_q e_q =
      (Matrix.kronecker (simO0 hN O0' O2') (1 : Matrix (Fin w_H) (Fin w_H) ℂ)).submatrix
        layout_step layout_step
    rw [hsim0, Matrix.submatrix_mul_equiv _ _ e_q e_q e_q,
      Matrix.submatrix_mul_equiv _ _ e_q e_q e_q,
      submatrix_kronecker_one (e0Equiv hN), kronecker_one_submatrix_twoSlot]
    simp only [Matrix.submatrix_submatrix]
    congr 2 <;> (funext x; rfl)
  · simp only [↓reduceIte]
    change (condOp (fun p : Bool × Bool => !p.1 && !p.2)
          (Matrix.kronecker (star O0') (1 : Matrix (Fin w_H) (Fin w_H) ℂ))).submatrix e_q e_q *
        (condOp (fun p : Bool × Bool => p.1 && !p.2)
          (Matrix.kronecker (star O2') (1 : Matrix (Fin w_H) (Fin w_H) ℂ))).submatrix e_q e_q *
        (Matrix.kronecker (star (permMat swapTagEquiv))
          (1 : Matrix (Qubits (Nat.clog 2 N + Nat.clog 2 N) × Fin w_H) _ ℂ)).submatrix e_q e_q =
      (Matrix.kronecker (star (simO0 hN O0' O2')) (1 : Matrix (Fin w_H) (Fin w_H) ℂ)).submatrix
        layout_step layout_step
    rw [hsim0, Matrix.submatrix_mul_equiv _ _ e_q e_q e_q,
      Matrix.submatrix_mul_equiv _ _ e_q e_q e_q,
      star_submatrix, star_submatrix_twoSlot, submatrix_kronecker_one (e0Equiv hN),
      kronecker_one_submatrix_twoSlot_adj]
    simp only [Matrix.submatrix_submatrix]
    congr 2 <;> (funext x; rfl)

private lemma compileQuery_preserves_13 {N b w I_H w_H : ℕ} (hN : 0 < N)
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (adj : Bool)
    (layout_step : Fin I_H ≃ Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N) + (b + 1)) × Fin w_H) :
    PreservesFalseSlice
      ((compileTwoSlot 1 3 adj (e1StepEquiv hN w layout_step) (e1StepEquiv hN w layout_step)
        boolTripleEquiv (fun p => !p.1 && p.2.1) (fun p => p.1 && !p.2.1)
        ⟨permMat flipZ0Equiv, permMat_mem_unitary _⟩).unitary O)
      ((Matrix.kronecker (if adj then star (simO1 hN (O 1) (O 3)) else simO1 hN (O 1) (O 3))
        (1 : Matrix (Fin w_H) (Fin w_H) ℂ)).submatrix layout_step layout_step) := by
  let O1' : Matrix (Qubits (Nat.clog 2 N + Nat.clog 2 N + b))
      (Qubits (Nat.clog 2 N + Nat.clog 2 N + b)) ℂ := O 1
  let O3' : Matrix (Qubits (Nat.clog 2 N + Nat.clog 2 N + b))
      (Qubits (Nat.clog 2 N + Nat.clog 2 N + b)) ℂ := O 3
  let e_q : Fin I_H ≃ (Bool × Bool × Bool) ×
      (Qubits (Nat.clog 2 N + Nat.clog 2 N + b) × Fin w_H) :=
    e1StepEquiv hN w layout_step
  have hbase := compileTwoSlot_preserves O 1 3 adj (e1StepEquiv hN w layout_step)
    (e1StepEquiv hN w layout_step) boolTripleEquiv
    (fun p => !p.1 && p.2.1) (fun p => p.1 && !p.2.1)
    ⟨permMat flipZ0Equiv, permMat_mem_unitary _⟩
  refine Eq.subst (motive := fun M => PreservesFalseSlice _ M) ?_ hbase
  have hsim1 : simO1 hN O1' O3' =
      (Matrix.kronecker (permMat flipZ0Equiv)
          (1 : Matrix (Qubits (Nat.clog 2 N + Nat.clog 2 N + b))
            (Qubits (Nat.clog 2 N + Nat.clog 2 N + b)) ℂ) *
        condOp (fun p : Bool × Bool × Bool => p.1 && !p.2.1) O3' *
        condOp (fun p : Bool × Bool × Bool => !p.1 && p.2.1) O1').submatrix
        (e1Equiv hN b) (e1Equiv hN b) := rfl
  cases adj
  · simp only [Bool.false_eq_true, ↓reduceIte]
    change (Matrix.kronecker (permMat flipZ0Equiv)
          (1 : Matrix (Qubits (Nat.clog 2 N + Nat.clog 2 N + b) × Fin w_H) _ ℂ)).submatrix e_q e_q *
        (condOp (fun p : Bool × Bool × Bool => p.1 && !p.2.1)
          (Matrix.kronecker O3' (1 : Matrix (Fin w_H) (Fin w_H) ℂ))).submatrix e_q e_q *
        (condOp (fun p : Bool × Bool × Bool => !p.1 && p.2.1)
          (Matrix.kronecker O1' (1 : Matrix (Fin w_H) (Fin w_H) ℂ))).submatrix e_q e_q =
      (Matrix.kronecker (simO1 hN O1' O3') (1 : Matrix (Fin w_H) (Fin w_H) ℂ)).submatrix
        layout_step layout_step
    rw [hsim1, Matrix.submatrix_mul_equiv _ _ e_q e_q e_q,
      Matrix.submatrix_mul_equiv _ _ e_q e_q e_q,
      submatrix_kronecker_one (e1Equiv hN b), kronecker_one_submatrix_twoSlot]
    simp only [Matrix.submatrix_submatrix]
    congr 2 <;> (funext x; rfl)
  · simp only [↓reduceIte]
    change (condOp (fun p : Bool × Bool × Bool => !p.1 && p.2.1)
          (Matrix.kronecker (star O1') (1 : Matrix (Fin w_H) (Fin w_H) ℂ))).submatrix e_q e_q *
        (condOp (fun p : Bool × Bool × Bool => p.1 && !p.2.1)
          (Matrix.kronecker (star O3') (1 : Matrix (Fin w_H) (Fin w_H) ℂ))).submatrix e_q e_q *
        (Matrix.kronecker (star (permMat flipZ0Equiv))
          (1 : Matrix (Qubits (Nat.clog 2 N + Nat.clog 2 N + b) × Fin w_H) _ ℂ)).submatrix e_q e_q =
      (Matrix.kronecker (star (simO1 hN O1' O3')) (1 : Matrix (Fin w_H) (Fin w_H) ℂ)).submatrix
        layout_step layout_step
    rw [hsim1, Matrix.submatrix_mul_equiv _ _ e_q e_q e_q,
      Matrix.submatrix_mul_equiv _ _ e_q e_q e_q,
      star_submatrix, star_submatrix_twoSlot, submatrix_kronecker_one (e1Equiv hN b),
      kronecker_one_submatrix_twoSlot_adj]
    simp only [Matrix.submatrix_submatrix]
    congr 2 <;> (funext x; rfl)

private lemma compileControlledQuery_preserves_02 {N b w I_H w_H : ℕ} (hN : 0 < N)
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (adj : Bool)
    (layout_step : Fin I_H ≃ Bool × (Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N)) × Fin w_H)) :
    PreservesFalseSlice
      ((compileTwoSlot 0 2 adj (ec0StepEquiv hN b w layout_step) (ec0StepEquiv hN b w layout_step)
        boolTripleEquiv (fun p => p.1 && (!p.2.1 && !p.2.2)) (fun p => p.1 && (p.2.1 && !p.2.2))
        ⟨controlled (permMat swapTagEquiv), controlled_mem_unitary (permMat_mem_unitary _)⟩).unitary O)
      ((controlled (Matrix.kronecker (if adj then star (simO0 hN (O 0) (O 2)) else simO0 hN (O 0) (O 2))
        (1 : Matrix (Fin w_H) (Fin w_H) ℂ))).submatrix layout_step layout_step) := by
  let O0' : Matrix (Qubits (Nat.clog 2 N + Nat.clog 2 N))
      (Qubits (Nat.clog 2 N + Nat.clog 2 N)) ℂ := O 0
  let O2' : Matrix (Qubits (Nat.clog 2 N + Nat.clog 2 N))
      (Qubits (Nat.clog 2 N + Nat.clog 2 N)) ℂ := O 2
  let e_q : Fin I_H ≃ (Bool × (Bool × Bool)) ×
      (Qubits (Nat.clog 2 N + Nat.clog 2 N) × Fin w_H) :=
    ec0StepEquiv hN b w layout_step
  have hbase := compileTwoSlot_preserves O 0 2 adj (ec0StepEquiv hN b w layout_step)
    (ec0StepEquiv hN b w layout_step) boolTripleEquiv
    (fun p => p.1 && (!p.2.1 && !p.2.2)) (fun p => p.1 && (p.2.1 && !p.2.2))
    ⟨controlled (permMat swapTagEquiv), controlled_mem_unitary (permMat_mem_unitary _)⟩
  refine Eq.subst (motive := fun M => PreservesFalseSlice _ M) ?_ hbase
  have hsim0 : simO0 hN O0' O2' =
      (Matrix.kronecker (permMat swapTagEquiv)
          (1 : Matrix (Qubits (Nat.clog 2 N + Nat.clog 2 N))
            (Qubits (Nat.clog 2 N + Nat.clog 2 N)) ℂ) *
        condOp (fun p : Bool × Bool => p.1 && !p.2) O2' *
        condOp (fun p : Bool × Bool => !p.1 && !p.2) O0').submatrix
        (e0Equiv hN) (e0Equiv hN) := rfl
  cases adj
  · simp only [Bool.false_eq_true, ↓reduceIte]
    change (Matrix.kronecker (controlled (permMat swapTagEquiv))
          (1 : Matrix (Qubits (Nat.clog 2 N + Nat.clog 2 N) × Fin w_H) _ ℂ)).submatrix e_q e_q *
        (condOp (fun p : Bool × (Bool × Bool) => p.1 && (p.2.1 && !p.2.2))
          (Matrix.kronecker O2' (1 : Matrix (Fin w_H) (Fin w_H) ℂ))).submatrix e_q e_q *
        (condOp (fun p : Bool × (Bool × Bool) => p.1 && (!p.2.1 && !p.2.2))
          (Matrix.kronecker O0' (1 : Matrix (Fin w_H) (Fin w_H) ℂ))).submatrix e_q e_q =
      (controlled (Matrix.kronecker (simO0 hN O0' O2')
        (1 : Matrix (Fin w_H) (Fin w_H) ℂ))).submatrix layout_step layout_step
    rw [hsim0, Matrix.submatrix_mul_equiv _ _ e_q e_q e_q,
      Matrix.submatrix_mul_equiv _ _ e_q e_q e_q,
      submatrix_kronecker_one (e0Equiv hN), controlled_submatrix,
      controlled_kronecker_one_submatrix_twoSlot]
    simp only [Matrix.submatrix_submatrix]
    congr 2 <;> (funext x; rfl)
  · simp only [↓reduceIte]
    change (condOp (fun p : Bool × (Bool × Bool) => p.1 && (!p.2.1 && !p.2.2))
          (Matrix.kronecker (star O0') (1 : Matrix (Fin w_H) (Fin w_H) ℂ))).submatrix e_q e_q *
        (condOp (fun p : Bool × (Bool × Bool) => p.1 && (p.2.1 && !p.2.2))
          (Matrix.kronecker (star O2') (1 : Matrix (Fin w_H) (Fin w_H) ℂ))).submatrix e_q e_q *
        (Matrix.kronecker (star (controlled (permMat swapTagEquiv)))
          (1 : Matrix (Qubits (Nat.clog 2 N + Nat.clog 2 N) × Fin w_H) _ ℂ)).submatrix e_q e_q =
      (controlled (Matrix.kronecker (star (simO0 hN O0' O2'))
        (1 : Matrix (Fin w_H) (Fin w_H) ℂ))).submatrix layout_step layout_step
    rw [hsim0, Matrix.submatrix_mul_equiv _ _ e_q e_q e_q,
      Matrix.submatrix_mul_equiv _ _ e_q e_q e_q,
      star_submatrix, star_submatrix_twoSlot, submatrix_kronecker_one (e0Equiv hN),
      controlled_submatrix, controlled_kronecker_one_submatrix_twoSlot_adj, controlled_star]
    simp only [Matrix.submatrix_submatrix]
    congr 2 <;> (funext x; rfl)

private lemma compileControlledQuery_preserves_13 {N b w I_H w_H : ℕ} (hN : 0 < N)
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (adj : Bool)
    (layout_step : Fin I_H ≃ Bool × (Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N) + (b + 1)) × Fin w_H)) :
    PreservesFalseSlice
      ((compileTwoSlot 1 3 adj (ec1StepEquiv hN w layout_step) (ec1StepEquiv hN w layout_step)
        boolQuadEquiv (fun p => p.1 && (!p.2.1 && p.2.2.1)) (fun p => p.1 && (p.2.1 && !p.2.2.1))
        ⟨controlled (permMat flipZ0Equiv), controlled_mem_unitary (permMat_mem_unitary _)⟩).unitary O)
      ((controlled (Matrix.kronecker (if adj then star (simO1 hN (O 1) (O 3)) else simO1 hN (O 1) (O 3))
        (1 : Matrix (Fin w_H) (Fin w_H) ℂ))).submatrix layout_step layout_step) := by
  let O1' : Matrix (Qubits (Nat.clog 2 N + Nat.clog 2 N + b))
      (Qubits (Nat.clog 2 N + Nat.clog 2 N + b)) ℂ := O 1
  let O3' : Matrix (Qubits (Nat.clog 2 N + Nat.clog 2 N + b))
      (Qubits (Nat.clog 2 N + Nat.clog 2 N + b)) ℂ := O 3
  let e_q : Fin I_H ≃ (Bool × (Bool × Bool × Bool)) ×
      (Qubits (Nat.clog 2 N + Nat.clog 2 N + b) × Fin w_H) :=
    ec1StepEquiv hN w layout_step
  have hbase := compileTwoSlot_preserves O 1 3 adj (ec1StepEquiv hN w layout_step)
    (ec1StepEquiv hN w layout_step) boolQuadEquiv
    (fun p => p.1 && (!p.2.1 && p.2.2.1)) (fun p => p.1 && (p.2.1 && !p.2.2.1))
    ⟨controlled (permMat flipZ0Equiv), controlled_mem_unitary (permMat_mem_unitary _)⟩
  refine Eq.subst (motive := fun M => PreservesFalseSlice _ M) ?_ hbase
  have hsim1 : simO1 hN O1' O3' =
      (Matrix.kronecker (permMat flipZ0Equiv)
          (1 : Matrix (Qubits (Nat.clog 2 N + Nat.clog 2 N + b))
            (Qubits (Nat.clog 2 N + Nat.clog 2 N + b)) ℂ) *
        condOp (fun p : Bool × Bool × Bool => p.1 && !p.2.1) O3' *
        condOp (fun p : Bool × Bool × Bool => !p.1 && p.2.1) O1').submatrix
        (e1Equiv hN b) (e1Equiv hN b) := rfl
  cases adj
  · simp only [Bool.false_eq_true, ↓reduceIte]
    change (Matrix.kronecker (controlled (permMat flipZ0Equiv))
          (1 : Matrix (Qubits (Nat.clog 2 N + Nat.clog 2 N + b) × Fin w_H) _ ℂ)).submatrix e_q e_q *
        (condOp (fun p : Bool × (Bool × Bool × Bool) => p.1 && (p.2.1 && !p.2.2.1))
          (Matrix.kronecker O3' (1 : Matrix (Fin w_H) (Fin w_H) ℂ))).submatrix e_q e_q *
        (condOp (fun p : Bool × (Bool × Bool × Bool) => p.1 && (!p.2.1 && p.2.2.1))
          (Matrix.kronecker O1' (1 : Matrix (Fin w_H) (Fin w_H) ℂ))).submatrix e_q e_q =
      (controlled (Matrix.kronecker (simO1 hN O1' O3')
        (1 : Matrix (Fin w_H) (Fin w_H) ℂ))).submatrix layout_step layout_step
    rw [hsim1, Matrix.submatrix_mul_equiv _ _ e_q e_q e_q,
      Matrix.submatrix_mul_equiv _ _ e_q e_q e_q,
      submatrix_kronecker_one (e1Equiv hN b), controlled_submatrix,
      controlled_kronecker_one_submatrix_twoSlot]
    simp only [Matrix.submatrix_submatrix]
    congr 2 <;> (funext x; rfl)
  · simp only [↓reduceIte]
    change (condOp (fun p : Bool × (Bool × Bool × Bool) => p.1 && (!p.2.1 && p.2.2.1))
          (Matrix.kronecker (star O1') (1 : Matrix (Fin w_H) (Fin w_H) ℂ))).submatrix e_q e_q *
        (condOp (fun p : Bool × (Bool × Bool × Bool) => p.1 && (p.2.1 && !p.2.2.1))
          (Matrix.kronecker (star O3') (1 : Matrix (Fin w_H) (Fin w_H) ℂ))).submatrix e_q e_q *
        (Matrix.kronecker (star (controlled (permMat flipZ0Equiv)))
          (1 : Matrix (Qubits (Nat.clog 2 N + Nat.clog 2 N + b) × Fin w_H) _ ℂ)).submatrix e_q e_q =
      (controlled (Matrix.kronecker (star (simO1 hN O1' O3'))
        (1 : Matrix (Fin w_H) (Fin w_H) ℂ))).submatrix layout_step layout_step
    rw [hsim1, Matrix.submatrix_mul_equiv _ _ e_q e_q e_q,
      Matrix.submatrix_mul_equiv _ _ e_q e_q e_q,
      star_submatrix, star_submatrix_twoSlot, submatrix_kronecker_one (e1Equiv hN b),
      controlled_submatrix, controlled_kronecker_one_submatrix_twoSlot_adj, controlled_star]
    simp only [Matrix.submatrix_submatrix]
    congr 2 <;> (funext x; rfl)

private lemma compileQuery_preserves_4 {N b w I_H w_H : ℕ} (hN : 0 < N)
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (adj : Bool)
    (layout_step : Fin I_H ≃ Qubits (Nat.clog 2 (2 * N) + w) × Fin w_H) :
    PreservesFalseSlice
      (FiniteOracleCircuit.unitary
        ([FiniteOracleStep.query (4 : Fin 5) adj (4 * w_H)
          (e4StepEquivClean hN b layout_step)] :
            FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (Fin (I_H * 2))) O)
      ((Matrix.kronecker (if adj then star (simO4 hN (O 4)) else simO4 hN (O 4))
        (1 : Matrix (Fin w_H) (Fin w_H) ℂ)).submatrix layout_step layout_step) := by
  intro s₁ a₁ s₂
  simp only [FiniteOracleCircuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one,
    FiniteOracleStep.mat, Matrix.submatrix_apply]
  rcases hl1 : layout_step s₁ with ⟨q₁, wh₁⟩
  rcases hl2 : layout_step s₂ with ⟨q₂, wh₂⟩
  rcases he1 : e4Equiv hN w q₁ with ⟨b4₁, r₁⟩
  rcases he2 : e4Equiv hN w q₂ with ⟨b4₂, r₂⟩
  let O4' : Matrix (Qubits (Nat.clog 2 N + w)) (Qubits (Nat.clog 2 N + w)) ℂ := O 4
  have hL : e4StepEquivClean hN b layout_step ((eIOf I_H).symm (s₁, a₁)) =
      (r₁, finProdFinEquiv (boolPairEquiv (b4₁, a₁), wh₁)) := by
    dsimp [e4StepEquivClean]
    rw [(eIOf I_H).apply_symm_apply]
    change ((e4Equiv hN w (layout_step s₁).1).2,
        finProdFinEquiv (boolPairEquiv ((e4Equiv hN w (layout_step s₁).1).1, a₁),
          (layout_step s₁).2)) = _
    rw [hl1]; dsimp; rw [he1]
  have hR : e4StepEquivClean hN b layout_step ((eIOf I_H).symm (s₂, false)) =
      (r₂, finProdFinEquiv (boolPairEquiv (b4₂, false), wh₂)) := by
    dsimp [e4StepEquivClean]
    rw [(eIOf I_H).apply_symm_apply]
    change ((e4Equiv hN w (layout_step s₂).1).2,
        finProdFinEquiv (boolPairEquiv ((e4Equiv hN w (layout_step s₂).1).1, false),
          (layout_step s₂).2)) = _
    rw [hl2]; dsimp; rw [he2]
  rw [hL, hR]
  change (if adj then star O4' else O4') r₁ r₂ *
      (1 : Matrix (Fin (4 * w_H)) (Fin (4 * w_H)) ℂ)
        (finProdFinEquiv (boolPairEquiv (b4₁, a₁), wh₁))
        (finProdFinEquiv (boolPairEquiv (b4₂, false), wh₂)) =
    if a₁ = false then
      (if adj then star (simO4 hN O4') else simO4 hN O4') q₁ q₂ *
        (1 : Matrix (Fin w_H) (Fin w_H) ℂ) wh₁ wh₂
    else 0
  simp only [Matrix.one_apply, finProdFinEquiv.injective.eq_iff,
    Prod.mk.injEq, boolPairEquiv.injective.eq_iff]
  have hO4_star : star (simO4 hN O4') =
      (Matrix.kronecker (1 : Matrix Bool Bool ℂ) (star O4')).submatrix (e4Equiv hN w) (e4Equiv hN w) := by
    ext x y
    simp only [simO4, Matrix.star_apply, Matrix.submatrix_apply, Matrix.kronecker,
      Matrix.kroneckerMap_apply, Matrix.one_apply, star_mul']
    cases (e4Equiv hN w x).1 <;> cases (e4Equiv hN w y).1 <;> simp [mul_comm]
  cases a₁
  · simp only [↓reduceIte, Bool.true_eq_false, and_true, true_and]
    cases adj
    · simp only [Bool.false_eq_true, ↓reduceIte, simO4, Matrix.submatrix_apply, he1, he2,
        Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases hb : b4₁ = b4₂ <;> by_cases hw : wh₁ = wh₂ <;> simp [hb, hw]
    · simp only [↓reduceIte, hO4_star, Matrix.submatrix_apply, he1, he2,
        Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases hb : b4₁ = b4₂ <;> by_cases hw : wh₁ = wh₂ <;> simp [hb, hw]
  · simp

private lemma compileControlledQuery_preserves_4 {N b w I_H w_H : ℕ} (hN : 0 < N)
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (adj : Bool)
    (layout_step : Fin I_H ≃ Bool × (Qubits (Nat.clog 2 (2 * N) + w) × Fin w_H)) :
    PreservesFalseSlice
      (FiniteOracleCircuit.unitary
        ([FiniteOracleStep.controlledQuery (4 : Fin 5) rfl adj (4 * w_H)
          (ec4StepEquivClean hN b layout_step)] :
            FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (Fin (I_H * 2))) O)
      ((controlled (Matrix.kronecker (if adj then star (simO4 hN (O 4)) else simO4 hN (O 4))
        (1 : Matrix (Fin w_H) (Fin w_H) ℂ))).submatrix layout_step layout_step) := by
  intro s₁ a₁ s₂
  simp only [FiniteOracleCircuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one,
    FiniteOracleStep.mat, Matrix.submatrix_apply]
  rcases hl1 : layout_step s₁ with ⟨c₁, q₁, wh₁⟩
  rcases hl2 : layout_step s₂ with ⟨c₂, q₂, wh₂⟩
  rcases he1 : e4Equiv hN w q₁ with ⟨b4₁, r₁⟩
  rcases he2 : e4Equiv hN w q₂ with ⟨b4₂, r₂⟩
  let O4' : Matrix (Qubits (Nat.clog 2 N + w)) (Qubits (Nat.clog 2 N + w)) ℂ := O 4
  have hL : ec4StepEquivClean hN b layout_step ((eIOf I_H).symm (s₁, a₁)) =
      (c₁, r₁, finProdFinEquiv (boolPairEquiv (b4₁, a₁), wh₁)) := by
    dsimp [ec4StepEquivClean]
    rw [(eIOf I_H).apply_symm_apply]
    change ((layout_step s₁).1, (e4Equiv hN w (layout_step s₁).2.1).2,
        finProdFinEquiv (boolPairEquiv ((e4Equiv hN w (layout_step s₁).2.1).1, a₁),
          (layout_step s₁).2.2)) = _
    rw [hl1]; dsimp; rw [he1]
  have hR : ec4StepEquivClean hN b layout_step ((eIOf I_H).symm (s₂, false)) =
      (c₂, r₂, finProdFinEquiv (boolPairEquiv (b4₂, false), wh₂)) := by
    dsimp [ec4StepEquivClean]
    rw [(eIOf I_H).apply_symm_apply]
    change ((layout_step s₂).1, (e4Equiv hN w (layout_step s₂).2.1).2,
        finProdFinEquiv (boolPairEquiv ((e4Equiv hN w (layout_step s₂).2.1).1, false),
          (layout_step s₂).2.2)) = _
    rw [hl2]; dsimp; rw [he2]
  rw [hL, hR]
  change (controlled (Matrix.kronecker (if adj then star O4' else O4')
      (1 : Matrix (Fin (4 * w_H)) (Fin (4 * w_H)) ℂ)))
      (c₁, r₁, finProdFinEquiv (boolPairEquiv (b4₁, a₁), wh₁))
      (c₂, r₂, finProdFinEquiv (boolPairEquiv (b4₂, false), wh₂)) =
    if a₁ = false then
      (controlled (Matrix.kronecker (if adj then star (simO4 hN O4') else simO4 hN O4')
        (1 : Matrix (Fin w_H) (Fin w_H) ℂ)))
        (c₁, q₁, wh₁) (c₂, q₂, wh₂)
    else 0
  have hO4_star : star (simO4 hN O4') =
      (Matrix.kronecker (1 : Matrix Bool Bool ℂ) (star O4')).submatrix (e4Equiv hN w) (e4Equiv hN w) := by
    ext x y
    simp only [simO4, Matrix.star_apply, Matrix.submatrix_apply, Matrix.kronecker,
      Matrix.kroneckerMap_apply, Matrix.one_apply, star_mul']
    cases (e4Equiv hN w x).1 <;> cases (e4Equiv hN w y).1 <;> simp [mul_comm]
  have hq_eq : q₁ = q₂ ↔ b4₁ = b4₂ ∧ r₁ = r₂ := by
    rw [← (e4Equiv hN w).injective.eq_iff, he1, he2, Prod.mk.injEq]
  cases a₁ <;> cases c₁ <;> cases c₂
  · simp only [controlled, Matrix.of_apply, Matrix.one_apply,
      finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, boolPairEquiv.injective.eq_iff,
      ↓reduceIte]
    by_cases hb : b4₁ = b4₂ <;> by_cases hr : r₁ = r₂ <;> by_cases hw : wh₁ = wh₂ <;>
      simp [hq_eq, hb, hr, hw]
  · simp [controlled]
  · simp [controlled]
  · change (if adj then star O4' else O4') r₁ r₂ *
        (1 : Matrix (Fin (4 * w_H)) (Fin (4 * w_H)) ℂ)
          (finProdFinEquiv (boolPairEquiv (b4₁, false), wh₁))
          (finProdFinEquiv (boolPairEquiv (b4₂, false), wh₂)) =
      (if adj then star (simO4 hN O4') else simO4 hN O4') q₁ q₂ *
        (1 : Matrix (Fin w_H) (Fin w_H) ℂ) wh₁ wh₂
    simp only [Matrix.one_apply, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq,
      boolPairEquiv.injective.eq_iff, and_true]
    cases adj
    · simp only [Bool.false_eq_true, ↓reduceIte, simO4, Matrix.submatrix_apply, he1, he2,
        Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases hb : b4₁ = b4₂ <;> by_cases hw : wh₁ = wh₂ <;> simp [hb, hw]
    · simp only [↓reduceIte, hO4_star, Matrix.submatrix_apply, he1, he2,
        Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases hb : b4₁ = b4₂ <;> by_cases hw : wh₁ = wh₂ <;> simp [hb, hw]
  · simp [controlled, Matrix.one_apply, finProdFinEquiv.injective.eq_iff,
      boolPairEquiv.injective.eq_iff]
  · simp [controlled]
  · simp [controlled]
  · simp [controlled, Matrix.kronecker_apply, Matrix.one_apply,
      finProdFinEquiv.injective.eq_iff, boolPairEquiv.injective.eq_iff]

private lemma compileStep_preserves {N b w I_H : ℕ} (hN : 0 < N)
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (step : FiniteOracleStep (OptimalQLSP.OracleRegisters (2 * N) (b + 1) w)
      (fun _ => true) (Fin I_H)) :
    PreservesFalseSlice ((compileStep hN step).unitary O) (step.mat (simO hN O)) := by
  cases step with
  | known U =>
      simpa [compileStep, FiniteOracleCircuit.unitary, FiniteOracleStep.mat] using
        liftKnownU_preserves (U : Matrix (Fin I_H) (Fin I_H) ℂ)
  | query k adj w_H layout_step =>
      fin_cases k
      · dsimp only [compileStep, compileQuery, FiniteOracleStep.mat, simO]
        exact compileQuery_preserves_02 hN O adj layout_step
      · dsimp only [compileStep, compileQuery, FiniteOracleStep.mat, simO]
        exact compileQuery_preserves_13 hN O adj layout_step
      · dsimp only [compileStep, compileQuery, FiniteOracleStep.mat, simO]
        exact compileQuery_preserves_02 hN O adj layout_step
      · dsimp only [compileStep, compileQuery, FiniteOracleStep.mat, simO]
        exact compileQuery_preserves_13 hN O adj layout_step
      · dsimp only [compileStep, compileQuery, FiniteOracleStep.mat, simO]
        exact compileQuery_preserves_4 hN O adj layout_step
  | controlledQuery k _ adj w_H layout_step =>
      fin_cases k
      · dsimp only [compileStep, compileControlledQuery, FiniteOracleStep.mat, simO]
        exact compileControlledQuery_preserves_02 hN O adj layout_step
      · dsimp only [compileStep, compileControlledQuery, FiniteOracleStep.mat, simO]
        exact compileControlledQuery_preserves_13 hN O adj layout_step
      · dsimp only [compileStep, compileControlledQuery, FiniteOracleStep.mat, simO]
        exact compileControlledQuery_preserves_02 hN O adj layout_step
      · dsimp only [compileStep, compileControlledQuery, FiniteOracleStep.mat, simO]
        exact compileControlledQuery_preserves_13 hN O adj layout_step
      · dsimp only [compileStep, compileControlledQuery, FiniteOracleStep.mat, simO]
        exact compileControlledQuery_preserves_4 hN O adj layout_step

private def prependSteps {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (steps : List (FiniteOracleStep J ctl I))
    (next : RetainedOracle.QueryProgram J ctl I) :
    RetainedOracle.QueryProgram J ctl I :=
  steps.foldr RetainedOracle.QueryProgram.apply next

private lemma conjSuperop_mul {ι : Type*} [Fintype ι] (A B ρ : Matrix ι ι ℂ) :
    conjSuperop A (conjSuperop B ρ) = conjSuperop (A * B) ρ := by
  simp [conjSuperop, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private lemma queryProgramLaw_prependSteps {r : ℕ} {J : Fin r → Type}
    [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool}
    {I : Type} [Fintype I] [DecidableEq I]
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (weight : Fin r → ℕ)
    (steps : FiniteOracleCircuit J ctl I) (next : RetainedOracle.QueryProgram J ctl I)
    (rho : Matrix I I ℂ) :
    RetainedOracle.queryProgramLaw O weight (prependSteps steps next) rho =
      (RetainedOracle.queryProgramLaw O weight next (conjSuperop (steps.unitary O) rho)).map
        fun leaf => (leaf.1, leaf.2 + (steps.map (stepWeight weight)).sum) := by
  induction steps generalizing rho with
  | nil =>
      simp [prependSteps, FiniteOracleCircuit.unitary, conjSuperop]
  | cons s ss ih =>
      simp only [prependSteps, List.foldr_cons, RetainedOracle.queryProgramLaw]
      dsimp only [prependSteps] at ih
      rw [ih (conjSuperop (s.mat O) rho), List.map_map]
      have hunit : FiniteOracleCircuit.unitary (s :: ss) O =
          FiniteOracleCircuit.unitary ss O * s.mat O := by
        simp [FiniteOracleCircuit.unitary, List.prod_append]
      rw [hunit, conjSuperop_mul]
      refine List.map_congr_left fun leaf _ => ?_
      have hsw : stepWeight weight s =
          match s with
          | .known _ => 0
          | .query k _ _ _ => weight k
          | .controlledQuery k _ _ _ _ => weight k := by
        cases s <;> rfl
      cases s <;>
        · simp only [Function.comp_apply, List.map_cons, List.sum_cons, hsw]
          congr 1
          try omega

private def liftInstrument {I_H outcomes : ℕ}
    (M : CopyMeasurements.QuantumInstrument (Fin I_H) (Fin outcomes)) :
    CopyMeasurements.QuantumInstrument (Fin (I_H * 2)) (Fin outcomes) where
  multiplicity := M.multiplicity
  kraus o j := liftKnownU (M.kraus o j)
  complete := by
    have hmul : ∀ K : Matrix (Fin I_H) (Fin I_H) ℂ,
        (liftKnownU K)ᴴ * liftKnownU K = liftKnownU (Kᴴ * K) := by
      intro K
      have hstar : (liftKnownU K)ᴴ = liftKnownU Kᴴ := by
        ext a b
        simp only [liftKnownU, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
          Matrix.kronecker, Matrix.kroneckerMap_apply]
        cases (eIOf I_H a).2 <;> cases (eIOf I_H b).2 <;> simp [Matrix.one_apply]
      rw [hstar]
      unfold liftKnownU
      rw [Matrix.submatrix_mul_equiv _ _ (eIOf I_H) (eIOf I_H) (eIOf I_H), ← kronecker_mul_one]
    simp_rw [hmul]
    have hlin : ∑ o : Fin outcomes, ∑ j : Fin (M.multiplicity o),
        liftKnownU ((M.kraus o j)ᴴ * M.kraus o j) =
        liftKnownU (∑ o : Fin outcomes, ∑ j : Fin (M.multiplicity o),
          (M.kraus o j)ᴴ * M.kraus o j) := by
      ext x y
      simp [liftKnownU, Matrix.sum_apply, Finset.sum_mul]
    rw [hlin, M.complete]
    ext x y
    simp only [liftKnownU, Matrix.submatrix_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hne : eIOf I_H x ≠ eIOf I_H y := fun h => hxy ((eIOf I_H).injective h)
      by_cases h1 : (eIOf I_H x).1 = (eIOf I_H y).1 <;>
        by_cases h2 : (eIOf I_H x).2 = (eIOf I_H y).2
      · exfalso; exact hne (Prod.ext h1 h2)
      · simp [hxy, h2]
      · simp [hxy, h1]
      · simp [hxy, h1]

private lemma liftInstrument_branch {I_H outcomes : ℕ}
    (M : CopyMeasurements.QuantumInstrument (Fin I_H) (Fin outcomes))
    (o : Fin outcomes) (ρ_H : Matrix (Fin I_H) (Fin I_H) ℂ) :
    CopyMeasurements.instrumentBranch (liftInstrument M) o (liftRho ρ_H) =
      liftRho (CopyMeasurements.instrumentBranch M o ρ_H) := by
  simp only [CopyMeasurements.instrumentBranch, krausApply, liftInstrument]
  have hterm : ∀ j : Fin (M.multiplicity o),
      liftKnownU (M.kraus o j) * liftRho ρ_H * (liftKnownU (M.kraus o j))ᴴ =
        liftRho (M.kraus o j * ρ_H * (M.kraus o j)ᴴ) := by
    intro j
    exact preservesFalseSlice_conjSuperop (liftKnownU_preserves (M.kraus o j)) ρ_H
  simp_rw [hterm]
  ext x y
  simp [liftRho, Matrix.sum_apply, Finset.sum_mul]
  rfl

private def compileProgram {N b w I_H : ℕ} (hN : 0 < N) :
    RetainedOracle.QueryProgram (OptimalQLSP.OracleRegisters (2 * N) (b + 1) w)
      (fun _ => true) (Fin I_H) →
    RetainedOracle.QueryProgram (OptimalQLSP.OracleRegisters N b w)
      (fun _ => true) (Fin (I_H * 2))
  | .halt success => .halt success
  | .apply step next => prependSteps (compileStep hN step) (compileProgram hN next)
  | .instrument outcomes M next =>
      .instrument outcomes (liftInstrument M) fun o => compileProgram hN (next o)

private lemma queryProgramLaw_compileProgram {N b w I_H : ℕ} (hN : 0 < N)
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (weight : Fin 5 → ℕ) (hw4 : weight 4 = 0)
    (hw02 : weight 0 + weight 2 = 2 * weight 0 ∧ weight 2 = weight 0)
    (hw13 : weight 1 + weight 3 = 2 * weight 1 ∧ weight 3 = weight 1)
    (Q : RetainedOracle.QueryProgram (OptimalQLSP.OracleRegisters (2 * N) (b + 1) w)
      (fun _ => true) (Fin I_H))
    (ρ_H : Matrix (Fin I_H) (Fin I_H) ℂ) :
    RetainedOracle.queryProgramLaw O weight (compileProgram hN Q) (liftRho ρ_H) =
      (RetainedOracle.queryProgramLaw (simO hN O) weight Q ρ_H).map
        fun leaf => ((leaf.1.1, liftRho leaf.1.2), 2 * leaf.2) := by
  induction Q generalizing ρ_H with
  | halt success =>
      simp [compileProgram, RetainedOracle.queryProgramLaw]
  | apply step next ih =>
      simp only [compileProgram, RetainedOracle.queryProgramLaw]
      rw [queryProgramLaw_prependSteps,
        preservesFalseSlice_conjSuperop (compileStep_preserves hN O step) ρ_H,
        ih (conjSuperop (step.mat (simO hN O)) ρ_H), List.map_map, List.map_map,
        compileStep_weight hN step weight hw4 hw02 hw13]
      refine List.map_congr_left fun leaf _ => ?_
      have hsw : stepWeight weight step =
          match step with
          | .known _ => 0
          | .query k _ _ _ => weight k
          | .controlledQuery k _ _ _ _ => weight k := by
        cases step <;> rfl
      cases step <;>
        · simp only [Function.comp_apply, hsw]
          congr 1
          try omega
  | instrument outcomes M next ih =>
      simp only [compileProgram, RetainedOracle.queryProgramLaw, List.map_flatMap]
      congr 1
      ext o
      rw [liftInstrument_branch, ih]

private lemma foldl_max_map_two {I₁ I₂ : Type}
    (f : RetainedOracle.QueryLeaf I₁ → RetainedOracle.QueryLeaf I₂)
    (hf : ∀ x, (f x).2 = 2 * x.2)
    (l : List (RetainedOracle.QueryLeaf I₁)) (acc : ℕ) :
    (l.map f).foldl (fun m leaf => max m leaf.2) (2 * acc) =
      2 * l.foldl (fun m leaf => max m leaf.2) acc := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.foldl_cons, hf x]
      rw [show max (2 * acc) (2 * x.2) = 2 * max acc x.2 by omega]
      exact ih (max acc x.2)

private lemma worstCaseQueries_compileProgram {N b w I_H : ℕ} (hN : 0 < N)
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (P_H : RetainedOracle.QueryProgram (OptimalQLSP.OracleRegisters (2 * N) (b + 1) w)
      (fun _ => true) (Fin I_H))
    (ρ_H : Matrix (Fin I_H) (Fin I_H) ℂ) :
    RetainedOracle.worstCaseQueries (compileProgram hN P_H) O (fun k => if k = 4 then 0 else 1)
        (liftRho ρ_H) =
      2 * RetainedOracle.worstCaseQueries P_H (simO hN O) (fun k => if k = 4 then 0 else 1) ρ_H := by
  unfold RetainedOracle.worstCaseQueries
  rw [queryProgramLaw_compileProgram hN O (fun k => if k = 4 then 0 else 1)
    (by decide) (by decide) (by decide) P_H ρ_H]
  have hfilt : ((RetainedOracle.queryProgramLaw (simO hN O) (fun k => if k = 4 then 0 else 1) P_H ρ_H).map
      fun leaf => ((leaf.1.1, liftRho leaf.1.2), 2 * leaf.2)).filter
        (fun leaf => decide (0 < leaf.1.2.trace.re)) =
      ((RetainedOracle.queryProgramLaw (simO hN O) (fun k => if k = 4 then 0 else 1) P_H ρ_H).filter
        (fun leaf => decide (0 < leaf.1.2.trace.re))).map
          fun leaf => ((leaf.1.1, liftRho leaf.1.2), 2 * leaf.2) := by
    rw [List.filter_map]
    refine congrArg (List.map _) (List.filter_congr fun leaf _ => ?_)
    simp [liftRho_trace]
  rw [hfilt]
  simpa using foldl_max_map_two (fun leaf : RetainedOracle.QueryLeaf (Fin I_H) =>
      ((leaf.1.1, liftRho leaf.1.2), 2 * leaf.2)) (fun _ => rfl)
    ((RetainedOracle.queryProgramLaw (simO hN O) (fun k => if k = 4 then 0 else 1) P_H ρ_H).filter
      fun leaf => decide (0 < leaf.1.2.trace.re)) 0

private def workEquiv (work_H : ℕ) : (Bool × Fin work_H) × Bool ≃ Fin (4 * work_H) :=
  (Equiv.prodCongr
    ((Equiv.prodCongr finTwoEquiv.symm (Equiv.refl (Fin work_H))).trans finProdFinEquiv)
    finTwoEquiv.symm).trans
    (finProdFinEquiv.trans (finCongr (by ring)))

private def simLayout {N I_H work_H : ℕ} (layout_H : Fin I_H ≃ Fin (2 * N) × Fin work_H) :
    Fin (I_H * 2) ≃ Fin N × Fin (4 * work_H) :=
  (eIOf I_H).trans
    ((Equiv.prodCongr (layout_H.trans (Equiv.prodCongr (e2N N) (Equiv.refl (Fin work_H))))
        (Equiv.refl Bool)).trans
      ⟨fun ⟨⟨⟨b2, i⟩, wH⟩, anc⟩ => (i, workEquiv work_H ((b2, wH), anc)),
       fun ⟨i, wfull⟩ =>
         let q := (workEquiv work_H).symm wfull
         (((q.1.1, i), q.1.2), q.2),
       fun ⟨⟨⟨b2, i⟩, wH⟩, anc⟩ => by simp,
       fun ⟨i, wfull⟩ => by simp⟩)

private lemma retainedOutput_compileProgram {N b w I_H work_H : ℕ} (hN : 0 < N)
    (layout_H : Fin I_H ≃ Fin (2 * N) × Fin work_H)
    (P_H : RetainedOracle.QueryProgram (OptimalQLSP.OracleRegisters (2 * N) (b + 1) w)
      (fun _ => true) (Fin I_H))
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (ρ_H : Matrix (Fin I_H) (Fin I_H) ℂ) (flag : Bool) :
    RetainedOracle.retainedOutput (simLayout layout_H) (compileProgram hN P_H) O (liftRho ρ_H) flag =
      traceLeft ((RetainedOracle.retainedOutput layout_H P_H (simO hN O) ρ_H flag).submatrix
        (e2N N).symm (e2N N).symm) := by
  unfold RetainedOracle.retainedOutput
  rw [queryProgramLaw_compileProgram hN O (fun _ => 0) rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ P_H ρ_H,
    List.map_map]
  let f : RetainedOracle.QueryLeaf (Fin I_H) → Matrix (Fin I_H) (Fin I_H) ℂ :=
    fun leaf => if leaf.1.1 = flag then leaf.1.2 else 0
  have hmap : (List.map ((fun leaf : RetainedOracle.QueryLeaf (Fin (I_H * 2)) =>
        if leaf.1.1 = flag then leaf.1.2 else 0) ∘
        fun leaf : RetainedOracle.QueryLeaf (Fin I_H) =>
          ((leaf.1.1, liftRho leaf.1.2), 2 * leaf.2))
      (RetainedOracle.queryProgramLaw (simO hN O) (fun _ => 0) P_H ρ_H)) =
      ((RetainedOracle.queryProgramLaw (simO hN O) (fun _ => 0) P_H ρ_H).map f).map liftRho := by
    rw [List.map_map]
    refine List.map_congr_left fun leaf _ => ?_
    simp only [Function.comp_apply, f]
    split_ifs <;> simp [liftRho_zero]
  rw [hmap, liftRho_list_sum]
  set S_H := ((RetainedOracle.queryProgramLaw (simO hN O) (fun _ => 0) P_H ρ_H).map f).sum
  ext i₁ i₂
  simp only [traceRight, Matrix.of_apply, Matrix.submatrix_apply, traceLeft]
  rw [← Fintype.sum_equiv (workEquiv work_H)
      (fun p : (Bool × Fin work_H) × Bool =>
        (liftRho S_H) ((simLayout layout_H).symm (i₁, workEquiv work_H p))
          ((simLayout layout_H).symm (i₂, workEquiv work_H p)))
      (fun wfull : Fin (4 * work_H) =>
        (liftRho S_H) ((simLayout layout_H).symm (i₁, wfull))
          ((simLayout layout_H).symm (i₂, wfull)))
      (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_bool]
  have htrue : (∑ p : Bool × Fin work_H,
      (liftRho S_H) ((simLayout layout_H).symm (i₁, workEquiv work_H (p, true)))
        ((simLayout layout_H).symm (i₂, workEquiv work_H (p, true)))) = 0 := by
    refine Finset.sum_eq_zero fun ⟨b2, wH⟩ _ => ?_
    simp [simLayout, liftRho, pureDensity, ket, PiLp.single_apply]
  rw [htrue, zero_add, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun wH _ => ?_
  simp [simLayout, liftRho, pureDensity, ket, PiLp.single_apply]

private def liftStart {I_H : ℕ} (start_H : EuclideanSpace ℂ (Fin I_H)) :
    EuclideanSpace ℂ (Fin (I_H * 2)) :=
  WithLp.toLp 2 fun x => if (eIOf I_H x).2 = false then start_H (eIOf I_H x).1 else 0

private lemma liftStart_isState {I_H : ℕ} {start_H : EuclideanSpace ℂ (Fin I_H)}
    (hstart : IsState start_H) : IsState (liftStart start_H) := by
  unfold IsState at hstart ⊢
  have hsq : ‖liftStart start_H‖ ^ 2 = ‖start_H‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [← Fintype.sum_equiv (eIOf I_H).symm
        (fun p : Fin I_H × Bool => ‖liftStart start_H ((eIOf I_H).symm p)‖ ^ 2)
        (fun x : Fin (I_H * 2) => ‖liftStart start_H x‖ ^ 2) (fun _ => rfl),
      Fintype.sum_prod_type]
    simp only [liftStart, Equiv.apply_symm_apply, Fintype.sum_bool]
    simp [EuclideanSpace.norm_sq_eq]
  nlinarith [norm_nonneg (liftStart start_H), norm_nonneg start_H]

private lemma pureDensity_liftStart {I_H : ℕ} (start_H : EuclideanSpace ℂ (Fin I_H)) :
    pureDensity (liftStart start_H) = liftRho (pureDensity start_H) := by
  ext x y
  simp only [pureDensity, liftStart, Matrix.of_apply, liftRho, Matrix.submatrix_apply,
    ket, PiLp.single_apply]
  cases h1 : (eIOf I_H x).2 <;> cases h2 : (eIOf I_H y).2 <;> simp [h1, h2]

private lemma hermitian_reduction_aux :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (hd : 1 ≤ d) (kappa eps : ℝ) (hkappa : 1 ≤ kappa)
      (heps : 0 < eps ∧ eps < 1),
      OptimalQLSP.queryComplexity d hd kappa eps hkappa heps ≤
        ENNReal.ofReal C * hermitianQueryComplexity d kappa eps := by
  refine ⟨2, by norm_num, fun d hd kappa eps hkappa heps => ?_⟩
  have h2_eq : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  rw [h2_eq]
  unfold OptimalQLSP.queryComplexity
  refine iSup_le fun N => iSup_le fun hN => iSup_le fun hdN =>
    iSup_le fun b => iSup_le fun w => iSup_le fun decode => ?_
  let hN' : 0 < 2 * N := by omega
  let hdN' : d ≤ 2 * N := by omega
  let decode' : Qubits (b + 1) → ℂ := fun z => if z 0 then decode (Fin.tail z) else 0
  let S_U : Set ℝ≥0∞ :=
    {q : ℝ≥0∞ | ∃ budget : ℕ, q = budget ∧ ∃ I work : ℕ,
      ∃ layout : Fin I ≃ Fin N × Fin work, ∃ start : EuclideanSpace ℂ (Fin I),
      ∃ _ : IsState start,
      ∃ P : RetainedOracle.QueryProgram (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (Fin I),
        OptimalQLSP.IsUniversalSolver hN d kappa eps decode layout start ‹_› P budget}
  let S_H : Set ℝ≥0∞ :=
    {q : ℝ≥0∞ | ∃ budget : ℕ, q = budget ∧ ∃ I work : ℕ,
      ∃ layout : Fin I ≃ Fin (2 * N) × Fin work, ∃ start : EuclideanSpace ℂ (Fin I),
      ∃ _ : IsState start,
      ∃ P : RetainedOracle.QueryProgram (OptimalQLSP.OracleRegisters (2 * N) (b + 1) w)
          (fun _ => true) (Fin I),
        IsHermitianSolver hN' d kappa eps decode' layout start ‹_› P budget}
  have h_le_herm : sInf S_H ≤ hermitianQueryComplexity d kappa eps := by
    unfold hermitianQueryComplexity
    exact le_iSup_of_le (2 * N) (le_iSup_of_le hN' (le_iSup_of_le hdN'
      (le_iSup_of_le (b + 1) (le_iSup_of_le w (le_iSup_of_le decode' le_rfl)))))
  have h_inv_le : (2 : ℝ≥0∞)⁻¹ * sInf S_U ≤ sInf S_H := by
    refine le_sInf fun q hq => ?_
    rcases hq with ⟨budget_H, rfl, I_H, work_H, layout_H, start_H, hstart_H, P_H, hsolver_H⟩
    have huniv : OptimalQLSP.IsUniversalSolver hN d kappa eps decode (simLayout layout_H)
        (liftStart start_H) (liftStart_isState hstart_H) (compileProgram hN P_H) (2 * budget_H) := by
      refine ⟨hd, hdN, hkappa, heps.1, heps.2, ?_⟩
      intro A hA hsp hAnorm hAinv bvec hb O hOacc hOprep
      have hA_dil := (dilatedMat_isUnit_and_inv hA).1
      have hA_dil_herm : (dilatedMat A).IsHermitian := dilatedMat_isHermitian A
      have hA_dil_sp : IsSparse (dilatedMat A) d := dilatedMat_isSparse hsp
      have hA_dil_norm : specNorm (dilatedMat A) ≤ 1 := dilatedMat_specNorm_le hAnorm
      have hA_dil_inv : specNorm (dilatedMat A)⁻¹ ≤ kappa :=
        dilatedMat_inv_specNorm_le hA hkappa hAinv
      have hb_dil : dilatedVec bvec ≠ 0 := dilatedVec_ne_zero hb
      have hsim_acc : LinearSystemAccess.IsTwoSidedSparseAccess (dilatedMat A) d decode'
          (simO hN O 0) (simO hN O 2) (simO hN O 1) (simO hN O 3) := by
        rcases hOacc with ⟨_, _, _, hO0, hO1, hO2, hO3⟩
        have hcol0 : IsColumnOracle (dilatedMat A).transpose d (simO0 hN (O 0) (O 2)) :=
          simO0_isColumnOracle hN hdN hO0 hO2
        have hcol2 : IsColumnOracle (dilatedMat A).conjTranspose.transpose d (simO0 hN (O 0) (O 2)) := by
          rw [hA_dil_herm.eq]; exact hcol0
        have hent1 : IsEntryOracle (dilatedMat A) decode' (simO1 hN (O 1) (O 3)) :=
          simO1_isEntryOracle hN A decode hO1 hO3
        have hent3 : IsEntryOracle (dilatedMat A).conjTranspose decode' (simO1 hN (O 1) (O 3)) := by
          rw [hA_dil_herm.eq]; exact hent1
        exact ⟨hN', hd, hdN', hcol0, hent1, hcol2, hent3⟩
      have hsim_prep : LinearSystemAccess.IsWorkspaceStatePrep (dilatedVec bvec) (simO hN O 4) :=
        simO4_isWorkspaceStatePrep hN hOprep
      obtain ⟨hsol_H, hq_H⟩ := hsolver_H.2.2.2.2.2 (dilatedMat A) hA_dil hA_dil_herm hA_dil_sp
        hA_dil_norm hA_dil_inv (dilatedVec bvec) hb_dil (simO hN O) hsim_acc hsim_prep
      constructor
      · rw [pureDensity_liftStart,
          retainedOutput_compileProgram hN layout_H P_H O (pureDensity start_H) true,
          retainedOutput_compileProgram hN layout_H P_H O (pureDensity start_H) false]
        rcases hsol_H with ⟨hsuc_psd, hfail_psd, htr_sum, heps0, hhalf, hdist⟩
        set suc_H := RetainedOracle.retainedOutput layout_H P_H (simO hN O) (pureDensity start_H) true
        set fail_H := RetainedOracle.retainedOutput layout_H P_H (simO hN O) (pureDensity start_H) false
        have hsuc_tr : (traceLeft (suc_H.submatrix (e2N N).symm (e2N N).symm)).trace = suc_H.trace :=
          traceLeft_submatrix_trace (e2N N) suc_H
        have hfail_tr : (traceLeft (fail_H.submatrix (e2N N).symm (e2N N).symm)).trace = fail_H.trace :=
          traceLeft_submatrix_trace (e2N N) fail_H
        refine ⟨traceLeft_submatrix_posSemidef (e2N N) hsuc_psd,
          traceLeft_submatrix_posSemidef (e2N N) hfail_psd, ?_, heps0, ?_, ?_⟩
        · rw [hsuc_tr, hfail_tr]; exact htr_sum
        · rw [hsuc_tr]; exact hhalf
        · rw [hsuc_tr]
          have hsmul : ((suc_H.trace.re : ℂ)⁻¹ •
              traceLeft (suc_H.submatrix (e2N N).symm (e2N N).symm)) =
              traceLeft (((suc_H.trace.re : ℂ)⁻¹ • suc_H).submatrix (e2N N).symm (e2N N).symm) := by
            ext i j
            simp [traceLeft]
            ring
          rw [hsmul, ← traceLeft_pureDensity_dilated_solution hN A hA bvec hb]
          have hnorm_psd : ((suc_H.trace.re : ℂ)⁻¹ • suc_H).PosSemidef := by
            rw [← Complex.ofReal_inv]
            exact hsuc_psd.smul (Complex.nonneg_iff.mpr
              ⟨inv_nonneg.mpr (by linarith : 0 ≤ suc_H.trace.re), rfl⟩)
          have htar_psd : (pureDensity (linearSystemSolution hN' (dilatedMat A) hA_dil (dilatedVec bvec) hb_dil)).PosSemidef :=
            pureDensity_posSemidef _
          exact (traceLeft_submatrix_traceDistance_le (e2N N)
            hnorm_psd.isHermitian htar_psd.isHermitian).trans hdist
      · rw [pureDensity_liftStart, worstCaseQueries_compileProgram]
        exact Nat.mul_le_mul_left 2 hq_H
    have hmem : ((2 * budget_H : ℕ) : ℝ≥0∞) ∈ S_U :=
      ⟨2 * budget_H, rfl, I_H * 2, 4 * work_H, simLayout layout_H, liftStart start_H,
        liftStart_isState hstart_H, compileProgram hN P_H, huniv⟩
    have hsInf_le : sInf S_U ≤ (2 : ℝ≥0∞) * (budget_H : ℝ≥0∞) := by
      calc sInf S_U ≤ ((2 * budget_H : ℕ) : ℝ≥0∞) := sInf_le hmem
        _ = (2 : ℝ≥0∞) * (budget_H : ℝ≥0∞) := by push_cast; rfl
    calc (2 : ℝ≥0∞)⁻¹ * sInf S_U ≤ (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * (budget_H : ℝ≥0∞)) :=
          mul_le_mul' le_rfl hsInf_le
      _ = (budget_H : ℝ≥0∞) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  calc sInf S_U = (2 : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ * sInf S_U) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ (2 : ℝ≥0∞) * sInf S_H := mul_le_mul' le_rfl h_inv_le
    _ ≤ (2 : ℝ≥0∞) * hermitianQueryComplexity d kappa eps := mul_le_mul' le_rfl h_le_herm

end HermitianReductionProof

open QAlgorithms QAlgorithms.OptimalQLSPPaper in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (hd : 1 ≤ d) (kappa eps : ℝ) (hkappa : 1 ≤ kappa)
      (heps : 0 < eps ∧ eps < 1),
      OptimalQLSP.queryComplexity d hd kappa eps hkappa heps ≤
        ENNReal.ofReal C * hermitianQueryComplexity d kappa eps :=
  HermitianReductionProof.hermitian_reduction_aux
