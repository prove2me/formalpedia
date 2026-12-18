-- Prove2me | solution 1 for RightEntanglement.theorem_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:36:02.0547+00:00
-- url     : https://prove2.me/submissions/32618766-88f3-46b8-9e3b-8f8f1b2cead5

import Theorems.hex_4b.hex_dc.Thm_RightEntanglement_proposition_15
import Theorems.hex_e8.hex_43.Thm_RightEntanglement_lemma_14
import Definitions.hex_b0.hex_02.Def_RightEntanglement_FMS
import Definitions.hex_50.hex_5e.Def_RightEntanglement_SelfTest

open scoped Matrix Kronecker ComplexOrder

namespace RightEntanglement
namespace W56T

lemma sqrt2_sq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

lemma sqrt2_sq' : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by rw [sq]; exact sqrt2_sq

lemma sqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
  have : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  exact_mod_cast this.ne'

lemma colProj_c (x : Fin 2) : colProj 0 (cStr x) = ketBra (cvec x) := by
  have h2 := sqrt2_sq
  have hne := sqrt2_ne
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases x <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
  · simp [colProj, msObs, cStr, rowTriple, cvec, ketBra, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, pauliZ, pauliX, Matrix.kroneckerMap_apply,
      Matrix.one_apply, signC, Matrix.add_apply, Matrix.smul_apply]
    try field_simp
    try ring_nf
    try (rw [sqrt2_sq']; norm_num)

lemma rowProj_r (y : Fin 2) : rowProj 0 (rStr y) = ketBra (rvec y) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases y <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
  · simp [rowProj, msObs, rStr, rowTriple, rvec, ketBra, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, pauliZ, pauliX, Matrix.kroneckerMap_apply,
      Matrix.one_apply, signC, Matrix.add_apply, Matrix.smul_apply]
    try norm_num

lemma cr_inner (x y : Fin 2) : star (cvec x) ⬝ᵥ rvec y = signC (sxy x y) / (Real.sqrt 2 : ℂ) := by
  fin_cases x <;> fin_cases y <;>
  · simp [dotProduct, cvec, rvec, sxy, signC, Fintype.sum_prod_type, Fin.sum_univ_two]

lemma cc_inner (x : Fin 2) : star (cvec x) ⬝ᵥ cvec x = 1 := by
  have h2 := sqrt2_sq
  have hne := sqrt2_ne
  fin_cases x <;>
  · simp [dotProduct, cvec, signC, Fintype.sum_prod_type, Fin.sum_univ_two]
    field_simp
    try ring_nf
    try (rw [sqrt2_sq'])

lemma rr_inner (y : Fin 2) : star (rvec y) ⬝ᵥ rvec y = 1 := by
  fin_cases y <;> simp [dotProduct, rvec, Fintype.sum_prod_type, Fin.sum_univ_two]


section schmidt

lemma suppProj_of {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (V : Matrix ι (Fin r) ℂ)
    (hV : Vᴴ * V = 1) (μ : Fin r → ℝ) (hμ : ∀ k, μ k ≠ 0) :
    IsSuppProj (V * Matrix.diagonal (fun k => (μ k : ℂ)) * Vᴴ) (V * Vᴴ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
  · intro v hv
    have h1 : (Vᴴ * (V * Matrix.diagonal (fun k => (μ k : ℂ)) * Vᴴ)) *ᵥ v = 0 := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    have e : Vᴴ * (V * Matrix.diagonal (fun k => (μ k : ℂ)) * Vᴴ) =
        Matrix.diagonal (fun k => (μ k : ℂ)) * Vᴴ := by
      simp only [← Matrix.mul_assoc]; rw [hV, Matrix.one_mul]
    rw [e, ← Matrix.mulVec_mulVec] at h1
    have h2 : Vᴴ *ᵥ v = 0 := by
      funext k
      have := congrFun h1 k
      rw [Matrix.mulVec_diagonal] at this
      simp only [Pi.zero_apply, mul_eq_zero] at this ⊢
      rcases this with h | h
      · exact absurd (by exact_mod_cast h) (hμ k)
      · exact h
    rw [← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero]

theorem schmidt {dA dB : ℕ} (ψ : Fin dA × Fin dB → ℂ) (hψ : IsUnitVec ψ) :
    ∃ (r : ℕ) (VA : Matrix (Fin dA) (Fin r) ℂ) (VB : Matrix (Fin dB) (Fin r) ℂ) (σ : Fin r → ℝ),
      VAᴴ * VA = 1 ∧ VBᴴ * VB = 1 ∧ (∀ k, 0 < σ k) ∧
      coeffMat ψ = VA * Matrix.diagonal (fun k => (σ k : ℂ)) * VBᵀ ∧
      ∑ k, σ k ^ 2 = 1 ∧
      IsSuppProj (reducedA ψ) (VA * VAᴴ) ∧ IsSuppProj (reducedB ψ) (VB * VBᴴ) := by
  classical
  set Ψ := coeffMat ψ with hΨ
  have hρ' : reducedA ψ = Ψ * Ψᴴ := rfl
  have hρH : (reducedA ψ).IsHermitian := by
    rw [hρ']; exact Matrix.isHermitian_mul_conjTranspose_self Ψ
  have hρpsd : (reducedA ψ).PosSemidef := by
    rw [hρ']; exact Matrix.posSemidef_self_mul_conjTranspose Ψ
  set ρ := reducedA ψ with hρdef
  set U : Matrix (Fin dA) (Fin dA) ℂ := (hρH.eigenvectorUnitary : Matrix (Fin dA) (Fin dA) ℂ)
    with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  set lam := hρH.eigenvalues with hlam
  have hD : star U * ρ * U = Matrix.diagonal (fun j => (lam j : ℂ)) := by
    have := hρH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at this
    rw [this]; rfl
  have hρU : ρ = U * Matrix.diagonal (fun j => (lam j : ℂ)) * star U := by
    rw [← hD]
    calc ρ = (U * star U) * ρ * (U * star U) := by rw [hUU']; simp
      _ = U * (star U * ρ * U) * star U := by noncomm_ring
  let K := {j : Fin dA // lam j ≠ 0}
  let eK := Fintype.equivFin K
  set r := Fintype.card K with hr
  let VA : Matrix (Fin dA) (Fin r) ℂ := Matrix.of fun i m => U i (eK.symm m).1
  let μ : Fin r → ℝ := fun m => lam (eK.symm m).1
  have hμpos : ∀ m, 0 < μ m := fun m =>
    lt_of_le_of_ne (hρpsd.eigenvalues_nonneg _) (Ne.symm (eK.symm m).2)
  let σ : Fin r → ℝ := fun m => Real.sqrt (μ m)
  have hσpos : ∀ m, 0 < σ m := fun m => Real.sqrt_pos.mpr (hμpos m)
  have hσsq : ∀ m, σ m ^ 2 = μ m := fun m => Real.sq_sqrt (hμpos m).le
  have hVV : VAᴴ * VA = 1 := by
    ext m l
    have := congrFun (congrFun hUU (eK.symm m).1) (eK.symm l).1
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, VA] at this ⊢
    rw [this, Matrix.one_apply, Matrix.one_apply]
    by_cases h : m = l
    · subst h; simp
    · have h' : (eK.symm m).1 ≠ (eK.symm l).1 := fun h'' =>
        h (eK.symm.injective (Subtype.ext h''))
      rw [if_neg h, if_neg h']
  have hρV : ρ = VA * Matrix.diagonal (fun m => (μ m : ℂ)) * VAᴴ := by
    ext i i'
    rw [hρU]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, VA, μ]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j => lam j ≠ 0)]
    have h0 : ∑ j : {j // ¬ lam j ≠ 0}, U i j.1 * (lam j.1 : ℂ) * star (U i' j.1) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have : lam j.1 = 0 := not_not.mp j.2
      simp [this]
    rw [h0, add_zero]
    rw [← Equiv.sum_comp eK.symm]
  -- support of Ψ
  have hQΨ : VA * VAᴴ * Ψ = Ψ := by
    set Q := 1 - VA * VAᴴ with hQ
    have hQV : Q * VA = 0 := by
      rw [hQ, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hVV, Matrix.mul_one, sub_self]
    have hQH : Qᴴ = Q := by
      rw [hQ, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    have h1 : (Q * Ψ) * (Q * Ψ)ᴴ = 0 := by
      rw [Matrix.conjTranspose_mul, hQH,
        show Q * Ψ * (Ψᴴ * Q) = Q * (Ψ * Ψᴴ) * Q by simp only [Matrix.mul_assoc]]
      rw [← hρ', hρV, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQV, Matrix.zero_mul,
        Matrix.zero_mul, Matrix.zero_mul]
    have h2 : (Q * Ψ)ᴴ = 0 := by
      apply Matrix.conjTranspose_mul_self_eq_zero.mp
      rw [Matrix.conjTranspose_conjTranspose]; exact h1
    have h3 : Q * Ψ = 0 := by
      rw [← Matrix.conjTranspose_conjTranspose (Q * Ψ), h2, Matrix.conjTranspose_zero]
    rw [hQ, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h3
    exact h3.symm
  -- Bob's isometry
  let Dinv : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun m => ((σ m)⁻¹ : ℂ))
  let Dσ : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun m => (σ m : ℂ))
  have hDD : Dσ * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext m
    have : (σ m : ℂ) ≠ 0 := by exact_mod_cast (hσpos m).ne'
    field_simp
  let M : Matrix (Fin r) (Fin dB) ℂ := Dinv * VAᴴ * Ψ
  let VB : Matrix (Fin dB) (Fin r) ℂ := Mᵀ
  have hMM : M * Mᴴ = 1 := by
    have hDinvH : Dinvᴴ = Dinv := by
      rw [Matrix.diagonal_conjTranspose]; congr 1; funext m; simp
    calc M * Mᴴ = Dinv * (VAᴴ * (Ψ * Ψᴴ) * VA) * Dinv := by
          simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hDinvH,
            Matrix.mul_assoc]
      _ = Dinv * Matrix.diagonal (fun m => (μ m : ℂ)) * Dinv := by
          rw [← hρ', hρV, show VAᴴ * (VA * Matrix.diagonal (fun m => (μ m : ℂ)) * VAᴴ) * VA =
            Matrix.diagonal (fun m => (μ m : ℂ)) by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc VAᴴ VA, hVV, Matrix.one_mul, Matrix.mul_one]]
      _ = 1 := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1; funext m
          have : (σ m : ℂ) ≠ 0 := by exact_mod_cast (hσpos m).ne'
          have h2 : (μ m : ℂ) = (σ m : ℂ) ^ 2 := by rw [← hσsq m]; push_cast; ring
          rw [h2]; field_simp
  have hVBV : VBᴴ * VB = 1 := by
    have : VBᴴ * VB = (M * Mᴴ)ᵀ := by
      have e : (Mᵀ)ᴴ = (Mᴴ)ᵀ := by ext i j; simp
      rw [Matrix.transpose_mul, ← e]
    rw [this, hMM, Matrix.transpose_one]
  have hΨ2 : Ψ = VA * Dσ * VBᵀ := by
    simp only [VB, M, Matrix.transpose_transpose]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc VA Dσ Dinv, hDD,
      Matrix.mul_one, hQΨ]
  have hsum : ∑ k, σ k ^ 2 = 1 := by
    have h := hψ
    unfold IsUnitVec at h
    have htr : ρ.trace = 1 := by
      rw [hρ']
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, hΨ,
        coeffMat, Matrix.of_apply]
      have : ∀ i j, ψ (i, j) * star (ψ (i, j)) = ((‖ψ (i, j)‖ ^ 2 : ℝ) : ℂ) := by
        intro i j
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [this]
      simp_rw [← Complex.ofReal_sum]
      rw [← Fintype.sum_prod_type' (fun i j => ‖ψ (i, j)‖ ^ 2), h, Complex.ofReal_one]
    rw [hρV, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVV, Matrix.one_mul,
      Matrix.trace_diagonal] at htr
    have : ((∑ k, σ k ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← htr]; push_cast; simp_rw [← hσsq]; push_cast; rfl
    exact_mod_cast this
  refine ⟨r, VA, VB, σ, hVV, hVBV, hσpos, hΨ2, hsum, ?_, ?_⟩
  · rw [hρV]
    exact suppProj_of VA hVV μ fun m => (hμpos m).ne'
  · have hρB : reducedB ψ = VB * Matrix.diagonal (fun m => ((σ m ^ 2 : ℝ) : ℂ)) * VBᴴ := by
      have e1 : (coeffMat ψ)ᵀ = VB * Dσ * VAᵀ := by
        rw [← hΨ, hΨ2, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.diagonal_transpose, Matrix.mul_assoc]
      have hDσmap : Dσ.map (starRingEnd ℂ) = Dσ := by
        ext a b
        simp only [Dσ, Matrix.map_apply, Matrix.diagonal_apply]
        split_ifs <;> simp
      have hVBmap : (VBᵀ).map (starRingEnd ℂ) = VBᴴ := by
        ext a b; simp [Matrix.conjTranspose_apply]
      have e2 : (coeffMat ψ).map (starRingEnd ℂ) = VA.map (starRingEnd ℂ) * Dσ * VBᴴ := by
        rw [← hΨ, hΨ2, Matrix.map_mul, Matrix.map_mul, hDσmap, hVBmap]
      have e3 : VAᵀ * VA.map (starRingEnd ℂ) = 1 := by
        have := congrArg Matrix.transpose hVV
        rw [Matrix.transpose_mul, Matrix.transpose_one] at this
        rw [← this]; rfl
      unfold reducedB
      rw [e1, e2]
      calc VB * Dσ * VAᵀ * (VA.map (starRingEnd ℂ) * Dσ * VBᴴ)
          = VB * Dσ * (VAᵀ * VA.map (starRingEnd ℂ)) * Dσ * VBᴴ := by
            simp only [Matrix.mul_assoc]
        _ = VB * Matrix.diagonal (fun m => ((σ m ^ 2 : ℝ) : ℂ)) * VBᴴ := by
            rw [e3, Matrix.mul_one, Matrix.mul_assoc VB Dσ Dσ, Matrix.diagonal_mul_diagonal]
            congr 2; funext m; push_cast; ring
    rw [hρB]
    exact suppProj_of VB hVBV (fun m => σ m ^ 2) fun m => (pow_pos (hσpos m) 2).ne'

end schmidt


section perfect

lemma corr_trace {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
    (ψ : ιA × ιB → ℂ) (E : Matrix ιA ιA ℂ) (F : Matrix ιB ιB ℂ) :
    star ψ ⬝ᵥ ((E ⊗ₖ F) *ᵥ ψ) = (E * coeffMat ψ * Fᵀ * (coeffMat ψ)ᴴ).trace := by
  simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, coeffMat,
    Matrix.of_apply, Fintype.sum_prod_type, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma kron_sum {ι κ α β : Type*} [Fintype α] [Fintype β] (E : α → Matrix ι ι ℂ)
    (F : β → Matrix κ κ ℂ) : (∑ a, E a) ⊗ₖ (∑ b, F b) = ∑ a, ∑ b, E a ⊗ₖ F b := by
  ext p q
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

lemma corr_sum {ιA ιB α β : Type} [Fintype ιA] [Fintype ιB] [Fintype α] [Fintype β]
    (ψ : ιA × ιB → ℂ) (E : α → Matrix ιA ιA ℂ) (F : β → Matrix ιB ιB ℂ) :
    ∑ a, ∑ b, corr ψ (E a) (F b) = corr ψ (∑ a, E a) (∑ b, F b) := by
  unfold corr
  rw [kron_sum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]

lemma corr_nonneg {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
    (ψ : ιA × ιB → ℂ) {M : Matrix ιA ιA ℂ} {N : Matrix ιB ιB ℂ} (hM : M.PosSemidef)
    (hN : N.PosSemidef) : 0 ≤ corr ψ M N := by
  have := (hM.kronecker hN).dotProduct_mulVec_nonneg ψ
  exact (Complex.nonneg_iff.mp this).1

lemma corr_one {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
    (ψ : ιA × ιB → ℂ) (hψ : IsUnitVec ψ) : corr ψ 1 1 = 1 := by
  unfold corr
  rw [Matrix.one_kronecker_one, Matrix.one_mulVec]
  unfold IsUnitVec at hψ
  rw [← hψ, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.sq_norm, Complex.normSq_apply]
  ring

lemma perfect_zero {dA dB : ℕ} (S : Strategy (Fin dA) (Fin dB) QA QB (Fin 5) (Fin 5))
    (hS : winProb gFMS S = 1) (q : QA) (r : QB) (a b : Fin 5)
    (hl : gFMS.V q r a b = false) : corr S.ψ (S.E q a) (S.F r b) = 0 := by
  classical
  have hπ : ∀ q r, gFMS.π q r = 1 / 25 := fun _ _ => rfl
  have hnn : ∀ q r a b, 0 ≤ corr S.ψ (S.E q a) (S.F r b) := fun q r a b =>
    corr_nonneg _ ((S.E_povm q).1 a) ((S.F_povm r).1 b)
  have htot : ∑ q, ∑ r, gFMS.π q r * ∑ a, ∑ b, corr S.ψ (S.E q a) (S.F r b) = 1 := by
    simp_rw [corr_sum, (S.E_povm _).2, (S.F_povm _).2, corr_one S.ψ S.ψ_unit, mul_one, hπ]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hA : Fintype.card QA = 5 := rfl
    have hB : Fintype.card QB = 5 := rfl
    rw [hA, hB]; norm_num
  have hlose : ∑ q, ∑ r, gFMS.π q r * ∑ a, ∑ b,
      (if gFMS.V q r a b then 0 else corr S.ψ (S.E q a) (S.F r b)) = 0 := by
    have h1 : ∀ q r, gFMS.π q r * ∑ a, ∑ b,
        (if gFMS.V q r a b then 0 else corr S.ψ (S.E q a) (S.F r b)) =
        gFMS.π q r * ∑ a, ∑ b, corr S.ψ (S.E q a) (S.F r b) -
        gFMS.π q r * ∑ a, ∑ b,
          (if gFMS.V q r a b then corr S.ψ (S.E q a) (S.F r b) else 0) := by
      intro q r
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    simp_rw [h1, Finset.sum_sub_distrib]
    rw [htot]
    have := hS
    unfold winProb winProbOf at this
    rw [this, sub_self]
  have hterm : ∀ q r a b, 0 ≤ (if gFMS.V q r a b then 0 else corr S.ψ (S.E q a) (S.F r b)) :=
    fun q r a b => by split_ifs; exact le_rfl; exact hnn q r a b
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => Finset.sum_nonneg fun r _ =>
    mul_nonneg (by rw [hπ]; norm_num) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg
      fun b _ => hterm q r a b))).mp hlose q (Finset.mem_univ _)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ =>
    mul_nonneg (by rw [hπ]; norm_num) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg
      fun b _ => hterm q r a b))).mp h2 r (Finset.mem_univ _)
  rw [hπ, mul_eq_zero] at h3
  rcases h3 with h3 | h3
  · norm_num at h3
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg
      fun b _ => hterm q r a b)).mp h3 a (Finset.mem_univ _)
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hterm q r a b)).mp h4 b
    (Finset.mem_univ _)
  rw [hl] at h5
  simpa using h5

section zt
open scoped Matrix.Norms.L2Operator MatrixOrder

lemma zero_of_trace {ι : Type*} [Fintype ι] [DecidableEq ι] {E F D : Matrix ι ι ℂ}
    (hE : E.PosSemidef) (hF : F.PosSemidef) (hD : Dᴴ = D) (h : (E * D * F * D).trace.re = 0) :
    E * D * F = 0 := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hE.nonneg
  obtain ⟨G, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hF.nonneg
  rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose] at h ⊢
  set N := B * D * Gᴴ with hN
  have e1 : (Bᴴ * B * D * (Gᴴ * G) * D).trace = (N * Nᴴ).trace := by
    rw [hN, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hD]
    rw [show Bᴴ * B * D * (Gᴴ * G) * D = Bᴴ * (B * D * Gᴴ * G * D) by simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hpsd : (N * Nᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose N
  have h0 : (N * Nᴴ).trace = 0 := by
    have hnn := hpsd.trace_nonneg
    apply Complex.ext
    · rw [← e1]; simpa using h
    · exact (Complex.nonneg_iff.mp hnn).2.symm
  have hN0 : N = 0 := Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp h0
  calc Bᴴ * B * D * (Gᴴ * G) = Bᴴ * N * G := by rw [hN]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hN0, Matrix.mul_zero, Matrix.zero_mul]

end zt

lemma corr_compress {dA dB r : ℕ} (ψ : Fin dA × Fin dB → ℂ) (VA : Matrix (Fin dA) (Fin r) ℂ)
    (VB : Matrix (Fin dB) (Fin r) ℂ) (D : Matrix (Fin r) (Fin r) ℂ) (hD : Dᴴ = D)
    (hΨ : coeffMat ψ = VA * D * VBᵀ) (E : Matrix (Fin dA) (Fin dA) ℂ)
    (F : Matrix (Fin dB) (Fin dB) ℂ) :
    corr ψ E F = ((VAᴴ * E * VA) * D * (VBᵀ * Fᵀ * (VBᵀ)ᴴ) * D).trace.re := by
  unfold corr
  rw [corr_trace, hΨ, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hD]
  congr 1
  rw [show E * (VA * D * VBᵀ) * Fᵀ * ((VBᵀ)ᴴ * (D * VAᴴ)) =
      (E * VA * D * VBᵀ * Fᵀ * (VBᵀ)ᴴ * D) * VAᴴ by simp only [Matrix.mul_assoc]]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

end perfect


section gen
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma mat_eq_zero_of_mulVec {M : Matrix ι ι ℂ} (h : ∀ x, M *ᵥ x = 0) : M = 0 := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

lemma le_proj_mul {E P : Matrix ι ι ℂ} (hE : E.PosSemidef) (hPE : (P - E).PosSemidef)
    (hP : IsStarProjection P) : E * (1 - P) = 0 := by
  have hPP : P * P = P := hP.isIdempotentElem
  apply mat_eq_zero_of_mulVec
  intro x
  rw [← Matrix.mulVec_mulVec]
  set y := (1 - P) *ᵥ x with hy
  have hPy : P *ᵥ y = 0 := by
    rw [hy, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self,
      Matrix.zero_mulVec]
  have h1 := hE.dotProduct_mulVec_nonneg y
  have h2 := hPE.dotProduct_mulVec_nonneg y
  rw [Matrix.sub_mulVec, dotProduct_sub, hPy, dotProduct_zero, zero_sub] at h2
  have h3 : star y ⬝ᵥ (E *ᵥ y) = 0 := le_antisymm (neg_nonneg.mp h2) h1
  exact (hE.dotProduct_mulVec_zero_iff y).mp h3

lemma posSemidef_sum' {α : Type*} (s : Finset α) {E : α → Matrix ι ι ℂ}
    (hE : ∀ a, (E a).PosSemidef) : (∑ a ∈ s, E a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact (hE a).add ih

lemma povm_ortho {α : Type*} [Fintype α] [DecidableEq α] {E : α → Matrix ι ι ℂ}
    (hE : IsPOVM E) (S : Finset α) (hP : IsStarProjection (∑ a ∈ S, E a)) {a b : α}
    (ha : a ∈ S) (hb : b ∉ S) : E a * E b = 0 := by
  set P := ∑ a ∈ S, E a with hPdef
  have h1 : E a * (1 - P) = 0 := by
    refine le_proj_mul (hE.1 a) ?_ hP
    rw [hPdef, ← Finset.add_sum_erase _ _ ha, add_sub_cancel_left]
    exact posSemidef_sum' _ hE.1
  have hQ : 1 - P = ∑ a ∈ Sᶜ, E a := by
    rw [← hE.2, ← Finset.sum_add_sum_compl S E, hPdef, add_sub_cancel_left]
  have hQproj : IsStarProjection (1 - P) := hP.one_sub
  have h2 : E b * (1 - (1 - P)) = 0 := by
    refine le_proj_mul (hE.1 b) ?_ hQproj
    rw [hQ, ← Finset.add_sum_erase _ _ (Finset.mem_compl.mpr hb), add_sub_cancel_left]
    exact posSemidef_sum' _ hE.1
  rw [sub_sub_cancel] at h2
  have h3 : P * E b = 0 := by
    have hPH : Pᴴ = P := (Matrix.star_eq_conjTranspose P).symm.trans hP.isSelfAdjoint.star_eq
    have := congrArg Matrix.conjTranspose h2
    rwa [Matrix.conjTranspose_mul, (hE.1 b).1.eq, hPH, Matrix.conjTranspose_zero] at this
  calc E a * E b = E a * (P + (1 - P)) * E b := by rw [add_sub_cancel, Matrix.mul_one]
    _ = E a * (P * E b) + E a * (1 - P) * E b := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [h3, h1, Matrix.mul_zero, Matrix.zero_mul, add_zero]

/-- a Hermitian idempotent matrix is `W W†` for an isometry `W` -/
lemma proj_isometry {P : Matrix ι ι ℂ} (hH : P.IsHermitian) (hP : P * P = P) :
    ∃ (k : ℕ) (W : Matrix ι (Fin k) ℂ), Wᴴ * W = 1 ∧ W * Wᴴ = P := by
  classical
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  set lam := hH.eigenvalues with hlam
  have hD : star U * P * U = Matrix.diagonal (fun j => (lam j : ℂ)) := by
    have := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at this
    rw [this]; rfl
  have hPU : P = U * Matrix.diagonal (fun j => (lam j : ℂ)) * star U := by
    rw [← hD]
    calc P = (U * star U) * P * (U * star U) := by rw [hUU']; simp
      _ = U * (star U * P * U) * star U := by noncomm_ring
  have hlam1 : ∀ j, (lam j : ℂ) * lam j = lam j := by
    intro j
    have h1 : Matrix.diagonal (fun j => (lam j : ℂ)) * Matrix.diagonal (fun j => (lam j : ℂ)) =
        Matrix.diagonal (fun j => (lam j : ℂ)) := by
      rw [← hD]
      calc star U * P * U * (star U * P * U) = star U * P * (U * star U) * P * U := by
            noncomm_ring
        _ = star U * (P * P) * U := by rw [hUU']; noncomm_ring
        _ = star U * P * U := by rw [hP]
    have := congrFun (congrFun h1 j) j
    simpa [Matrix.diagonal_mul_diagonal] using this
  let K := {j : ι // lam j ≠ 0}
  have hlamK : ∀ k : K, (lam k.1 : ℂ) = 1 := fun k => by
    have h := hlam1 k.1
    have hne : (lam k.1 : ℂ) ≠ 0 := by exact_mod_cast k.2
    exact (mul_left_cancel₀ hne (h.trans (mul_one _).symm))
  let eK := Fintype.equivFin K
  refine ⟨Fintype.card K, Matrix.of fun i m => U i (eK.symm m).1, ?_, ?_⟩
  · ext m l
    have := congrFun (congrFun hUU (eK.symm m).1) (eK.symm l).1
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply] at this ⊢
    rw [this, Matrix.one_apply, Matrix.one_apply]
    by_cases h : m = l
    · subst h; simp
    · have h' : (eK.symm m).1 ≠ (eK.symm l).1 := fun h'' =>
        h (eK.symm.injective (Subtype.ext h''))
      rw [if_neg h, if_neg h']
  · ext i i'
    rw [hPU]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j => lam j ≠ 0)]
    have h0 : ∑ j : {j // ¬ lam j ≠ 0}, U i j.1 * (lam j.1 : ℂ) * star (U i' j.1) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have : lam j.1 = 0 := not_not.mp j.2
      simp [this]
    rw [h0, add_zero]
    rw [← Equiv.sum_comp eK.symm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hlamK]; ring


end gen

/-- reindexing of the valid row answers -/
def eRf (i : Fin 3) (k : Fin 4) : RowAns i := ⟨rowTriple k, by revert k; decide⟩
def eCf (j : Fin 3) (k : Fin 4) : ColAns j := ⟨colTriple j k, by revert j k; decide⟩

lemma eRf_bij (i : Fin 3) : Function.Bijective (eRf i) := by
  revert i; decide

lemma eCf_bij (j : Fin 3) : Function.Bijective (eCf j) := by
  revert j; decide

noncomputable def eR (i : Fin 3) : Fin 4 ≃ RowAns i := Equiv.ofBijective _ (eRf_bij i)
noncomputable def eC (j : Fin 3) : Fin 4 ≃ ColAns j := Equiv.ofBijective _ (eCf_bij j)

lemma eR_val (i : Fin 3) (k : Fin 4) : ((eR i) k).1 = rowTriple k := rfl
lemma eC_val (j : Fin 3) (k : Fin 4) : ((eC j) k).1 = colTriple j k := rfl

def cI (x : Fin 2) : Fin 5 := ⟨x.val + 1, by omega⟩

lemma cI_ne_zero (x : Fin 2) : (0 : Fin 5) ≠ cI x := by fin_cases x <;> decide


section core1
variable {n : ℕ} {D : Matrix (Fin n) (Fin n) ℂ} (hD : D.PosDef)
  {E : QA → Fin 5 → Matrix (Fin n) (Fin n) ℂ} {F : QB → Fin 5 → Matrix (Fin n) (Fin n) ℂ}
  (hE : ∀ q, IsPOVM (E q)) (hF : ∀ r, IsPOVM (F r))
  (hl : ∀ q r a b, gFMS.V q r a b = false → E q a * D * F r b = 0)
include hD hE hF hl

lemma cellW (q : QA) (r : QB) (S T : Finset (Fin 5))
    (hd : ∀ a b, (a ∈ S ∧ b ∉ T) ∨ (a ∉ S ∧ b ∈ T) → gFMS.V q r a b = false) :
    ∑ a ∈ S, E q a = ∑ b ∈ T, F r b ∧ IsStarProjection (∑ a ∈ S, E q a) ∧
      Commute (∑ a ∈ S, E q a) D :=
  lemma_14 D hD (E q) (F r) (hE q) (hF r) S T fun a b h => hl q r a b (hd a b h)

lemma flags : (∀ i, E (.R i) 0 = E (.R 0) 0) ∧ (∀ j, F (.C j) 0 = E (.R 0) 0) ∧
    IsStarProjection (E (.R 0) 0) ∧ Commute (E (.R 0) 0) D := by
  have h := fun i j => cellW hD hE hF hl (.R i) (.C j) {0} {0} (by revert i j; decide)
  simp only [Finset.sum_singleton] at h
  refine ⟨fun i => (h i 0).1.trans (h 0 0).1.symm, fun j => ((h 0 j).1).symm, (h 0 0).2.1,
    (h 0 0).2.2⟩

lemma ms_sector : ∃ (m : ℕ) (Wm : Matrix (Q2 × Fin m) (Fin n) ℂ) (DK : Matrix (Fin m) (Fin m) ℂ),
    Wm * Wmᴴ = 1 ∧ Wmᴴ * Wm = 1 - E (.R 0) 0 ∧ DK.PosDef ∧
    (∀ i (k : Fin 4), E (.R i) k.succ =
      Wmᴴ * (rowProj i (rowTriple k) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Wm) ∧
    (∀ j (k : Fin 4), F (.C j) k.succ =
      Wmᴴ * (colProj j (colTriple j k) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Wm) ∧
    Wm * D * Wmᴴ = (1 : Matrix Q2 Q2 ℂ) ⊗ₖ DK := by
  classical
  obtain ⟨hRi, hCj, hPf, hPfD⟩ := flags hD hE hF hl
  set Pf := E (.R 0) 0 with hPfdef
  have hPfH : Pfᴴ = Pf := (Matrix.star_eq_conjTranspose Pf).symm.trans hPf.isSelfAdjoint.star_eq
  have hPfP : Pf * Pf = Pf := hPf.isIdempotentElem
  -- nonflag effects are orthogonal to the flag
  have hproj : ∀ i, IsStarProjection (∑ a ∈ ({0} : Finset (Fin 5)), E (.R i) a) := by
    intro i; rw [Finset.sum_singleton, hRi]; exact hPf
  have hEPf' : ∀ i (k : Fin 4), Pf * E (.R i) k.succ = 0 := by
    intro i k
    have h1 := povm_ortho (hE (.R i)) {0} (hproj i) (a := 0) (b := k.succ) (by simp)
      (by simp [Fin.succ_ne_zero])
    rwa [hRi] at h1
  have hEPf : ∀ i (k : Fin 4), E (.R i) k.succ * Pf = 0 := by
    intro i k
    have := congrArg Matrix.conjTranspose (hEPf' i k)
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, ((hE (.R i)).1 k.succ).1.eq,
      hPfH] at this
  have hprojC : ∀ j, IsStarProjection (∑ a ∈ ({0} : Finset (Fin 5)), F (.C j) a) := by
    intro j; rw [Finset.sum_singleton, hCj]; exact hPf
  have hPfF : ∀ j (k : Fin 4), Pf * F (.C j) k.succ = 0 := by
    intro j k
    have h1 := povm_ortho (hF (.C j)) {0} (hprojC j) (a := 0) (b := k.succ) (by simp)
      (by simp [Fin.succ_ne_zero])
    rwa [hCj] at h1
  have hPfF' : ∀ j (k : Fin 4), F (.C j) k.succ * Pf = 0 := by
    intro j k
    have := congrArg Matrix.conjTranspose (hPfF j k)
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, ((hF (.C j)).1 k.succ).1.eq,
      hPfH] at this
  -- the isometry onto the nonflag sector
  have hQH : (1 - Pf).IsHermitian := by
    unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPfH]
  have hQQ : (1 - Pf) * (1 - Pf) = 1 - Pf := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPfP, sub_self, sub_zero]
  obtain ⟨n', Vm, hVV, hVVQ⟩ := proj_isometry hQH hQQ
  have hVinj : Function.Injective Vm.mulVec := by
    intro x y hxy
    have := congrArg (fun v => Vmᴴ *ᵥ v) hxy
    simpa [Matrix.mulVec_mulVec, hVV] using this
  set Dm := Vmᴴ * D * Vm with hDm
  have hDmpos : Dm.PosDef := hD.conjTranspose_mul_mul_same hVinj
  let A' : (i : Fin 3) → RowAns i → Matrix (Fin n') (Fin n') ℂ :=
    fun i s => Vmᴴ * E (.R i) ((eR i).symm s).succ * Vm
  let B' : (j : Fin 3) → ColAns j → Matrix (Fin n') (Fin n') ℂ :=
    fun j t => Vmᴴ * F (.C j) ((eC j).symm t).succ * Vm
  have hsum4E : ∀ i, ∑ k : Fin 4, E (.R i) k.succ = 1 - Pf := by
    intro i
    have := (hE (.R i)).2
    rw [Fin.sum_univ_succ, hRi] at this
    rw [← this, add_sub_cancel_left]
  have hsum4F : ∀ j, ∑ k : Fin 4, F (.C j) k.succ = 1 - Pf := by
    intro j
    have := (hF (.C j)).2
    rw [Fin.sum_univ_succ, hCj] at this
    rw [← this, add_sub_cancel_left]
  have hA' : ∀ i, IsPOVM (A' i) := by
    intro i
    refine ⟨fun s => ((hE _).1 _).conjTranspose_mul_mul_same Vm, ?_⟩
    rw [show ∑ s, A' i s = Vmᴴ * (∑ k : Fin 4, E (.R i) k.succ) * Vm by
      rw [Matrix.mul_sum, Matrix.sum_mul, ← Equiv.sum_comp (eR i)]
      simp [A']]
    rw [hsum4E, ← hVVQ]; simp only [← Matrix.mul_assoc]; rw [hVV, Matrix.one_mul, hVV]
  have hB' : ∀ j, IsPOVM (B' j) := by
    intro j
    refine ⟨fun t => ((hF _).1 _).conjTranspose_mul_mul_same Vm, ?_⟩
    rw [show ∑ t, B' j t = Vmᴴ * (∑ k : Fin 4, F (.C j) k.succ) * Vm by
      rw [Matrix.mul_sum, Matrix.sum_mul, ← Equiv.sum_comp (eC j)]
      simp [B']]
    rw [hsum4F, ← hVVQ]; simp only [← Matrix.mul_assoc]; rw [hVV, Matrix.one_mul, hVV]
  have hlossMS : ∀ (i j : Fin 3) (k k' : Fin 4), rowTriple k j ≠ colTriple j k' i →
      gFMS.V (.R i) (.C j) k.succ k'.succ = false := by decide
  have h40 : ∀ (i j : Fin 3) (s : RowAns i) (t : ColAns j), s.1 j ≠ t.1 i →
      A' i s * Dm * B' j t = 0 := by
    intro i j s t hst
    set k := (eR i).symm s
    set k' := (eC j).symm t
    have hs : s = (eR i) k := by simp [k]
    have ht : t = (eC j) k' := by simp [k']
    have hlo := hl _ _ _ _ (hlossMS i j k k' (by rw [hs, ht] at hst; exact hst))
    have eF : (1 - Pf) * F (.C j) k'.succ = F (.C j) k'.succ := by
      rw [Matrix.sub_mul, Matrix.one_mul, hPfF, sub_zero]
    have hQD : (1 - Pf) * D = D * (1 - Pf) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPfD.eq]
    have eD : (1 - Pf) * D * (1 - Pf) = D * (1 - Pf) := by
      rw [hQD, Matrix.mul_assoc, hQQ]
    have mid : E (.R i) k.succ * (1 - Pf) * D * (1 - Pf) * F (.C j) k'.succ =
        E (.R i) k.succ * D * F (.C j) k'.succ := by
      calc _ = E (.R i) k.succ * ((1 - Pf) * D * (1 - Pf)) * F (.C j) k'.succ := by
            simp only [Matrix.mul_assoc]
        _ = E (.R i) k.succ * D * ((1 - Pf) * F (.C j) k'.succ) := by
            rw [eD]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [eF]
    calc A' i s * Dm * B' j t
        = Vmᴴ * (E (.R i) k.succ * (Vm * Vmᴴ) * D * (Vm * Vmᴴ) * F (.C j) k'.succ) * Vm := by
          simp only [A', B', hDm, Matrix.mul_assoc]; rfl
      _ = 0 := by rw [hVVQ, mid, hlo, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨hAid, hBid, m, Um, DK, hUU, hUU', hDKpos, hUA, hUB, hUD⟩ :=
    proposition_15 Dm hDmpos A' B' hA' hB' h40
  have hEsand : ∀ i (k : Fin 4), (1 - Pf) * E (.R i) k.succ * (1 - Pf) = E (.R i) k.succ := by
    intro i k
    rw [Matrix.sub_mul, Matrix.one_mul, hEPf', sub_zero, Matrix.mul_sub, Matrix.mul_one, hEPf,
      sub_zero]
  have hFsand : ∀ j (k : Fin 4), (1 - Pf) * F (.C j) k.succ * (1 - Pf) = F (.C j) k.succ := by
    intro j k
    rw [Matrix.sub_mul, Matrix.one_mul, hPfF, sub_zero, Matrix.mul_sub, Matrix.mul_one, hPfF',
      sub_zero]
  refine ⟨m, Um * Vmᴴ, DK, ?_, ?_, hDKpos, ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Um * Vmᴴ * (Vm * Umᴴ) = Um * (Vmᴴ * Vm) * Umᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVV, Matrix.mul_one, hUU]
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Vm * Umᴴ * (Um * Vmᴴ) = Vm * (Umᴴ * Um) * Vmᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 - Pf := by rw [hUU', Matrix.mul_one, hVVQ]
  · intro i k
    have h := hUA i ((eR i) k)
    simp only [A', Equiv.symm_apply_apply, eR_val] at h
    rw [← h, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc E (.R i) k.succ = (1 - Pf) * E (.R i) k.succ * (1 - Pf) := (hEsand i k).symm
      _ = (Vm * Vmᴴ) * E (.R i) k.succ * (Vm * Vmᴴ) := by rw [hVVQ]
      _ = Vm * (Umᴴ * Um) * Vmᴴ * E (.R i) k.succ * Vm * (Umᴴ * Um) * Vmᴴ := by
          rw [hUU']; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  · intro j k
    have h := hUB j ((eC j) k)
    simp only [B', Equiv.symm_apply_apply, eC_val] at h
    rw [← h, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc F (.C j) k.succ = (1 - Pf) * F (.C j) k.succ * (1 - Pf) := (hFsand j k).symm
      _ = (Vm * Vmᴴ) * F (.C j) k.succ * (Vm * Vmᴴ) := by rw [hVVQ]
      _ = Vm * (Umᴴ * Um) * Vmᴴ * F (.C j) k.succ * Vm * (Umᴴ * Um) * Vmᴴ := by
          rw [hUU']; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  · rw [← hUD, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hDm]
    simp only [Matrix.mul_assoc]

end core1


section cancel
variable {k : ℕ} {P : Matrix (Fin k) (Fin k) ℂ}

lemma posdef_left_cancel {ι : Type*} (hP : P.PosDef) {M N : Matrix (Fin k) ι ℂ}
    (h : P * M = P * N) : M = N := by
  have hu : IsUnit P.det := (hP.det_pos).ne'.isUnit
  have := congrArg (fun Z => P⁻¹ * Z) h
  simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hu] using this

lemma posdef_right_cancel {ι : Type*} (hP : P.PosDef) {M N : Matrix ι (Fin k) ℂ}
    (h : M * P = N * P) : M = N := by
  have hu : IsUnit P.det := (hP.det_pos).ne'.isUnit
  have := congrArg (fun Z => Z * P⁻¹) h
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv P hu] using this

end cancel

lemma signC_sxy_sq (x y : Fin 2) : signC (sxy x y) * signC (sxy x y) = 1 := by
  fin_cases x <;> fin_cases y <;> simp [sxy, signC]

lemma alpha_ne (x y : Fin 2) : signC (sxy x y) / (Real.sqrt 2 : ℂ) ≠ 0 := by
  have := sqrt2_ne
  fin_cases x <;> fin_cases y <;> simp [sxy, signC, this]

lemma tail {α β γ δ : Type*} [Fintype β] [Fintype γ] {P : Matrix α β ℂ} {Q : Matrix β γ ℂ}
    {R : Matrix α γ ℂ} (h : P * Q = R) (Z : Matrix γ δ ℂ) : P * (Q * Z) = R * Z := by
  rw [← Matrix.mul_assoc, h]

lemma s_alpha (x y : Fin 2) :
    signC (sxy x y) * (signC (sxy x y) / (Real.sqrt 2 : ℂ)) = 1 / (Real.sqrt 2 : ℂ) := by
  rw [← mul_div_assoc, signC_sxy_sq]

lemma alpha_inv_s (x y : Fin 2) :
    (signC (sxy x y) / (Real.sqrt 2 : ℂ))⁻¹ * signC (sxy x y) = (Real.sqrt 2 : ℂ) := by
  have h := sqrt2_ne
  fin_cases x <;> fin_cases y <;> simp [sxy, signC] <;> ring

lemma sign_kill {k : ℕ} {P : Matrix (Fin k) (Fin k) ℂ} (hP : P.PosDef)
    (G L : Fin 2 → Matrix (Fin k) (Fin k) ℂ)
    (h : ∀ x y, G x * P = signC (sxy x y) • (P * L y)) : (∀ x, G x = 0) ∧ (∀ y, L y = 0) := by
  have h00 := h 0 0
  have h01 := h 0 1
  have h10 := h 1 0
  have h11 := h 1 1
  simp only [sxy, signC] at h00 h01 h10 h11
  norm_num at h00 h01 h10 h11
  have hL : L 0 = L 1 := posdef_left_cancel hP (h00.symm.trans h01)
  have hL1 : P * L 1 = 0 := by
    have e0 : P * L 0 = -(P * L 1) := h10.symm.trans h11
    have e : P * L 1 = -(P * L 1) := by rw [← hL] at e0 ⊢; exact e0
    have : (2:ℂ) • (P * L 1) = 0 := by
      rw [two_smul]; nth_rewrite 1 [e]; exact neg_add_cancel _
    have h2 := congrArg (fun Z => (1/2:ℂ) • Z) this
    simpa [smul_smul] using h2
  have hL1' : L 1 = 0 := posdef_left_cancel hP (by rw [hL1, Matrix.mul_zero])
  have hL0 : L 0 = 0 := hL.trans hL1'
  have hLall : ∀ y, L y = 0 := fun y => by fin_cases y; exact hL0; exact hL1'
  refine ⟨fun x => ?_, hLall⟩
  have := h x 0
  rw [hLall, Matrix.mul_zero, smul_zero] at this
  exact posdef_right_cancel hP (by rw [this, Matrix.zero_mul])

lemma bridge_core {n m l : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (hDH : Dᴴ = D)
    (Vf : Matrix (Fin n) (Fin l) ℂ) (Df : Matrix (Fin l) (Fin l) ℂ)
    (DK : Matrix (Fin m) (Fin m) ℂ) (hDf : Df.PosDef) (hDK : DK.PosDef)
    (Jc Jr : Fin 2 → Matrix (Fin n) (Fin m) ℂ)
    (hVV : Vfᴴ * Vf = 1) (hJcJc : ∀ x, (Jc x)ᴴ * Jc x = 1) (hJrJr : ∀ y, (Jr y)ᴴ * Jr y = 1)
    (hJcJr : ∀ x y, (Jc x)ᴴ * Jr y = (signC (sxy x y) / (Real.sqrt 2 : ℂ)) • 1)
    (hVJc : ∀ x, Vfᴴ * Jc x = 0) (hVJr : ∀ y, Vfᴴ * Jr y = 0)
    (hDVf : D * Vf = Vf * Df) (hDJc : ∀ x, D * Jc x = Jc x * DK)
    (hDJr : ∀ y, D * Jr y = Jr y * DK)
    (X Y : Fin 2 → Matrix (Fin n) (Fin n) ℂ) (hXH : ∀ x, (X x)ᴴ = X x)
    (hYH : ∀ y, (Y y)ᴴ = Y y)
    (hXS : ∀ x, (Vf * Vfᴴ + Jc x * (Jc x)ᴴ) * X x = X x)
    (hXS' : ∀ x, X x * (Vf * Vfᴴ + Jc x * (Jc x)ᴴ) = X x)
    (hYS : ∀ y, (Vf * Vfᴴ + Jr y * (Jr y)ᴴ) * Y y = Y y)
    (hYS' : ∀ y, Y y * (Vf * Vfᴴ + Jr y * (Jr y)ᴴ) = Y y)
    (h49 : ∀ x y, X x * D * Y y = signC (sxy x y) •
      ((Vf * Vfᴴ + Jc x * (Jc x)ᴴ) * D * (Vf * Vfᴴ + Jr y * (Jr y)ᴴ)))
    (h50 : ∀ x y, X x * D * (Vf * Vfᴴ + Jr y * (Jr y)ᴴ) = signC (sxy x y) •
      ((Vf * Vfᴴ + Jc x * (Jc x)ᴴ) * D * Y y)) :
    ∃ U V : Matrix (Fin m) (Fin l) ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      Uᴴ * DK * V = (Real.sqrt 2 : ℂ) • Df ∧ U * Df * Vᴴ = (1 / (Real.sqrt 2 : ℂ)) • DK ∧
      (∀ x, X x = Jc x * U * Vfᴴ + Vf * Uᴴ * (Jc x)ᴴ) ∧
      (∀ y, Y y = Jr y * V * Vfᴴ + Vf * Vᴴ * (Jr y)ᴴ) := by
  have hDfH : Dfᴴ = Df := hDf.1.eq
  have hDKH : DKᴴ = DK := hDK.1.eq
  -- adjoint relations
  have hVfD : Vfᴴ * D = Df * Vfᴴ := by
    have := congrArg Matrix.conjTranspose hDVf
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hDH, hDfH] at this
  have hJcD : ∀ x, (Jc x)ᴴ * D = DK * (Jc x)ᴴ := fun x => by
    have := congrArg Matrix.conjTranspose (hDJc x)
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hDH, hDKH] at this
  have hJcV : ∀ x, (Jc x)ᴴ * Vf = 0 := fun x => by
    have := congrArg Matrix.conjTranspose (hVJc x)
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] at this
  have hJrV : ∀ y, (Jr y)ᴴ * Vf = 0 := fun y => by
    have := congrArg Matrix.conjTranspose (hVJr y)
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] at this
  -- action of the supports
  have SVf : ∀ x, (Vf * Vfᴴ + Jc x * (Jc x)ᴴ) * Vf = Vf := fun x => by
    rw [Matrix.add_mul, Matrix.mul_assoc, hVV, Matrix.mul_one, Matrix.mul_assoc, hJcV,
      Matrix.mul_zero, add_zero]
  have S'Vf : ∀ y, (Vf * Vfᴴ + Jr y * (Jr y)ᴴ) * Vf = Vf := fun y => by
    rw [Matrix.add_mul, Matrix.mul_assoc, hVV, Matrix.mul_one, Matrix.mul_assoc, hJrV,
      Matrix.mul_zero, add_zero]
  have SJr : ∀ x y, (Vf * Vfᴴ + Jc x * (Jc x)ᴴ) * Jr y =
      (signC (sxy x y) / (Real.sqrt 2 : ℂ)) • Jc x := fun x y => by
    rw [Matrix.add_mul, Matrix.mul_assoc, hVJr, Matrix.mul_zero, zero_add, Matrix.mul_assoc,
      hJcJr, Matrix.mul_smul, Matrix.mul_one]
  have S'Jr : ∀ y, (Vf * Vfᴴ + Jr y * (Jr y)ᴴ) * Jr y = Jr y := fun y => by
    rw [Matrix.add_mul, Matrix.mul_assoc, hVJr, Matrix.mul_zero, zero_add, Matrix.mul_assoc,
      hJrJr, Matrix.mul_one]
  have SJc : ∀ x, (Vf * Vfᴴ + Jc x * (Jc x)ᴴ) * Jc x = Jc x := fun x => by
    rw [Matrix.add_mul, Matrix.mul_assoc, hVJc, Matrix.mul_zero, zero_add, Matrix.mul_assoc,
      hJcJc, Matrix.mul_one]
  have VfS : ∀ x, Vfᴴ * (Vf * Vfᴴ + Jc x * (Jc x)ᴴ) = Vfᴴ := fun x => by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hVV, Matrix.one_mul, ← Matrix.mul_assoc, hVJc,
      Matrix.zero_mul, add_zero]
  have JcS : ∀ x, (Jc x)ᴴ * (Vf * Vfᴴ + Jc x * (Jc x)ᴴ) = (Jc x)ᴴ := fun x => by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hJcV, Matrix.zero_mul, zero_add,
      ← Matrix.mul_assoc, hJcJc, Matrix.one_mul]
  have JcS' : ∀ x y, (Jc x)ᴴ * (Vf * Vfᴴ + Jr y * (Jr y)ᴴ) =
      (signC (sxy x y) / (Real.sqrt 2 : ℂ)) • (Jr y)ᴴ := fun x y => by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hJcV, Matrix.zero_mul, zero_add,
      ← Matrix.mul_assoc, hJcJr, Matrix.smul_mul, Matrix.one_mul]
  have XJr : ∀ x y, X x * Jr y = (signC (sxy x y) / (Real.sqrt 2 : ℂ)) • (X x * Jc x) := fun x y => by
    conv_lhs => rw [← hXS' x]
    rw [Matrix.mul_assoc, SJr, Matrix.mul_smul]
  have JcY : ∀ x y, (Jc x)ᴴ * Y y = (signC (sxy x y) / (Real.sqrt 2 : ℂ)) • ((Jr y)ᴴ * Y y) := fun x y => by
    conv_lhs => rw [← hYS y]
    rw [← Matrix.mul_assoc, JcS', Matrix.smul_mul]
  -- the four sandwiches of (50)
  have r52a : ∀ x y, Vfᴴ * (X x * (Vf * Df)) = signC (sxy x y) • (Df * (Vfᴴ * (Y y * Vf))) := by
    intro x y
    have e := congrArg (fun Z => Vfᴴ * Z * Vf) (h50 x y)
    simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul] at e
    rw [S'Vf, hDVf, ← Matrix.mul_assoc Vfᴴ (Vf * Vfᴴ + Jc x * (Jc x)ᴴ), VfS,
      ← Matrix.mul_assoc Vfᴴ D, hVfD] at e
    rw [e]; simp only [Matrix.mul_assoc]
  have r52b : ∀ x y, (Jc x)ᴴ * (X x * (Jr y * DK)) = signC (sxy x y) • (DK * ((Jc x)ᴴ * (Y y * Jr y))) := by
    intro x y
    have e := congrArg (fun Z => (Jc x)ᴴ * Z * Jr y) (h50 x y)
    simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul] at e
    rw [S'Jr, hDJr, ← Matrix.mul_assoc (Jc x)ᴴ (Vf * Vfᴴ + Jc x * (Jc x)ᴴ), JcS,
      ← Matrix.mul_assoc (Jc x)ᴴ D, hJcD] at e
    rw [e]; simp only [Matrix.mul_assoc]
  have r53a : ∀ x y, (Jc x)ᴴ * (X x * (Vf * Df)) = signC (sxy x y) • (DK * ((Jc x)ᴴ * (Y y * Vf))) := by
    intro x y
    have e := congrArg (fun Z => (Jc x)ᴴ * Z * Vf) (h50 x y)
    simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul] at e
    rw [S'Vf, hDVf, ← Matrix.mul_assoc (Jc x)ᴴ (Vf * Vfᴴ + Jc x * (Jc x)ᴴ), JcS,
      ← Matrix.mul_assoc (Jc x)ᴴ D, hJcD] at e
    rw [e]; simp only [Matrix.mul_assoc]
  have r53b : ∀ x y, Vfᴴ * (X x * (Jr y * DK)) = signC (sxy x y) • (Df * (Vfᴴ * (Y y * Jr y))) := by
    intro x y
    have e := congrArg (fun Z => Vfᴴ * Z * Jr y) (h50 x y)
    simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul] at e
    rw [S'Jr, hDJr, ← Matrix.mul_assoc Vfᴴ (Vf * Vfᴴ + Jc x * (Jc x)ᴴ), VfS,
      ← Matrix.mul_assoc Vfᴴ D, hVfD] at e
    rw [e]; simp only [Matrix.mul_assoc]
  -- (52a): the flag blocks vanish
  obtain ⟨hΓ, hΛ⟩ := sign_kill hDf (fun x => Vfᴴ * (X x * Vf)) (fun y => Vfᴴ * (Y y * Vf))
    (fun x y => by simp only [Matrix.mul_assoc]; exact r52a x y)
  -- (52b): the Magic-Square blocks vanish
  have r52b' : ∀ x y, (Jc x)ᴴ * (X x * Jc x) * DK =
      signC (sxy x y) • (DK * ((Jr y)ᴴ * (Y y * Jr y))) := by
    intro x y
    have e := r52b x y
    rw [← Matrix.mul_assoc (X x) (Jr y) DK, XJr, ← Matrix.mul_assoc (Jc x)ᴴ (Y y) (Jr y),
      JcY] at e
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc] at e
    refine smul_right_injective _ (alpha_ne x y) ?_
    simp only [smul_smul, Matrix.mul_assoc]
    rw [mul_comm]; exact e
  obtain ⟨hΔ, hΘ⟩ := sign_kill hDK (fun x => (Jc x)ᴴ * (X x * Jc x))
    (fun y => (Jr y)ᴴ * (Y y * Jr y)) r52b'
  -- (53)
  have r53a' : ∀ x y, (Jc x)ᴴ * (X x * Vf) * Df =
      (1 / (Real.sqrt 2 : ℂ)) • (DK * ((Jr y)ᴴ * (Y y * Vf))) := by
    intro x y
    have e := r53a x y
    rw [← Matrix.mul_assoc (Jc x)ᴴ (Y y) Vf, JcY] at e
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, s_alpha] at e
    simp only [Matrix.mul_assoc]; exact e
  have hUx : ∀ x, (Jc x)ᴴ * (X x * Vf) = (Jc 0)ᴴ * (X 0 * Vf) := fun x =>
    posdef_right_cancel hDf ((r53a' x 0).trans (r53a' 0 0).symm)
  have hs2 : (1 / (Real.sqrt 2 : ℂ)) ≠ 0 := one_div_ne_zero sqrt2_ne
  have hVy : ∀ y, (Jr y)ᴴ * (Y y * Vf) = (Jr 0)ᴴ * (Y 0 * Vf) := fun y =>
    posdef_left_cancel hDK (smul_right_injective _ hs2 ((r53a' 0 y).symm.trans (r53a' 0 0)))
  set U := (Jc 0)ᴴ * (X 0 * Vf) with hU
  set V := (Jr 0)ᴴ * (Y 0 * Vf) with hV
  -- columns of the bridge observables
  have XVf : ∀ x, X x * Vf = Jc x * U := fun x => by
    calc X x * Vf = (Vf * Vfᴴ + Jc x * (Jc x)ᴴ) * X x * Vf := by rw [hXS x]
      _ = Vf * (Vfᴴ * (X x * Vf)) + Jc x * ((Jc x)ᴴ * (X x * Vf)) := by
          rw [Matrix.add_mul, Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = Jc x * U := by rw [hΓ x, Matrix.mul_zero, zero_add, hUx x]
  have YVf : ∀ y, Y y * Vf = Jr y * V := fun y => by
    calc Y y * Vf = (Vf * Vfᴴ + Jr y * (Jr y)ᴴ) * Y y * Vf := by rw [hYS y]
      _ = Vf * (Vfᴴ * (Y y * Vf)) + Jr y * ((Jr y)ᴴ * (Y y * Vf)) := by
          rw [Matrix.add_mul, Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = Jr y * V := by rw [hΛ y, Matrix.mul_zero, zero_add, hVy y]
  have VXJc : ∀ x, Vfᴴ * (X x * Jc x) = Uᴴ := fun x => by
    rw [← hUx x, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hXH,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have VYJr : ∀ y, Vfᴴ * (Y y * Jr y) = Vᴴ := fun y => by
    rw [← hVy y, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hYH,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have XJc : ∀ x, X x * Jc x = Vf * Uᴴ := fun x => by
    calc X x * Jc x = (Vf * Vfᴴ + Jc x * (Jc x)ᴴ) * X x * Jc x := by rw [hXS x]
      _ = Vf * (Vfᴴ * (X x * Jc x)) + Jc x * ((Jc x)ᴴ * (X x * Jc x)) := by
          rw [Matrix.add_mul, Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = Vf * Uᴴ := by rw [hΔ x, Matrix.mul_zero, add_zero, VXJc x]
  have YJr : ∀ y, Y y * Jr y = Vf * Vᴴ := fun y => by
    calc Y y * Jr y = (Vf * Vfᴴ + Jr y * (Jr y)ᴴ) * Y y * Jr y := by rw [hYS y]
      _ = Vf * (Vfᴴ * (Y y * Jr y)) + Jr y * ((Jr y)ᴴ * (Y y * Jr y)) := by
          rw [Matrix.add_mul, Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = Vf * Vᴴ := by rw [hΘ y, Matrix.mul_zero, add_zero, VYJr y]
  -- (49), diagonal blocks
  have e49a : (signC (sxy 0 0) / (Real.sqrt 2 : ℂ)) • (Uᴴ * (DK * V)) = signC (sxy 0 0) • Df := by
    have e := congrArg (fun Z => Vfᴴ * Z * Vf) (h49 0 0)
    simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, smul_smul, YVf,
      tail (hDJr 0), tail (XJr 0 0), tail (XJc 0), tail hVV, Matrix.one_mul, S'Vf, hDVf,
      tail (SVf 0)] at e
    exact e
  have e49b : U * (Df * Vᴴ) = (1 / (Real.sqrt 2 : ℂ)) • DK := by
    have e := congrArg (fun Z => (Jc 0)ᴴ * Z * Jr 0) (h49 0 0)
    simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, smul_smul, YJr,
      tail hDVf, tail (XVf 0), tail (hJcJc 0), Matrix.one_mul, S'Jr, hDJr,
      tail (SJr 0 0), s_alpha] at e
    exact e
  have e53b : (signC (sxy 0 0) / (Real.sqrt 2 : ℂ)) • (Uᴴ * DK) =
      signC (sxy 0 0) • (Df * Vᴴ) := by
    have e := r53b 0 0
    simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      tail (XJr 0 0), tail (XJc 0), tail hVV, Matrix.one_mul, YJr] at e
    exact e
  have e53a : U * Df = (1 / (Real.sqrt 2 : ℂ)) • (DK * V) := by
    have e := r53a' 0 0
    rw [← hU, ← hV] at e
    exact e
  clear_value U V
  have hs00 : signC (sxy 0 0) = 1 := by simp [sxy, signC]
  have hsq2 : (Real.sqrt 2 : ℂ) * (1 / (Real.sqrt 2 : ℂ)) = 1 := by
    field_simp [sqrt2_ne]
  have hsq2' : (1 / (Real.sqrt 2 : ℂ)) * (Real.sqrt 2 : ℂ) = 1 := by
    rw [mul_comm]; exact hsq2
  have hstar2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := Complex.conj_ofReal _
  have hstar2' : star (1 / (Real.sqrt 2 : ℂ)) = 1 / (Real.sqrt 2 : ℂ) := by
    rw [star_div₀, star_one, hstar2]
  rw [hs00] at e49a e53b
  have f49a : Uᴴ * (DK * V) = (Real.sqrt 2 : ℂ) • Df := by
    have := congrArg (fun Z => (Real.sqrt 2 : ℂ) • Z) e49a
    simp only [smul_smul, one_div] at this
    rw [mul_inv_cancel₀ sqrt2_ne, one_smul, mul_one] at this
    exact this
  have f53b : Uᴴ * DK = (Real.sqrt 2 : ℂ) • (Df * Vᴴ) := by
    have := congrArg (fun Z => (Real.sqrt 2 : ℂ) • Z) e53b
    simp only [smul_smul, one_div] at this
    rw [mul_inv_cancel₀ sqrt2_ne, one_smul, mul_one] at this
    exact this
  have hUU : Uᴴ * U = 1 := by
    refine posdef_right_cancel hDf ?_
    rw [Matrix.mul_assoc, e53a, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_assoc Uᴴ DK V,
      f49a, smul_smul, hsq2', one_smul, Matrix.one_mul]
  have hUU' : U * Uᴴ = 1 := by
    refine posdef_right_cancel hDK ?_
    rw [Matrix.mul_assoc, f53b, Matrix.mul_smul, e49b, smul_smul, hsq2, one_smul,
      Matrix.one_mul]
  -- adjoint versions
  have g53b : DK * U = (Real.sqrt 2 : ℂ) • (V * Df) := by
    have := congrArg Matrix.conjTranspose f53b
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_conjTranspose, hDKH, hDfH, hstar2] at this
    exact this
  have g49a : Vᴴ * (DK * U) = (Real.sqrt 2 : ℂ) • Df := by
    have := congrArg Matrix.conjTranspose f49a
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_conjTranspose, hDKH, hDfH, hstar2, Matrix.mul_assoc] at this
    exact this
  have g53a : Df * Uᴴ = (1 / (Real.sqrt 2 : ℂ)) • (Vᴴ * DK) := by
    have := congrArg Matrix.conjTranspose e53a
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_conjTranspose, hDKH, hDfH, hstar2'] at this
    exact this
  have g49b : V * (Df * Uᴴ) = (1 / (Real.sqrt 2 : ℂ)) • DK := by
    have := congrArg Matrix.conjTranspose e49b
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_conjTranspose, hDKH, hDfH, hstar2', Matrix.mul_assoc] at this
    exact this
  have hVV1 : Vᴴ * V = 1 := by
    refine posdef_right_cancel hDf ?_
    have hVDf : V * Df = (1 / (Real.sqrt 2 : ℂ)) • (DK * U) := by
      rw [g53b, smul_smul, hsq2', one_smul]
    rw [Matrix.mul_assoc, hVDf, Matrix.mul_smul, g49a, smul_smul, hsq2', one_smul,
      Matrix.one_mul]
  have hVV2 : V * Vᴴ = 1 := by
    refine posdef_right_cancel hDK ?_
    have hVDK : Vᴴ * DK = (Real.sqrt 2 : ℂ) • (Df * Uᴴ) := by
      rw [g53a, smul_smul, hsq2, one_smul]
    rw [Matrix.mul_assoc, hVDK, Matrix.mul_smul, g49b, smul_smul, hsq2, one_smul,
      Matrix.one_mul]
  refine ⟨U, V, hUU, hUU', hVV1, hVV2, by rw [Matrix.mul_assoc]; exact f49a,
    by rw [Matrix.mul_assoc]; exact e49b, fun x => ?_, fun y => ?_⟩
  · calc X x = X x * (Vf * Vfᴴ + Jc x * (Jc x)ᴴ) := (hXS' x).symm
      _ = X x * Vf * Vfᴴ + X x * Jc x * (Jc x)ᴴ := by
          rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [XVf, XJc]
  · calc Y y = Y y * (Vf * Vfᴴ + Jr y * (Jr y)ᴴ) := (hYS' y).symm
      _ = Y y * Vf * Vfᴴ + Y y * Jr y * (Jr y)ᴴ := by
          rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [YVf, YJr]


section kvec

/-- `|v⟩ ⊗ I_m` as a `(Q2 × m) × m` matrix -/
def kvec {m : ℕ} (v : Q2 → ℂ) : Matrix (Q2 × Fin m) (Fin m) ℂ :=
  Matrix.of fun p j => v p.1 * (if p.2 = j then 1 else 0)

lemma star_ite01 (c : Prop) [Decidable c] :
    star (if c then (1:ℂ) else 0) = if c then 1 else 0 := by
  split_ifs <;> simp

lemma kvec_ct_kvec {m : ℕ} (v w : Q2 → ℂ) :
    (kvec (m := m) v)ᴴ * kvec (m := m) w = (star v ⬝ᵥ w) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  ext j j'
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kvec, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_ite01,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, dotProduct, Pi.star_apply]
  by_cases h : j = j'
  · subst h
    simp only [if_true, mul_one]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp [mul_ite, ite_mul, Finset.sum_ite_eq']
  · simp only [if_neg h, mul_zero]
    refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun i _ => ?_
    by_cases h1 : i = j
    · subst h1; simp [h]
    · simp [h1]

lemma kvec_mul_ct {m : ℕ} (v : Q2 → ℂ) :
    kvec (m := m) v * (kvec (m := m) v)ᴴ = ketBra v ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) := by
  ext ⟨z, i⟩ ⟨z', i'⟩
  rw [Matrix.mul_apply]
  simp only [kvec, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_ite01,
    Matrix.kroneckerMap_apply, ketBra, Matrix.vecMulVec_apply, Matrix.one_apply, Pi.star_apply]
  by_cases h : i = i'
  · subst h
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  · simp only [if_neg h, mul_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h1 : i = j
    · subst h1; simp [Ne.symm h]
    · simp [h1]

lemma kron1_kvec {m : ℕ} (DK : Matrix (Fin m) (Fin m) ℂ) (v : Q2 → ℂ) :
    ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ DK) * kvec (m := m) v = kvec (m := m) v * DK := by
  ext ⟨z, i⟩ j
  simp only [kvec, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq]
  rcases z with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp <;> ring

end kvec


lemma sign_alg {ι : Type*} [Fintype ι] (E0 E1 F0 F1 D : Matrix ι ι ℂ) (s : ℂ)
    (h : (s = 1 ∧ E0 * D * F1 = 0 ∧ E1 * D * F0 = 0) ∨
      (s = -1 ∧ E0 * D * F0 = 0 ∧ E1 * D * F1 = 0)) :
    (E0 - E1) * D * (F0 - F1) = s • ((E0 + E1) * D * (F0 + F1)) ∧
    (E0 - E1) * D * (F0 + F1) = s • ((E0 + E1) * D * (F0 - F1)) := by
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, h1, h2, one_smul]
    constructor <;> abel
  · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, h1, h2, neg_smul,
      one_smul]
    constructor <;> abel

lemma cI_eq (x : Fin 2) : cI x = (⟨x.val, by omega⟩ : Fin 4).succ := by
  fin_cases x <;> rfl

lemma colTriple0_c (x : Fin 2) : colTriple 0 (⟨x.val, by omega⟩ : Fin 4) = cStr x := by
  fin_cases x <;> rfl

lemma rowTriple_r (y : Fin 2) : rowTriple (⟨y.val, by omega⟩ : Fin 4) = rStr y := by
  fin_cases y <;> rfl

lemma colTriple0 (k : Fin 4) : colTriple 0 k = rowTriple k := rfl

lemma sgA_cond : ∀ (x : Fin 2) (k : Fin 5), 2 ≤ k.val → ∀ a b : Fin 5,
    (a ∈ ({k} : Finset (Fin 5)) ∧ b ∉ ({(bridgeIdx x k).succ} : Finset (Fin 5))) ∨
    (a ∉ ({k} : Finset (Fin 5)) ∧ b ∈ ({(bridgeIdx x k).succ} : Finset (Fin 5))) →
    gFMS.V (.T x) (.C 0) a b = false := by decide

lemma sgB_cond : ∀ (y : Fin 2) (k : Fin 5), 2 ≤ k.val → ∀ a b : Fin 5,
    (a ∈ ({(bridgeIdx y k).succ} : Finset (Fin 5)) ∧ b ∉ ({k} : Finset (Fin 5))) ∨
    (a ∉ ({(bridgeIdx y k).succ} : Finset (Fin 5)) ∧ b ∈ ({k} : Finset (Fin 5))) →
    gFMS.V (.R 0) (.U y) a b = false := by decide

section core2
variable {n : ℕ} {D : Matrix (Fin n) (Fin n) ℂ} (hD : D.PosDef)
  {E : QA → Fin 5 → Matrix (Fin n) (Fin n) ℂ} {F : QB → Fin 5 → Matrix (Fin n) (Fin n) ℂ}
  (hE : ∀ q, IsPOVM (E q)) (hF : ∀ r, IsPOVM (F r))
  (hl : ∀ q r a b, gFMS.V q r a b = false → E q a * D * F r b = 0)
include hD hE hF hl

theorem core_pre : ∃ (m l : ℕ) (Wm : Matrix (Q2 × Fin m) (Fin n) ℂ)
    (Vf : Matrix (Fin n) (Fin l) ℂ) (DK : Matrix (Fin m) (Fin m) ℂ)
    (Df : Matrix (Fin l) (Fin l) ℂ) (U V : Matrix (Fin m) (Fin l) ℂ),
    Wm * Wmᴴ = 1 ∧ Vfᴴ * Vf = 1 ∧ Wm * Vf = 0 ∧ Vf * Vfᴴ + Wmᴴ * Wm = 1 ∧
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
    D = Vf * Df * Vfᴴ + Wmᴴ * ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ DK) * Wm ∧
    Uᴴ * DK * V = (Real.sqrt 2 : ℂ) • Df ∧ U * Df * Vᴴ = (1 / (Real.sqrt 2 : ℂ)) • DK ∧
    Dfᴴ = Df ∧ DKᴴ = DK ∧
    (∀ i, E (.R i) 0 = Vf * Vfᴴ) ∧
    (∀ i (k : Fin 4), E (.R i) k.succ =
      Wmᴴ * (rowProj i (rowTriple k) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Wm) ∧
    (∀ j, F (.C j) 0 = Vf * Vfᴴ) ∧
    (∀ j (k : Fin 4), F (.C j) k.succ =
      Wmᴴ * (colProj j (colTriple j k) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Wm) ∧
    (∀ x, E (.T x) 0 = (1/2 : ℂ) • ((Vf * Vfᴴ + Wmᴴ * kvec (m := m) (cvec x) *
        (kvec (m := m) (cvec x))ᴴ * Wm) + (Wmᴴ * kvec (m := m) (cvec x) * U * Vfᴴ +
        Vf * Uᴴ * (kvec (m := m) (cvec x))ᴴ * Wm))) ∧
    (∀ x, E (.T x) 1 = (1/2 : ℂ) • ((Vf * Vfᴴ + Wmᴴ * kvec (m := m) (cvec x) *
        (kvec (m := m) (cvec x))ᴴ * Wm) - (Wmᴴ * kvec (m := m) (cvec x) * U * Vfᴴ +
        Vf * Uᴴ * (kvec (m := m) (cvec x))ᴴ * Wm))) ∧
    (∀ x (k : Fin 5), 2 ≤ k.val → E (.T x) k =
      Wmᴴ * (colProj 0 (rowTriple (bridgeIdx x k)) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Wm) ∧
    (∀ y, F (.U y) 0 = (1/2 : ℂ) • ((Vf * Vfᴴ + Wmᴴ * kvec (m := m) (rvec y) *
        (kvec (m := m) (rvec y))ᴴ * Wm) + (Wmᴴ * kvec (m := m) (rvec y) * V * Vfᴴ +
        Vf * Vᴴ * (kvec (m := m) (rvec y))ᴴ * Wm))) ∧
    (∀ y, F (.U y) 1 = (1/2 : ℂ) • ((Vf * Vfᴴ + Wmᴴ * kvec (m := m) (rvec y) *
        (kvec (m := m) (rvec y))ᴴ * Wm) - (Wmᴴ * kvec (m := m) (rvec y) * V * Vfᴴ +
        Vf * Vᴴ * (kvec (m := m) (rvec y))ᴴ * Wm))) ∧
    (∀ y (k : Fin 5), 2 ≤ k.val → F (.U y) k =
      Wmᴴ * (rowProj 0 (rowTriple (bridgeIdx y k)) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Wm) := by
  classical
  obtain ⟨hRi, hCj, hPf, hPfD⟩ := flags hD hE hF hl
  obtain ⟨m, Wm, DK, hWW, hWW', hDK, hER, hFC, hWD⟩ := ms_sector hD hE hF hl
  set Pf := E (.R 0) 0 with hPfdef
  have hPfH : Pfᴴ = Pf := (Matrix.star_eq_conjTranspose Pf).symm.trans hPf.isSelfAdjoint.star_eq
  have hPfP : Pf * Pf = Pf := hPf.isIdempotentElem
  obtain ⟨l, Vf, hVV, hVVP⟩ := proj_isometry (P := Pf) hPfH hPfP
  have hDH : Dᴴ = D := hD.1.eq
  have hDKH : DKᴴ = DK := hDK.1.eq
  have hcomp : Vf * Vfᴴ + Wmᴴ * Wm = 1 := by rw [hVVP, hWW']; abel
  have hWPf : Wm * Pf = 0 := by
    have : Wm * (Wmᴴ * Wm) = Wm := by rw [← Matrix.mul_assoc, hWW, Matrix.one_mul]
    rw [hWW', Matrix.mul_sub, Matrix.mul_one] at this
    have h2 : Wm - Wm * Pf = Wm - 0 := by rw [this, sub_zero]
    exact sub_right_injective h2
  have hWVf : Wm * Vf = 0 := by
    have : Vf = Pf * Vf := by rw [← hVVP, Matrix.mul_assoc, hVV, Matrix.mul_one]
    rw [this, ← Matrix.mul_assoc, hWPf, Matrix.zero_mul]
  have hPfWm : Pf * Wmᴴ = 0 := by
    have := congrArg Matrix.conjTranspose hWPf
    rwa [Matrix.conjTranspose_mul, hPfH, Matrix.conjTranspose_zero] at this
  have hVfWm : Vfᴴ * Wmᴴ = 0 := by
    have := congrArg Matrix.conjTranspose hWVf
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero] at this
  have hDWm : D * Wmᴴ = Wmᴴ * ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ DK) := by
    calc D * Wmᴴ = (Vf * Vfᴴ + Wmᴴ * Wm) * D * Wmᴴ := by rw [hcomp, Matrix.one_mul]
      _ = Pf * D * Wmᴴ + Wmᴴ * (Wm * D * Wmᴴ) := by
          rw [hVVP, Matrix.add_mul, Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = Wmᴴ * ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ DK) := by
          rw [hPfD.eq, Matrix.mul_assoc, hPfWm, Matrix.mul_zero, zero_add, hWD]
  set Df := Vfᴴ * D * Vf with hDfdef
  have hVinj : Function.Injective Vf.mulVec := by
    intro x y hxy
    have := congrArg (fun v => Vfᴴ *ᵥ v) hxy
    simpa [Matrix.mulVec_mulVec, hVV] using this
  have hDf : Df.PosDef := hD.conjTranspose_mul_mul_same hVinj
  have hDfH : Dfᴴ = Df := hDf.1.eq
  have hDVf : D * Vf = Vf * Df := by
    have h1 : Vf = Pf * Vf := by rw [← hVVP, Matrix.mul_assoc, hVV, Matrix.mul_one]
    calc D * Vf = D * Pf * Vf := by rw [Matrix.mul_assoc, ← h1]
      _ = Vf * Df := by rw [← hPfD.eq, ← hVVP]; simp only [hDfdef, Matrix.mul_assoc]
  have hDdec : D = Vf * Df * Vfᴴ + Wmᴴ * ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ DK) * Wm := by
    calc D = D * (Vf * Vfᴴ + Wmᴴ * Wm) := by rw [hcomp, Matrix.mul_one]
      _ = D * Vf * Vfᴴ + D * Wmᴴ * Wm := by rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hDVf, hDWm]
  -- the isometries onto `|c_x⟩ ⊗ K` and `|r_y⟩ ⊗ K`
  set Jc : Fin 2 → Matrix (Fin n) (Fin m) ℂ := fun x => Wmᴴ * kvec (m := m) (cvec x) with hJc
  set Jr : Fin 2 → Matrix (Fin n) (Fin m) ℂ := fun y => Wmᴴ * kvec (m := m) (rvec y) with hJr
  have hJcJc : ∀ x, (Jc x)ᴴ * Jc x = 1 := fun x => by
    simp only [hJc, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wm, hWW, Matrix.one_mul, kvec_ct_kvec, cc_inner,
      one_smul]
  have hJrJr : ∀ y, (Jr y)ᴴ * Jr y = 1 := fun y => by
    simp only [hJr, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wm, hWW, Matrix.one_mul, kvec_ct_kvec, rr_inner,
      one_smul]
  have hJcJr : ∀ x y, (Jc x)ᴴ * Jr y = (signC (sxy x y) / (Real.sqrt 2 : ℂ)) • 1 := fun x y => by
    simp only [hJc, hJr, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wm, hWW, Matrix.one_mul, kvec_ct_kvec, cr_inner]
  have hVJc : ∀ x, Vfᴴ * Jc x = 0 := fun x => by
    simp only [hJc]; rw [← Matrix.mul_assoc, hVfWm, Matrix.zero_mul]
  have hVJr : ∀ y, Vfᴴ * Jr y = 0 := fun y => by
    simp only [hJr]; rw [← Matrix.mul_assoc, hVfWm, Matrix.zero_mul]
  have hDJc : ∀ x, D * Jc x = Jc x * DK := fun x => by
    simp only [hJc]; rw [← Matrix.mul_assoc, hDWm, Matrix.mul_assoc, kron1_kvec,
      Matrix.mul_assoc]
  have hDJr : ∀ y, D * Jr y = Jr y * DK := fun y => by
    simp only [hJr]; rw [← Matrix.mul_assoc, hDWm, Matrix.mul_assoc, kron1_kvec,
      Matrix.mul_assoc]
  have hPic : ∀ x, F (.C 0) (cI x) = Jc x * (Jc x)ᴴ := fun x => by
    rw [cI_eq, hFC, colTriple0_c, colProj_c, ← kvec_mul_ct]
    simp only [hJc, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hPir : ∀ y, E (.R 0) (cI y) = Jr y * (Jr y)ᴴ := fun y => by
    rw [cI_eq, hER, rowTriple_r, rowProj_r, ← kvec_mul_ct]
    simp only [hJr, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  -- bridges
  have hbrA : ∀ x, E (.T x) 0 + E (.T x) 1 = Vf * Vfᴴ + Jc x * (Jc x)ᴴ ∧
      IsStarProjection (E (.T x) 0 + E (.T x) 1) := fun x => by
    have h := cellW hD hE hF hl (.T x) (.C 0) {0, 1} {0, cI x} (by revert x; decide)
    rw [Finset.sum_pair (by decide), Finset.sum_pair (cI_ne_zero x)] at h
    refine ⟨?_, h.2.1⟩
    rw [h.1, hCj, hPic, hVVP]
  have hbrB : ∀ y, F (.U y) 0 + F (.U y) 1 = Vf * Vfᴴ + Jr y * (Jr y)ᴴ ∧
      IsStarProjection (F (.U y) 0 + F (.U y) 1) := fun y => by
    have h := cellW hD hE hF hl (.R 0) (.U y) {0, cI y} {0, 1} (by revert y; decide)
    rw [Finset.sum_pair (cI_ne_zero y), Finset.sum_pair (by decide)] at h
    refine ⟨?_, h.1 ▸ h.2.1⟩
    rw [← h.1, hPir, hVVP]
  -- the sign observables and their supports
  set X : Fin 2 → Matrix (Fin n) (Fin n) ℂ := fun x => E (.T x) 0 - E (.T x) 1 with hX
  set Y : Fin 2 → Matrix (Fin n) (Fin n) ℂ := fun y => F (.U y) 0 - F (.U y) 1 with hY
  have hXH : ∀ x, (X x)ᴴ = X x := fun x => by
    simp only [hX, Matrix.conjTranspose_sub, ((hE _).1 0).1.eq, ((hE _).1 1).1.eq]
  have hYH : ∀ y, (Y y)ᴴ = Y y := fun y => by
    simp only [hY, Matrix.conjTranspose_sub, ((hF _).1 0).1.eq, ((hF _).1 1).1.eq]
  have hsupA : ∀ x, X x * (E (.T x) 0 + E (.T x) 1) = X x := fun x => by
    have h0 : E (.T x) 0 * (1 - (E (.T x) 0 + E (.T x) 1)) = 0 :=
      le_proj_mul ((hE _).1 0) (by rw [add_sub_cancel_left]; exact (hE _).1 1) (hbrA x).2
    have h1 : E (.T x) 1 * (1 - (E (.T x) 0 + E (.T x) 1)) = 0 :=
      le_proj_mul ((hE _).1 1) (by rw [add_sub_cancel_right]; exact (hE _).1 0) (hbrA x).2
    have : X x * (1 - (E (.T x) 0 + E (.T x) 1)) = 0 := by
      simp only [hX, Matrix.sub_mul, h0, h1, sub_zero]
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at this
    exact this.symm
  have hsupB : ∀ y, Y y * (F (.U y) 0 + F (.U y) 1) = Y y := fun y => by
    have h0 : F (.U y) 0 * (1 - (F (.U y) 0 + F (.U y) 1)) = 0 :=
      le_proj_mul ((hF _).1 0) (by rw [add_sub_cancel_left]; exact (hF _).1 1) (hbrB y).2
    have h1 : F (.U y) 1 * (1 - (F (.U y) 0 + F (.U y) 1)) = 0 :=
      le_proj_mul ((hF _).1 1) (by rw [add_sub_cancel_right]; exact (hF _).1 0) (hbrB y).2
    have : Y y * (1 - (F (.U y) 0 + F (.U y) 1)) = 0 := by
      simp only [hY, Matrix.sub_mul, h0, h1, sub_zero]
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at this
    exact this.symm
  have hSAH : ∀ x, (Vf * Vfᴴ + Jc x * (Jc x)ᴴ)ᴴ = Vf * Vfᴴ + Jc x * (Jc x)ᴴ := fun x => by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hSBH : ∀ y, (Vf * Vfᴴ + Jr y * (Jr y)ᴴ)ᴴ = Vf * Vfᴴ + Jr y * (Jr y)ᴴ := fun y => by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hXS' : ∀ x, X x * (Vf * Vfᴴ + Jc x * (Jc x)ᴴ) = X x := fun x => by
    rw [← (hbrA x).1]; exact hsupA x
  have hXS : ∀ x, (Vf * Vfᴴ + Jc x * (Jc x)ᴴ) * X x = X x := fun x => by
    have := congrArg Matrix.conjTranspose (hXS' x)
    rwa [Matrix.conjTranspose_mul, hXH, hSAH] at this
  have hYS' : ∀ y, Y y * (Vf * Vfᴴ + Jr y * (Jr y)ᴴ) = Y y := fun y => by
    rw [← (hbrB y).1]; exact hsupB y
  have hYS : ∀ y, (Vf * Vfᴴ + Jr y * (Jr y)ᴴ) * Y y = Y y := fun y => by
    have := congrArg Matrix.conjTranspose (hYS' y)
    rwa [Matrix.conjTranspose_mul, hYH, hSBH] at this
  -- the frustrated sign table
  have hsgn : ∀ x y, (signC (sxy x y) = 1 ∧ E (.T x) 0 * D * F (.U y) 1 = 0 ∧
      E (.T x) 1 * D * F (.U y) 0 = 0) ∨ (signC (sxy x y) = -1 ∧
      E (.T x) 0 * D * F (.U y) 0 = 0 ∧ E (.T x) 1 * D * F (.U y) 1 = 0) := by
    intro x y
    fin_cases x <;> fin_cases y
    · exact Or.inl ⟨by simp [sxy, signC], hl _ _ _ _ (by decide), hl _ _ _ _ (by decide)⟩
    · exact Or.inl ⟨by simp [sxy, signC], hl _ _ _ _ (by decide), hl _ _ _ _ (by decide)⟩
    · exact Or.inl ⟨by simp [sxy, signC], hl _ _ _ _ (by decide), hl _ _ _ _ (by decide)⟩
    · exact Or.inr ⟨by simp [sxy, signC], hl _ _ _ _ (by decide), hl _ _ _ _ (by decide)⟩
  have h49 : ∀ x y, X x * D * Y y = signC (sxy x y) •
      ((Vf * Vfᴴ + Jc x * (Jc x)ᴴ) * D * (Vf * Vfᴴ + Jr y * (Jr y)ᴴ)) := fun x y => by
    rw [← (hbrA x).1, ← (hbrB y).1]
    exact (sign_alg _ _ _ _ D _ (hsgn x y)).1
  have h50 : ∀ x y, X x * D * (Vf * Vfᴴ + Jr y * (Jr y)ᴴ) = signC (sxy x y) •
      ((Vf * Vfᴴ + Jc x * (Jc x)ᴴ) * D * Y y) := fun x y => by
    rw [← (hbrA x).1, ← (hbrB y).1]
    exact (sign_alg _ _ _ _ D _ (hsgn x y)).2
  obtain ⟨U, V, hUU, hUU', hVV1, hVV2, hUDV, hUDfV, hXf, hYf⟩ :=
    bridge_core D hDH Vf Df DK hDf hDK Jc Jr hVV hJcJc hJrJr hJcJr hVJc hVJr hDVf hDJc hDJr
      X Y hXH hYH hXS hXS' hYS hYS' h49 h50
  have hJcJcH : ∀ x, Jc x * (Jc x)ᴴ = Wmᴴ * kvec (m := m) (cvec x) * (kvec (m := m) (cvec x))ᴴ * Wm :=
    fun x => by simp only [hJc, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hJrJrH : ∀ y, Jr y * (Jr y)ᴴ = Wmᴴ * kvec (m := m) (rvec y) * (kvec (m := m) (rvec y))ᴴ * Wm :=
    fun y => by simp only [hJr, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hXf' : ∀ x, E (.T x) 0 - E (.T x) 1 = Wmᴴ * kvec (m := m) (cvec x) * U * Vfᴴ +
      Vf * Uᴴ * (kvec (m := m) (cvec x))ᴴ * Wm := fun x => by
    have := hXf x
    simp only [hX, hJc, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at this
    rw [this]; simp only [Matrix.mul_assoc]
  have hYf' : ∀ y, F (.U y) 0 - F (.U y) 1 = Wmᴴ * kvec (m := m) (rvec y) * V * Vfᴴ +
      Vf * Vᴴ * (kvec (m := m) (rvec y))ᴴ * Wm := fun y => by
    have := hYf y
    simp only [hY, hJr, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at this
    rw [this]; simp only [Matrix.mul_assoc]
  refine ⟨m, l, Wm, Vf, DK, Df, U, V, hWW, hVV, hWVf, hcomp, hUU, hUU', hVV1, hVV2, hDdec, hUDV,
    hUDfV, hDfH, hDKH, fun i => (hRi i).trans hVVP.symm, hER, fun j => (hCj j).trans hVVP.symm,
    hFC, fun x => ?_, fun x => ?_, fun x k hk => ?_, fun y => ?_, fun y => ?_, fun y k hk => ?_⟩
  · rw [← hJcJcH, ← (hbrA x).1, ← hXf' x]; module
  · rw [← hJcJcH, ← (hbrA x).1, ← hXf' x]; module
  · have h := cellW hD hE hF hl (.T x) (.C 0) {k} {(bridgeIdx x k).succ} (sgA_cond x k hk)
    rw [Finset.sum_singleton, Finset.sum_singleton] at h
    rw [h.1, hFC, colTriple0]
  · rw [← hJrJrH, ← (hbrB y).1, ← hYf' y]; module
  · rw [← hJrJrH, ← (hbrB y).1, ← hYf' y]; module
  · have h := cellW hD hE hF hl (.R 0) (.U y) {(bridgeIdx y k).succ} {k} (sgB_cond y k hk)
    rw [Finset.sum_singleton, Finset.sum_singleton] at h
    rw [← h.1, hER]

end core2


section blocks
variable {l : ℕ}

/-- stacking a flag row block on top of a Magic-Square row block -/
def stk {κ : Type*} (A : Matrix (Fin l) κ ℂ) (B : Matrix (Q2 × Fin l) κ ℂ) :
    Matrix (HF × Fin l) κ ℂ :=
  Matrix.of fun p i => Option.elim p.1 (A p.2 i) (fun z => B (z, p.2) i)

/-- a 2 × 2 block matrix on `H ⊗ ℂ^l` -/
def blk (a : Matrix (Fin l) (Fin l) ℂ) (b : Matrix (Fin l) (Q2 × Fin l) ℂ)
    (c : Matrix (Q2 × Fin l) (Fin l) ℂ) (d : Matrix (Q2 × Fin l) (Q2 × Fin l) ℂ) :
    Matrix (HF × Fin l) (HF × Fin l) ℂ :=
  Matrix.of fun p q => Option.elim p.1 (Option.elim q.1 (a p.2 q.2) (fun z' => b p.2 (z', q.2)))
    (fun z => Option.elim q.1 (c (z, p.2) q.2) (fun z' => d (z, p.2) (z', q.2)))

lemma stk_mul {κ ν : Type*} [Fintype κ] (A : Matrix (Fin l) κ ℂ) (B : Matrix (Q2 × Fin l) κ ℂ)
    (M : Matrix κ ν ℂ) : stk A B * M = stk (A * M) (B * M) := by
  ext ⟨h, j⟩ i
  cases h <;> simp [stk, Matrix.mul_apply]

lemma stk_mul_ct {κ : Type*} [Fintype κ] (A A' : Matrix (Fin l) κ ℂ)
    (B B' : Matrix (Q2 × Fin l) κ ℂ) :
    stk A B * (stk A' B')ᴴ = blk (A * A'ᴴ) (A * B'ᴴ) (B * A'ᴴ) (B * B'ᴴ) := by
  ext ⟨h, j⟩ ⟨h', j'⟩
  cases h <;> cases h' <;> simp [stk, blk, Matrix.mul_apply, Matrix.conjTranspose_apply]

lemma blk_add (a b c d a' b' c' d') :
    blk (l := l) a b c d + blk a' b' c' d' = blk (a + a') (b + b') (c + c') (d + d') := by
  ext ⟨h, j⟩ ⟨h', j'⟩
  cases h <;> cases h' <;> simp [blk]

lemma blk_smul (r : ℂ) (a b c d) :
    r • blk (l := l) a b c d = blk (r • a) (r • b) (r • c) (r • d) := by
  ext ⟨h, j⟩ ⟨h', j'⟩
  cases h <;> cases h' <;> simp [blk]

lemma kron_blk (M : Matrix HF HF ℂ) :
    M ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℂ) = blk (M none none • 1)
      (Matrix.of fun j p => M none (some p.1) * (1 : Matrix (Fin l) (Fin l) ℂ) j p.2)
      (Matrix.of fun p j => M (some p.1) none * (1 : Matrix (Fin l) (Fin l) ℂ) p.2 j)
      ((Matrix.of fun z z' => M (some z) (some z')) ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℂ)) := by
  ext ⟨h, j⟩ ⟨h', j'⟩
  cases h <;> cases h' <;> simp [blk, Matrix.kroneckerMap_apply, Matrix.smul_apply]

/-- `|c⟩ ⊗ M` -/
def kvecM {m : ℕ} (c : Q2 → ℂ) (M : Matrix (Fin l) (Fin m) ℂ) : Matrix (Q2 × Fin l) (Fin m) ℂ :=
  Matrix.of fun p i => c p.1 * M p.2 i

lemma kron_kvec {m : ℕ} (M : Matrix (Fin l) (Fin m) ℂ) (c : Q2 → ℂ) :
    ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ M) * kvec (m := m) c = kvecM c M := by
  ext ⟨z, j⟩ i
  simp only [kvec, kvecM, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq]
  rcases z with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp <;> ring

lemma kvecM_mul {m m' : ℕ} (c : Q2 → ℂ) (M : Matrix (Fin l) (Fin m) ℂ)
    (N : Matrix (Fin m) (Fin m') ℂ) : kvecM c M * N = kvecM c (M * N) := by
  ext ⟨z, j⟩ i
  simp [kvecM, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

lemma kvecM_mul_ct {m : ℕ} (c : Q2 → ℂ) (M M' : Matrix (Fin l) (Fin m) ℂ) :
    kvecM c M * (kvecM c M')ᴴ = ketBra c ⊗ₖ (M * M'ᴴ) := by
  ext ⟨z, j⟩ ⟨z', j'⟩
  simp [kvecM, Matrix.mul_apply, Matrix.kroneckerMap_apply, ketBra, Matrix.vecMulVec_apply,
    Finset.mul_sum, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma mul_kvecM_ct {m : ℕ} (c : Q2 → ℂ) (N M : Matrix (Fin l) (Fin m) ℂ) :
    N * (kvecM c M)ᴴ = Matrix.of fun j p => star (c p.1) * (N * Mᴴ) j p.2 := by
  ext j ⟨z', j'⟩
  simp [kvecM, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end blocks


/-- `(|⊥⟩ + σ|c⟩)/√2` -/
noncomputable def tv (c : Q2 → ℂ) (σ : ℂ) : HF → ℂ :=
  fun h => Option.elim h (1 / (Real.sqrt 2 : ℂ)) (fun u => σ * c u / (Real.sqrt 2 : ℂ))

lemma tvec_tv (x : Fin 2) (a : ℤˣ) : tvec x a = tv (cvec x) (signC a) := by
  funext h; cases h <;> rfl

lemma uvec_tv (y : Fin 2) (b : ℤˣ) : uvec y b = tv (rvec y) (signC b) := by
  funext h; cases h <;> rfl

section meas
variable {n m l : ℕ} {Wm : Matrix (Q2 × Fin m) (Fin n) ℂ} {Vf : Matrix (Fin n) (Fin l) ℂ}
  {U : Matrix (Fin m) (Fin l) ℂ}
  (hWW : Wm * Wmᴴ = 1) (hVV : Vfᴴ * Vf = 1) (hWVf : Wm * Vf = 0) (hUU : Uᴴ * U = 1)
include hWW hVV hWVf hUU

lemma W_Vf : stk Vfᴴ (((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Uᴴ) * Wm) * Vf =
    stk (1 : Matrix (Fin l) (Fin l) ℂ) 0 := by
  rw [stk_mul, hVV, Matrix.mul_assoc, hWVf, Matrix.mul_zero]

lemma W_Wm : stk Vfᴴ (((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Uᴴ) * Wm) * Wmᴴ =
    stk 0 ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Uᴴ) := by
  have h : Vfᴴ * Wmᴴ = 0 := by
    have := congrArg Matrix.conjTranspose hWVf
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero] at this
  rw [stk_mul, h, Matrix.mul_assoc, hWW, Matrix.mul_one]

lemma meas_flag : stk Vfᴴ (((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Uᴴ) * Wm) * (Vf * Vfᴴ) *
    (stk Vfᴴ (((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Uᴴ) * Wm))ᴴ = flagProj ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℂ) := by
  set W := stk Vfᴴ (((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Uᴴ) * Wm)
  have e : W * (Vf * Vfᴴ) * Wᴴ = (W * Vf) * (W * Vf)ᴴ := by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [e, W_Vf hWW hVV hWVf hUU, stk_mul_ct, kron_blk]
  congr 1
  · ext i j; simp [flagProj, Matrix.one_apply]
  · ext i p; simp [flagProj]
  · ext p i; simp [flagProj]
  · ext p q; simp [flagProj, Matrix.kroneckerMap_apply]

lemma meas_ms (P : Matrix Q2 Q2 ℂ) : stk Vfᴴ (((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Uᴴ) * Wm) *
    (Wmᴴ * (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Wm) *
    (stk Vfᴴ (((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Uᴴ) * Wm))ᴴ = emb P ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℂ) := by
  set W := stk Vfᴴ (((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Uᴴ) * Wm)
  have e : W * (Wmᴴ * (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Wm) * Wᴴ =
      (W * Wmᴴ) * (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * (W * Wmᴴ)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [e, W_Wm hWW hVV hWVf hUU, stk_mul, stk_mul_ct, kron_blk]
  have hk : ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Uᴴ) * (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
      ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Uᴴ)ᴴ = P ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, hUU]
  rw [hk]
  congr 1
  · ext i j; simp [emb]
  · ext i p; simp [emb]
  · ext p i; simp [emb]

lemma meas_sign (c : Q2 → ℂ) (σ : ℂ) (hσ : star σ = σ) (hσ2 : σ * σ = 1) :
    stk Vfᴴ (((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Uᴴ) * Wm) *
    ((1/2 : ℂ) • ((Vf * Vfᴴ + Wmᴴ * kvec (m := m) c * (kvec (m := m) c)ᴴ * Wm) +
      σ • (Wmᴴ * kvec (m := m) c * U * Vfᴴ + Vf * Uᴴ * (kvec (m := m) c)ᴴ * Wm))) *
    (stk Vfᴴ (((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Uᴴ) * Wm))ᴴ =
      ketBra (tv c σ) ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℂ) := by
  set W := stk Vfᴴ (((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Uᴴ) * Wm)
  have hWV := W_Vf hWW hVV hWVf hUU
  have hWW' := W_Wm hWW hVV hWVf hUU
  have hUH : Uᴴ * Uᴴᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose, hUU]
  have hWk : W * Wmᴴ * kvec (m := m) c = stk 0 (kvecM c Uᴴ) := by
    rw [hWW', stk_mul, Matrix.zero_mul, kron_kvec]
  have e1 : W * (Vf * Vfᴴ) * Wᴴ = blk 1 0 0 0 := by
    have e : W * (Vf * Vfᴴ) * Wᴴ = (W * Vf) * (W * Vf)ᴴ := by
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [e, hWV, stk_mul_ct]; simp
  have e2 : W * (Wmᴴ * kvec (m := m) c * (kvec (m := m) c)ᴴ * Wm) * Wᴴ =
      blk 0 0 0 (ketBra c ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℂ)) := by
    have e : W * (Wmᴴ * kvec (m := m) c * (kvec (m := m) c)ᴴ * Wm) * Wᴴ =
        (W * Wmᴴ * kvec (m := m) c) * (W * Wmᴴ * kvec (m := m) c)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [e, hWk, stk_mul_ct, kvecM_mul_ct, hUH]; simp
  have e3 : W * (Wmᴴ * kvec (m := m) c * U * Vfᴴ) * Wᴴ = blk 0 0 (kvecM c 1) 0 := by
    have e : W * (Wmᴴ * kvec (m := m) c * U * Vfᴴ) * Wᴴ =
        (W * Wmᴴ * kvec (m := m) c * U) * (W * Vf)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [e, hWk, hWV, stk_mul, kvecM_mul, hUU, stk_mul_ct]; simp
  have e4 : W * (Vf * Uᴴ * (kvec (m := m) c)ᴴ * Wm) * Wᴴ =
      blk 0 (Matrix.of fun j p => star (c p.1) * (1 : Matrix (Fin l) (Fin l) ℂ) j p.2) 0 0 := by
    have e : W * (Vf * Uᴴ * (kvec (m := m) c)ᴴ * Wm) * Wᴴ =
        (W * Vf * Uᴴ) * (W * Wmᴴ * kvec (m := m) c)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [e, hWk, hWV, stk_mul, Matrix.one_mul, Matrix.zero_mul, stk_mul_ct, mul_kvecM_ct, hUH]
    simp
  have hlin : W * ((1/2 : ℂ) • ((Vf * Vfᴴ + Wmᴴ * kvec (m := m) c * (kvec (m := m) c)ᴴ * Wm) +
      σ • (Wmᴴ * kvec (m := m) c * U * Vfᴴ + Vf * Uᴴ * (kvec (m := m) c)ᴴ * Wm))) * Wᴴ =
      (1/2 : ℂ) • ((W * (Vf * Vfᴴ) * Wᴴ + W * (Wmᴴ * kvec (m := m) c * (kvec (m := m) c)ᴴ * Wm) * Wᴴ)
        + σ • (W * (Wmᴴ * kvec (m := m) c * U * Vfᴴ) * Wᴴ +
          W * (Vf * Uᴴ * (kvec (m := m) c)ᴴ * Wm) * Wᴴ)) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
  rw [hlin, e1, e2, e3, e4, blk_add, blk_add, blk_smul, blk_add, blk_smul, kron_blk]
  have h2 := sqrt2_sq
  have hne := sqrt2_ne
  have hs2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := Complex.conj_ofReal _
  congr 1
  · ext i j
    simp only [tv, ketBra, Matrix.vecMulVec_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.zero_apply, Option.elim, Pi.star_apply, star_div₀, star_one, hs2, smul_eq_mul]
    by_cases h : i = j
    · subst h; simp only [Matrix.one_apply_eq]; field_simp; rw [sqrt2_sq']; ring
    · simp [Matrix.one_apply_ne h]
  · ext i p
    simp only [tv, ketBra, Matrix.vecMulVec_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.zero_apply, Option.elim, Pi.star_apply, star_div₀, star_one, hs2, smul_eq_mul,
      Matrix.of_apply, star_mul', hσ]
    field_simp
    rw [sqrt2_sq']; ring
  · ext p i
    simp only [tv, ketBra, Matrix.vecMulVec_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.zero_apply, Option.elim, Pi.star_apply, star_div₀, star_one, hs2, smul_eq_mul,
      Matrix.of_apply, kvecM]
    field_simp
    rw [sqrt2_sq']; ring
  · ext p q
    simp only [tv, ketBra, Matrix.vecMulVec_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.zero_apply, Option.elim, Pi.star_apply, star_div₀, star_one, hs2, smul_eq_mul,
      Matrix.of_apply, Matrix.kroneckerMap_apply, star_mul', hσ]
    field_simp
    rw [sqrt2_sq']
    linear_combination (-2 * (c p.1 * star (c q.1) * (1 : Matrix (Fin l) (Fin l) ℂ) p.2 q.2)) * hσ2

end meas


section ideal

lemma idealM_R0 (i : Fin 3) : idealM (.R i) 0 = flagProj := by simp [idealM, decA]
lemma idealM_Rs (i : Fin 3) (k : Fin 4) : idealM (.R i) k.succ = emb (rowProj i (rowTriple k)) := by
  simp [idealM, decA, Fin.succ_ne_zero]
lemma idealM_T0 (x : Fin 2) : idealM (.T x) 0 = ketBra (tvec x 1) := by simp [idealM, decA]
lemma idealM_T1 (x : Fin 2) : idealM (.T x) 1 = ketBra (tvec x (-1)) := by simp [idealM, decA]
lemma idealM_Tk (x : Fin 2) (k : Fin 5) (hk : 2 ≤ k.val) :
    idealM (.T x) k = emb (colProj 0 (rowTriple (bridgeIdx x k))) := by
  have h0 : k ≠ 0 := fun h => by rw [h] at hk; simp at hk
  have h1 : k ≠ 1 := fun h => by rw [h] at hk; simp at hk
  simp [idealM, decA, h0, h1]
lemma idealN_C0 (j : Fin 3) : idealN (.C j) 0 = flagProj := by simp [idealN, decB]
lemma idealN_Cs (j : Fin 3) (k : Fin 4) :
    idealN (.C j) k.succ = emb (colProj j (colTriple j k)) := by
  simp [idealN, decB, Fin.succ_ne_zero]
lemma idealN_U0 (y : Fin 2) : idealN (.U y) 0 = ketBra (uvec y 1) := by simp [idealN, decB]
lemma idealN_U1 (y : Fin 2) : idealN (.U y) 1 = ketBra (uvec y (-1)) := by simp [idealN, decB]
lemma idealN_Uk (y : Fin 2) (k : Fin 5) (hk : 2 ≤ k.val) :
    idealN (.U y) k = emb (rowProj 0 (rowTriple (bridgeIdx y k))) := by
  have h0 : k ≠ 0 := fun h => by rw [h] at hk; simp at hk
  have h1 : k ≠ 1 := fun h => by rw [h] at hk; simp at hk
  simp [idealN, decB, h0, h1]

lemma fin5_cases (k : Fin 5) : k = 0 ∨ k = 1 ∨ 2 ≤ k.val := by
  fin_cases k <;> simp

end ideal


section allmeas
variable {n m l : ℕ} {Wm : Matrix (Q2 × Fin m) (Fin n) ℂ} {Vf : Matrix (Fin n) (Fin l) ℂ}
  {U : Matrix (Fin m) (Fin l) ℂ}
  (hWW : Wm * Wmᴴ = 1) (hVV : Vfᴴ * Vf = 1) (hWVf : Wm * Vf = 0) (hUU : Uᴴ * U = 1)
include hWW hVV hWVf hUU

lemma alice_all (E : QA → Fin 5 → Matrix (Fin n) (Fin n) ℂ)
    (hR0 : ∀ i, E (.R i) 0 = Vf * Vfᴴ)
    (hRs : ∀ i (k : Fin 4), E (.R i) k.succ =
      Wmᴴ * (rowProj i (rowTriple k) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Wm)
    (hT0 : ∀ x, E (.T x) 0 = (1/2 : ℂ) • ((Vf * Vfᴴ + Wmᴴ * kvec (m := m) (cvec x) *
        (kvec (m := m) (cvec x))ᴴ * Wm) + (Wmᴴ * kvec (m := m) (cvec x) * U * Vfᴴ +
        Vf * Uᴴ * (kvec (m := m) (cvec x))ᴴ * Wm)))
    (hT1 : ∀ x, E (.T x) 1 = (1/2 : ℂ) • ((Vf * Vfᴴ + Wmᴴ * kvec (m := m) (cvec x) *
        (kvec (m := m) (cvec x))ᴴ * Wm) - (Wmᴴ * kvec (m := m) (cvec x) * U * Vfᴴ +
        Vf * Uᴴ * (kvec (m := m) (cvec x))ᴴ * Wm)))
    (hTk : ∀ x (k : Fin 5), 2 ≤ k.val → E (.T x) k =
      Wmᴴ * (colProj 0 (rowTriple (bridgeIdx x k)) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Wm) :
    ∀ q a, stk Vfᴴ (((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Uᴴ) * Wm) * E q a *
      (stk Vfᴴ (((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Uᴴ) * Wm))ᴴ =
        idealM q a ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℂ) := by
  intro q a
  cases q with
  | R i =>
    by_cases h : a = 0
    · subst h; rw [hR0, meas_flag hWW hVV hWVf hUU, idealM_R0]
    · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr h
      rw [hRs, meas_ms hWW hVV hWVf hUU, idealM_Rs]
  | T x =>
    rcases fin5_cases a with rfl | rfl | hk
    · have hm := meas_sign hWW hVV hWVf hUU (cvec x) 1 (by simp) (by simp)
      rw [one_smul] at hm
      rw [hT0, idealM_T0, tvec_tv, show signC (1 : ℤˣ) = 1 by simp [signC]]
      exact hm
    · have hm := meas_sign hWW hVV hWVf hUU (cvec x) (-1) (by simp) (by simp)
      rw [neg_one_smul, ← sub_eq_add_neg] at hm
      rw [hT1, idealM_T1, tvec_tv, show signC (-1 : ℤˣ) = -1 by simp [signC]]
      exact hm
    · rw [hTk x a hk, meas_ms hWW hVV hWVf hUU, idealM_Tk x a hk]

lemma bob_all (F : QB → Fin 5 → Matrix (Fin n) (Fin n) ℂ)
    (hC0 : ∀ j, F (.C j) 0 = Vf * Vfᴴ)
    (hCs : ∀ j (k : Fin 4), F (.C j) k.succ =
      Wmᴴ * (colProj j (colTriple j k) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Wm)
    (hU0 : ∀ y, F (.U y) 0 = (1/2 : ℂ) • ((Vf * Vfᴴ + Wmᴴ * kvec (m := m) (rvec y) *
        (kvec (m := m) (rvec y))ᴴ * Wm) + (Wmᴴ * kvec (m := m) (rvec y) * U * Vfᴴ +
        Vf * Uᴴ * (kvec (m := m) (rvec y))ᴴ * Wm)))
    (hU1 : ∀ y, F (.U y) 1 = (1/2 : ℂ) • ((Vf * Vfᴴ + Wmᴴ * kvec (m := m) (rvec y) *
        (kvec (m := m) (rvec y))ᴴ * Wm) - (Wmᴴ * kvec (m := m) (rvec y) * U * Vfᴴ +
        Vf * Uᴴ * (kvec (m := m) (rvec y))ᴴ * Wm)))
    (hUk : ∀ y (k : Fin 5), 2 ≤ k.val → F (.U y) k =
      Wmᴴ * (rowProj 0 (rowTriple (bridgeIdx y k)) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Wm) :
    ∀ r b, stk Vfᴴ (((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Uᴴ) * Wm) * F r b *
      (stk Vfᴴ (((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Uᴴ) * Wm))ᴴ =
        idealN r b ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℂ) := by
  intro r b
  cases r with
  | C j =>
    by_cases h : b = 0
    · subst h; rw [hC0, meas_flag hWW hVV hWVf hUU, idealN_C0]
    · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr h
      rw [hCs, meas_ms hWW hVV hWVf hUU, idealN_Cs]
  | U y =>
    rcases fin5_cases b with rfl | rfl | hk
    · have hm := meas_sign hWW hVV hWVf hUU (rvec y) 1 (by simp) (by simp)
      rw [one_smul] at hm
      rw [hU0, idealN_U0, uvec_tv, show signC (1 : ℤˣ) = 1 by simp [signC]]
      exact hm
    · have hm := meas_sign hWW hVV hWVf hUU (rvec y) (-1) (by simp) (by simp)
      rw [neg_one_smul, ← sub_eq_add_neg] at hm
      rw [hU1, idealN_U1, uvec_tv, show signC (-1 : ℤˣ) = -1 by simp [signC]]
      exact hm
    · rw [hUk y b hk, meas_ms hWW hVV hWVf hUU, idealN_Uk y b hk]

end allmeas


section final_helpers

lemma stk_ct_mul {l : ℕ} {κ : Type*} (A A' : Matrix (Fin l) κ ℂ)
    (B B' : Matrix (Q2 × Fin l) κ ℂ) :
    (stk A B)ᴴ * stk A' B' = Aᴴ * A' + Bᴴ * B' := by
  ext i i'
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, stk,
    Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_option, Option.elim]

lemma stk_unitary {n m l : ℕ} {Wm : Matrix (Q2 × Fin m) (Fin n) ℂ}
    {Vf : Matrix (Fin n) (Fin l) ℂ} {U : Matrix (Fin m) (Fin l) ℂ}
    (hWW : Wm * Wmᴴ = 1) (hVV : Vfᴴ * Vf = 1) (hWVf : Wm * Vf = 0) (hUU : Uᴴ * U = 1)
    (hUU' : U * Uᴴ = 1) (hcomp : Vf * Vfᴴ + Wmᴴ * Wm = 1) :
    stk Vfᴴ (((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Uᴴ) * Wm) *
      (stk Vfᴴ (((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Uᴴ) * Wm))ᴴ = 1 ∧
    (stk Vfᴴ (((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Uᴴ) * Wm))ᴴ *
      stk Vfᴴ (((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Uᴴ) * Wm) = 1 := by
  have hVW : Vfᴴ * Wmᴴ = 0 := by
    have := congrArg Matrix.conjTranspose hWVf
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero] at this
  constructor
  · have h1 := kron_blk (l := l) (1 : Matrix HF HF ℂ)
    rw [Matrix.one_kronecker_one] at h1
    rw [stk_mul_ct, h1]
    have e1 : Vfᴴ * ((((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Uᴴ) * Wm))ᴴ = 0 := by
      rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, hVW, Matrix.zero_mul]
    have e2 : (((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Uᴴ) * Wm) * Vfᴴᴴ = 0 := by
      rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hWVf, Matrix.mul_zero]
    have e3 : (((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Uᴴ) * Wm) * (((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Uᴴ) * Wm)ᴴ =
        (1 : Matrix Q2 Q2 ℂ) ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℂ) := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wm, hWW,
        Matrix.one_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hUU]
    rw [e1, e2, e3, Matrix.conjTranspose_conjTranspose, hVV]
    congr 1
    · ext i j; simp
    · ext i p; simp
    · ext p i; simp
    · ext p q; simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
  · rw [stk_ct_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ U),
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hUU', Matrix.one_kronecker_one, Matrix.one_mul,
      hcomp]

lemma kron_mulVec {ιA ιB : Type} {κA κB : Type*} [Fintype ιA] [Fintype ιB]
    (A : Matrix κA ιA ℂ) (B : Matrix κB ιB ℂ) (ψ : ιA × ιB → ℂ) (p : κA) (q : κB) :
    ((A ⊗ₖ B) *ᵥ ψ) (p, q) = (A * coeffMat ψ * Bᵀ) p q := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.mul_apply,
    coeffMat, Matrix.of_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

lemma trace_normSq {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) :
    ∑ p : Fin k × Fin k, ‖A p.1 p.2‖ ^ 2 = (A * Aᴴ).trace.re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

end final_helpers


section statelem
variable {n m l : ℕ} {Wm : Matrix (Q2 × Fin m) (Fin n) ℂ} {Vf : Matrix (Fin n) (Fin l) ℂ}
  {U V : Matrix (Fin m) (Fin l) ℂ} {DK : Matrix (Fin m) (Fin m) ℂ} {Df : Matrix (Fin l) (Fin l) ℂ}

lemma state_blk (hWW : Wm * Wmᴴ = 1) (hVV : Vfᴴ * Vf = 1) (hWVf : Wm * Vf = 0)
    (hUU : Uᴴ * U = 1) (hVV1 : Vᴴ * V = 1) :
    stk Vfᴴ (((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Uᴴ) * Wm) *
      (Vf * Df * Vfᴴ + Wmᴴ * ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ DK) * Wm) *
      (stk Vfᴴ (((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Vᴴ) * Wm))ᴴ =
    blk Df 0 0 ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ (Uᴴ * DK * V)) := by
  set W := stk Vfᴴ (((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Uᴴ) * Wm)
  set W' := stk Vfᴴ (((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Vᴴ) * Wm)
  have a1 : W * Vf = stk 1 0 := W_Vf hWW hVV hWVf hUU
  have a2 : W * Wmᴴ = stk 0 ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Uᴴ) := W_Wm hWW hVV hWVf hUU
  have b1 : W' * Vf = stk 1 0 := W_Vf hWW hVV hWVf hVV1
  have b2 : W' * Wmᴴ = stk 0 ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Vᴴ) := W_Wm hWW hVV hWVf hVV1
  have e1 : W * (Vf * Df * Vfᴴ) * W'ᴴ = (W * Vf) * Df * (W' * Vf)ᴴ := by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have e2 : W * (Wmᴴ * ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ DK) * Wm) * W'ᴴ =
      (W * Wmᴴ) * ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ DK) * (W' * Wmᴴ)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_add, Matrix.add_mul, e1, e2, a1, a2, b1, b2, stk_mul 1 0 Df, stk_mul_ct,
    stk_mul 0 _ ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ DK), stk_mul_ct, blk_add]
  have hk : ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Uᴴ) * ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ DK) *
      ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Vᴴ)ᴴ = (1 : Matrix Q2 Q2 ℂ) ⊗ₖ (Uᴴ * DK * V) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  rw [hk]
  simp

lemma trace_D (hWW : Wm * Wmᴴ = 1) (hVV : Vfᴴ * Vf = 1) (hWVf : Wm * Vf = 0)
    (hUU : Uᴴ * U = 1) (hVV1 : Vᴴ * V = 1) (hDfH : Dfᴴ = Df) (hDKH : DKᴴ = DK)
    (hUDfV : U * Df * Vᴴ = (1 / (Real.sqrt 2 : ℂ)) • DK) :
    ((Vf * Df * Vfᴴ + Wmᴴ * ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ DK) * Wm) *
      (Vf * Df * Vfᴴ + Wmᴴ * ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ DK) * Wm)).trace =
    9 * (Df * Df).trace := by
  have hVW : Vfᴴ * Wmᴴ = 0 := by
    have := congrArg Matrix.conjTranspose hWVf
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero] at this
  have hDK : DK = (Real.sqrt 2 : ℂ) • (U * Df * Vᴴ) := by
    rw [hUDfV, smul_smul, mul_one_div_cancel sqrt2_ne, one_smul]
  have hDK2 : (DK * DK).trace = 2 * (Df * Df).trace := by
    have e : DK * DK = DK * DKᴴ := by rw [hDKH]
    have hs2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := Complex.conj_ofReal _
    rw [e, hDK, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hs2, sqrt2_sq, Matrix.trace_smul, smul_eq_mul]
    congr 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hDfH]
    rw [show U * Df * Vᴴ * (V * (Df * Uᴴ)) = U * Df * (Vᴴ * V) * Df * Uᴴ by
      simp only [Matrix.mul_assoc], hVV1, Matrix.mul_one,
      Matrix.trace_mul_comm (U * Df * Df) Uᴴ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU,
      Matrix.one_mul]
  have expand : (Vf * Df * Vfᴴ + Wmᴴ * ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ DK) * Wm) *
      (Vf * Df * Vfᴴ + Wmᴴ * ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ DK) * Wm) =
      Vf * (Df * Df) * Vfᴴ + Wmᴴ * ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ (DK * DK)) * Wm := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    have t1 : Vf * Df * Vfᴴ * (Vf * Df * Vfᴴ) = Vf * (Df * Df) * Vfᴴ := by
      rw [show Vf * Df * Vfᴴ * (Vf * Df * Vfᴴ) = Vf * Df * (Vfᴴ * Vf) * Df * Vfᴴ by
        simp only [Matrix.mul_assoc], hVV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have t2 : Vf * Df * Vfᴴ * (Wmᴴ * ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ DK) * Wm) = 0 := by
      rw [show Vf * Df * Vfᴴ * (Wmᴴ * ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ DK) * Wm) =
        Vf * Df * (Vfᴴ * Wmᴴ) * ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ DK) * Wm by
          simp only [Matrix.mul_assoc], hVW]; simp
    have t3 : Wmᴴ * ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ DK) * Wm * (Vf * Df * Vfᴴ) = 0 := by
      rw [show Wmᴴ * ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ DK) * Wm * (Vf * Df * Vfᴴ) =
        Wmᴴ * ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ DK) * (Wm * Vf) * Df * Vfᴴ by
          simp only [Matrix.mul_assoc], hWVf]; simp
    have t4 : Wmᴴ * ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ DK) * Wm * (Wmᴴ * ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ DK) * Wm) =
        Wmᴴ * ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ (DK * DK)) * Wm := by
      rw [show Wmᴴ * ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ DK) * Wm * (Wmᴴ * ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ DK) * Wm) =
        Wmᴴ * ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ DK) * (Wm * Wmᴴ) * ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ DK) * Wm by
          simp only [Matrix.mul_assoc], hWW, Matrix.mul_one, Matrix.mul_assoc Wmᴴ,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [t1, t2, t3, t4, add_zero, zero_add]
  rw [expand, Matrix.trace_add, Matrix.trace_mul_comm (Vf * (Df * Df)) Vfᴴ, ← Matrix.mul_assoc,
    hVV, Matrix.one_mul,
    Matrix.trace_mul_comm (Wmᴴ * ((1 : Matrix Q2 Q2 ℂ) ⊗ₖ (DK * DK))) Wm, ← Matrix.mul_assoc,
    hWW, Matrix.one_mul, Matrix.trace_kronecker, hDK2, Matrix.trace_one]
  simp
  ring

end statelem


lemma map_conj_ct {κ ι : Type*} (M : Matrix κ ι ℂ) :
    (M.map (starRingEnd ℂ))ᴴ = (Mᴴ).map (starRingEnd ℂ) := by
  ext i j; simp [Matrix.conjTranspose_apply]

lemma map_conj_tr {κ ι : Type*} (M : Matrix κ ι ℂ) :
    (M.map (starRingEnd ℂ))ᵀ = Mᴴ := by
  ext i j; simp [Matrix.conjTranspose_apply]

theorem t11 (dA dB : ℕ) (S : Strategy (Fin dA) (Fin dB) QA QB (Fin 5) (Fin 5))
    (hS : winProb gFMS S = 1) :
    SelfTest S psiFMS idealM (fun r b => conjEff (idealN r b)) := by
  classical
  obtain ⟨r, VA, VB, σ, hVA, hVB, hσpos, hΨ, hσsum, hsuppA, hsuppB⟩ := schmidt S.ψ S.ψ_unit
  set D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun k => (σ k : ℂ)) with hDdef
  have hD : D.PosDef := Matrix.posDef_diagonal_iff.mpr fun k => by
    exact_mod_cast hσpos k
  have hDH : Dᴴ = D := hD.1.eq
  have hVBt : VBᵀ * (VBᵀ)ᴴ = 1 := by
    have h := congrArg Matrix.transpose hVB
    rw [Matrix.transpose_mul, Matrix.transpose_one] at h
    rw [← h]; congr 1
  set Et : QA → Fin 5 → Matrix (Fin r) (Fin r) ℂ := fun q a => VAᴴ * S.E q a * VA with hEtdef
  set Ft : QB → Fin 5 → Matrix (Fin r) (Fin r) ℂ :=
    fun q b => VBᵀ * (S.F q b)ᵀ * (VBᵀ)ᴴ with hFtdef
  have hEt : ∀ q, IsPOVM (Et q) := fun q =>
    ⟨fun a => ((S.E_povm q).1 a).conjTranspose_mul_mul_same VA, by
      simp only [Et]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, (S.E_povm q).2, Matrix.mul_one, hVA]⟩
  have hFt : ∀ q, IsPOVM (Ft q) := fun q =>
    ⟨fun b => by
      have := ((S.F_povm q).1 b).transpose.conjTranspose_mul_mul_same ((VBᵀ)ᴴ)
      rwa [Matrix.conjTranspose_conjTranspose] at this, by
      simp only [Ft]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.transpose_sum, (S.F_povm q).2,
        Matrix.transpose_one, Matrix.mul_one, hVBt]⟩
  have hl : ∀ q r' a b, gFMS.V q r' a b = false → Et q a * D * Ft r' b = 0 := by
    intro q r' a b hv
    have h0 := perfect_zero S hS q r' a b hv
    rw [corr_compress S.ψ VA VB D hDH hΨ] at h0
    exact zero_of_trace ((hEt q).1 a) ((hFt r').1 b) hDH h0
  obtain ⟨m, l, Wm, Vf, DK, Df, U, V, hWW, hVV, hWVf, hcomp, hUU, hUU', hVV1, hVV2, hDdec, hUDV,
    hUDfV, hDfH, hDKH, hR0, hRs, hC0, hCs, hT0, hT1, hTk, hU0, hU1, hUk⟩ := core_pre hD hEt hFt hl
  set W := stk Vfᴴ (((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Uᴴ) * Wm) with hWdef
  set W' := stk Vfᴴ (((1 : Matrix Q2 Q2 ℂ) ⊗ₖ Vᴴ) * Wm) with hW'def
  obtain ⟨hW1, hW2⟩ := stk_unitary hWW hVV hWVf hUU hUU' hcomp
  obtain ⟨hW'1, hW'2⟩ := stk_unitary hWW hVV hWVf hVV1 hVV2 hcomp
  have hA := alice_all hWW hVV hWVf hUU Et hR0 hRs hT0 hT1 hTk
  have hB := bob_all hWW hVV hWVf hVV1 Ft hC0 hCs hU0 hU1 hUk
  have hconjmul : ∀ {κ ι ν : Type} [Fintype ι] (A : Matrix κ ι ℂ) (B : Matrix ι ν ℂ),
      A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) = (A * B).map (starRingEnd ℂ) :=
    fun A B => (Matrix.map_mul).symm
  refine ⟨l, W * VAᴴ, W'.map (starRingEnd ℂ) * VBᴴ, fun p => 3 * Df p.1 p.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the auxiliary state is a unit vector
    unfold IsUnitVec
    have htr : (D * D).trace = 1 := by
      rw [hDdef, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      have : ((∑ k, σ k ^ 2 : ℝ) : ℂ) = 1 := by rw [hσsum]; simp
      rw [← this]; push_cast; simp [sq]
    have h9 : 9 * (Df * Df).trace = 1 := by
      rw [← trace_D hWW hVV hWVf hUU hVV1 hDfH hDKH hUDfV, ← hDdec]; exact htr
    calc ∑ p : Fin l × Fin l, ‖3 * Df p.1 p.2‖ ^ 2 = 9 * ∑ p : Fin l × Fin l, ‖Df p.1 p.2‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [norm_mul, mul_pow]; norm_num
      _ = 9 * (Df * Dfᴴ).trace.re := by rw [trace_normSq]
      _ = 1 := by
          rw [hDfH]
          have := congrArg Complex.re h9
          simp at this
          linarith
  · refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc W * VAᴴ * (VA * Wᴴ) = W * (VAᴴ * VA) * Wᴴ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hVA, Matrix.mul_one, hW1]
    · have e : (W * VAᴴ)ᴴ * (W * VAᴴ) = VA * VAᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        calc VA * Wᴴ * (W * VAᴴ) = VA * (Wᴴ * W) * VAᴴ := by simp only [Matrix.mul_assoc]
          _ = VA * VAᴴ := by rw [hW2, Matrix.mul_one]
      rw [e]; exact hsuppA
  · refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, map_conj_ct]
      calc W'.map (starRingEnd ℂ) * VBᴴ * (VB * (W'ᴴ).map (starRingEnd ℂ))
          = W'.map (starRingEnd ℂ) * (VBᴴ * VB) * (W'ᴴ).map (starRingEnd ℂ) := by
            simp only [Matrix.mul_assoc]
        _ = (W' * W'ᴴ).map (starRingEnd ℂ) := by rw [hVB, Matrix.mul_one, hconjmul]
        _ = 1 := by rw [hW'1]; exact Matrix.map_one _ (by simp) (by simp)
    · have e : (W'.map (starRingEnd ℂ) * VBᴴ)ᴴ * (W'.map (starRingEnd ℂ) * VBᴴ) = VB * VBᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, map_conj_ct]
        calc VB * (W'ᴴ).map (starRingEnd ℂ) * (W'.map (starRingEnd ℂ) * VBᴴ)
            = VB * ((W'ᴴ).map (starRingEnd ℂ) * W'.map (starRingEnd ℂ)) * VBᴴ := by
              simp only [Matrix.mul_assoc]
          _ = VB * VBᴴ := by
              rw [hconjmul, hW'2, Matrix.map_one _ (by simp) (by simp), Matrix.mul_one]
      rw [e]; exact hsuppB
  · -- the state
    intro h k h' k'
    rw [kron_mulVec]
    have hVBt' : VBᵀ * VBᴴᵀ = 1 := hVBt
    have e : W * VAᴴ * coeffMat S.ψ * (W'.map (starRingEnd ℂ) * VBᴴ)ᵀ = W * D * W'ᴴ := by
      rw [hΨ, Matrix.transpose_mul, map_conj_tr]
      calc W * VAᴴ * (VA * D * VBᵀ) * (VBᴴᵀ * W'ᴴ)
          = W * (VAᴴ * VA) * D * (VBᵀ * VBᴴᵀ) * W'ᴴ := by simp only [Matrix.mul_assoc]
        _ = W * D * W'ᴴ := by rw [hVA, hVBt', Matrix.mul_one, Matrix.mul_one]
    rw [e, hDdec, state_blk hWW hVV hWVf hUU hVV1, hUDV]
    cases h with
    | none =>
      cases h' with
      | none => simp [blk, psiFMS]
      | some z' => simp [blk, psiFMS]
    | some z =>
      cases h' with
      | none => simp [blk, psiFMS]
      | some z' =>
        simp only [blk, psiFMS, Matrix.of_apply, Option.elim, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
        split_ifs <;> ring
  · intro x a
    calc W * VAᴴ * S.E x a * (W * VAᴴ)ᴴ = W * Et x a * Wᴴ := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          simp only [Et, Matrix.mul_assoc]
      _ = idealM x a ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℂ) := hA x a
  · intro y b
    have hFH : (S.F y b)ᴴ = S.F y b := ((S.F_povm y).1 b).1.eq
    have hFb : VBᴴ * S.F y b * VB = (Ft y b).map (starRingEnd ℂ) := by
      simp only [Ft]
      rw [Matrix.map_mul, Matrix.map_mul]
      have e1 : (VBᵀ).map (starRingEnd ℂ) = VBᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
      have e2 : ((S.F y b)ᵀ).map (starRingEnd ℂ) = (S.F y b)ᴴ := by
        ext i j; simp [Matrix.conjTranspose_apply]
      have e3 : ((VBᵀ)ᴴ).map (starRingEnd ℂ) = VB := by ext i j; simp [Matrix.conjTranspose_apply]
      rw [e1, e2, e3, hFH]
    calc W'.map (starRingEnd ℂ) * VBᴴ * S.F y b * (W'.map (starRingEnd ℂ) * VBᴴ)ᴴ
        = W'.map (starRingEnd ℂ) * (VBᴴ * S.F y b * VB) * (W'ᴴ).map (starRingEnd ℂ) := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, map_conj_ct]
          simp only [Matrix.mul_assoc]
      _ = (W' * Ft y b * W'ᴴ).map (starRingEnd ℂ) := by rw [hFb, hconjmul, hconjmul]
      _ = conjEff (idealN y b) ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℂ) := by
          rw [hB y b]
          ext ⟨h, i⟩ ⟨h', j⟩
          simp only [conjEff, Matrix.map_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
          split_ifs <;> simp

end W56T
end RightEntanglement

open RightEntanglement

theorem solution (dA dB : ℕ) (S : Strategy (Fin dA) (Fin dB) QA QB (Fin 5) (Fin 5))
    (hS : winProb gFMS S = 1) :
    SelfTest S psiFMS idealM (fun r b => conjEff (idealN r b)) :=
  W56T.t11 dA dB S hS
