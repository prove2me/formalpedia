-- Prove2me | solution 1 for PrivAmpRenyi.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @mischa-thisness
-- created : 2026-12-16T08:25:38.781359+00:00
-- url     : https://prove2.me/submissions/7122e044-17c7-4107-a2ab-ec43b27a1f0f

import Definitions.hex_58.hex_b8.Def_WHMultiplicativity_schattenNorm
import Definitions.hex_81.hex_3d.Def_PrivAmpRenyi_Basic
import Definitions.hex_56.hex_b3.Def_PrivAmpRenyi_Channels

open Matrix
open scoped ComplexOrder ENNReal

namespace SolLemma10

lemma unitary_mul_conj {d : Type*} [Fintype d] [DecidableEq d] (U : Matrix.unitaryGroup d ℂ) :
    U.val * U.valᴴ = 1 :=
  Unitary.coe_mul_star_self U

lemma unitary_conj_mul {d : Type*} [Fintype d] [DecidableEq d] (U : Matrix.unitaryGroup d ℂ) :
    U.valᴴ * U.val = 1 :=
  Unitary.coe_star_mul_self U

lemma unitary_mk_of_conj_mul {d : Type*} [Fintype d] [DecidableEq d] {U : Matrix d d ℂ}
    (h : Uᴴ * U = 1) : U ∈ Matrix.unitaryGroup d ℂ := by
  refine ⟨?_, ?_⟩
  · simpa [Matrix.star_eq_conjTranspose] using h
  · simpa [Matrix.star_eq_conjTranspose] using mul_eq_one_comm.mp h

lemma re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma re_mul_star_self (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

lemma unitary_col_norm_sq {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (j : d) :
    ∑ i : d, ‖U.val i j‖ ^ 2 = 1 := by
  have hjj := congrFun₂ (unitary_conj_mul U) j j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hjj
  have hre := congrArg Complex.re hjj
  simp only [Complex.re_sum, Complex.one_re] at hre
  rw [← hre]
  exact Finset.sum_congr rfl fun i _ => (re_star_mul_self (U.val i j)).symm

lemma unitary_diag_norm {d : Type*} [Fintype d] [DecidableEq d]
    (α : d → ℂ) (hα : ∀ i, star (α i) * α i = 1) :
    Matrix.diagonal α ∈ Matrix.unitaryGroup d ℂ := by
  apply unitary_mk_of_conj_mul
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
  split_ifs with h
  · exact hα i
  · rfl

lemma cfc_hermitian_eq {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = hA.eigenvectorUnitary.val *
      Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
      hA.eigenvectorUnitary.valᴴ := by
  simpa [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Function.comp_def] using hA.cfc_eq f

lemma cfc_eq_of_unitary_diagonal {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ)
    (U : Matrix.unitaryGroup d ℂ) (lam : d → ℝ)
    (hspec : A = U.val * Matrix.diagonal (fun i => (lam i : ℂ)) * U.valᴴ) :
    cfc f A = U.val * Matrix.diagonal (fun i => (f (lam i) : ℂ)) * U.valᴴ := by
  let UA := hA.eigenvectorUnitary.val
  let ev := hA.eigenvalues
  let V := UAᴴ * U.val
  have hUA_mul : UA * UAᴴ = 1 := unitary_mul_conj hA.eigenvectorUnitary
  have hUA_mul' : UAᴴ * UA = 1 := unitary_conj_mul hA.eigenvectorUnitary
  have hU_mul : U.val * U.valᴴ = 1 := unitary_mul_conj U
  have hU_mul' : U.valᴴ * U.val = 1 := unitary_conj_mul U
  have hV_mul : UA * V = U.val := by
    simp only [V, ← Matrix.mul_assoc, hUA_mul, Matrix.one_mul]
  have h1 : A = UA * Matrix.diagonal (fun i => (ev i : ℂ)) * UAᴴ := by
    simpa [UA, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hA.spectral_theorem
  have hcomm : Matrix.diagonal (fun i => (ev i : ℂ)) * V =
      V * Matrix.diagonal (fun i => (lam i : ℂ)) := by
    have h2 : UAᴴ * A * U.val = Matrix.diagonal (fun i => (ev i : ℂ)) * V := by
      rw [h1]
      simp only [Matrix.mul_assoc, V]
      rw [← Matrix.mul_assoc UAᴴ UA, hUA_mul', Matrix.one_mul]
    have h3 : UAᴴ * A * U.val = V * Matrix.diagonal (fun i => (lam i : ℂ)) := by
      rw [hspec]
      simp only [Matrix.mul_assoc, V]
      rw [hU_mul', Matrix.mul_one]
    exact h2.symm.trans h3
  have hcomm_f : Matrix.diagonal (fun i => (f (ev i) : ℂ)) * V =
      V * Matrix.diagonal (fun i => (f (lam i) : ℂ)) := by
    ext i j
    have hij := congrFun₂ hcomm i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
    by_cases hVij : V i j = 0
    · simp [hVij]
    · have hij' : (ev i : ℂ) * V i j = (lam j : ℂ) * V i j := by
        simpa [mul_comm (V i j)] using hij
      have heq : (ev i : ℂ) = (lam j : ℂ) := mul_right_cancel₀ hVij hij'
      have heq' : ev i = lam j := by exact_mod_cast heq
      rw [heq', mul_comm]
  calc cfc f A
    _ = UA * Matrix.diagonal (fun i => (f (ev i) : ℂ)) * UAᴴ := cfc_hermitian_eq hA f
    _ = UA * Matrix.diagonal (fun i => (f (ev i) : ℂ)) * (V * U.valᴴ) := by
        simp only [V, Matrix.mul_assoc, hU_mul, Matrix.mul_one]
    _ = UA * (Matrix.diagonal (fun i => (f (ev i) : ℂ)) * V) * U.valᴴ := by
        simp only [Matrix.mul_assoc]
    _ = UA * (V * Matrix.diagonal (fun i => (f (lam i) : ℂ))) * U.valᴴ := by
        rw [hcomm_f]
    _ = U.val * Matrix.diagonal (fun i => (f (lam i) : ℂ)) * U.valᴴ := by
        simp only [← Matrix.mul_assoc, hV_mul]

lemma extend_orthonormal_subfamily {d : Type*} [Fintype d] [DecidableEq d]
    (P : d → Prop) [DecidablePred P] (w : {i : d // P i} → EuclideanSpace ℂ d)
    (hw : Orthonormal ℂ w) :
    ∃ u : d → EuclideanSpace ℂ d, Orthonormal ℂ u ∧ ∀ i (hi : P i), u i = w ⟨i, hi⟩ := by
  let K : Submodule ℂ (EuclideanSpace ℂ d) := Submodule.span ℂ (Set.range w)
  have hfinK : Module.finrank ℂ K = Fintype.card {i : d // P i} :=
    finrank_span_eq_card hw.linearIndependent
  have hfinTot : Module.finrank ℂ (EuclideanSpace ℂ d) = Fintype.card d := finrank_euclideanSpace
  have hfinAdd : Module.finrank ℂ K + Module.finrank ℂ Kᗮ = Fintype.card d := by
    rw [← hfinTot]
    exact Submodule.finrank_add_finrank_orthogonal K
  have hcardPQ : Fintype.card {i : d // P i} + Fintype.card {i : d // ¬ P i} = Fintype.card d := by
    have hle := Fintype.card_subtype_le P
    have hcompl := Fintype.card_subtype_compl P
    omega
  have hcardPerp : Fintype.card {i : d // ¬ P i} = Module.finrank ℂ Kᗮ := by omega
  obtain ⟨bPerp⟩ : Nonempty (OrthonormalBasis (Fin (Module.finrank ℂ Kᗮ)) ℂ Kᗮ) :=
    ⟨stdOrthonormalBasis ℂ Kᗮ⟩
  obtain ⟨eQ⟩ : Nonempty ({i : d // ¬ P i} ≃ Fin (Module.finrank ℂ Kᗮ)) :=
    ⟨Fintype.equivOfCardEq (by simp [hcardPerp])⟩
  let u : d → EuclideanSpace ℂ d := fun i =>
    if h : P i then w ⟨i, h⟩ else (bPerp (eQ ⟨i, h⟩) : EuclideanSpace ℂ d)
  refine ⟨u, ?_, fun i hi => dif_pos hi⟩
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hi : P i <;> by_cases hj : P j
  · simp only [u, dif_pos hi, dif_pos hj]
    rw [orthonormal_iff_ite.mp hw ⟨i, hi⟩ ⟨j, hj⟩]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨i, hi⟩ : {i : d // P i}) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Subtype.val h)
      simp [hij, hne]
  · simp only [u, dif_pos hi, dif_neg hj]
    have hne : i ≠ j := fun h => hj (h ▸ hi)
    rw [if_neg hne]
    have hmem : (bPerp (eQ ⟨j, hj⟩) : EuclideanSpace ℂ d) ∈ Kᗮ := (bPerp (eQ ⟨j, hj⟩)).2
    exact (Submodule.mem_orthogonal K _).mp hmem (w ⟨i, hi⟩)
      (Submodule.subset_span (Set.mem_range_self (⟨i, hi⟩ : {i : d // P i})))
  · simp only [u, dif_neg hi, dif_pos hj]
    have hne : i ≠ j := fun h => hi (h ▸ hj)
    rw [if_neg hne]
    have hmem : (bPerp (eQ ⟨i, hi⟩) : EuclideanSpace ℂ d) ∈ Kᗮ := (bPerp (eQ ⟨i, hi⟩)).2
    exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal K _).mp hmem (w ⟨j, hj⟩)
      (Submodule.subset_span (Set.mem_range_self (⟨j, hj⟩ : {i : d // P i}))))
  · simp only [u, dif_neg hi, dif_neg hj]
    have hb := orthonormal_iff_ite.mp bPerp.orthonormal (eQ ⟨i, hi⟩) (eQ ⟨j, hj⟩)
    change inner ℂ (bPerp (eQ ⟨i, hi⟩)) (bPerp (eQ ⟨j, hj⟩)) = _
    rw [hb]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : eQ ⟨i, hi⟩ ≠ eQ ⟨j, hj⟩ := fun h => hij (congrArg Subtype.val (eQ.injective h))
      simp [hij, hne]

lemma svd_exists {d : Type*} [Fintype d] [DecidableEq d] (X : Matrix d d ℂ) :
    ∃ (U V : Matrix.unitaryGroup d ℂ) (s : d → ℝ),
      (∀ i, 0 ≤ s i) ∧ X = U.val * Matrix.diagonal (fun i => (s i : ℂ)) * V.valᴴ := by
  have hXX : (Xᴴ * X).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self X
  let hH := hXX.isHermitian
  let V : Matrix.unitaryGroup d ℂ := hH.eigenvectorUnitary
  let ev : d → ℝ := hH.eigenvalues
  let s : d → ℝ := fun i => Real.sqrt (ev i)
  let _ : DecidablePred (fun i : d => 0 < s i) := Classical.decPred _
  have hs_nn : ∀ i, 0 ≤ s i := fun i => Real.sqrt_nonneg _
  have hev_nn : ∀ i, 0 ≤ ev i := hXX.eigenvalues_nonneg
  have hs_sq : ∀ i, s i * s i = ev i := fun i => Real.mul_self_sqrt (hev_nn i)
  let v : d → EuclideanSpace ℂ d := fun i => hH.eigenvectorBasis i
  have hv_eig : ∀ i, (Xᴴ * X).mulVec (v i).ofLp = (ev i : ℂ) • (v i).ofLp := fun i =>
    hH.mulVec_eigenvectorBasis i
  have hv_orth : Orthonormal ℂ v := hH.eigenvectorBasis.orthonormal
  have hdot_v : ∀ i j, star (v i).ofLp ⬝ᵥ (v j).ofLp = if i = j then 1 else 0 := by
    intro i j
    have h2 : inner ℂ (v i) (v j) = star (v i).ofLp ⬝ᵥ (v j).ofLp := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [← h2]
    exact orthonormal_iff_ite.mp hv_orth i j
  have hXdot : ∀ i j, star (X.mulVec (v i).ofLp) ⬝ᵥ X.mulVec (v j).ofLp =
      (ev j : ℂ) * (if i = j then 1 else 0) := by
    intro i j
    calc star (X.mulVec (v i).ofLp) ⬝ᵥ X.mulVec (v j).ofLp
      _ = star (v i).ofLp ⬝ᵥ (Xᴴ * X).mulVec (v j).ofLp := by
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
            ← Matrix.dotProduct_mulVec]
      _ = star (v i).ofLp ⬝ᵥ ((ev j : ℂ) • (v j).ofLp) := by rw [hv_eig j]
      _ = (ev j : ℂ) * (star (v i).ofLp ⬝ᵥ (v j).ofLp) := dotProduct_smul _ _ _
      _ = (ev j : ℂ) * (if i = j then 1 else 0) := by rw [hdot_v i j]
  let w : {i : d // 0 < s i} → EuclideanSpace ℂ d := fun i =>
    WithLp.toLp 2 (((s i.1 : ℂ)⁻¹) • X.mulVec (v i.1).ofLp)
  have hw_orth : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro i j
    have hinner : inner ℂ (w i) (w j) = star (w i).ofLp ⬝ᵥ (w j).ofLp := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hinner]
    change star (((s i.1 : ℂ)⁻¹) • X.mulVec (v i.1).ofLp) ⬝ᵥ
        (((s j.1 : ℂ)⁻¹) • X.mulVec (v j.1).ofLp) = _
    rw [star_smul, smul_dotProduct, dotProduct_smul, hXdot i.1 j.1]
    have hsi : (s i.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr i.2.ne'
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one, star_inv₀, Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
      have hev_eq : (ev i.1 : ℂ) = (s i.1 : ℂ) * (s i.1 : ℂ) := by exact_mod_cast (hs_sq i.1).symm
      rw [hev_eq]
      field_simp [hsi]
    · have hij' : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      simp [hij, hij']
  obtain ⟨u, hu_orth, hu_eq⟩ := extend_orthonormal_subfamily (fun i : d => 0 < s i) w hw_orth
  let Umat : Matrix d d ℂ := Matrix.of fun r j => (u j).ofLp r
  have hU_star_mul : Umatᴴ * Umat = 1 := by
    ext i j
    simp only [Umat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    have h1 : inner ℂ (u i) (u j) = ∑ r : d, star ((u i).ofLp r) * (u j).ofLp r := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [← h1]
    exact orthonormal_iff_ite.mp hu_orth i j
  let U : Matrix.unitaryGroup d ℂ := ⟨Umat, unitary_mk_of_conj_mul hU_star_mul⟩
  refine ⟨U, V, s, hs_nn, ?_⟩
  have hXV : X * V.val = U.val * Matrix.diagonal (fun i => (s i : ℂ)) := by
    ext r j
    have hVcol : (X * V.val) r j = X.mulVec (v j).ofLp r := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, V, v,
        Matrix.IsHermitian.eigenvectorUnitary_apply]
    rw [hVcol]
    simp only [U, Umat, Matrix.mul_diagonal, Matrix.of_apply]
    by_cases hj : 0 < s j
    · rw [hu_eq j hj]
      simp only [w, Pi.smul_apply, smul_eq_mul]
      have hsj : (s j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj.ne'
      field_simp [hsj]
    · have hsj0 : s j = 0 := le_antisymm (not_lt.mp hj) (hs_nn j)
      have hev0 : ev j = 0 := by rw [← hs_sq j, hsj0, mul_zero]
      have hnorm0 : ∑ k : d, ‖X.mulVec (v j).ofLp k‖ ^ 2 = 0 := by
        have hdot := hXdot j j
        rw [hev0, if_pos rfl, Complex.ofReal_zero, zero_mul] at hdot
        have hre := congrArg Complex.re hdot
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at hre
        rw [← hre]
        exact Finset.sum_congr rfl fun k _ => (re_star_mul_self _).symm
      have hterm0 : ‖X.mulVec (v j).ofLp r‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp hnorm0 r (Finset.mem_univ r)
      have hxr0 : X.mulVec (v j).ofLp r = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hterm0)
      rw [hxr0, hsj0, Complex.ofReal_zero, mul_zero]
  calc X = X * (V.val * V.valᴴ) := by rw [unitary_mul_conj V, Matrix.mul_one]
    _ = (X * V.val) * V.valᴴ := (Matrix.mul_assoc _ _ _).symm
    _ = U.val * Matrix.diagonal (fun i => (s i : ℂ)) * V.valᴴ := by rw [hXV]

lemma schattenNorm_one_eq_sum_of_svd {d : Type*} [Fintype d] [DecidableEq d]
    {X : Matrix d d ℂ} {U V : Matrix.unitaryGroup d ℂ} {s : d → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hX : X = U.val * Matrix.diagonal (fun i => (s i : ℂ)) * V.valᴴ) :
    WHMultiplicativity.schattenNorm 1 X = ∑ i : d, s i := by
  unfold WHMultiplicativity.schattenNorm
  rw [if_neg (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)]
  simp only [ENNReal.toReal_one, div_one, Real.rpow_one]
  have hXX_psd : (Xᴴ * X).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self X
  have hXX : Xᴴ * X = V.val * Matrix.diagonal (fun i => ((s i ^ 2 : ℝ) : ℂ)) * V.valᴴ := by
    rw [hX, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose]
    have hdiag : star (fun i : d => (s i : ℂ)) = fun i : d => (s i : ℂ) := by funext i; simp
    rw [hdiag]
    calc V.val * (Matrix.diagonal (fun i => (s i : ℂ)) * U.valᴴ) *
          (U.val * Matrix.diagonal (fun i => (s i : ℂ)) * V.valᴴ)
      _ = V.val * (Matrix.diagonal (fun i => (s i : ℂ)) *
            ((U.valᴴ * U.val) * Matrix.diagonal (fun i => (s i : ℂ)))) * V.valᴴ := by
          simp only [Matrix.mul_assoc]
      _ = V.val * (Matrix.diagonal (fun i => (s i : ℂ)) * Matrix.diagonal (fun i => (s i : ℂ))) *
            V.valᴴ := by rw [unitary_conj_mul U, Matrix.one_mul]
      _ = V.val * Matrix.diagonal (fun i => ((s i ^ 2 : ℝ) : ℂ)) * V.valᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2; congr 1; funext i; simp [sq]
  rw [cfc_eq_of_unitary_diagonal hXX_psd.isHermitian (fun x : ℝ => x ^ (1 / 2 : ℝ)) V
      (fun i => s i ^ 2) hXX,
    Matrix.trace_mul_cycle, unitary_conj_mul V, Matrix.one_mul, Matrix.trace_diagonal]
  simp only [Complex.re_sum, Complex.ofReal_re]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Real.rpow_natCast (s i) 2, ← Real.rpow_mul (hs i)]
  norm_num

lemma schattenNorm_one_nonneg {d : Type*} [Fintype d] [DecidableEq d] (X : Matrix d d ℂ) :
    0 ≤ WHMultiplicativity.schattenNorm 1 X := by
  obtain ⟨U, V, s, hs, hX⟩ := svd_exists X
  rw [schattenNorm_one_eq_sum_of_svd hs hX]
  exact Finset.sum_nonneg fun i _ => hs i

lemma schattenNorm_one_zero {d : Type*} [Fintype d] [DecidableEq d] :
    WHMultiplicativity.schattenNorm 1 (0 : Matrix d d ℂ) = 0 := by
  have h0 : (0 : Matrix d d ℂ) = (1 : Matrix.unitaryGroup d ℂ).val *
      Matrix.diagonal (fun _ : d => ((0 : ℝ) : ℂ)) * (1 : Matrix.unitaryGroup d ℂ).valᴴ := by
    simp
  rw [schattenNorm_one_eq_sum_of_svd (fun _ => le_rfl) h0, Finset.sum_const_zero]

lemma schattenNorm_one_smul {d : Type*} [Fintype d] [DecidableEq d] (c : ℂ) (X : Matrix d d ℂ) :
    WHMultiplicativity.schattenNorm 1 (c • X) = ‖c‖ * WHMultiplicativity.schattenNorm 1 X := by
  obtain ⟨U, V, s, hs, hX⟩ := svd_exists X
  by_cases hc : c = 0
  · subst hc; simp [schattenNorm_one_zero]
  · let α : ℂ := c / (‖c‖ : ℂ)
    have hα_norm : ‖α‖ = 1 := by
      simp [α, div_self (norm_ne_zero_iff.mpr hc)]
    have hα_mul : star α * α = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hα_norm]; simp
    have hU'_conj : (α • U.val)ᴴ * (α • U.val) = 1 := by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hα_mul, one_smul, unitary_conj_mul U]
    let U' : Matrix.unitaryGroup d ℂ := ⟨α • U.val, unitary_mk_of_conj_mul hU'_conj⟩
    have hcX : c • X = U'.val * Matrix.diagonal (fun i => ((‖c‖ * s i : ℝ) : ℂ)) * V.valᴴ := by
      rw [hX]
      ext r j
      simp only [U', Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.conjTranspose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hαc : α * (‖c‖ : ℂ) = c :=
        div_mul_cancel₀ c (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc))
      simp only [Complex.ofReal_mul]
      linear_combination U.val r k * (s k : ℂ) * star (V.val j k) * hαc.symm
    rw [schattenNorm_one_eq_sum_of_svd (fun i => mul_nonneg (norm_nonneg c) (hs i)) hcX,
      schattenNorm_one_eq_sum_of_svd hs hX, Finset.mul_sum]

lemma schattenNorm_one_posSemidef {d : Type*} [Fintype d] [DecidableEq d]
    {Y : Matrix d d ℂ} (hY : Y.PosSemidef) :
    WHMultiplicativity.schattenNorm 1 Y = Y.trace.re := by
  have hspec : Y = hY.isHermitian.eigenvectorUnitary.val *
      Matrix.diagonal (fun i => (hY.isHermitian.eigenvalues i : ℂ)) *
      hY.isHermitian.eigenvectorUnitary.valᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hY.isHermitian.spectral_theorem
  rw [schattenNorm_one_eq_sum_of_svd (fun i => hY.eigenvalues_nonneg i) hspec]
  conv_rhs => rw [hspec]
  rw [Matrix.trace_mul_cycle, unitary_conj_mul hY.isHermitian.eigenvectorUnitary, Matrix.one_mul,
    Matrix.trace_diagonal]
  simp

lemma norm_trace_conjTranspose_mul_le_svd {d : Type*} [Fintype d] [DecidableEq d]
    {X Y : Matrix d d ℂ} {U_X V_X U_Y V_Y : Matrix.unitaryGroup d ℂ} {s t : d → ℝ}
    (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i)
    (hX : X = U_X.val * Matrix.diagonal (fun i => (s i : ℂ)) * V_X.valᴴ)
    (hY : Y = U_Y.val * Matrix.diagonal (fun i => (t i : ℂ)) * V_Y.valᴴ) :
    ‖(Yᴴ * X).trace‖ ≤
      ∑ i : d, ∑ j : d,
        t i * s j * ((‖(U_Y.valᴴ * U_X.val) i j‖ ^ 2 + ‖(V_Y.valᴴ * V_X.val) i j‖ ^ 2) / 2) := by
  let W₁ : Matrix.unitaryGroup d ℂ := star U_Y * U_X
  let W₂ : Matrix.unitaryGroup d ℂ := star V_Y * V_X
  have hW₁ : W₁.val = U_Y.valᴴ * U_X.val := rfl
  have hW₂ : W₂.val = V_Y.valᴴ * V_X.val := rfl
  have htr : (Yᴴ * X).trace =
      ∑ i : d, ∑ j : d, (t i : ℂ) * (s j : ℂ) * W₁.val i j * star (W₂.val i j) := by
    have hdiag : star (fun i : d => (t i : ℂ)) = fun i : d => (t i : ℂ) := by funext i; simp
    have hY' : Yᴴ = V_Y.val * Matrix.diagonal (fun i => (t i : ℂ)) * U_Y.valᴴ := by
      rw [hY, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, hdiag, Matrix.mul_assoc]
    rw [hY', hX]
    have hcyc : (V_Y.val * Matrix.diagonal (fun i => (t i : ℂ)) * U_Y.valᴴ *
          (U_X.val * Matrix.diagonal (fun i => (s i : ℂ)) * V_X.valᴴ)).trace =
        (Matrix.diagonal (fun i => (t i : ℂ)) * W₁.val *
          Matrix.diagonal (fun i => (s i : ℂ)) * W₂.valᴴ).trace := by
      have hassoc : V_Y.val * Matrix.diagonal (fun i => (t i : ℂ)) * U_Y.valᴴ *
            (U_X.val * Matrix.diagonal (fun i => (s i : ℂ)) * V_X.valᴴ) =
          V_Y.val * (Matrix.diagonal (fun i => (t i : ℂ)) * (U_Y.valᴴ * U_X.val) *
            Matrix.diagonal (fun i => (s i : ℂ)) * V_X.valᴴ) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, Matrix.trace_mul_comm]
      have h2 : Matrix.diagonal (fun i => (t i : ℂ)) * (U_Y.valᴴ * U_X.val) *
            Matrix.diagonal (fun i => (s i : ℂ)) * V_X.valᴴ * V_Y.val =
          Matrix.diagonal (fun i => (t i : ℂ)) * W₁.val *
            Matrix.diagonal (fun i => (s i : ℂ)) * W₂.valᴴ := by
        have hW₂' : W₂.valᴴ = V_X.valᴴ * V_Y.val := by
          rw [hW₂, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        rw [hW₁, hW₂']; simp only [Matrix.mul_assoc]
      rw [h2]
    rw [hcyc]
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply]
    ring
  rw [htr]
  calc ‖∑ i : d, ∑ j : d, (t i : ℂ) * (s j : ℂ) * W₁.val i j * star (W₂.val i j)‖
    _ ≤ ∑ i : d, ‖∑ j : d, (t i : ℂ) * (s j : ℂ) * W₁.val i j * star (W₂.val i j)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : d, ∑ j : d, ‖(t i : ℂ) * (s j : ℂ) * W₁.val i j * star (W₂.val i j)‖ :=
        Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ ≤ ∑ i : d, ∑ j : d, t i * s j * ((‖W₁.val i j‖ ^ 2 + ‖W₂.val i j‖ ^ 2) / 2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ht i),
          abs_of_nonneg (hs j), norm_star]
        have hts : 0 ≤ t i * s j := mul_nonneg (ht i) (hs j)
        have ham : ‖W₁.val i j‖ * ‖W₂.val i j‖ ≤ (‖W₁.val i j‖ ^ 2 + ‖W₂.val i j‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖W₁.val i j‖ - ‖W₂.val i j‖)]
        rw [mul_assoc (t i * s j)]
        exact mul_le_mul_of_nonneg_left ham hts

lemma norm_trace_unitary_mul_le_schattenNorm_one {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (X : Matrix d d ℂ) :
    ‖(U.valᴴ * X).trace‖ ≤ WHMultiplicativity.schattenNorm 1 X := by
  obtain ⟨U_X, V_X, s, hs, hX⟩ := svd_exists X
  have hU : U.val = U.val * Matrix.diagonal (fun _ : d => ((1 : ℝ) : ℂ)) *
      (1 : Matrix.unitaryGroup d ℂ).valᴴ := by simp
  let W₁ : Matrix.unitaryGroup d ℂ := star U * U_X
  let W₂ : Matrix.unitaryGroup d ℂ := star (1 : Matrix.unitaryGroup d ℂ) * V_X
  let w : d → d → ℝ := fun i j => (‖W₁.val i j‖ ^ 2 + ‖W₂.val i j‖ ^ 2) / 2
  have hw_col : ∀ j, ∑ i : d, w i j = 1 := fun j => by
    simp only [w, ← Finset.sum_div, Finset.sum_add_distrib, unitary_col_norm_sq W₁ j,
      unitary_col_norm_sq W₂ j]
    norm_num
  have hbase : ‖(U.valᴴ * X).trace‖ ≤ ∑ i : d, ∑ j : d, 1 * s j * w i j :=
    norm_trace_conjTranspose_mul_le_svd hs (fun _ => zero_le_one) hX hU
  rw [schattenNorm_one_eq_sum_of_svd hs hX]
  calc ‖(U.valᴴ * X).trace‖
    _ ≤ ∑ i : d, ∑ j : d, 1 * s j * w i j := hbase
    _ = ∑ j : d, s j * (∑ i : d, w i j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ j : d, s j := by simp [hw_col]

lemma exists_unitary_trace_eq_schattenNorm_one {d : Type*} [Fintype d] [DecidableEq d]
    (X : Matrix d d ℂ) :
    ∃ U : Matrix.unitaryGroup d ℂ, (U.valᴴ * X).trace = (WHMultiplicativity.schattenNorm 1 X : ℂ) := by
  obtain ⟨U_X, V_X, s, hs, hX⟩ := svd_exists X
  refine ⟨U_X * star V_X, ?_⟩
  rw [schattenNorm_one_eq_sum_of_svd hs hX]
  have hU : (U_X * star V_X).valᴴ = V_X.val * U_X.valᴴ := by
    change (U_X.val * V_X.valᴴ)ᴴ = V_X.val * U_X.valᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [hU, hX]
  calc (V_X.val * U_X.valᴴ * (U_X.val * Matrix.diagonal (fun i => (s i : ℂ)) * V_X.valᴴ)).trace
    _ = (V_X.val * ((U_X.valᴴ * U_X.val) * Matrix.diagonal (fun i => (s i : ℂ))) * V_X.valᴴ).trace := by
        congr 1; simp only [Matrix.mul_assoc]
    _ = (V_X.val * Matrix.diagonal (fun i => (s i : ℂ)) * V_X.valᴴ).trace := by
        rw [unitary_conj_mul U_X, Matrix.one_mul]
    _ = (Matrix.diagonal (fun i => (s i : ℂ))).trace := by
        rw [Matrix.trace_mul_cycle, unitary_conj_mul V_X, Matrix.one_mul]
    _ = ((∑ i : d, s i : ℝ) : ℂ) := by
        rw [Matrix.trace_diagonal, Complex.ofReal_sum]

lemma schattenNorm_one_add_le {d : Type*} [Fintype d] [DecidableEq d] (X Y : Matrix d d ℂ) :
    WHMultiplicativity.schattenNorm 1 (X + Y) ≤
      WHMultiplicativity.schattenNorm 1 X + WHMultiplicativity.schattenNorm 1 Y := by
  obtain ⟨U, hU⟩ := exists_unitary_trace_eq_schattenNorm_one (X + Y)
  have h1 : WHMultiplicativity.schattenNorm 1 (X + Y) = ‖(U.valᴴ * (X + Y)).trace‖ := by
    rw [hU, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (schattenNorm_one_nonneg _)]
  rw [h1, Matrix.mul_add, Matrix.trace_add]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_trace_unitary_mul_le_schattenNorm_one U X)
    (norm_trace_unitary_mul_le_schattenNorm_one U Y))

lemma schattenNorm_one_sum_le {d ι : Type*} [Fintype d] [DecidableEq d]
    (s : Finset ι) (f : ι → Matrix d d ℂ) :
    WHMultiplicativity.schattenNorm 1 (∑ i ∈ s, f i) ≤
      ∑ i ∈ s, WHMultiplicativity.schattenNorm 1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [schattenNorm_one_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (schattenNorm_one_add_le (f a) (∑ i ∈ s, f i)).trans (by linarith)

lemma subtype_apply_heq {d : Type*} {α : d → ℝ}
    {F : ∀ r : ℝ, Matrix {i : d // α i = r} {i : d // α i = r} ℂ}
    {r₁ r₂ : ℝ} (hr : r₁ = r₂) (p₁ : {i : d // α i = r₁}) (q₁ : {i : d // α i = r₁})
    (p₂ : {i : d // α i = r₂}) (q₂ : {i : d // α i = r₂})
    (hp : p₁.1 = p₂.1) (hq : q₁.1 = q₂.1) :
    F r₁ p₁ q₁ = F r₂ p₂ q₂ := by
  subst hr
  have hp' : p₁ = p₂ := Subtype.ext hp
  have hq' : q₁ = q₂ := Subtype.ext hq
  rw [hp', hq']

lemma normal_spectral_decomp {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℂ} (hM : PrivAmpRenyi.IsNormal M) :
    ∃ (U : Matrix.unitaryGroup d ℂ) (μ : d → ℂ),
      M = U.val * Matrix.diagonal μ * U.valᴴ := by
  classical
  let H₁ : Matrix d d ℂ := (2 : ℂ)⁻¹ • (M + Mᴴ)
  let H₂ : Matrix d d ℂ := (-(Complex.I / 2)) • (M - Mᴴ)
  have hH₁ : H₁.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm]
    simp [H₁]
  have hH₂ : H₂.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose]
    ext i j
    simp only [H₂, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, star_neg, star_div₀,
      Complex.star_def, Complex.conj_I, star_ofNat]
    ring
  have hM_eq : M = H₁ + Complex.I • H₂ := by
    ext i j
    simp only [H₁, H₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (M i j - Mᴴ i j) / 2 * hI
  have hcomm : H₁ * H₂ = H₂ * H₁ := by
    have h1 : (M + Mᴴ) * (M - Mᴴ) = (M - Mᴴ) * (M + Mᴴ) := by
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
        Matrix.mul_add, hM]
      abel
    simp only [H₁, H₂, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1, mul_comm]
  let U₁ := hH₁.eigenvectorUnitary
  let α : d → ℝ := hH₁.eigenvalues
  have hH₁_spec : H₁ = U₁.val * Matrix.diagonal (fun i => (α i : ℂ)) * U₁.valᴴ := by
    simpa [U₁, α, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hH₁.spectral_theorem
  let K : Matrix d d ℂ := U₁.valᴴ * H₂ * U₁.val
  have hK_herm : K.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hH₂.eq, ← Matrix.mul_assoc]
  have hK_comm : Matrix.diagonal (fun i => (α i : ℂ)) * K =
      K * Matrix.diagonal (fun i => (α i : ℂ)) := by
    have hD : Matrix.diagonal (fun i => (α i : ℂ)) = U₁.valᴴ * H₁ * U₁.val := by
      rw [hH₁_spec]
      calc Matrix.diagonal (fun i => (α i : ℂ))
        _ = (U₁.valᴴ * U₁.val) * Matrix.diagonal (fun i => (α i : ℂ)) * (U₁.valᴴ * U₁.val) := by
            rw [unitary_conj_mul U₁, Matrix.one_mul, Matrix.mul_one]
        _ = U₁.valᴴ * (U₁.val * Matrix.diagonal (fun i => (α i : ℂ)) * U₁.valᴴ) * U₁.val := by
            simp only [Matrix.mul_assoc]
    rw [hD]
    calc (U₁.valᴴ * H₁ * U₁.val) * (U₁.valᴴ * H₂ * U₁.val)
      _ = U₁.valᴴ * H₁ * (U₁.val * U₁.valᴴ) * H₂ * U₁.val := by simp only [Matrix.mul_assoc]
      _ = U₁.valᴴ * (H₁ * H₂) * U₁.val := by
          rw [unitary_mul_conj U₁, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U₁.valᴴ * (H₂ * H₁) * U₁.val := by rw [hcomm]
      _ = U₁.valᴴ * H₂ * (U₁.val * U₁.valᴴ) * H₁ * U₁.val := by
          rw [unitary_mul_conj U₁, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (U₁.valᴴ * H₂ * U₁.val) * (U₁.valᴴ * H₁ * U₁.val) := by simp only [Matrix.mul_assoc]
  have hK_block : ∀ i j : d, α i ≠ α j → K i j = 0 := by
    intro i j hne
    have hij := congrFun₂ hK_comm i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
    have hdiff : ((α i : ℂ) - (α j : ℂ)) * K i j = 0 := by linear_combination hij
    have hneC : (α i : ℂ) - (α j : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    exact (mul_eq_zero.mp hdiff).resolve_left hneC
  let B (r : ℝ) : Matrix {i : d // α i = r} {i : d // α i = r} ℂ := fun p q => K p.1 q.1
  have hB_herm : ∀ r : ℝ, (B r).IsHermitian := fun r => by
    ext p q
    simp only [B]
    exact congrFun₂ hK_herm.eq p.1 q.1
  let Wb (r : ℝ) := (hB_herm r).eigenvectorUnitary
  let βb (r : ℝ) := (hB_herm r).eigenvalues
  let Wmat : Matrix d d ℂ := Matrix.of fun i j =>
    if h : α i = α j then (Wb (α i)).val ⟨i, rfl⟩ ⟨j, h.symm⟩ else 0
  have hW_star_mul : Wmatᴴ * Wmat = 1 := by
    ext i j
    simp only [Wmat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hij : α i = α j
    · have hterm : ∀ k : d,
          star (if h : α k = α i then (Wb (α k)).val ⟨k, rfl⟩ ⟨i, h.symm⟩ else 0) *
            (if h : α k = α j then (Wb (α k)).val ⟨k, rfl⟩ ⟨j, h.symm⟩ else 0) =
          if hk : α k = α i then
            star ((Wb (α i)).val ⟨k, hk⟩ ⟨i, rfl⟩) * (Wb (α i)).val ⟨k, hk⟩ ⟨j, hij.symm⟩
          else 0 := fun k => by
        by_cases hk : α k = α i
        · have hk' : α k = α j := hk.trans hij
          simp only [dif_pos hk, dif_pos hk']
          congr 1
          · congr 1
            exact subtype_apply_heq (F := fun r => (Wb r).val) hk ⟨k, rfl⟩ ⟨i, hk.symm⟩
              ⟨k, hk⟩ ⟨i, rfl⟩ rfl rfl
          · exact subtype_apply_heq (F := fun r => (Wb r).val) hk ⟨k, rfl⟩ ⟨j, hk'.symm⟩
              ⟨k, hk⟩ ⟨j, hij.symm⟩ rfl rfl
        · have hk' : α k ≠ α j := fun h => hk (h.trans hij.symm)
          simp [dif_neg hk, dif_neg hk']
      simp_rw [hterm]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : d => α k = α i)]
      have h0 : ∑ k ∈ Finset.univ.filter (fun k : d => ¬ α k = α i),
          (if hk : α k = α i then
            star ((Wb (α i)).val ⟨k, hk⟩ ⟨i, rfl⟩) * (Wb (α i)).val ⟨k, hk⟩ ⟨j, hij.symm⟩
          else 0) = 0 :=
        Finset.sum_eq_zero fun k hk => by simp [(Finset.mem_filter.mp hk).2]
      rw [h0, add_zero]
      have hsub : ∑ k ∈ Finset.univ.filter (fun k : d => α k = α i),
          (if hk : α k = α i then
            star ((Wb (α i)).val ⟨k, hk⟩ ⟨i, rfl⟩) * (Wb (α i)).val ⟨k, hk⟩ ⟨j, hij.symm⟩
          else 0) =
        ∑ x : {k : d // α k = α i},
          star ((Wb (α i)).val x ⟨i, rfl⟩) * (Wb (α i)).val x ⟨j, hij.symm⟩ := by
        refine Finset.sum_bij (fun k hk => ⟨k, (Finset.mem_filter.mp hk).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, Subtype.ext rfl⟩)
          (fun k hk => by simp [(Finset.mem_filter.mp hk).2])
      rw [hsub]
      have hmul : (∑ x : {k : d // α k = α i},
            star ((Wb (α i)).val x ⟨i, rfl⟩) * (Wb (α i)).val x ⟨j, hij.symm⟩) =
          ((Wb (α i)).valᴴ * (Wb (α i)).val) ⟨i, rfl⟩ ⟨j, hij.symm⟩ := by
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [hmul, unitary_conj_mul (Wb (α i)), Matrix.one_apply]
      by_cases h : i = j <;> simp [h]
    · have hne : i ≠ j := fun h => hij (congrArg α h)
      rw [if_neg hne]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : α k = α i
      · have hk' : α k ≠ α j := fun h => hij (hk.symm.trans h)
        simp [dif_pos hk, dif_neg hk']
      · simp [dif_neg hk]
  let W : Matrix.unitaryGroup d ℂ := ⟨Wmat, unitary_mk_of_conj_mul hW_star_mul⟩
  have hW_comm_α : W.valᴴ * Matrix.diagonal (fun i => (α i : ℂ)) * W.val =
      Matrix.diagonal (fun i => (α i : ℂ)) := by
    have hc : Matrix.diagonal (fun i => (α i : ℂ)) * W.val =
        W.val * Matrix.diagonal (fun i => (α i : ℂ)) := by
      ext i j
      simp only [W, Wmat, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
      by_cases h : α i = α j
      · simp [h, mul_comm]
      · simp [h]
    rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, unitary_conj_mul W, Matrix.one_mul]
  let β : d → ℝ := fun i => βb (α i) ⟨i, rfl⟩
  have hW_diag_K : W.valᴴ * K * W.val = Matrix.diagonal (fun i => (β i : ℂ)) := by
    have hKW : K * W.val = W.val * Matrix.diagonal (fun i => (β i : ℂ)) := by
      ext i j
      rw [Matrix.mul_diagonal]
      simp only [W, Wmat, Matrix.mul_apply, Matrix.of_apply]
      by_cases hij : α i = α j
      · have hterm : ∀ k : d,
            K i k * (if h : α k = α j then (Wb (α k)).val ⟨k, rfl⟩ ⟨j, h.symm⟩ else 0) =
            if hk : α k = α i then
              B (α i) ⟨i, rfl⟩ ⟨k, hk⟩ * (Wb (α i)).val ⟨k, hk⟩ ⟨j, hij.symm⟩
            else 0 := fun k => by
          by_cases hk : α k = α i
          · have hk' : α k = α j := hk.trans hij
            simp only [dif_pos hk, dif_pos hk', B]
            congr 1
            exact subtype_apply_heq (F := fun r => (Wb r).val) hk ⟨k, rfl⟩ ⟨j, hk'.symm⟩
              ⟨k, hk⟩ ⟨j, hij.symm⟩ rfl rfl
          · have hk' : α k ≠ α j := fun h => hk (h.trans hij.symm)
            simp [dif_neg hk, dif_neg hk']
        simp_rw [hterm]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : d => α k = α i)]
        have h0 : ∑ k ∈ Finset.univ.filter (fun k : d => ¬ α k = α i),
            (if hk : α k = α i then
              B (α i) ⟨i, rfl⟩ ⟨k, hk⟩ * (Wb (α i)).val ⟨k, hk⟩ ⟨j, hij.symm⟩
            else 0) = 0 :=
          Finset.sum_eq_zero fun k hk => by simp [(Finset.mem_filter.mp hk).2]
        rw [h0, add_zero]
        have hsub : ∑ k ∈ Finset.univ.filter (fun k : d => α k = α i),
            (if hk : α k = α i then
              B (α i) ⟨i, rfl⟩ ⟨k, hk⟩ * (Wb (α i)).val ⟨k, hk⟩ ⟨j, hij.symm⟩
            else 0) =
          (B (α i) * (Wb (α i)).val) ⟨i, rfl⟩ ⟨j, hij.symm⟩ := by
          simp only [Matrix.mul_apply]
          refine Finset.sum_bij (fun k hk => ⟨k, (Finset.mem_filter.mp hk).2⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, Subtype.ext rfl⟩)
            (fun k hk => by simp [(Finset.mem_filter.mp hk).2])
        rw [hsub]
        have hspecB : B (α i) * (Wb (α i)).val =
            (Wb (α i)).val * Matrix.diagonal (fun p => (βb (α i) p : ℂ)) := by
          have hs : B (α i) = (Wb (α i)).val *
              Matrix.diagonal (fun p => (βb (α i) p : ℂ)) * (Wb (α i)).valᴴ := by
            simpa [Wb, βb, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
              Function.comp_def] using (hB_herm (α i)).spectral_theorem
          calc B (α i) * (Wb (α i)).val
            _ = (Wb (α i)).val * Matrix.diagonal (fun p => (βb (α i) p : ℂ)) *
                  ((Wb (α i)).valᴴ * (Wb (α i)).val) := by
                conv_lhs => rw [hs]
                simp only [Matrix.mul_assoc]
            _ = (Wb (α i)).val * Matrix.diagonal (fun p => (βb (α i) p : ℂ)) := by
                rw [unitary_conj_mul (Wb (α i)), Matrix.mul_one]
        rw [hspecB, Matrix.mul_diagonal, dif_pos hij]
        congr 1
        have hβ_eq : βb (α i) ⟨j, hij.symm⟩ = βb (α j) ⟨j, rfl⟩ := by
          have hgen : ∀ (r₁ r₂ : ℝ) (hr : r₁ = r₂) (p₁ : {x : d // α x = r₁})
              (p₂ : {x : d // α x = r₂}), p₁.1 = p₂.1 → βb r₁ p₁ = βb r₂ p₂ := by
            intro r₁ r₂ hr p₁ p₂ hp; subst hr; rw [Subtype.ext hp]
          exact hgen (α i) (α j) hij ⟨j, hij.symm⟩ ⟨j, rfl⟩ rfl
        exact congrArg Complex.ofReal hβ_eq
      · rw [dif_neg hij, zero_mul]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : α k = α j
        · have hik : α i ≠ α k := fun h => hij (h.trans hk)
          rw [hK_block i k hik, zero_mul]
        · simp [dif_neg hk]
    rw [Matrix.mul_assoc, hKW, ← Matrix.mul_assoc, unitary_conj_mul W, Matrix.one_mul]
  let U : Matrix.unitaryGroup d ℂ := U₁ * W
  let μ : d → ℂ := fun i => (α i : ℂ) + Complex.I * (β i : ℂ)
  refine ⟨U, μ, ?_⟩
  have hUMU : U.valᴴ * M * U.val = Matrix.diagonal μ := by
    have hUval : U.val = U₁.val * W.val := rfl
    have hUstar : U.valᴴ = W.valᴴ * U₁.valᴴ := by rw [hUval, Matrix.conjTranspose_mul]
    rw [hUstar, hUval, hM_eq, Matrix.mul_add, Matrix.add_mul]
    have hsm : W.valᴴ * U₁.valᴴ * (Complex.I • H₂) * (U₁.val * W.val) =
        Complex.I • (W.valᴴ * U₁.valᴴ * H₂ * (U₁.val * W.val)) := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hsm]
    have h1 : W.valᴴ * U₁.valᴴ * H₁ * (U₁.val * W.val) =
        Matrix.diagonal (fun i => (α i : ℂ)) := by
      have ha : W.valᴴ * U₁.valᴴ * H₁ * (U₁.val * W.val) =
          W.valᴴ * (U₁.valᴴ * H₁ * U₁.val) * W.val := by simp only [Matrix.mul_assoc]
      have hb : U₁.valᴴ * H₁ * U₁.val = Matrix.diagonal (fun i => (α i : ℂ)) := by
        rw [hH₁_spec]
        calc U₁.valᴴ * (U₁.val * Matrix.diagonal (fun i => (α i : ℂ)) * U₁.valᴴ) * U₁.val
          _ = (U₁.valᴴ * U₁.val) * Matrix.diagonal (fun i => (α i : ℂ)) * (U₁.valᴴ * U₁.val) := by
              simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun i => (α i : ℂ)) := by
              rw [unitary_conj_mul U₁, Matrix.one_mul, Matrix.mul_one]
      rw [ha, hb, hW_comm_α]
    have h2 : W.valᴴ * U₁.valᴴ * H₂ * (U₁.val * W.val) =
        Matrix.diagonal (fun i => (β i : ℂ)) := by
      have ha : W.valᴴ * U₁.valᴴ * H₂ * (U₁.val * W.val) = W.valᴴ * K * W.val := by
        simp only [K, Matrix.mul_assoc]
      rw [ha, hW_diag_K]
    rw [h1, h2]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, μ]
    split_ifs <;> simp
  calc M = (U.val * U.valᴴ) * M * (U.val * U.valᴴ) := by
        rw [unitary_mul_conj U, Matrix.one_mul, Matrix.mul_one]
    _ = U.val * (U.valᴴ * M * U.val) * U.valᴴ := by simp only [Matrix.mul_assoc]
    _ = U.val * Matrix.diagonal μ * U.valᴴ := by rw [hUMU]

lemma pos_of_isCompletelyPositive {A B : Type*} [Fintype A] [Fintype B]
    {N : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hCP : PrivAmpRenyi.IsCompletelyPositive N)
    {X : Matrix A A ℂ} (hX : X.PosSemidef) : (N X).PosSemidef := by
  let f : A × Fin 1 → A := Prod.fst
  have hX1 : (X.submatrix f f).PosSemidef := hX.submatrix f
  have hY1 : (PrivAmpRenyi.tensorId N (X.submatrix f f)).PosSemidef := hCP 1 _ hX1
  let g : B → B × Fin 1 := fun b => (b, 0)
  have hsub : (PrivAmpRenyi.tensorId N (X.submatrix f f)).submatrix g g = N X := by ext i j; rfl
  rw [← hsub]
  exact hY1.submatrix g

end SolLemma10

theorem solution {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (N : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hCP : PrivAmpRenyi.IsCompletelyPositive N)
    (hTN : PrivAmpRenyi.IsTraceNonincreasing N) (M : Matrix A A ℂ) (hM : PrivAmpRenyi.IsNormal M) :
    WHMultiplicativity.schattenNorm 1 (N M) ≤ WHMultiplicativity.schattenNorm 1 M := by
  obtain ⟨U, μ, hspec⟩ := SolLemma10.normal_spectral_decomp hM
  let P : A → Matrix A A ℂ := fun j =>
    Matrix.vecMulVec (fun r => U.val r j) (star fun r => U.val r j)
  have hP_psd : ∀ j, (P j).PosSemidef := fun j => by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext r c; simp [P, Matrix.vecMulVec_apply, mul_comm]
    · have hq : star x ⬝ᵥ (P j).mulVec x =
          star (∑ r : A, star (U.val r j) * x r) * (∑ r : A, star (U.val r j) * x r) := by
        simp only [P, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
          star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
      rw [hq, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      exact Complex.zero_le_real.mpr (sq_nonneg _)
  have hP_tr : ∀ j, (P j).trace.re = 1 := fun j => by
    have htr : (P j).trace.re = ∑ r : A, ‖U.val r j‖ ^ 2 := by
      simp only [P, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply,
        Complex.re_sum]
      exact Finset.sum_congr rfl fun r _ => SolLemma10.re_mul_star_self _
    rw [htr]
    exact SolLemma10.unitary_col_norm_sq U j
  have hM_sum : M = ∑ j : A, μ j • P j := by
    rw [hspec]
    ext r c
    rw [Matrix.mul_apply]
    simp only [P, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      Pi.star_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal]
    ring
  have hM_norm : WHMultiplicativity.schattenNorm 1 M = ∑ j : A, ‖μ j‖ := by
    let α : A → ℂ := fun j => if μ j = 0 then 1 else μ j / (‖μ j‖ : ℂ)
    have hα_mul : ∀ j, star (α j) * α j = 1 := fun j => by
      by_cases hj : μ j = 0
      · simp [α, hj]
      · have hnorm : ‖α j‖ = 1 := by simp [α, hj, div_self (norm_ne_zero_iff.mpr hj)]
        rw [Complex.star_def, Complex.conj_mul', hnorm]; simp
    let Dα : Matrix.unitaryGroup A ℂ := ⟨Matrix.diagonal α, SolLemma10.unitary_diag_norm α hα_mul⟩
    have hsvd : M = (U * Dα).val * Matrix.diagonal (fun j => (‖μ j‖ : ℂ)) * U.valᴴ := by
      rw [hspec]
      change U.val * Matrix.diagonal μ * U.valᴴ =
        U.val * Matrix.diagonal α * Matrix.diagonal (fun j => (‖μ j‖ : ℂ)) * U.valᴴ
      rw [Matrix.mul_assoc U.val (Matrix.diagonal α), Matrix.diagonal_mul_diagonal]
      congr 2; congr 1; funext j
      by_cases hj : μ j = 0
      · simp [α, hj]
      · simp only [α, if_neg hj]
        exact (div_mul_cancel₀ (μ j) (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hj))).symm
    exact SolLemma10.schattenNorm_one_eq_sum_of_svd (fun j => norm_nonneg (μ j)) hsvd
  rw [hM_norm, hM_sum, map_sum]
  calc WHMultiplicativity.schattenNorm 1 (∑ j : A, N (μ j • P j))
    _ ≤ ∑ j : A, WHMultiplicativity.schattenNorm 1 (N (μ j • P j)) :=
        SolLemma10.schattenNorm_one_sum_le _ _
    _ = ∑ j : A, ‖μ j‖ * WHMultiplicativity.schattenNorm 1 (N (P j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, SolLemma10.schattenNorm_one_smul]
    _ = ∑ j : A, ‖μ j‖ * (N (P j)).trace.re := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [SolLemma10.schattenNorm_one_posSemidef
          (SolLemma10.pos_of_isCompletelyPositive hCP (hP_psd j))]
    _ ≤ ∑ j : A, ‖μ j‖ * 1 :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left ((hTN (P j) (hP_psd j)).trans_eq (hP_tr j)) (norm_nonneg _)
    _ = ∑ j : A, ‖μ j‖ := by simp
