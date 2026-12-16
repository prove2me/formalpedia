-- Prove2me | solution 1 for PrivAmpRenyi.theorem_8
-- status  : ACCEPTED   (prove)
-- author  : @mischa-thisness
-- created : 2026-12-16T08:36:54.39386+00:00
-- url     : https://prove2.me/submissions/6f7d119b-8104-42b8-9bbd-4ef8d10f6537

import Definitions.hex_58.hex_b8.Def_WHMultiplicativity_schattenNorm
import Definitions.hex_81.hex_3d.Def_PrivAmpRenyi_Basic
import Definitions.hex_a8.hex_55.Def_PrivAmpRenyi_SandwichedRenyi
import Definitions.hex_56.hex_b3.Def_PrivAmpRenyi_Channels
import Definitions.hex_15.hex_9e.Def_PrivAmpRenyi_Randomizing
import Theorems.hex_85.hex_78.Thm_PrivAmpRenyi_lemma_7
import Theorems.hex_72.hex_9d.Thm_PrivAmpRenyi_lemma_10

open Matrix
open scoped Kronecker ComplexOrder ENNReal

namespace SolTheorem8

lemma real_smul_mat {d : Type*} (r : ℝ) (M : Matrix d d ℂ) :
    r • M = (r : ℂ) • M := by
  ext i j; simp [Complex.real_smul]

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

lemma unitary_row_norm_sq {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (i : d) :
    ∑ j : d, ‖U.val i j‖ ^ 2 = 1 := by
  have hii := congrFun₂ (unitary_mul_conj U) i i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hii
  have hre := congrArg Complex.re hii
  simp only [Complex.re_sum, Complex.one_re] at hre
  rw [← hre]
  exact Finset.sum_congr rfl fun j _ => (re_mul_star_self (U.val i j)).symm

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

lemma schattenNorm_ofReal_eq_sum_rpow_of_svd {d : Type*} [Fintype d] [DecidableEq d]
    {X : Matrix d d ℂ} {U V : Matrix.unitaryGroup d ℂ} {s : d → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hX : X = U.val * Matrix.diagonal (fun i => (s i : ℂ)) * V.valᴴ)
    {p : ℝ} (hp : 0 ≤ p) :
    WHMultiplicativity.schattenNorm (ENNReal.ofReal p) X = (∑ i : d, s i ^ p) ^ (1 / p) := by
  unfold WHMultiplicativity.schattenNorm
  rw [if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp]
  congr 1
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
  rw [cfc_eq_of_unitary_diagonal hXX_psd.isHermitian (fun x : ℝ => x ^ (p / 2)) V
      (fun i => s i ^ 2) hXX,
    Matrix.trace_mul_cycle, unitary_conj_mul V, Matrix.one_mul, Matrix.trace_diagonal]
  simp only [Complex.re_sum, Complex.ofReal_re]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Real.rpow_natCast (s i) 2, ← Real.rpow_mul (hs i)]
  congr 1; ring

lemma schattenNorm_ofReal_nonneg {d : Type*} [Fintype d] [DecidableEq d]
    {p : ℝ} (hp : 0 ≤ p) (X : Matrix d d ℂ) :
    0 ≤ WHMultiplicativity.schattenNorm (ENNReal.ofReal p) X := by
  obtain ⟨U, V, s, hs, hX⟩ := svd_exists X
  rw [schattenNorm_ofReal_eq_sum_rpow_of_svd hs hX hp]
  exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hs i) p) _

lemma schattenNorm_ofReal_zero {d : Type*} [Fintype d] [DecidableEq d]
    {p : ℝ} (hp : 0 < p) :
    WHMultiplicativity.schattenNorm (ENNReal.ofReal p) (0 : Matrix d d ℂ) = 0 := by
  have h0 : (0 : Matrix d d ℂ) = (1 : Matrix.unitaryGroup d ℂ).val *
      Matrix.diagonal (fun _ : d => ((0 : ℝ) : ℂ)) * (1 : Matrix.unitaryGroup d ℂ).valᴴ := by
    simp
  rw [schattenNorm_ofReal_eq_sum_rpow_of_svd (fun _ => le_rfl) h0 hp.le]
  simp only [Real.zero_rpow hp.ne', Finset.sum_const_zero]
  exact Real.zero_rpow (one_div_ne_zero hp.ne')

lemma schattenNorm_ofReal_smul {d : Type*} [Fintype d] [DecidableEq d]
    {p : ℝ} (hp : 0 < p) (c : ℂ) (X : Matrix d d ℂ) :
    WHMultiplicativity.schattenNorm (ENNReal.ofReal p) (c • X) =
      ‖c‖ * WHMultiplicativity.schattenNorm (ENNReal.ofReal p) X := by
  obtain ⟨U, V, s, hs, hX⟩ := svd_exists X
  by_cases hc : c = 0
  · subst hc; simp [schattenNorm_ofReal_zero hp]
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
    rw [schattenNorm_ofReal_eq_sum_rpow_of_svd (fun i => mul_nonneg (norm_nonneg c) (hs i)) hcX hp.le,
      schattenNorm_ofReal_eq_sum_rpow_of_svd hs hX hp.le]
    have hsum : ∑ i : d, (‖c‖ * s i) ^ p = ‖c‖ ^ p * ∑ i : d, s i ^ p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Real.mul_rpow (norm_nonneg c) (hs i)
    rw [hsum, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) p)
        (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hs i) p),
      ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

lemma schattenNorm_ofReal_eq_zero_iff {d : Type*} [Fintype d] [DecidableEq d]
    {p : ℝ} (hp : 0 < p) (X : Matrix d d ℂ) :
    WHMultiplicativity.schattenNorm (ENNReal.ofReal p) X = 0 ↔ X = 0 := by
  constructor
  · intro hz
    obtain ⟨U, V, s, hs, hX⟩ := svd_exists X
    rw [schattenNorm_ofReal_eq_sum_rpow_of_svd hs hX hp.le] at hz
    have hsum_nn : 0 ≤ ∑ i : d, s i ^ p := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hs i) p
    have hsum0 : ∑ i : d, s i ^ p = 0 := by
      by_contra hne
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne hsum_nn (Ne.symm hne)) (1 / p)).ne' hz
    have hs0 : ∀ i, s i = 0 := fun i => by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        Real.rpow_nonneg (hs j) p).mp hsum0 i (Finset.mem_univ i)
      by_contra hsi
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hs i) (Ne.symm hsi)) p).ne' hi
    rw [hX]
    have hd0 : Matrix.diagonal (fun i => (s i : ℂ)) = 0 := by
      ext i j; simp [Matrix.diagonal_apply, hs0]
    rw [hd0, Matrix.mul_zero, Matrix.zero_mul]
  · rintro rfl
    exact schattenNorm_ofReal_zero hp

lemma schattenNorm_ofReal_unitary_diag_unitary {d : Type*} [Fintype d] [DecidableEq d]
    (U V : Matrix.unitaryGroup d ℂ) (c : d → ℂ) {p : ℝ} (hp : 0 ≤ p) :
    WHMultiplicativity.schattenNorm (ENNReal.ofReal p) (U.val * Matrix.diagonal c * V.valᴴ) =
      (∑ i : d, ‖c i‖ ^ p) ^ (1 / p) := by
  letI : DecidablePred (fun i : d => c i = 0) := Classical.decPred _
  let α : d → ℂ := fun i => if c i = 0 then 1 else c i / (‖c i‖ : ℂ)
  have hα : ∀ i, star (α i) * α i = 1 := fun i => by
    by_cases hi : c i = 0
    · simp [α, hi]
    · have hn : ‖α i‖ = 1 := by simp [α, hi]
      rw [Complex.star_def, Complex.conj_mul', hn]; simp
  let Dα : Matrix.unitaryGroup d ℂ := ⟨Matrix.diagonal α, unitary_diag_norm α hα⟩
  have hsvd : U.val * Matrix.diagonal c * V.valᴴ =
      (U * Dα).val * Matrix.diagonal (fun i => (‖c i‖ : ℂ)) * V.valᴴ := by
    change U.val * Matrix.diagonal c * V.valᴴ =
      U.val * Matrix.diagonal α * Matrix.diagonal (fun i => (‖c i‖ : ℂ)) * V.valᴴ
    rw [Matrix.mul_assoc U.val (Matrix.diagonal α), Matrix.diagonal_mul_diagonal]
    apply congrArg (fun M => U.val * M * V.valᴴ)
    apply congrArg Matrix.diagonal
    funext i
    by_cases hi : c i = 0
    · simp [α, hi]
    · simp only [α, if_neg hi]
      exact (div_mul_cancel₀ (c i) (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hi))).symm
  exact schattenNorm_ofReal_eq_sum_rpow_of_svd (fun i => norm_nonneg (c i)) hsvd hp

lemma schattenNorm_two_sq {d : Type*} [Fintype d] [DecidableEq d] (X : Matrix d d ℂ) :
    WHMultiplicativity.schattenNorm 2 X ^ 2 = ∑ i : d, ∑ j : d, ‖X i j‖ ^ 2 := by
  unfold WHMultiplicativity.schattenNorm
  rw [if_neg (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2]
  have hdiv : (2 : ℝ) / 2 = 1 := by norm_num
  rw [hdiv]
  have hfun : (fun x : ℝ => x ^ (1 : ℝ)) = id := funext Real.rpow_one
  rw [hfun]
  have hsa : IsSelfAdjoint (Xᴴ * X) := by
    rw [isSelfAdjoint_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  rw [cfc_id ℝ (Xᴴ * X)]
  have htr : (Xᴴ * X).trace.re = ∑ i : d, ∑ j : d, ‖X i j‖ ^ 2 := by
    have hm : (Xᴴ * X).trace = ∑ j : d, ∑ i : d, ((‖X i j‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [hm, Finset.sum_comm]
    simp only [Complex.re_sum, Complex.ofReal_re]
  rw [htr, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  norm_num

lemma schattenNorm_two_conj_unitary {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (M : Matrix d d ℂ) :
    WHMultiplicativity.schattenNorm 2 (U.val * M * U.valᴴ) ^ 2 =
      WHMultiplicativity.schattenNorm 2 M ^ 2 := by
  have htr : ∀ A : Matrix d d ℂ, WHMultiplicativity.schattenNorm 2 A ^ 2 = (Aᴴ * A).trace.re := fun A => by
    rw [schattenNorm_two_sq]
    have hm : (Aᴴ * A).trace = ∑ j : d, ∑ i : d, ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [hm, Finset.sum_comm]
    simp only [Complex.re_sum, Complex.ofReal_re]
  rw [htr, htr]
  apply congrArg Complex.re
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc (U.val * (Mᴴ * U.valᴴ) * (U.val * M * U.valᴴ)).trace
    _ = (U.val * (Mᴴ * ((U.valᴴ * U.val) * M)) * U.valᴴ).trace := by
        congr 1; simp only [Matrix.mul_assoc]
    _ = (U.val * (Mᴴ * M) * U.valᴴ).trace := by rw [unitary_conj_mul U, Matrix.one_mul]
    _ = (Mᴴ * M).trace := by rw [Matrix.trace_mul_cycle, unitary_conj_mul U, Matrix.one_mul]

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

lemma norm_trace_conjTranspose_mul_le_holder {d : Type*} [Fintype d] [DecidableEq d]
    {X Y : Matrix d d ℂ} {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) :
    ‖(Yᴴ * X).trace‖ ≤
      WHMultiplicativity.schattenNorm (ENNReal.ofReal p) X *
        WHMultiplicativity.schattenNorm (ENNReal.ofReal q) Y := by
  obtain ⟨U_X, V_X, s, hs, hX⟩ := svd_exists X
  obtain ⟨U_Y, V_Y, t, ht, hY⟩ := svd_exists Y
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  let W₁ : Matrix.unitaryGroup d ℂ := star U_Y * U_X
  let W₂ : Matrix.unitaryGroup d ℂ := star V_Y * V_X
  let w : d → d → ℝ := fun i j => (‖W₁.val i j‖ ^ 2 + ‖W₂.val i j‖ ^ 2) / 2
  have hw_nn : ∀ i j, 0 ≤ w i j := fun i j => by positivity
  have hw_row : ∀ i, ∑ j : d, w i j = 1 := fun i => by
    simp only [w, ← Finset.sum_div, Finset.sum_add_distrib, unitary_row_norm_sq W₁ i,
      unitary_row_norm_sq W₂ i]
    norm_num
  have hw_col : ∀ j, ∑ i : d, w i j = 1 := fun j => by
    simp only [w, ← Finset.sum_div, Finset.sum_add_distrib, unitary_col_norm_sq W₁ j,
      unitary_col_norm_sq W₂ j]
    norm_num
  have hbase : ‖(Yᴴ * X).trace‖ ≤ ∑ i : d, ∑ j : d, t i * s j * w i j :=
    norm_trace_conjTranspose_mul_le_svd hs ht hX hY
  rw [schattenNorm_ofReal_eq_sum_rpow_of_svd hs hX hp0.le,
    schattenNorm_ofReal_eq_sum_rpow_of_svd ht hY hq0.le]
  set A : ℝ := (∑ j : d, s j ^ p) ^ (1 / p)
  set B : ℝ := (∑ i : d, t i ^ q) ^ (1 / q)
  have hA_nn : 0 ≤ A := Real.rpow_nonneg (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hs j) p) _
  have hB_nn : 0 ≤ B := Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ht i) q) _
  by_cases hA0 : A = 0
  · have hsum0 : ∑ j : d, s j ^ p = 0 := by
      by_contra hne
      have hpos : 0 < ∑ j : d, s j ^ p :=
        lt_of_le_of_ne (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hs j) p) (Ne.symm hne)
      exact (Real.rpow_pos_of_pos hpos (1 / p)).ne' hA0
    have hs0 : ∀ j, s j = 0 := fun j => by
      have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        Real.rpow_nonneg (hs k) p).mp hsum0 j (Finset.mem_univ j)
      by_contra hne
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hs j) (Ne.symm hne)) p).ne' hj
    have hz : ∑ i : d, ∑ j : d, t i * s j * w i j = 0 := by simp [hs0]
    rw [hA0, zero_mul]; linarith
  · by_cases hB0 : B = 0
    · have hsum0 : ∑ i : d, t i ^ q = 0 := by
        by_contra hne
        have hpos : 0 < ∑ i : d, t i ^ q :=
          lt_of_le_of_ne (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ht i) q) (Ne.symm hne)
        exact (Real.rpow_pos_of_pos hpos (1 / q)).ne' hB0
      have ht0 : ∀ i, t i = 0 := fun i => by
        have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
          Real.rpow_nonneg (ht k) q).mp hsum0 i (Finset.mem_univ i)
        by_contra hne
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (ht i) (Ne.symm hne)) q).ne' hi
      have hz : ∑ i : d, ∑ j : d, t i * s j * w i j = 0 := by simp [ht0]
      rw [hB0, mul_zero]; linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hBpos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
      have hAp : A ^ p = ∑ j : d, s j ^ p := by
        rw [← Real.rpow_mul (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hs j) p),
          one_div_mul_cancel hp0.ne', Real.rpow_one]
      have hBq : B ^ q = ∑ i : d, t i ^ q := by
        rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ht i) q),
          one_div_mul_cancel hq0.ne', Real.rpow_one]
      have hpt : ∀ i j, t i / B * (s j / A) ≤
          (1 / p) * (s j / A) ^ p + (1 / q) * (t i / B) ^ q := fun i j => by
        have h1 : 0 ≤ (s j / A) ^ p := Real.rpow_nonneg (div_nonneg (hs j) hApos.le) p
        have h2 : 0 ≤ (t i / B) ^ q := Real.rpow_nonneg (div_nonneg (ht i) hBpos.le) q
        have hgm := Real.geom_mean_le_arith_mean2_weighted (div_nonneg zero_le_one hp0.le)
          (div_nonneg zero_le_one hq0.le) h1 h2 hpq
        rw [← Real.rpow_mul (div_nonneg (hs j) hApos.le), mul_one_div_cancel hp0.ne', Real.rpow_one,
          ← Real.rpow_mul (div_nonneg (ht i) hBpos.le), mul_one_div_cancel hq0.ne', Real.rpow_one] at hgm
        linarith
      have hsum_le : ∑ i : d, ∑ j : d, w i j * (t i / B * (s j / A)) ≤ 1 := by
        calc ∑ i : d, ∑ j : d, w i j * (t i / B * (s j / A))
          _ ≤ ∑ i : d, ∑ j : d, w i j * ((1 / p) * (s j / A) ^ p + (1 / q) * (t i / B) ^ q) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (hpt i j) (hw_nn i j)
          _ = (1 / p) * (∑ j : d, (∑ i : d, w i j) * (s j / A) ^ p) +
              (1 / q) * (∑ i : d, (∑ j : d, w i j) * (t i / B) ^ q) := by
              simp only [mul_add, Finset.sum_add_distrib]
              congr 1
              · rw [Finset.sum_comm, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ => by ring
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => by ring
          _ = (1 / p) * ((∑ j : d, s j ^ p) / A ^ p) + (1 / q) * ((∑ i : d, t i ^ q) / B ^ q) := by
              simp only [hw_col, hw_row, one_mul]
              congr 2
              · rw [Finset.sum_div]
                exact Finset.sum_congr rfl fun j _ => Real.div_rpow (hs j) hApos.le p
              · rw [Finset.sum_div]
                exact Finset.sum_congr rfl fun i _ => Real.div_rpow (ht i) hBpos.le q
          _ = 1 := by
              rw [← hAp, ← hBq, div_self (Real.rpow_pos_of_pos hApos p).ne',
                div_self (Real.rpow_pos_of_pos hBpos q).ne', mul_one, mul_one, hpq]
      have hmul := mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hApos.le hBpos.le)
      have hrew : A * B * ∑ i : d, ∑ j : d, w i j * (t i / B * (s j / A)) =
          ∑ i : d, ∑ j : d, t i * s j * w i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp [hApos.ne', hBpos.ne']
      rw [hrew, mul_one] at hmul
      exact hbase.trans hmul

lemma norm_trace_conjTranspose_mul_le_two {d : Type*} [Fintype d] [DecidableEq d]
    (X Y : Matrix d d ℂ) :
    ‖(Yᴴ * X).trace‖ ≤
      WHMultiplicativity.schattenNorm 2 X * WHMultiplicativity.schattenNorm 2 Y := by
  have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2eq]
  exact norm_trace_conjTranspose_mul_le_holder (p := 2) (q := 2) (by norm_num) (by norm_num) (by norm_num)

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
  have h1eq : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by norm_num
  rw [h1eq, schattenNorm_ofReal_eq_sum_rpow_of_svd hs hX zero_le_one]
  simp only [Real.rpow_one, div_one]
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
  have h1eq : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by norm_num
  rw [h1eq, schattenNorm_ofReal_eq_sum_rpow_of_svd hs hX zero_le_one]
  simp only [Real.rpow_one, div_one]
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
  have h1eq : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by norm_num
  have h1 : WHMultiplicativity.schattenNorm 1 (X + Y) = ‖(U.valᴴ * (X + Y)).trace‖ := by
    rw [hU, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by rw [h1eq]; exact schattenNorm_ofReal_nonneg zero_le_one _)]
  rw [h1, Matrix.mul_add, Matrix.trace_add]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_trace_unitary_mul_le_schattenNorm_one U X)
    (norm_trace_unitary_mul_le_schattenNorm_one U Y))

lemma trace_svd_dual_mul {d : Type*} [Fintype d] [DecidableEq d]
    (U V : Matrix.unitaryGroup d ℂ) (a b : d → ℂ) :
    (V.val * Matrix.diagonal a * U.valᴴ * (U.val * Matrix.diagonal b * V.valᴴ)).trace =
      ∑ i : d, a i * b i := by
  have h1 : V.val * Matrix.diagonal a * U.valᴴ * (U.val * Matrix.diagonal b * V.valᴴ) =
      V.val * (Matrix.diagonal a * ((U.valᴴ * U.val) * Matrix.diagonal b)) * V.valᴴ := by
    simp only [Matrix.mul_assoc]
  rw [h1, unitary_conj_mul U, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
    Matrix.trace_mul_cycle, unitary_conj_mul V, Matrix.one_mul, Matrix.trace_diagonal]

lemma hadamard_three_lines_unit_strip {F : ℂ → ℂ} {m₁ m₂ C : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hdiff : Differentiable ℂ F)
    (hbdd : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖F z‖ ≤ C)
    (h0 : ∀ t : ℝ, ‖F (Complex.I * (t : ℂ))‖ ≤ m₁)
    (h1 : ∀ t : ℝ, ‖F (1 + Complex.I * (t : ℂ))‖ ≤ m₂)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ‖F (θ : ℂ)‖ ≤ m₁ ^ (1 - θ) * m₂ ^ θ := by
  let G : ℂ → ℂ := fun z =>
    Complex.exp ((z - 1) * (Real.log m₁ : ℂ) - z * (Real.log m₂ : ℂ)) * F z
  have hG_norm : ∀ z : ℂ, ‖G z‖ = m₁ ^ (z.re - 1) * m₂ ^ (-z.re) * ‖F z‖ := fun z => by
    simp only [G, norm_mul, Complex.norm_exp]
    have hre : ((z - 1) * (Real.log m₁ : ℂ) - z * (Real.log m₂ : ℂ)).re =
        (z.re - 1) * Real.log m₁ + (-z.re) * Real.log m₂ := by
      simp [Complex.sub_re, Complex.mul_re]; ring
    rw [hre, Real.exp_add, Real.rpow_def_of_pos hm₁, Real.rpow_def_of_pos hm₂]
    congr 1; congr 1 <;> congr 1 <;> ring
  have hG_diff : DiffContOnCl ℂ G (Complex.re ⁻¹' Set.Ioo 0 1) := by
    have hGd : Differentiable ℂ G :=
      ((((differentiable_id.sub (differentiable_const 1)).mul (differentiable_const _)).sub
        (differentiable_id.mul (differentiable_const _))).cexp).mul hdiff
    exact hGd.diffContOnCl
  let Bbound : ℝ := max (m₁ ^ (-1 : ℝ)) 1 * max (m₂ ^ (-1 : ℝ)) 1 * max C 0
  have hG_unif : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖G z‖ ≤ Bbound := fun z hz0 hz1 => by
    rw [hG_norm]
    have hm1_le : m₁ ^ (z.re - 1) ≤ max (m₁ ^ (-1 : ℝ)) 1 := by
      rcases le_total 1 m₁ with h | h
      · exact le_trans (Real.rpow_le_rpow_of_exponent_le h (by linarith : z.re - 1 ≤ 0))
          (by rw [Real.rpow_zero]; exact le_max_right _ _)
      · exact le_trans (Real.rpow_le_rpow_of_exponent_ge hm₁ h (by linarith : (-1 : ℝ) ≤ z.re - 1))
          (le_max_left _ _)
    have hm2_le : m₂ ^ (-z.re) ≤ max (m₂ ^ (-1 : ℝ)) 1 := by
      rcases le_total 1 m₂ with h | h
      · exact le_trans (Real.rpow_le_rpow_of_exponent_le h (by linarith : -z.re ≤ 0))
          (by rw [Real.rpow_zero]; exact le_max_right _ _)
      · exact le_trans (Real.rpow_le_rpow_of_exponent_ge hm₂ h (by linarith : (-1 : ℝ) ≤ -z.re))
          (le_max_left _ _)
    have h12 : m₁ ^ (z.re - 1) * m₂ ^ (-z.re) ≤
        max (m₁ ^ (-1 : ℝ)) 1 * max (m₂ ^ (-1 : ℝ)) 1 :=
      mul_le_mul hm1_le hm2_le (Real.rpow_nonneg hm₂.le _) (le_trans zero_le_one (le_max_right _ _))
    exact mul_le_mul h12 ((hbdd z hz0 hz1).trans (le_max_left C 0)) (norm_nonneg _)
      (mul_nonneg (le_trans zero_le_one (le_max_right _ _))
        (le_trans zero_le_one (le_max_right _ _)))
  have hgrowth : ∃ c < Real.pi / (1 - 0), ∃ B : ℝ,
      G =O[Filter.comap (abs ∘ Complex.im) Filter.atTop ⊓
        Filter.principal (Complex.re ⁻¹' Set.Ioo 0 1)]
        fun z : ℂ => Real.exp (B * Real.exp (c * |z.im|)) := by
    refine ⟨0, div_pos Real.pi_pos (by norm_num), 0, ?_⟩
    apply Asymptotics.isBigO_iff.mpr
    refine ⟨Bbound, ?_⟩
    apply Filter.Eventually.filter_mono inf_le_right
    apply Filter.eventually_principal.mpr
    intro z hz
    simpa using hG_unif z hz.1.le hz.2.le
  have hleft : ∀ z : ℂ, z.re = 0 → ‖G z‖ ≤ 1 := fun z hz => by
    rw [hG_norm, hz, zero_sub, neg_zero, Real.rpow_zero, mul_one, Real.rpow_neg_one]
    have hz_eq : z = Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp [hz]
    rw [hz_eq, inv_mul_le_iff₀ hm₁, mul_one]
    exact h0 z.im
  have hright : ∀ z : ℂ, z.re = 1 → ‖G z‖ ≤ 1 := fun z hz => by
    rw [hG_norm, hz, sub_self, Real.rpow_zero, one_mul, Real.rpow_neg_one]
    have hz_eq : z = 1 + Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp [hz]
    rw [hz_eq, inv_mul_le_iff₀ hm₂, mul_one]
    exact h1 z.im
  have hstrip := PhragmenLindelof.vertical_strip hG_diff hgrowth hleft hright (z := (θ : ℂ))
    (by simpa using hθ0) (by simpa using hθ1)
  rw [hG_norm, Complex.ofReal_re] at hstrip
  have hpos1 : 0 < m₁ ^ (1 - θ) := Real.rpow_pos_of_pos hm₁ _
  have hpos2 : 0 < m₂ ^ θ := Real.rpow_pos_of_pos hm₂ _
  have hmul := mul_le_mul_of_nonneg_left hstrip (mul_pos hpos1 hpos2).le
  have hcancel : m₁ ^ (1 - θ) * m₂ ^ θ * (m₁ ^ (θ - 1) * m₂ ^ (-θ) * ‖F (θ : ℂ)‖) = ‖F (θ : ℂ)‖ := by
    have h1 : m₁ ^ (1 - θ) * m₁ ^ (θ - 1) = 1 := by
      rw [← Real.rpow_add hm₁, show (1 - θ) + (θ - 1) = 0 by ring, Real.rpow_zero]
    have h2 : m₂ ^ θ * m₂ ^ (-θ) = 1 := by
      rw [← Real.rpow_add hm₂, add_neg_cancel, Real.rpow_zero]
    calc m₁ ^ (1 - θ) * m₂ ^ θ * (m₁ ^ (θ - 1) * m₂ ^ (-θ) * ‖F (θ : ℂ)‖)
      _ = (m₁ ^ (1 - θ) * m₁ ^ (θ - 1)) * (m₂ ^ θ * m₂ ^ (-θ)) * ‖F (θ : ℂ)‖ := by ring
      _ = ‖F (θ : ℂ)‖ := by rw [h1, h2, one_mul, one_mul]
  rw [hcancel, mul_one] at hmul
  exact hmul

lemma norm_trace_mul_diag_unitary_diag_le_one {d : Type*} [Fintype d] [DecidableEq d]
    (Q : Matrix d d ℂ) (U_A U : Matrix.unitaryGroup d ℂ) (c : d → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) :
    ‖(Q * (U_A.val * Matrix.diagonal c * (U_A.valᴴ * U.val * U_A.val) *
        Matrix.diagonal c * U_A.valᴴ)).trace‖ ≤ WHMultiplicativity.schattenNorm 1 Q := by
  let Utilde : Matrix.unitaryGroup d ℂ := star U_A * U * U_A
  let M : Matrix d d ℂ := U_A.val * Matrix.diagonal c * Utilde.val * Matrix.diagonal c * U_A.valᴴ
  change ‖(Q * M).trace‖ ≤ WHMultiplicativity.schattenNorm 1 Q
  obtain ⟨U_Q, V_Q, q, hq, hQ⟩ := svd_exists Q
  have htr : (Q * M).trace = ∑ j : d, (q j : ℂ) * (V_Q.valᴴ * M * U_Q.val) j j := by
    rw [hQ]
    have h1 : (U_Q.val * Matrix.diagonal (fun i => (q i : ℂ)) * V_Q.valᴴ * M).trace =
        (Matrix.diagonal (fun i => (q i : ℂ)) * (V_Q.valᴴ * M * U_Q.val)).trace := by
      have ha : U_Q.val * Matrix.diagonal (fun i => (q i : ℂ)) * V_Q.valᴴ * M =
          U_Q.val * (Matrix.diagonal (fun i => (q i : ℂ)) * V_Q.valᴴ * M) := by
        simp only [Matrix.mul_assoc]
      rw [ha, Matrix.trace_mul_comm]
      congr 1; simp only [Matrix.mul_assoc]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
  have h1eq : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by norm_num
  rw [htr, h1eq, schattenNorm_ofReal_eq_sum_rpow_of_svd hq hQ zero_le_one]
  simp only [Real.rpow_one, div_one]
  calc ‖∑ j : d, (q j : ℂ) * (V_Q.valᴴ * M * U_Q.val) j j‖
    _ ≤ ∑ j : d, ‖(q j : ℂ) * (V_Q.valᴴ * M * U_Q.val) j j‖ := norm_sum_le _ _
    _ ≤ ∑ j : d, q j := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hq j)]
        refine mul_le_of_le_one_right (hq j) ?_
        let x : d → ℂ := fun k => (U_A.valᴴ * U_Q.val) k j
        let y : d → ℂ := fun k => (U_A.valᴴ * V_Q.val) k j
        have hx_norm : ∑ k : d, ‖x k‖ ^ 2 = 1 := unitary_col_norm_sq (star U_A * U_Q) j
        have hy_norm : ∑ k : d, ‖y k‖ ^ 2 = 1 := unitary_col_norm_sq (star U_A * V_Q) j
        let dx : EuclideanSpace ℂ d := WithLp.toLp 2 (fun k => c k * x k)
        let dy : EuclideanSpace ℂ d := WithLp.toLp 2 (fun k => star (c k) * y k)
        have hentry : (V_Q.valᴴ * M * U_Q.val) j j =
            inner ℂ dy (WithLp.toLp 2 (Utilde.val.mulVec dx.ofLp)) := by
          have hM_eq : V_Q.valᴴ * M * U_Q.val =
              ((U_A.valᴴ * V_Q.val)ᴴ * Matrix.diagonal c) * Utilde.val *
                (Matrix.diagonal c * (U_A.valᴴ * U_Q.val)) := by
            simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
          rw [hM_eq]
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec,
            WithLp.ofLp_toLp, dy, dx, Pi.star_apply, star_mul', star_star, x, y]
          rw [Matrix.mul_apply]
          have hstep1 : ∀ k : d,
              (((U_A.valᴴ * V_Q.val)ᴴ * Matrix.diagonal c) * Utilde.val) j k *
                (Matrix.diagonal c * (U_A.valᴴ * U_Q.val)) k j =
              ∑ r : d, star ((U_A.valᴴ * V_Q.val) r j) * c r * Utilde.val r k *
                (c k * (U_A.valᴴ * U_Q.val) k j) := fun k => by
            rw [Matrix.mul_apply, Matrix.diagonal_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
          simp_rw [hstep1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
        rw [hentry]
        have hcs := @norm_inner_le_norm ℂ (EuclideanSpace ℂ d) _ _ _ dy
          (WithLp.toLp 2 (Utilde.val.mulVec dx.ofLp))
        have hdy_le : ‖dy‖ ≤ 1 := by
          have hsq : ‖dy‖ ^ 2 ≤ 1 := by
            rw [EuclideanSpace.norm_sq_eq]
            calc ∑ k : d, ‖dy.ofLp k‖ ^ 2
              _ = ∑ k : d, ‖c k‖ ^ 2 * ‖y k‖ ^ 2 :=
                  Finset.sum_congr rfl fun k _ => by simp [dy, norm_mul, mul_pow]
              _ ≤ ∑ k : d, 1 * ‖y k‖ ^ 2 :=
                  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
                    (by nlinarith [hc k, norm_nonneg (c k)]) (sq_nonneg _)
              _ = 1 := by simp [hy_norm]
          nlinarith [norm_nonneg dy]
        have hUdx_eq : ‖WithLp.toLp 2 (Utilde.val.mulVec dx.ofLp)‖ ^ 2 = ‖dx‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          have h1 : (∑ k : d, ‖Utilde.val.mulVec dx.ofLp k‖ ^ 2 : ℝ) =
              (star (Utilde.val.mulVec dx.ofLp) ⬝ᵥ Utilde.val.mulVec dx.ofLp).re := by
            simp only [dotProduct, Pi.star_apply, Complex.re_sum]
            exact Finset.sum_congr rfl fun k _ => (re_star_mul_self _).symm
          have h2 : star (Utilde.val.mulVec dx.ofLp) ⬝ᵥ Utilde.val.mulVec dx.ofLp =
              star dx.ofLp ⬝ᵥ dx.ofLp := by
            rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
              ← Matrix.dotProduct_mulVec, unitary_conj_mul Utilde, Matrix.one_mulVec]
          rw [h1, h2]
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          exact Finset.sum_congr rfl fun k _ => re_star_mul_self _
        have hdx_le : ‖dx‖ ≤ 1 := by
          have hsq : ‖dx‖ ^ 2 ≤ 1 := by
            rw [EuclideanSpace.norm_sq_eq]
            calc ∑ k : d, ‖dx.ofLp k‖ ^ 2
              _ = ∑ k : d, ‖c k‖ ^ 2 * ‖x k‖ ^ 2 :=
                  Finset.sum_congr rfl fun k _ => by simp [dx, norm_mul, mul_pow]
              _ ≤ ∑ k : d, 1 * ‖x k‖ ^ 2 :=
                  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
                    (by nlinarith [hc k, norm_nonneg (c k)]) (sq_nonneg _)
              _ = 1 := by simp [hx_norm]
          nlinarith [norm_nonneg dx]
        have hUdx_le : ‖WithLp.toLp 2 (Utilde.val.mulVec dx.ofLp)‖ ≤ 1 := by
          nlinarith [norm_nonneg (WithLp.toLp 2 (Utilde.val.mulVec dx.ofLp)), norm_nonneg dx]
        exact hcs.trans (mul_le_one₀ hdy_le (norm_nonneg _) hUdx_le)

lemma schattenNorm_one_conj_psd_le {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.PosSemidef) (B : Matrix d d ℂ)
    {α : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2) :
    WHMultiplicativity.schattenNorm 1 (A * B * A) ≤
      (WHMultiplicativity.schattenNorm (ENNReal.ofReal (2 * α / (α - 1))) A) ^ 2 *
        WHMultiplicativity.schattenNorm (ENNReal.ofReal α) B := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hαm1 : 0 < α - 1 := sub_pos.mpr hα1
  let β : ℝ := α / (α - 1)
  have hβ0 : 0 < β := div_pos hα0 hαm1
  have hβ2 : 2 ≤ β := by simp only [β, le_div_iff₀ hαm1]; linarith
  have hβ1 : 1 < β := by linarith
  have h2β : 2 * β = 2 * α / (α - 1) := by simp only [β]; ring
  have h2β0 : 0 < 2 * α / (α - 1) := div_pos (by linarith) hαm1
  have hαβ : 1 / α + 1 / β = 1 := by simp only [β]; field_simp [hα0.ne', hαm1.ne']; ring
  have h1eq : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by norm_num
  have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  obtain ⟨U, hU⟩ := exists_unitary_trace_eq_schattenNorm_one (A * B * A)
  have hnorm_eq : WHMultiplicativity.schattenNorm 1 (A * B * A) = ‖((A * U.val * A)ᴴ * B).trace‖ := by
    have htr : ((A * U.val * A)ᴴ * B).trace = (U.valᴴ * (A * B * A)).trace := by
      have hconj : (A * U.val * A)ᴴ = A * U.valᴴ * A := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA.isHermitian.eq, Matrix.mul_assoc]
      calc ((A * U.val * A)ᴴ * B).trace
        _ = (A * (U.valᴴ * A * B)).trace := by rw [hconj]; simp only [Matrix.mul_assoc]
        _ = ((U.valᴴ * A * B) * A).trace := Matrix.trace_mul_comm _ _
        _ = (U.valᴴ * (A * B * A)).trace := by simp only [Matrix.mul_assoc]
    rw [htr, hU, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by rw [h1eq]; exact schattenNorm_ofReal_nonneg zero_le_one _)]
  rw [hnorm_eq]
  have hhold := norm_trace_conjTranspose_mul_le_holder (X := B) (Y := A * U.val * A)
    (p := α) (q := β) hα1 hβ1 hαβ
  refine hhold.trans ?_
  rw [mul_comm (WHMultiplicativity.schattenNorm (ENNReal.ofReal α) B)]
  refine mul_le_mul_of_nonneg_right ?_ (schattenNorm_ofReal_nonneg hα0.le B)
  by_cases hA0 : A = 0
  · subst hA0; simp [schattenNorm_ofReal_zero hβ0, schattenNorm_ofReal_zero h2β0]
  · have hA_norm_pos : 0 < WHMultiplicativity.schattenNorm (ENNReal.ofReal (2 * α / (α - 1))) A :=
      lt_of_le_of_ne (schattenNorm_ofReal_nonneg h2β0.le A)
        (Ne.symm ((schattenNorm_ofReal_eq_zero_iff h2β0 A).not.mpr hA0))
    set r : ℝ := (WHMultiplicativity.schattenNorm (ENNReal.ofReal (2 * α / (α - 1))) A) ^ 2
    have hr_pos : 0 < r := sq_pos_of_pos hA_norm_pos
    let hH := hA.isHermitian
    let U_A := hH.eigenvectorUnitary
    let a : d → ℝ := hH.eigenvalues
    have ha_nn : ∀ i, 0 ≤ a i := hA.eigenvalues_nonneg
    have hA_spec : A = U_A.val * Matrix.diagonal (fun i => (a i : ℂ)) * U_A.valᴴ := by
      simpa [U_A, a, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Function.comp_def] using hH.spectral_theorem
    have hsum_a : ∑ i : d, a i ^ (2 * β) = r ^ β := by
      have hs := schattenNorm_ofReal_eq_sum_rpow_of_svd (p := 2 * α / (α - 1)) ha_nn hA_spec h2β0.le
      rw [← h2β] at hs
      have h1 : (WHMultiplicativity.schattenNorm (ENNReal.ofReal (2 * α / (α - 1))) A) ^ (2 * β) =
          ∑ i : d, a i ^ (2 * β) := by
        rw [← h2β, hs, ← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha_nn i) _),
          one_div_mul_cancel (by linarith : (2 * β) ≠ 0), Real.rpow_one]
      rw [← h1]
      simp only [r]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hA_norm_pos.le]
      rfl
    by_cases hAU0 : A * U.val * A = 0
    · rw [hAU0, schattenNorm_ofReal_zero hβ0]; exact hr_pos.le
    · obtain ⟨U_W, V_W, s, hs, hAU⟩ := svd_exists (A * U.val * A)
      set N_AU : ℝ := WHMultiplicativity.schattenNorm (ENNReal.ofReal β) (A * U.val * A)
      have hN_pos : 0 < N_AU :=
        lt_of_le_of_ne (schattenNorm_ofReal_nonneg hβ0.le _)
          (Ne.symm ((schattenNorm_ofReal_eq_zero_iff hβ0 _).not.mpr hAU0))
      have hN_eq : N_AU = (∑ i : d, s i ^ β) ^ (1 / β) :=
        schattenNorm_ofReal_eq_sum_rpow_of_svd hs hAU hβ0.le
      let u : d → ℝ := fun i => s i / N_AU
      have hu_nn : ∀ i, 0 ≤ u i := fun i => div_nonneg (hs i) hN_pos.le
      have hu_sum : ∑ i : d, u i ^ β = 1 := by
        have h1 : N_AU ^ β = ∑ i : d, s i ^ β := by
          rw [hN_eq, ← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hs i) β),
            one_div_mul_cancel hβ0.ne', Real.rpow_one]
        simp only [u]
        have h2 : ∑ i : d, (s i / N_AU) ^ β = (∑ i : d, s i ^ β) / N_AU ^ β := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => Real.div_rpow (hs i) hN_pos.le β
        rw [h2, ← h1, div_self (Real.rpow_pos_of_pos hN_pos β).ne']
      let Wz : ℂ → Matrix d d ℂ := fun z =>
        V_W.val * Matrix.diagonal (fun i =>
          if u i = 0 then 0 else Complex.exp ((β : ℂ) * (1 - z / 2) * (Real.log (u i) : ℂ))) * U_W.valᴴ
      let Az : ℂ → Matrix d d ℂ := fun z =>
        U_A.val * Matrix.diagonal (fun i =>
          if a i = 0 then 0 else Complex.exp (((β : ℂ) * z / 2) * (Real.log (a i) : ℂ))) * U_A.valᴴ
      let F : ℂ → ℂ := fun z => (Wz z * (Az z * U.val * Az z)).trace
      have hWz_apply : ∀ z i j, Wz z i j =
          ∑ k : d, V_W.val i k * (if u k = 0 then 0
            else Complex.exp ((β : ℂ) * (1 - z / 2) * (Real.log (u k) : ℂ))) *
            star (U_W.val j k) := fun z i j => by
        simp only [Wz]
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
      have hAz_apply : ∀ z i j, Az z i j =
          ∑ k : d, U_A.val i k * (if a k = 0 then 0
            else Complex.exp (((β : ℂ) * z / 2) * (Real.log (a k) : ℂ))) *
            star (U_A.val j k) := fun z i j => by
        simp only [Az]
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
      have hWz_diff : ∀ i j, Differentiable ℂ (fun z => Wz z i j) := fun i j => by
        simp_rw [hWz_apply]
        refine Differentiable.fun_sum fun k _ => ?_
        by_cases hu0 : u k = 0
        · simp only [if_pos hu0, mul_zero, zero_mul]; exact differentiable_const _
        · simp only [if_neg hu0]
          have h1 : Differentiable ℂ (fun z : ℂ =>
              Complex.exp ((β : ℂ) * (1 - z / 2) * (Real.log (u k) : ℂ))) :=
            ((((differentiable_const (1 : ℂ)).sub (differentiable_id.div_const 2)).const_mul _).mul_const _).cexp
          exact ((h1.const_mul _).mul_const _)
      have hAz_diff : ∀ i j, Differentiable ℂ (fun z => Az z i j) := fun i j => by
        simp_rw [hAz_apply]
        refine Differentiable.fun_sum fun k _ => ?_
        by_cases ha0 : a k = 0
        · simp only [if_pos ha0, mul_zero, zero_mul]; exact differentiable_const _
        · simp only [if_neg ha0]
          have h1 : Differentiable ℂ (fun z : ℂ =>
              Complex.exp (((β : ℂ) * z / 2) * (Real.log (a k) : ℂ))) :=
            (((differentiable_id.const_mul _).div_const 2).mul_const _).cexp
          exact ((h1.const_mul _).mul_const _)
      have hF_diff : Differentiable ℂ F := by
        simp only [F, Matrix.trace, Matrix.diag, Matrix.mul_apply]
        refine Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ => ?_
        refine (hWz_diff i j).mul (Differentiable.fun_sum fun k _ => ?_)
        exact (Differentiable.fun_sum fun l _ => (hAz_diff j l).mul (differentiable_const _)).mul
          (hAz_diff k i)
      let K_W : ℝ := ∑ i : d, ∑ j : d, ∑ k : d, ‖V_W.val i k‖ * max (u k ^ β) (u k ^ (β / 2)) * ‖U_W.val j k‖
      let K_A : ℝ := ∑ i : d, ∑ j : d, ∑ k : d, ‖U_A.val i k‖ * max 1 (a k ^ (β / 2)) * ‖U_A.val j k‖
      let K_U : ℝ := ∑ i : d, ∑ j : d, ‖U.val i j‖
      have hKW_nn : 0 ≤ K_W := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (norm_nonneg _)
          (le_max_of_le_left (Real.rpow_nonneg (hu_nn k) _))) (norm_nonneg _)
      have hKA_nn : 0 ≤ K_A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (norm_nonneg _)
          (le_max_of_le_left zero_le_one)) (norm_nonneg _)
      have hF_bdd : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 →
          ‖F z‖ ≤ ((Fintype.card d : ℝ) ^ 2) * (K_W * K_A * K_U * K_A) := fun z hz0 hz1 => by
        have hW_ent : ∀ i j, ‖Wz z i j‖ ≤ K_W := fun i j => by
          have h1 : ‖Wz z i j‖ ≤ ∑ k : d, ‖V_W.val i k‖ * max (u k ^ β) (u k ^ (β / 2)) * ‖U_W.val j k‖ := by
            rw [hWz_apply]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            simp only [norm_mul, norm_star]
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (norm_nonneg _)
            by_cases hu0 : u k = 0
            · rw [if_pos hu0, norm_zero]; exact le_max_of_le_left (Real.rpow_nonneg (hu_nn k) _)
            · rw [if_neg hu0, Complex.norm_exp]
              have huk : 0 < u k := lt_of_le_of_ne (hu_nn k) (Ne.symm hu0)
              have hre : ((β : ℂ) * (1 - z / 2) * (Real.log (u k) : ℂ)).re =
                  Real.log (u k) * (β * (1 - z.re / 2)) := by
                simp [Complex.mul_re, Complex.sub_re, Complex.div_ofNat_re]; ring
              rw [hre, ← Real.rpow_def_of_pos huk]
              rcases le_total 1 (u k) with hge | hle
              · exact le_trans (Real.rpow_le_rpow_of_exponent_le hge (by nlinarith)) (le_max_left _ _)
              · exact le_trans (Real.rpow_le_rpow_of_exponent_ge huk hle (by nlinarith)) (le_max_right _ _)
          have h2 : (∑ k : d, ‖V_W.val i k‖ * max (u k ^ β) (u k ^ (β / 2)) * ‖U_W.val j k‖) ≤
              ∑ j' : d, ∑ k : d, ‖V_W.val i k‖ * max (u k ^ β) (u k ^ (β / 2)) * ‖U_W.val j' k‖ :=
            Finset.single_le_sum
              (f := fun j' : d => ∑ k : d, ‖V_W.val i k‖ * max (u k ^ β) (u k ^ (β / 2)) * ‖U_W.val j' k‖)
              (fun _ _ => Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (norm_nonneg _)
                (le_max_of_le_left (Real.rpow_nonneg (hu_nn k) _))) (norm_nonneg _))
              (Finset.mem_univ j)
          have h3 : (∑ j' : d, ∑ k : d, ‖V_W.val i k‖ * max (u k ^ β) (u k ^ (β / 2)) * ‖U_W.val j' k‖) ≤ K_W :=
            Finset.single_le_sum
              (f := fun i' : d => ∑ j' : d, ∑ k : d, ‖V_W.val i' k‖ * max (u k ^ β) (u k ^ (β / 2)) * ‖U_W.val j' k‖)
              (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun k _ =>
                mul_nonneg (mul_nonneg (norm_nonneg _) (le_max_of_le_left (Real.rpow_nonneg (hu_nn k) _))) (norm_nonneg _))
              (Finset.mem_univ i)
          exact h1.trans (h2.trans h3)
        have hA_ent : ∀ i j, ‖Az z i j‖ ≤ K_A := fun i j => by
          have h1 : ‖Az z i j‖ ≤ ∑ k : d, ‖U_A.val i k‖ * max 1 (a k ^ (β / 2)) * ‖U_A.val j k‖ := by
            rw [hAz_apply]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            simp only [norm_mul, norm_star]
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (norm_nonneg _)
            by_cases ha0 : a k = 0
            · rw [if_pos ha0, norm_zero]; exact le_max_of_le_left zero_le_one
            · rw [if_neg ha0, Complex.norm_exp]
              have hak : 0 < a k := lt_of_le_of_ne (ha_nn k) (Ne.symm ha0)
              have hre : (((β : ℂ) * z / 2) * (Real.log (a k) : ℂ)).re =
                  Real.log (a k) * (β * z.re / 2) := by
                simp [Complex.mul_re, Complex.div_ofNat_re]; ring
              rw [hre, ← Real.rpow_def_of_pos hak]
              rcases le_total 1 (a k) with hge | hle
              · exact le_trans (Real.rpow_le_rpow_of_exponent_le hge (by nlinarith)) (le_max_right _ _)
              · exact le_trans (Real.rpow_le_rpow_of_exponent_ge hak hle (by nlinarith : (0 : ℝ) ≤ β * z.re / 2))
                  (by rw [Real.rpow_zero]; exact le_max_left _ _)
          have h2 : (∑ k : d, ‖U_A.val i k‖ * max 1 (a k ^ (β / 2)) * ‖U_A.val j k‖) ≤
              ∑ j' : d, ∑ k : d, ‖U_A.val i k‖ * max 1 (a k ^ (β / 2)) * ‖U_A.val j' k‖ :=
            Finset.single_le_sum
              (f := fun j' : d => ∑ k : d, ‖U_A.val i k‖ * max 1 (a k ^ (β / 2)) * ‖U_A.val j' k‖)
              (fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (norm_nonneg _)
                (le_max_of_le_left zero_le_one)) (norm_nonneg _))
              (Finset.mem_univ j)
          have h3 : (∑ j' : d, ∑ k : d, ‖U_A.val i k‖ * max 1 (a k ^ (β / 2)) * ‖U_A.val j' k‖) ≤ K_A :=
            Finset.single_le_sum
              (f := fun i' : d => ∑ j' : d, ∑ k : d, ‖U_A.val i' k‖ * max 1 (a k ^ (β / 2)) * ‖U_A.val j' k‖)
              (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                mul_nonneg (mul_nonneg (norm_nonneg _) (le_max_of_le_left zero_le_one)) (norm_nonneg _))
              (Finset.mem_univ i)
          exact h1.trans (h2.trans h3)
        simp only [F, Matrix.trace, Matrix.diag, Matrix.mul_apply]
        have hcard : ∀ i j k l, ‖Wz z i j * (Az z j l * U.val l k * Az z k i)‖ ≤ K_W * K_A * ‖U.val l k‖ * K_A := fun i j k l => by
          simp only [norm_mul]
          have h1 : ‖Wz z i j‖ * ‖Az z j l‖ ≤ K_W * K_A :=
            mul_le_mul (hW_ent i j) (hA_ent j l) (norm_nonneg _) hKW_nn
          have h2 : ‖Wz z i j‖ * ‖Az z j l‖ * ‖U.val l k‖ * ‖Az z k i‖ ≤ K_W * K_A * ‖U.val l k‖ * K_A :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (hA_ent k i) (norm_nonneg _)
              (mul_nonneg (mul_nonneg hKW_nn hKA_nn) (norm_nonneg _))
          linarith
        calc ‖∑ i : d, ∑ j : d, Wz z i j * ∑ k : d, (∑ l : d, Az z j l * U.val l k) * Az z k i‖
          _ ≤ ∑ i : d, ∑ j : d, ∑ k : d, ∑ l : d, ‖Wz z i j * (Az z j l * U.val l k * Az z k i)‖ := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
              rw [Finset.mul_sum]
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
              rw [Finset.sum_mul, Finset.mul_sum]
              exact norm_sum_le _ _
          _ ≤ ∑ i : d, ∑ j : d, ∑ k : d, ∑ l : d, K_W * K_A * ‖U.val l k‖ * K_A :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hcard i j k l
          _ = ((Fintype.card d : ℝ) ^ 2) * (K_W * K_A * K_U * K_A) := by
              have hinner : ∑ k : d, ∑ l : d, K_W * K_A * ‖U.val l k‖ * K_A =
                  K_W * K_A * K_U * K_A := by
                rw [Finset.sum_comm]
                simp only [K_U, Finset.mul_sum, Finset.sum_mul]
              simp only [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              ring
      have hleft : ∀ t : ℝ, ‖F (Complex.I * (t : ℂ))‖ ≤ 1 := fun t => by
        let c : d → ℂ := fun i =>
          if a i = 0 then 0 else Complex.exp (((β : ℂ) * (Complex.I * (t : ℂ)) / 2) * (Real.log (a i) : ℂ))
        have hc : ∀ i, ‖c i‖ ≤ 1 := fun i => by
          by_cases ha0 : a i = 0
          · simp [c, ha0]
          · simp only [c, if_neg ha0, Complex.norm_exp]
            have hre : (((β : ℂ) * (Complex.I * (t : ℂ)) / 2) * (Real.log (a i) : ℂ)).re = 0 := by
              simp [Complex.mul_re, Complex.div_ofNat_re]
            rw [hre, Real.exp_zero]
        have hAz_eq : Az (Complex.I * (t : ℂ)) * U.val * Az (Complex.I * (t : ℂ)) =
            U_A.val * Matrix.diagonal c * (U_A.valᴴ * U.val * U_A.val) *
              Matrix.diagonal c * U_A.valᴴ := by
          simp only [Az, c, Matrix.mul_assoc]
        have hW1 : WHMultiplicativity.schattenNorm 1 (Wz (Complex.I * (t : ℂ))) = 1 := by
          rw [h1eq, schattenNorm_ofReal_unitary_diag_unitary V_W U_W _ zero_le_one]
          simp only [Real.rpow_one, div_one]
          have hterm : ∀ i : d,
              ‖if u i = 0 then (0 : ℂ)
                else Complex.exp ((β : ℂ) * (1 - Complex.I * (t : ℂ) / 2) * (Real.log (u i) : ℂ))‖ =
                u i ^ β := fun i => by
            by_cases hu0 : u i = 0
            · simp [hu0, Real.zero_rpow hβ0.ne']
            · rw [if_neg hu0, Complex.norm_exp]
              have hui : 0 < u i := lt_of_le_of_ne (hu_nn i) (Ne.symm hu0)
              have hre : ((β : ℂ) * (1 - Complex.I * (t : ℂ) / 2) * (Real.log (u i) : ℂ)).re =
                  Real.log (u i) * β := by
                simp [Complex.mul_re, Complex.sub_re, Complex.div_ofNat_re]; ring
              rw [hre, ← Real.rpow_def_of_pos hui]
          simp_rw [hterm]
          exact hu_sum
        change ‖(Wz (Complex.I * (t : ℂ)) * (Az (Complex.I * (t : ℂ)) * U.val * Az (Complex.I * (t : ℂ)))).trace‖ ≤ 1
        rw [hAz_eq]
        exact (norm_trace_mul_diag_unitary_diag_le_one _ U_A U c hc).trans_eq hW1
      have hright : ∀ t : ℝ, ‖F (1 + Complex.I * (t : ℂ))‖ ≤ r ^ (β / 2) := fun t => by
        let z : ℂ := 1 + Complex.I * (t : ℂ)
        have htr_cs : ‖(Wz z * (Az z * U.val * Az z)).trace‖ ≤
            WHMultiplicativity.schattenNorm 2 (Az z * U.val * Az z) *
              WHMultiplicativity.schattenNorm 2 (Wz z)ᴴ := by
          simpa [Matrix.conjTranspose_conjTranspose] using
            norm_trace_conjTranspose_mul_le_two (Az z * U.val * Az z) (Wz z)ᴴ
        have hW2 : WHMultiplicativity.schattenNorm 2 (Wz z)ᴴ = 1 := by
          have hWh : (Wz z)ᴴ = U_W.val * Matrix.diagonal (fun i =>
              star (if u i = 0 then (0 : ℂ)
                else Complex.exp ((β : ℂ) * (1 - z / 2) * (Real.log (u i) : ℂ)))) * V_W.valᴴ := by
            simp only [Wz, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.diagonal_conjTranspose, Matrix.mul_assoc]; rfl
          rw [hWh, h2eq, schattenNorm_ofReal_unitary_diag_unitary U_W V_W _ (by norm_num)]
          have hterm : ∀ i : d,
              ‖star (if u i = 0 then (0 : ℂ)
                else Complex.exp ((β : ℂ) * (1 - z / 2) * (Real.log (u i) : ℂ)))‖ ^ (2 : ℝ) =
                u i ^ β := fun i => by
            rw [norm_star]
            by_cases hu0 : u i = 0
            · simp [hu0, Real.zero_rpow hβ0.ne']
            · rw [if_neg hu0, Complex.norm_exp]
              have hui : 0 < u i := lt_of_le_of_ne (hu_nn i) (Ne.symm hu0)
              have hre : ((β : ℂ) * (1 - z / 2) * (Real.log (u i) : ℂ)).re =
                  Real.log (u i) * (β / 2) := by
                simp only [z, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.one_im,
                  Complex.add_re, Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
                  Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
                  mul_zero, zero_mul, sub_zero, add_zero, zero_add, one_mul]
                ring
              rw [hre, ← Real.rpow_def_of_pos hui, ← Real.rpow_mul hui.le]
              congr 1; ring
          simp_rw [hterm, hu_sum, Real.one_rpow]
        have hA2 : WHMultiplicativity.schattenNorm 2 (Az z * U.val * Az z) ≤ r ^ (β / 2) := by
          let Utilde : Matrix.unitaryGroup d ℂ := star U_A * U * U_A
          have hUt_val : Utilde.val = U_A.valᴴ * U.val * U_A.val := rfl
          let dA : d → ℂ := fun i =>
            if a i = 0 then 0 else Complex.exp (((β : ℂ) * z / 2) * (Real.log (a i) : ℂ))
          have hdA_norm : ∀ i, ‖dA i‖ = a i ^ (β / 2) := fun i => by
            by_cases ha0 : a i = 0
            · simp [dA, ha0, Real.zero_rpow (by linarith : β / 2 ≠ 0)]
            · simp only [dA, if_neg ha0, Complex.norm_exp]
              have hai : 0 < a i := lt_of_le_of_ne (ha_nn i) (Ne.symm ha0)
              have hre : (((β : ℂ) * z / 2) * (Real.log (a i) : ℂ)).re =
                  Real.log (a i) * (β / 2) := by
                simp only [z, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.one_re,
                  Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re,
                  Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
                  add_zero, zero_add, one_mul]
                ring
              rw [hre, ← Real.rpow_def_of_pos hai]
          have hsq : WHMultiplicativity.schattenNorm 2 (Az z * U.val * Az z) ^ 2 ≤ (r ^ (β / 2)) ^ 2 := by
            have hconj : Az z * U.val * Az z =
                U_A.val * (Matrix.diagonal dA * Utilde.val * Matrix.diagonal dA) * U_A.valᴴ := by
              rw [hUt_val]
              simp only [Az, dA, Matrix.mul_assoc]
            have h2eq' : WHMultiplicativity.schattenNorm 2 (Az z * U.val * Az z) ^ 2 =
                WHMultiplicativity.schattenNorm 2 (Matrix.diagonal dA * Utilde.val * Matrix.diagonal dA) ^ 2 := by
              rw [hconj]
              exact schattenNorm_two_conj_unitary U_A _
            rw [h2eq', schattenNorm_two_sq]
            have hent : ∀ i j : d, ‖(Matrix.diagonal dA * Utilde.val * Matrix.diagonal dA) i j‖ ^ 2 =
                a i ^ β * a j ^ β * ‖Utilde.val i j‖ ^ 2 := fun i j => by
              simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, norm_mul, hdA_norm, mul_pow]
              have hpow : ∀ x : ℝ, 0 ≤ x → (x ^ (β / 2)) ^ 2 = x ^ β := fun x hx => by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx]; congr 1; ring
              rw [hpow (a i) (ha_nn i), hpow (a j) (ha_nn j)]
              ring
            simp_rw [hent]
            have ham : ∀ i j : d, a i ^ β * a j ^ β * ‖Utilde.val i j‖ ^ 2 ≤
                (1 / 2 : ℝ) * (a i ^ (2 * β) + a j ^ (2 * β)) * ‖Utilde.val i j‖ ^ 2 := fun i j => by
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              have hsqi : a i ^ (2 * β) = (a i ^ β) ^ 2 := by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (ha_nn i)]; congr 1; ring
              have hsqj : a j ^ (2 * β) = (a j ^ β) ^ 2 := by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (ha_nn j)]; congr 1; ring
              rw [hsqi, hsqj]
              nlinarith [sq_nonneg (a i ^ β - a j ^ β)]
            calc ∑ i : d, ∑ j : d, a i ^ β * a j ^ β * ‖Utilde.val i j‖ ^ 2
              _ ≤ ∑ i : d, ∑ j : d, (1 / 2 : ℝ) * (a i ^ (2 * β) + a j ^ (2 * β)) * ‖Utilde.val i j‖ ^ 2 :=
                  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ham i j
              _ = (1 / 2 : ℝ) * (∑ i : d, a i ^ (2 * β) * (∑ j : d, ‖Utilde.val i j‖ ^ 2)) +
                  (1 / 2 : ℝ) * (∑ j : d, a j ^ (2 * β) * (∑ i : d, ‖Utilde.val i j‖ ^ 2)) := by
                  simp only [mul_add, add_mul, Finset.sum_add_distrib]
                  congr 1
                  · rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [Finset.mul_sum, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun j _ => by ring
                  · rw [Finset.sum_comm, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [Finset.mul_sum, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun i _ => by ring
              _ = ∑ i : d, a i ^ (2 * β) := by
                  simp only [unitary_row_norm_sq Utilde, unitary_col_norm_sq Utilde, mul_one]; ring
              _ = r ^ β := hsum_a
              _ = (r ^ (β / 2)) ^ 2 := by
                  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr_pos.le]; congr 1; ring
          exact le_of_sq_le_sq hsq (Real.rpow_nonneg hr_pos.le _)
        exact htr_cs.trans (by rw [hW2, mul_one]; exact hA2)
      let θ : ℝ := 2 / β
      have hθ0 : 0 ≤ θ := div_nonneg (by norm_num) hβ0.le
      have hθ1 : θ ≤ 1 := by simp only [θ, div_le_one hβ0]; exact hβ2
      have h3l := hadamard_three_lines_unit_strip zero_lt_one (Real.rpow_pos_of_pos hr_pos _)
        hF_diff hF_bdd hleft hright hθ0 hθ1
      have hF_eval : F (θ : ℂ) = (N_AU : ℂ) := by
        have hAz_θ : Az (θ : ℂ) = A := by
          rw [hA_spec]
          apply congrArg (fun M => U_A.val * M * U_A.valᴴ)
          apply congrArg Matrix.diagonal
          funext i
          by_cases ha0 : a i = 0
          · simp [ha0]
          · rw [if_neg ha0]
            have hai : 0 < a i := lt_of_le_of_ne (ha_nn i) (Ne.symm ha0)
            have hexp : ((β : ℂ) * (θ : ℂ) / 2) = (1 : ℂ) := by
              have h1 : β * θ / 2 = 1 := by simp only [θ]; field_simp [hβ0.ne']
              exact_mod_cast h1
            rw [hexp, one_mul, ← Complex.ofReal_exp, Real.exp_log hai]
        have hWz_θ : Wz (θ : ℂ) = V_W.val * Matrix.diagonal (fun i => ((u i ^ (β - 1) : ℝ) : ℂ)) * U_W.valᴴ := by
          apply congrArg (fun M => V_W.val * M * U_W.valᴴ)
          apply congrArg Matrix.diagonal
          funext i
          by_cases hu0 : u i = 0
          · simp [hu0, Real.zero_rpow (by linarith : β - 1 ≠ 0)]
          · rw [if_neg hu0]
            have hui : 0 < u i := lt_of_le_of_ne (hu_nn i) (Ne.symm hu0)
            have hexp : (β : ℂ) * (1 - (θ : ℂ) / 2) = ((β - 1 : ℝ) : ℂ) := by
              have h1 : β * (1 - θ / 2) = β - 1 := by simp only [θ]; field_simp [hβ0.ne']
              exact_mod_cast h1
            rw [hexp, ← Complex.ofReal_mul, mul_comm (β - 1), ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hui]
        simp only [F, hAz_θ, hWz_θ, hAU]
        rw [trace_svd_dual_mul]
        have htr_real : ∑ i : d, ((u i ^ (β - 1) : ℝ) : ℂ) * (s i : ℂ) =
            ((∑ i : d, u i ^ (β - 1) * s i : ℝ) : ℂ) := by
          simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum]
        rw [htr_real]
        congr 1
        have hsum_u : ∑ i : d, u i ^ (β - 1) * s i = N_AU * ∑ i : d, u i ^ β := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsu : s i = N_AU * u i := by simp only [u]; field_simp [hN_pos.ne']
          rw [hsu]
          by_cases hu0 : u i = 0
          · simp [hu0, Real.zero_rpow hβ0.ne']
          · have hui : 0 < u i := lt_of_le_of_ne (hu_nn i) (Ne.symm hu0)
            have hpow : u i ^ (β - 1) * u i = u i ^ β := by
              conv_lhs => rhs; rw [← Real.rpow_one (u i)]
              rw [← Real.rpow_add hui, sub_add_cancel]
            linear_combination N_AU * hpow
        rw [hsum_u, hu_sum, mul_one]
      rw [hF_eval, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN_pos, Real.one_rpow,
        one_mul, ← Real.rpow_mul hr_pos.le] at h3l
      have hexp1 : β / 2 * θ = 1 := by simp only [θ]; field_simp [hβ0.ne']
      rw [hexp1, Real.rpow_one] at h3l
      exact h3l

def tensorIdLin {A C E : Type*} (N : Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ) :
    Matrix (A × E) (A × E) ℂ →ₗ[ℂ] Matrix (C × E) (C × E) ℂ where
  toFun := PrivAmpRenyi.tensorId N
  map_add' X Y := by
    ext ⟨c, e⟩ ⟨c', e'⟩
    let X' : Matrix A A ℂ := fun a a' => X (a, e) (a', e')
    let Y' : Matrix A A ℂ := fun a a' => Y (a, e) (a', e')
    have hadd : (fun a a' => (X + Y) (a, e) (a', e')) = X' + Y' := rfl
    change N (fun a a' => (X + Y) (a, e) (a', e')) c c' = N X' c c' + N Y' c c'
    rw [hadd, map_add]; rfl
  map_smul' r X := by
    ext ⟨c, e⟩ ⟨c', e'⟩
    let X' : Matrix A A ℂ := fun a a' => X (a, e) (a', e')
    have hsm : (fun a a' => (r • X) (a, e) (a', e')) = r • X' := rfl
    change N (fun a a' => (r • X) (a, e) (a', e')) c c' = r * N X' c c'
    rw [hsm, map_smul]; rfl

lemma tensorId_sub {A C E : Type*} (N₁ N₂ : Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ)
    (X : Matrix (A × E) (A × E) ℂ) :
    PrivAmpRenyi.tensorId (N₁ - N₂) X = PrivAmpRenyi.tensorId N₁ X - PrivAmpRenyi.tensorId N₂ X := by
  ext ⟨c, e⟩ ⟨c', e'⟩; rfl

lemma tensorId_conj_right {A C E : Type*} [Fintype A] [DecidableEq A]
    [Fintype C] [DecidableEq C] [Fintype E]
    (N : Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ) (K : Matrix E E ℂ) (X : Matrix (A × E) (A × E) ℂ) :
    PrivAmpRenyi.tensorId N (((1 : Matrix A A ℂ) ⊗ₖ K) * X * ((1 : Matrix A A ℂ) ⊗ₖ K)) =
      ((1 : Matrix C C ℂ) ⊗ₖ K) * PrivAmpRenyi.tensorId N X * ((1 : Matrix C C ℂ) ⊗ₖ K) := by
  ext ⟨c, e⟩ ⟨c', e'⟩
  have hL : (fun a a' => (((1 : Matrix A A ℂ) ⊗ₖ K) * X * ((1 : Matrix A A ℂ) ⊗ₖ K)) (a, e) (a', e')) =
      ∑ e₁ : E, ∑ e₂ : E, (K e e₁ * K e₂ e') • (fun a a' => X (a, e₁) (a', e₂)) := by
    ext a a'
    simp only [Matrix.mul_apply, Matrix.kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : ∀ p1 : A, ∀ p2 : E,
        (∑ q1 : A, ∑ q2 : E, (if a = q1 then (1 : ℂ) else 0) * K e q2 * X (q1, q2) (p1, p2)) =
          ∑ q2 : E, K e q2 * X (a, q2) (p1, p2) := fun p1 p2 => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q2 _ => by simp [ite_mul, eq_comm]
    simp_rw [h1]
    have h2 : ∀ p1 : A,
        (∑ p2 : E, (∑ q2 : E, K e q2 * X (a, q2) (p1, p2)) *
          ((if p1 = a' then (1 : ℂ) else 0) * K p2 e')) =
        if p1 = a' then ∑ q2 : E, ∑ p2 : E, K e q2 * K p2 e' * X (a, q2) (a', p2) else 0 := fun p1 => by
      by_cases hp : p1 = a'
      · subst hp
        simp only [ite_true, one_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q2 _ => Finset.sum_congr rfl fun p2 _ => by ring
      · simp [hp]
    simp_rw [h2]; simp
  have hR : (((1 : Matrix C C ℂ) ⊗ₖ K) * PrivAmpRenyi.tensorId N X * ((1 : Matrix C C ℂ) ⊗ₖ K)) (c, e) (c', e') =
      ∑ e₁ : E, ∑ e₂ : E, K e e₁ * K e₂ e' * PrivAmpRenyi.tensorId N X (c, e₁) (c', e₂) := by
    simp only [Matrix.mul_apply, Matrix.kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type]
    have h1 : ∀ p1 : C, ∀ p2 : E,
        (∑ q1 : C, ∑ q2 : E, (if c = q1 then (1 : ℂ) else 0) * K e q2 *
          PrivAmpRenyi.tensorId N X (q1, q2) (p1, p2)) =
        ∑ q2 : E, K e q2 * PrivAmpRenyi.tensorId N X (c, q2) (p1, p2) := fun p1 p2 => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q2 _ => by simp [ite_mul, eq_comm]
    simp_rw [h1]
    have h2 : ∀ p1 : C,
        (∑ p2 : E, (∑ q2 : E, K e q2 * PrivAmpRenyi.tensorId N X (c, q2) (p1, p2)) *
          ((if p1 = c' then (1 : ℂ) else 0) * K p2 e')) =
        if p1 = c' then ∑ q2 : E, ∑ p2 : E, K e q2 * K p2 e' *
          PrivAmpRenyi.tensorId N X (c, q2) (c', p2) else 0 := fun p1 => by
      by_cases hp : p1 = c'
      · subst hp
        simp only [ite_true, one_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q2 _ => Finset.sum_congr rfl fun p2 _ => by ring
      · simp [hp]
    simp_rw [h2]; simp
  rw [hR]
  let M : E → E → Matrix A A ℂ := fun e₁ e₂ a a' => X (a, e₁) (a', e₂)
  have hL' : (fun a a' => (((1 : Matrix A A ℂ) ⊗ₖ K) * X * ((1 : Matrix A A ℂ) ⊗ₖ K)) (a, e) (a', e')) =
      ∑ e₁ : E, ∑ e₂ : E, (K e e₁ * K e₂ e') • M e₁ e₂ := hL
  change N (fun a a' => (((1 : Matrix A A ℂ) ⊗ₖ K) * X * ((1 : Matrix A A ℂ) ⊗ₖ K)) (a, e) (a', e')) c c' = _
  rw [hL', map_sum]
  simp_rw [map_sum, map_smul]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, PrivAmpRenyi.tensorId, M]

lemma tensorId_isCompletelyPositive {A C E : Type*} [Fintype A] [Fintype C] [Fintype E]
    {N : Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ} (hCP : PrivAmpRenyi.IsCompletelyPositive N) :
    PrivAmpRenyi.IsCompletelyPositive (tensorIdLin (E := E) N) := by
  intro k X hX
  let e : E × Fin k ≃ Fin (Fintype.card (E × Fin k)) := Fintype.equivFin (E × Fin k)
  let fwd : A × Fin (Fintype.card (E × Fin k)) → (A × E) × Fin k :=
    fun p => ((p.1, (e.symm p.2).1), (e.symm p.2).2)
  let bwd : (C × E) × Fin k → C × Fin (Fintype.card (E × Fin k)) :=
    fun p => (p.1.1, e (p.1.2, p.2))
  have hX' : (X.submatrix fwd fwd).PosSemidef := hX.submatrix fwd
  have hY' : (PrivAmpRenyi.tensorId N (X.submatrix fwd fwd)).PosSemidef := hCP _ _ hX'
  have hsub : (PrivAmpRenyi.tensorId N (X.submatrix fwd fwd)).submatrix bwd bwd =
      PrivAmpRenyi.tensorId (tensorIdLin (E := E) N) X := by
    ext ⟨⟨c, r⟩, i⟩ ⟨⟨c', r'⟩, j⟩
    simp only [Matrix.submatrix_apply, PrivAmpRenyi.tensorId, tensorIdLin, LinearMap.coe_mk,
      AddHom.coe_mk, bwd, fwd, Equiv.symm_apply_apply]
  rw [← hsub]
  exact hY'.submatrix bwd

lemma tensorId_isTracePreserving {A C E : Type*} [Fintype A] [Fintype C] [Fintype E]
    {N : Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ} (hTP : PrivAmpRenyi.IsTracePreserving N) :
    PrivAmpRenyi.IsTracePreserving (tensorIdLin (E := E) N) := by
  intro X
  change (∑ ce : C × E, N (fun a a' => X (a, ce.2) (a', ce.2)) ce.1 ce.1) =
    ∑ ae : A × E, X ae ae
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have h1 : ∀ e : E, (∑ c : C, N (fun a a' => X (a, e) (a', e)) c c) =
      ∑ a : A, X (a, e) (a, e) := fun e => hTP (fun a a' => X (a, e) (a', e))
  simp_rw [h1]
  rw [Finset.sum_comm]
  exact (Fintype.sum_prod_type (fun ae : A × E => X ae ae)).symm

lemma partialTraceA_posSemidef {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    {X : Matrix (A × B) (A × B) ℂ} (hX : X.PosSemidef) :
    (PrivAmpRenyi.partialTraceA X).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext b₁ b₂
    simp only [Matrix.conjTranspose_apply, PrivAmpRenyi.partialTraceA, star_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact congrFun₂ hX.isHermitian.eq (a, b₁) (a, b₂)
  · have hsum : star x ⬝ᵥ (PrivAmpRenyi.partialTraceA X).mulVec x =
        ∑ a : A, star (fun p : A × B => if p.1 = a then x p.2 else 0) ⬝ᵥ
          X.mulVec (fun p : A × B => if p.1 = a then x p.2 else 0) := by
      simp only [dotProduct, Matrix.mulVec, PrivAmpRenyi.partialTraceA, Pi.star_apply,
        Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      have h1 : ∀ b₁ : B, (∑ a : A, ∑ b₂ : B, star (x b₁) * (X (a, b₁) (a, b₂) * x b₂)) =
          ∑ a : A, ∑ a₁ : A, ∑ b₂ : B,
            star (if a₁ = a then x b₁ else 0) *
              (∑ a₂ : A, X (a₁, b₁) (a₂, b₂) * (if a₂ = a then x b₂ else 0)) := fun b₁ => by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun b₂ _ => ?_
          simp only [ite_true]
          congr 1
          rw [Finset.sum_eq_single a]
          · simp
          · intro a₂ _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ a) h
        · intro a₁ _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ a) h
      trans ∑ b₁ : B, ∑ a : A, ∑ b₂ : B, star (x b₁) * (X (a, b₁) (a, b₂) * x b₂)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.sum_comm]
      · simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ => ?_
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
    rw [hsum]
    exact Finset.sum_nonneg fun a _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hX).2 _

lemma one_kronecker_posSemidef {C E : Type*} [Fintype C] [DecidableEq C] [Fintype E]
    {B : Matrix E E ℂ} (hB : B.PosSemidef) :
    ((1 : Matrix C C ℂ) ⊗ₖ B).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      hB.isHermitian.eq]
  · have hsum : star x ⬝ᵥ ((1 : Matrix C C ℂ) ⊗ₖ B).mulVec x =
        ∑ c : C, star (fun e : E => x (c, e)) ⬝ᵥ B.mulVec (fun e : E => x (c, e)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.kronecker_apply, Matrix.one_apply,
        Pi.star_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e₁ _ => ?_
      congr 1
      rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ c) h
    rw [hsum]
    exact Finset.sum_nonneg fun c _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 _

lemma hashChannel_isChannel {A C : Type*} [Fintype A] [Fintype C] [DecidableEq C]
    (f : A → C) : PrivAmpRenyi.IsChannel (PrivAmpRenyi.hashChannel f) := by
  classical
  constructor
  · intro k X hX
    let K : A → Matrix (C × Fin k) (A × Fin k) ℂ := fun a =>
      Matrix.of fun ce ae => if ce.1 = f a ∧ ae.1 = a ∧ ce.2 = ae.2 then 1 else 0
    have heq : PrivAmpRenyi.tensorId (PrivAmpRenyi.hashChannel f) X =
        ∑ a : A, K a * X * (K a)ᴴ := by
      ext ⟨c, i⟩ ⟨c', j⟩
      simp only [PrivAmpRenyi.tensorId, PrivAmpRenyi.hashChannel, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply, K, Matrix.of_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hc : f a = c ∧ f a = c'
      · rcases hc with ⟨hc1, hc2⟩
        have hcc' : c = c' := hc1.symm.trans hc2
        subst hcc'
        simp only [hc1, and_self, ite_true, mul_one]
        have hinner : ∀ q : A × Fin k,
            (∑ p : A × Fin k, (if p.1 = a ∧ i = p.2 then (1 : ℂ) else 0) * X p q) =
              X (a, i) q := fun q => by
          rw [Finset.sum_eq_single (a, i)]
          · simp
          · intro p _ hne
            have hnot : ¬ (p.1 = a ∧ i = p.2) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2.symm)
            simp [hnot]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        simp_rw [true_and, hinner]
        rw [Finset.sum_eq_single (a, j)]
        · simp
        · intro q _ hne
          have hnot : ¬ (q.1 = a ∧ j = q.2) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2.symm)
          simp [hnot]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp only [if_neg hc, mul_zero]
        symm
        refine Finset.sum_eq_zero fun q _ => ?_
        by_cases hc1 : c = f a
        · have hc2 : c' ≠ f a := fun h => hc ⟨hc1.symm, h.symm⟩
          simp [hc2]
        · simp [hc1]
    rw [heq]
    exact Matrix.posSemidef_sum Finset.univ fun a _ => hX.mul_mul_conjTranspose_same (K a)
  · intro X
    simp only [PrivAmpRenyi.hashChannel, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul]
    have htr : ∀ c : C, (Matrix.single c c (1 : ℂ)).trace = 1 := fun c => by
      simp [Matrix.trace, Matrix.diag, Matrix.single_apply]
    simp_rw [htr, mul_one]
    rfl

lemma unifChannel_isChannel {A C : Type*} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    [Nonempty C] : PrivAmpRenyi.IsChannel (PrivAmpRenyi.unifChannel A C) := by
  constructor
  · intro k X hX
    have hCpos : (0 : ℝ) < (Fintype.card C : ℝ) := by exact_mod_cast Fintype.card_pos (α := C)
    have heq : PrivAmpRenyi.tensorId (PrivAmpRenyi.unifChannel A C) X =
        ((Fintype.card C : ℝ)⁻¹ : ℝ) • ((1 : Matrix C C ℂ) ⊗ₖ PrivAmpRenyi.partialTraceA X) := by
      ext ⟨c, i⟩ ⟨c', j⟩
      change (Matrix.trace (fun a a' => X (a, i) (a', j)) •
          (((Fintype.card C : ℂ))⁻¹ • (1 : Matrix C C ℂ))) c c' = _
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Matrix.one_apply,
        Matrix.kronecker_apply, PrivAmpRenyi.partialTraceA, Matrix.trace, Matrix.diag,
        Complex.ofReal_inv, Complex.ofReal_natCast]
      ring
    rw [heq]
    exact (one_kronecker_posSemidef (partialTraceA_posSemidef hX)).smul (inv_nonneg.mpr hCpos.le)
  · intro X
    have hCne : (Fintype.card C : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := C)).ne'
    simp only [PrivAmpRenyi.unifChannel, LinearMap.smulRight_apply, Matrix.traceLinearMap_apply,
      Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    field_simp [hCne]

lemma pmf_nonempty {H : Type*} (p : PMF H) : Nonempty H := by
  by_contra h
  haveI : IsEmpty H := not_nonempty_iff.mp h
  have h1 := p.tsum_coe
  simp at h1

lemma genPow_isHermitian {d : Type*} [Fintype d] [DecidableEq d]
    (s : ℝ) {σ : Matrix d d ℂ} (hσ : σ.IsHermitian) :
    (PrivAmpRenyi.genPow s σ).IsHermitian := by
  unfold PrivAmpRenyi.genPow
  rw [cfc_hermitian_eq hσ]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2; congr 1; funext i; simp

lemma genPow_posSemidef {d : Type*} [Fintype d] [DecidableEq d]
    {σ : Matrix d d ℂ} (hσ : σ.PosSemidef) (s : ℝ) :
    (PrivAmpRenyi.genPow s σ).PosSemidef := by
  unfold PrivAmpRenyi.genPow
  rw [cfc_hermitian_eq hσ.isHermitian]
  have hd : (Matrix.diagonal (fun i =>
      ((if hσ.isHermitian.eigenvalues i = 0 then (0 : ℝ)
        else hσ.isHermitian.eigenvalues i ^ s : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    apply Complex.zero_le_real.mpr
    split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (hσ.eigenvalues_nonneg i) s
  exact hd.mul_mul_conjTranspose_same hσ.isHermitian.eigenvectorUnitary.val

lemma genPow_mul_inv_eq_proj {d : Type*} [Fintype d] [DecidableEq d]
    {σ : Matrix d d ℂ} (hσ : σ.PosSemidef) (s : ℝ) :
    PrivAmpRenyi.genPow s σ * PrivAmpRenyi.genPow (-s) σ = PrivAmpRenyi.genPow 0 σ := by
  unfold PrivAmpRenyi.genPow
  rw [cfc_hermitian_eq hσ.isHermitian, cfc_hermitian_eq hσ.isHermitian, cfc_hermitian_eq hσ.isHermitian]
  let U := hσ.isHermitian.eigenvectorUnitary
  let ev := hσ.isHermitian.eigenvalues
  calc U.val * Matrix.diagonal (fun i => ((if ev i = 0 then 0 else ev i ^ s : ℝ) : ℂ)) * U.valᴴ *
        (U.val * Matrix.diagonal (fun i => ((if ev i = 0 then 0 else ev i ^ (-s) : ℝ) : ℂ)) * U.valᴴ)
    _ = U.val * (Matrix.diagonal (fun i => ((if ev i = 0 then 0 else ev i ^ s : ℝ) : ℂ)) *
          ((U.valᴴ * U.val) * Matrix.diagonal (fun i => ((if ev i = 0 then 0 else ev i ^ (-s) : ℝ) : ℂ)))) * U.valᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U.val * Matrix.diagonal (fun i => ((if ev i = 0 then 0 else ev i ^ (0 : ℝ) : ℝ) : ℂ)) * U.valᴴ := by
        rw [unitary_conj_mul U, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
        congr 2; congr 1; funext i
        by_cases h0 : ev i = 0
        · simp [h0]
        · have hpos : 0 < ev i := lt_of_le_of_ne (hσ.eigenvalues_nonneg i) (Ne.symm h0)
          simp only [h0, ite_false, ← Complex.ofReal_mul]
          congr 1
          rw [← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero]

lemma proj_mul_self_of_posSemidef {d : Type*} [Fintype d] [DecidableEq d]
    {σ : Matrix d d ℂ} (hσ : σ.PosSemidef) :
    PrivAmpRenyi.genPow 0 σ * σ = σ := by
  unfold PrivAmpRenyi.genPow
  let U := hσ.isHermitian.eigenvectorUnitary
  let ev := hσ.isHermitian.eigenvalues
  have hspec : σ = U.val * Matrix.diagonal (fun i => (ev i : ℂ)) * U.valᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hσ.isHermitian.spectral_theorem
  rw [cfc_hermitian_eq hσ.isHermitian]
  conv_lhs => rhs; rw [hspec]
  conv_rhs => rw [hspec]
  calc U.val * Matrix.diagonal (fun i => ((if ev i = 0 then 0 else ev i ^ (0 : ℝ) : ℝ) : ℂ)) * U.valᴴ *
        (U.val * Matrix.diagonal (fun i => (ev i : ℂ)) * U.valᴴ)
    _ = U.val * (Matrix.diagonal (fun i => ((if ev i = 0 then 0 else ev i ^ (0 : ℝ) : ℝ) : ℂ)) *
          ((U.valᴴ * U.val) * Matrix.diagonal (fun i => (ev i : ℂ)))) * U.valᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U.val * Matrix.diagonal (fun i => (ev i : ℂ)) * U.valᴴ := by
        rw [unitary_conj_mul U, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
        congr 2; congr 1; funext i
        by_cases h0 : ev i = 0 <;> simp [h0]

lemma supportedOn_proj_mul {A E : Type*} [Fintype A] [DecidableEq A]
    [Fintype E] [DecidableEq E] {ρ : Matrix (A × E) (A × E) ℂ} {σ : Matrix E E ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.PosSemidef)
    (hsupp : PrivAmpRenyi.SupportedOn ρ ((1 : Matrix A A ℂ) ⊗ₖ σ)) :
    ((1 : Matrix A A ℂ) ⊗ₖ PrivAmpRenyi.genPow 0 σ) * ρ = ρ ∧
    ρ * ((1 : Matrix A A ℂ) ⊗ₖ PrivAmpRenyi.genPow 0 σ) = ρ := by
  have hleft : ((1 : Matrix A A ℂ) ⊗ₖ PrivAmpRenyi.genPow 0 σ) * ρ = ρ := by
    apply Matrix.ext_of_mulVec_single
    intro j
    have hmem : ρ.mulVec (Pi.single j 1) ∈ LinearMap.range (((1 : Matrix A A ℂ) ⊗ₖ σ).mulVecLin) :=
      hsupp ⟨Pi.single j 1, rfl⟩
    rcases hmem with ⟨w, hw⟩
    rw [Matrix.mulVecLin_apply] at hw
    change (((1 : Matrix A A ℂ) ⊗ₖ PrivAmpRenyi.genPow 0 σ) * ρ).mulVec (Pi.single j 1) =
      ρ.mulVec (Pi.single j 1)
    rw [← Matrix.mulVec_mulVec, ← hw, Matrix.mulVec_mulVec]
    have hproj : ((1 : Matrix A A ℂ) ⊗ₖ PrivAmpRenyi.genPow 0 σ) * ((1 : Matrix A A ℂ) ⊗ₖ σ) =
        (1 : Matrix A A ℂ) ⊗ₖ σ := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, proj_mul_self_of_posSemidef hσ]
    rw [hproj]
  refine ⟨hleft, ?_⟩
  have hP_herm : ((1 : Matrix A A ℂ) ⊗ₖ PrivAmpRenyi.genPow 0 σ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      (genPow_isHermitian 0 hσ.isHermitian).eq]
  have hconj := congrArg Matrix.conjTranspose hleft
  rw [Matrix.conjTranspose_mul, hρ.eq, hP_herm.eq] at hconj
  exact hconj

lemma recover_from_sandwichedOp {A E : Type*} [Fintype A] [DecidableEq A]
    [Fintype E] [DecidableEq E] {α : ℝ} {ρ : Matrix (A × E) (A × E) ℂ} {σ : Matrix E E ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.PosSemidef)
    (hsupp : PrivAmpRenyi.SupportedOn ρ ((1 : Matrix A A ℂ) ⊗ₖ σ)) :
    ((1 : Matrix A A ℂ) ⊗ₖ PrivAmpRenyi.genPow ((α - 1) / (2 * α)) σ) *
        PrivAmpRenyi.sandwichedOp α σ ρ *
      ((1 : Matrix A A ℂ) ⊗ₖ PrivAmpRenyi.genPow ((α - 1) / (2 * α)) σ) = ρ := by
  unfold PrivAmpRenyi.sandwichedOp
  have hneg : -((α - 1) / (2 * α)) = (1 - α) / (2 * α) := by ring
  have hmul : ((1 : Matrix A A ℂ) ⊗ₖ PrivAmpRenyi.genPow ((α - 1) / (2 * α)) σ) *
      ((1 : Matrix A A ℂ) ⊗ₖ PrivAmpRenyi.genPow ((1 - α) / (2 * α)) σ) =
      (1 : Matrix A A ℂ) ⊗ₖ PrivAmpRenyi.genPow 0 σ := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← hneg, genPow_mul_inv_eq_proj hσ]
  have hmul' : ((1 : Matrix A A ℂ) ⊗ₖ PrivAmpRenyi.genPow ((1 - α) / (2 * α)) σ) *
      ((1 : Matrix A A ℂ) ⊗ₖ PrivAmpRenyi.genPow ((α - 1) / (2 * α)) σ) =
      (1 : Matrix A A ℂ) ⊗ₖ PrivAmpRenyi.genPow 0 σ := by
    have hcomm : PrivAmpRenyi.genPow ((1 - α) / (2 * α)) σ *
        PrivAmpRenyi.genPow ((α - 1) / (2 * α)) σ = PrivAmpRenyi.genPow 0 σ := by
      have hneg' : -((1 - α) / (2 * α)) = (α - 1) / (2 * α) := by ring
      rw [← hneg', genPow_mul_inv_eq_proj hσ]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hcomm]
  have ⟨hL, hR⟩ := supportedOn_proj_mul hρ hσ hsupp
  calc ((1 : Matrix A A ℂ) ⊗ₖ PrivAmpRenyi.genPow ((α - 1) / (2 * α)) σ) *
        (((1 : Matrix A A ℂ) ⊗ₖ PrivAmpRenyi.genPow ((1 - α) / (2 * α)) σ) * ρ *
          ((1 : Matrix A A ℂ) ⊗ₖ PrivAmpRenyi.genPow ((1 - α) / (2 * α)) σ)) *
        ((1 : Matrix A A ℂ) ⊗ₖ PrivAmpRenyi.genPow ((α - 1) / (2 * α)) σ)
    _ = (((1 : Matrix A A ℂ) ⊗ₖ PrivAmpRenyi.genPow ((α - 1) / (2 * α)) σ) *
          ((1 : Matrix A A ℂ) ⊗ₖ PrivAmpRenyi.genPow ((1 - α) / (2 * α)) σ)) * ρ *
        (((1 : Matrix A A ℂ) ⊗ₖ PrivAmpRenyi.genPow ((1 - α) / (2 * α)) σ) *
          ((1 : Matrix A A ℂ) ⊗ₖ PrivAmpRenyi.genPow ((α - 1) / (2 * α)) σ)) := by
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix A A ℂ) ⊗ₖ PrivAmpRenyi.genPow 0 σ) * ρ *
          ((1 : Matrix A A ℂ) ⊗ₖ PrivAmpRenyi.genPow 0 σ) := by rw [hmul, hmul']
    _ = ρ := by rw [hL, hR]

lemma sandwichedOp_posSemidef {A E : Type*} [Fintype A] [DecidableEq A]
    [Fintype E] [DecidableEq E] (α : ℝ) {σ : Matrix E E ℂ} (hσ : σ.IsHermitian)
    {ρ : Matrix (A × E) (A × E) ℂ} (hρ : ρ.PosSemidef) :
    (PrivAmpRenyi.sandwichedOp α σ ρ).PosSemidef := by
  unfold PrivAmpRenyi.sandwichedOp
  have hK : ((1 : Matrix A A ℂ) ⊗ₖ PrivAmpRenyi.genPow ((1 - α) / (2 * α)) σ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      (genPow_isHermitian _ hσ).eq]
  have heq : ((1 : Matrix A A ℂ) ⊗ₖ PrivAmpRenyi.genPow ((1 - α) / (2 * α)) σ) * ρ *
      ((1 : Matrix A A ℂ) ⊗ₖ PrivAmpRenyi.genPow ((1 - α) / (2 * α)) σ) =
      ((1 : Matrix A A ℂ) ⊗ₖ PrivAmpRenyi.genPow ((1 - α) / (2 * α)) σ) * ρ *
      ((1 : Matrix A A ℂ) ⊗ₖ PrivAmpRenyi.genPow ((1 - α) / (2 * α)) σ)ᴴ := by rw [hK.eq]
  rw [heq]
  exact hρ.mul_mul_conjTranspose_same _

lemma schattenNorm_one_kron_genPow {C E : Type*} [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] [Nonempty C]
    {α : ℝ} (hα1 : 1 < α) {σ : Matrix E E ℂ} (hσ : σ.PosSemidef) (hσ_tr : σ.trace = 1) :
    (WHMultiplicativity.schattenNorm (ENNReal.ofReal (2 * α / (α - 1)))
        ((1 : Matrix C C ℂ) ⊗ₖ PrivAmpRenyi.genPow ((α - 1) / (2 * α)) σ)) ^ 2 =
      (Fintype.card C : ℝ) ^ ((α - 1) / α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hαm1 : 0 < α - 1 := sub_pos.mpr hα1
  set r : ℝ := 2 * α / (α - 1)
  have hr0 : 0 < r := div_pos (by linarith) hαm1
  have hinv_r : (α - 1) / (2 * α) = 1 / r := by simp only [r]; field_simp [hα0.ne', hαm1.ne']
  let U_σ := hσ.isHermitian.eigenvectorUnitary
  let ev := hσ.isHermitian.eigenvalues
  have hev_nn : ∀ e, 0 ≤ ev e := fun e => hσ.eigenvalues_nonneg e
  have hK_spec : PrivAmpRenyi.genPow ((α - 1) / (2 * α)) σ =
      U_σ.val * Matrix.diagonal (fun e => ((if ev e = 0 then (0 : ℝ) else ev e ^ ((α - 1) / (2 * α)) : ℝ) : ℂ)) * U_σ.valᴴ :=
    cfc_hermitian_eq hσ.isHermitian _
  obtain ⟨U_big, hU_big⟩ : ∃ U_big : Matrix.unitaryGroup (C × E) ℂ, U_big.val = (1 : Matrix C C ℂ) ⊗ₖ U_σ.val :=
    ⟨⟨(1 : Matrix C C ℂ) ⊗ₖ U_σ.val,
      unitary_mk_of_conj_mul (by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, unitary_conj_mul U_σ, Matrix.one_kronecker_one])⟩, rfl⟩
  let s_big : C × E → ℝ := fun p => if ev p.2 = 0 then 0 else ev p.2 ^ ((α - 1) / (2 * α))
  have hs_nn : ∀ p, 0 ≤ s_big p := fun p => by
    simp only [s_big]; split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (hev_nn p.2) _
  have hsvd : (1 : Matrix C C ℂ) ⊗ₖ PrivAmpRenyi.genPow ((α - 1) / (2 * α)) σ =
      U_big.val * Matrix.diagonal (fun p => (s_big p : ℂ)) * U_big.valᴴ := by
    rw [hK_spec]
    have hdiag : (1 : Matrix C C ℂ) ⊗ₖ
        Matrix.diagonal (fun e => ((if ev e = 0 then (0 : ℝ) else ev e ^ ((α - 1) / (2 * α)) : ℝ) : ℂ)) =
        Matrix.diagonal (fun p : C × E => (s_big p : ℂ)) := by
      ext ⟨c₁, e₁⟩ ⟨c₂, e₂⟩
      simp only [Matrix.kronecker_apply, Matrix.one_apply, Matrix.diagonal_apply, s_big, Prod.mk.injEq]
      by_cases hc : c₁ = c₂ <;> by_cases he : e₁ = e₂ <;> simp [hc, he]
    calc (1 : Matrix C C ℂ) ⊗ₖ (U_σ.val *
          Matrix.diagonal (fun e => ((if ev e = 0 then (0 : ℝ) else ev e ^ ((α - 1) / (2 * α)) : ℝ) : ℂ)) * U_σ.valᴴ)
      _ = ((1 : Matrix C C ℂ) ⊗ₖ U_σ.val) *
          ((1 : Matrix C C ℂ) ⊗ₖ Matrix.diagonal (fun e => ((if ev e = 0 then (0 : ℝ) else ev e ^ ((α - 1) / (2 * α)) : ℝ) : ℂ))) *
          ((1 : Matrix C C ℂ) ⊗ₖ U_σ.valᴴ) := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
      _ = U_big.val * Matrix.diagonal (fun p => (s_big p : ℂ)) * U_big.valᴴ := by
          rw [hdiag, hU_big, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rw [schattenNorm_ofReal_eq_sum_rpow_of_svd hs_nn hsvd hr0.le]
  have hsum : ∑ p : C × E, s_big p ^ r = (Fintype.card C : ℝ) := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ c : C, ∑ e : E, s_big (c, e) ^ r = 1 := fun c => by
      have hterm : ∀ e : E, s_big (c, e) ^ r = ev e := fun e => by
        simp only [s_big]
        by_cases he0 : ev e = 0
        · simp [he0, Real.zero_rpow hr0.ne']
        · rw [if_neg he0, hinv_r, ← Real.rpow_mul (hev_nn e),
            one_div_mul_cancel hr0.ne', Real.rpow_one]
      simp_rw [hterm]
      have hspec : σ = U_σ.val * Matrix.diagonal (fun e => (ev e : ℂ)) * U_σ.valᴴ := by
        simpa [U_σ, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Function.comp_def] using hσ.isHermitian.spectral_theorem
      have htr : ∑ e : E, ev e = σ.trace.re := by
        conv_rhs => rw [hspec]
        rw [Matrix.trace_mul_cycle, unitary_conj_mul U_σ, Matrix.one_mul, Matrix.trace_diagonal]
        simp
      rw [htr, hσ_tr, Complex.one_re]
    simp only [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [hsum, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1
  simp only [r]; field_simp [hα0.ne', hαm1.ne']; ring

lemma dupuis_pointwise_holder {A C E : Type*} [Fintype A] [DecidableEq A]
    [Fintype C] [DecidableEq C] [Nonempty C] [Fintype E] [DecidableEq E]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ)
    {α : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    {ρ Y Ytilde : Matrix (A × E) (A × E) ℂ} {σ : Matrix E E ℂ}
    (hσ_psd : σ.PosSemidef) (hσ_tr : σ.trace = 1)
    (hrec : ((1 : Matrix A A ℂ) ⊗ₖ PrivAmpRenyi.genPow ((α - 1) / (2 * α)) σ) * Y *
        ((1 : Matrix A A ℂ) ⊗ₖ PrivAmpRenyi.genPow ((α - 1) / (2 * α)) σ) = ρ)
    (hY_pos : 0 < WHMultiplicativity.schattenNorm (ENNReal.ofReal α) Y)
    (hYtilde : Ytilde = ((WHMultiplicativity.schattenNorm (ENNReal.ofReal α) Y)⁻¹ : ℂ) • Y) :
    WHMultiplicativity.schattenNorm 1 (PrivAmpRenyi.tensorId Φ ρ) ≤
      (Fintype.card C : ℝ) ^ ((α - 1) / α) * WHMultiplicativity.schattenNorm (ENNReal.ofReal α) Y *
        WHMultiplicativity.schattenNorm (ENNReal.ofReal α) (PrivAmpRenyi.tensorId Φ Ytilde) := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hK_psd : ((1 : Matrix C C ℂ) ⊗ₖ PrivAmpRenyi.genPow ((α - 1) / (2 * α)) σ).PosSemidef :=
    one_kronecker_posSemidef (genPow_posSemidef hσ_psd _)
  have hK_norm : (WHMultiplicativity.schattenNorm (ENNReal.ofReal (2 * α / (α - 1)))
      ((1 : Matrix C C ℂ) ⊗ₖ PrivAmpRenyi.genPow ((α - 1) / (2 * α)) σ)) ^ 2 =
      (Fintype.card C : ℝ) ^ ((α - 1) / α) :=
    schattenNorm_one_kron_genPow hα1 hσ_psd hσ_tr
  have hconj_eq : PrivAmpRenyi.tensorId Φ ρ =
      ((1 : Matrix C C ℂ) ⊗ₖ PrivAmpRenyi.genPow ((α - 1) / (2 * α)) σ) *
        PrivAmpRenyi.tensorId Φ Y *
        ((1 : Matrix C C ℂ) ⊗ₖ PrivAmpRenyi.genPow ((α - 1) / (2 * α)) σ) := by
    rw [← hrec]
    exact tensorId_conj_right Φ (PrivAmpRenyi.genPow ((α - 1) / (2 * α)) σ) Y
  rw [hconj_eq]
  have h1 := schattenNorm_one_conj_psd_le hK_psd (PrivAmpRenyi.tensorId Φ Y) hα1 hα2
  have hscale : PrivAmpRenyi.tensorId Φ Y =
      (WHMultiplicativity.schattenNorm (ENNReal.ofReal α) Y : ℂ) • PrivAmpRenyi.tensorId Φ Ytilde := by
    have hlin : PrivAmpRenyi.tensorId Φ (((WHMultiplicativity.schattenNorm (ENNReal.ofReal α) Y)⁻¹ : ℂ) • Y) =
        ((WHMultiplicativity.schattenNorm (ENNReal.ofReal α) Y)⁻¹ : ℂ) • PrivAmpRenyi.tensorId Φ Y :=
      (tensorIdLin (E := E) Φ).map_smul _ Y
    rw [hYtilde, hlin, smul_smul,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hY_pos.ne'), one_smul]
  have hnorm_scale : WHMultiplicativity.schattenNorm (ENNReal.ofReal α) (PrivAmpRenyi.tensorId Φ Y) =
      WHMultiplicativity.schattenNorm (ENNReal.ofReal α) Y *
        WHMultiplicativity.schattenNorm (ENNReal.ofReal α) (PrivAmpRenyi.tensorId Φ Ytilde) := by
    rw [hscale, schattenNorm_ofReal_smul hα0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY_pos]
  rw [hK_norm, hnorm_scale, ← mul_assoc] at h1
  exact h1

lemma isCQ_smul {A E : Type*} (c : ℂ) {X : Matrix (A × E) (A × E) ℂ}
    (hX : PrivAmpRenyi.IsCQ X) : PrivAmpRenyi.IsCQ (c • X) := by
  intro a a' e e' hne; simp [hX a a' e e' hne]

end SolTheorem8

theorem solution {A C E : Type} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] {H : Type*} (p : PMF H) (α : ℝ) (hα1 : 1 < α) (hα2 : α ≤ 2)
    (lam : ℝ) (hlam : 0 ≤ lam) (ρ : Matrix (A × E) (A × E) ℂ) (σ : Matrix E E ℂ)
    (hρ : PrivAmpRenyi.IsDensity ρ) (hσ : PrivAmpRenyi.IsDensity σ)
    (hsupp : PrivAmpRenyi.SupportedOn ρ ((1 : Matrix A A ℂ) ⊗ₖ σ)) :
    (∀ R : H → (Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ), (∀ h, PrivAmpRenyi.IsChannel (R h)) →
      PrivAmpRenyi.IsRandomizing E p R lam →
      ∑' h, p h * ENNReal.ofReal
          (WHMultiplicativity.schattenNorm 1
            (PrivAmpRenyi.tensorId (R h - PrivAmpRenyi.unifChannel A C) ρ)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (2 / α - 1) *
          (2 : ℝ) ^ ((α - 1) / α *
            (Real.logb 2 (Fintype.card C) - PrivAmpRenyi.sandwichedEntropy α ρ σ)) *
          lam ^ (2 * ((α - 1) / α)))) ∧
    (∀ hash : H → A → C, PrivAmpRenyi.IsRandomizingCQ E p hash lam → PrivAmpRenyi.IsCQ ρ →
      ∑' h, p h * ENNReal.ofReal
          (WHMultiplicativity.schattenNorm 1
            (PrivAmpRenyi.tensorId
              (PrivAmpRenyi.hashChannel (hash h) - PrivAmpRenyi.unifChannel A C) ρ)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (2 / α - 1) *
          (2 : ℝ) ^ ((α - 1) / α *
            (Real.logb 2 (Fintype.card C) - PrivAmpRenyi.sandwichedEntropy α ρ σ)) *
          lam ^ (2 * ((α - 1) / α)))) := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hαm1 : 0 < α - 1 := sub_pos.mpr hα1
  have h1eq : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by norm_num
  let Y := PrivAmpRenyi.sandwichedOp α σ ρ
  have hY_psd : Y.PosSemidef := SolTheorem8.sandwichedOp_posSemidef α hσ.1.isHermitian hρ.1
  have hrec := SolTheorem8.recover_from_sandwichedOp (α := α) hρ.1.isHermitian hσ.1 hsupp
  have hY_ne0 : Y ≠ 0 := by
    intro h0
    rw [show PrivAmpRenyi.sandwichedOp α σ ρ = 0 from h0, Matrix.mul_zero, Matrix.zero_mul] at hrec
    have htr := hρ.2
    rw [← hrec, Matrix.trace_zero] at htr
    norm_num at htr
  have hY_norm_pos : 0 < WHMultiplicativity.schattenNorm (ENNReal.ofReal α) Y :=
    lt_of_le_of_ne (SolTheorem8.schattenNorm_ofReal_nonneg hα0.le Y)
      (Ne.symm ((SolTheorem8.schattenNorm_ofReal_eq_zero_iff hα0 Y).not.mpr hY_ne0))
  have hY_rpow_eq : PrivAmpRenyi.traceRpow α Y =
      WHMultiplicativity.schattenNorm (ENNReal.ofReal α) Y ^ α := by
    unfold PrivAmpRenyi.traceRpow
    have hspec : Y = hY_psd.isHermitian.eigenvectorUnitary.val *
        Matrix.diagonal (fun i => (hY_psd.isHermitian.eigenvalues i : ℂ)) *
        hY_psd.isHermitian.eigenvectorUnitary.valᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hY_psd.isHermitian.spectral_theorem
    have hsn := SolTheorem8.schattenNorm_ofReal_eq_sum_rpow_of_svd (p := α)
      hY_psd.eigenvalues_nonneg hspec hα0.le
    rw [SolTheorem8.cfc_hermitian_eq hY_psd.isHermitian (fun x => x ^ α),
      Matrix.trace_mul_cycle, SolTheorem8.unitary_conj_mul hY_psd.isHermitian.eigenvectorUnitary,
      Matrix.one_mul, Matrix.trace_diagonal, hsn]
    simp only [Complex.re_sum, Complex.ofReal_re]
    rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hY_psd.eigenvalues_nonneg i) α),
      one_div_mul_cancel hα0.ne', Real.rpow_one]
  have hent_eq : (2 : ℝ) ^ (((α - 1) / α) * (-PrivAmpRenyi.sandwichedEntropy α ρ σ)) =
      WHMultiplicativity.schattenNorm (ENNReal.ofReal α) Y := by
    unfold PrivAmpRenyi.sandwichedEntropy
    change (2 : ℝ) ^ (((α - 1) / α) * -((1 / (1 - α)) * Real.logb 2 (PrivAmpRenyi.traceRpow α Y))) =
      WHMultiplicativity.schattenNorm (ENNReal.ofReal α) Y
    rw [hY_rpow_eq, Real.logb_rpow_eq_mul_logb_of_pos hY_norm_pos]
    have hexp : ((α - 1) / α) *
        -((1 / (1 - α)) * (α * Real.logb 2 (WHMultiplicativity.schattenNorm (ENNReal.ofReal α) Y))) =
        Real.logb 2 (WHMultiplicativity.schattenNorm (ENNReal.ofReal α) Y) := by
      have h1mα : 1 - α ≠ 0 := by linarith
      field_simp [hα0.ne', h1mα]; ring
    rw [hexp, Real.rpow_logb (by norm_num) (by norm_num) hY_norm_pos]
  let ρtilde : Matrix (A × E) (A × E) ℂ :=
    ((WHMultiplicativity.schattenNorm (ENNReal.ofReal α) Y)⁻¹ : ℝ) • ρ
  have hρtilde_psd : ρtilde.PosSemidef := hρ.1.smul (inv_nonneg.mpr hY_norm_pos.le)
  have hYtilde_eq : PrivAmpRenyi.sandwichedOp α σ ρtilde =
      ((WHMultiplicativity.schattenNorm (ENNReal.ofReal α) Y)⁻¹ : ℂ) • Y := by
    simp only [PrivAmpRenyi.sandwichedOp, ρtilde, Y, SolTheorem8.real_smul_mat,
      Complex.ofReal_inv, Matrix.mul_smul, Matrix.smul_mul]
  have hYtilde_norm : WHMultiplicativity.schattenNorm (ENNReal.ofReal α)
      (PrivAmpRenyi.sandwichedOp α σ ρtilde) = 1 := by
    rw [hYtilde_eq, SolTheorem8.schattenNorm_ofReal_smul hα0, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hY_norm_pos, inv_mul_cancel₀ hY_norm_pos.ne']
  have hcommon : ∀ [Nonempty C] (R : H → (Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ)),
      (∀ h, PrivAmpRenyi.IsChannel (R h)) →
      (∑' h, p h * ENNReal.ofReal
          (WHMultiplicativity.schattenNorm (ENNReal.ofReal α)
            (PrivAmpRenyi.tensorId (R h - PrivAmpRenyi.unifChannel A C)
              (PrivAmpRenyi.sandwichedOp α σ ρtilde))) ≤
        (2 : ℝ≥0∞) ^ (2 / α - 1) * (ENNReal.ofReal lam) ^ (2 * ((α - 1) / α))) →
      ∑' h, p h * ENNReal.ofReal
          (WHMultiplicativity.schattenNorm 1
            (PrivAmpRenyi.tensorId (R h - PrivAmpRenyi.unifChannel A C) ρ)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (2 / α - 1) *
          (2 : ℝ) ^ ((α - 1) / α *
            (Real.logb 2 (Fintype.card C) - PrivAmpRenyi.sandwichedEntropy α ρ σ)) *
          lam ^ (2 * ((α - 1) / α))) := by
    intro _ R _ hinterp
    have hCpos : (0 : ℝ) < (Fintype.card C : ℝ) := by exact_mod_cast Fintype.card_pos (α := C)
    have hpt : ∀ h, WHMultiplicativity.schattenNorm 1
          (PrivAmpRenyi.tensorId (R h - PrivAmpRenyi.unifChannel A C) ρ) ≤
        (Fintype.card C : ℝ) ^ ((α - 1) / α) *
          WHMultiplicativity.schattenNorm (ENNReal.ofReal α) Y *
          WHMultiplicativity.schattenNorm (ENNReal.ofReal α)
            (PrivAmpRenyi.tensorId (R h - PrivAmpRenyi.unifChannel A C)
              (PrivAmpRenyi.sandwichedOp α σ ρtilde)) := fun h =>
      SolTheorem8.dupuis_pointwise_holder (R h - PrivAmpRenyi.unifChannel A C) hα1 hα2
        hσ.1 hσ.2 hrec hY_norm_pos hYtilde_eq
    have hsum_le : ∑' h, p h * ENNReal.ofReal
          (WHMultiplicativity.schattenNorm 1
            (PrivAmpRenyi.tensorId (R h - PrivAmpRenyi.unifChannel A C) ρ)) ≤
        ENNReal.ofReal ((Fintype.card C : ℝ) ^ ((α - 1) / α) *
            WHMultiplicativity.schattenNorm (ENNReal.ofReal α) Y) *
          ∑' h, p h * ENNReal.ofReal
            (WHMultiplicativity.schattenNorm (ENNReal.ofReal α)
              (PrivAmpRenyi.tensorId (R h - PrivAmpRenyi.unifChannel A C)
                (PrivAmpRenyi.sandwichedOp α σ ρtilde))) := by
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun h => ?_
      calc p h * ENNReal.ofReal
            (WHMultiplicativity.schattenNorm 1
              (PrivAmpRenyi.tensorId (R h - PrivAmpRenyi.unifChannel A C) ρ))
        _ ≤ p h * ENNReal.ofReal ((Fintype.card C : ℝ) ^ ((α - 1) / α) *
              WHMultiplicativity.schattenNorm (ENNReal.ofReal α) Y *
              WHMultiplicativity.schattenNorm (ENNReal.ofReal α)
                (PrivAmpRenyi.tensorId (R h - PrivAmpRenyi.unifChannel A C)
                  (PrivAmpRenyi.sandwichedOp α σ ρtilde))) := by
            gcongr; exact hpt h
        _ = ENNReal.ofReal ((Fintype.card C : ℝ) ^ ((α - 1) / α) *
                WHMultiplicativity.schattenNorm (ENNReal.ofReal α) Y) *
              (p h * ENNReal.ofReal
                (WHMultiplicativity.schattenNorm (ENNReal.ofReal α)
                  (PrivAmpRenyi.tensorId (R h - PrivAmpRenyi.unifChannel A C)
                    (PrivAmpRenyi.sandwichedOp α σ ρtilde)))) := by
            rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hCpos.le _) hY_norm_pos.le)]; ring
    have hrhs_eq : ENNReal.ofReal ((Fintype.card C : ℝ) ^ ((α - 1) / α) *
          WHMultiplicativity.schattenNorm (ENNReal.ofReal α) Y) *
        ((2 : ℝ≥0∞) ^ (2 / α - 1) * (ENNReal.ofReal lam) ^ (2 * ((α - 1) / α))) =
        ENNReal.ofReal ((2 : ℝ) ^ (2 / α - 1) *
          (2 : ℝ) ^ ((α - 1) / α *
            (Real.logb 2 (Fintype.card C) - PrivAmpRenyi.sandwichedEntropy α ρ σ)) *
          lam ^ (2 * ((α - 1) / α))) := by
      have h2_eq : (2 : ℝ≥0∞) ^ (2 / α - 1) = ENNReal.ofReal ((2 : ℝ) ^ (2 / α - 1)) := by
        rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]; simp
      have hlam_eq : (ENNReal.ofReal lam) ^ (2 * ((α - 1) / α)) =
          ENNReal.ofReal (lam ^ (2 * ((α - 1) / α))) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hlam (mul_nonneg (by norm_num) (div_nonneg hαm1.le hα0.le))]
      have hC_eq : (Fintype.card C : ℝ) ^ ((α - 1) / α) *
            WHMultiplicativity.schattenNorm (ENNReal.ofReal α) Y =
          (2 : ℝ) ^ ((α - 1) / α *
            (Real.logb 2 (Fintype.card C) - PrivAmpRenyi.sandwichedEntropy α ρ σ)) := by
        have h1 : (Fintype.card C : ℝ) ^ ((α - 1) / α) =
            (2 : ℝ) ^ (((α - 1) / α) * Real.logb 2 (Fintype.card C)) := by
          rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hCpos]
        rw [h1, ← hent_eq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      rw [h2_eq, hlam_eq, hC_eq,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
      congr 1; ring
    exact hsum_le.trans ((by gcongr : _ ≤ ENNReal.ofReal ((Fintype.card C : ℝ) ^ ((α - 1) / α) *
        WHMultiplicativity.schattenNorm (ENNReal.ofReal α) Y) *
      ((2 : ℝ≥0∞) ^ (2 / α - 1) * (ENNReal.ofReal lam) ^ (2 * ((α - 1) / α)))).trans_eq hrhs_eq)
  have hM1_le2 : ∀ [Nonempty C] (R : H → (Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ)),
      (∀ h, PrivAmpRenyi.IsChannel (R h)) →
      ∀ η : Matrix (A × E) (A × E) ℂ, PrivAmpRenyi.IsNormal η →
        WHMultiplicativity.schattenNorm 1 η = 1 →
        ∑' h, p h * ENNReal.ofReal
          (WHMultiplicativity.schattenNorm 1
            (PrivAmpRenyi.tensorId (R h - PrivAmpRenyi.unifChannel A C) η)) ≤ 2 := by
    intro _ R hR η hη_norm hη1
    have hpt : ∀ h, WHMultiplicativity.schattenNorm 1
        (PrivAmpRenyi.tensorId (R h - PrivAmpRenyi.unifChannel A C) η) ≤ 2 := fun h => by
      rw [SolTheorem8.tensorId_sub, sub_eq_add_neg]
      have hneg : WHMultiplicativity.schattenNorm 1
            (-PrivAmpRenyi.tensorId (PrivAmpRenyi.unifChannel A C) η) =
          WHMultiplicativity.schattenNorm 1
            (PrivAmpRenyi.tensorId (PrivAmpRenyi.unifChannel A C) η) := by
        rw [h1eq]
        simpa using SolTheorem8.schattenNorm_ofReal_smul zero_lt_one (-1 : ℂ)
          (PrivAmpRenyi.tensorId (PrivAmpRenyi.unifChannel A C) η)
      have h1 : WHMultiplicativity.schattenNorm 1 (PrivAmpRenyi.tensorId (R h) η) ≤ 1 := by
        have hcp := SolTheorem8.tensorId_isCompletelyPositive (E := E) (hR h).1
        have htp := SolTheorem8.tensorId_isTracePreserving (E := E) (hR h).2
        have htn : PrivAmpRenyi.IsTraceNonincreasing (SolTheorem8.tensorIdLin (E := E) (R h)) :=
          fun X _ => by rw [htp X]
        exact (PrivAmpRenyi.lemma_10 (SolTheorem8.tensorIdLin (E := E) (R h)) hcp htn η hη_norm).trans_eq hη1
      have h2 : WHMultiplicativity.schattenNorm 1
          (PrivAmpRenyi.tensorId (PrivAmpRenyi.unifChannel A C) η) ≤ 1 := by
        have hu := SolTheorem8.unifChannel_isChannel (A := A) (C := C)
        have hcp := SolTheorem8.tensorId_isCompletelyPositive (E := E) hu.1
        have htp := SolTheorem8.tensorId_isTracePreserving (E := E) hu.2
        have htn : PrivAmpRenyi.IsTraceNonincreasing
            (SolTheorem8.tensorIdLin (E := E) (PrivAmpRenyi.unifChannel A C)) :=
          fun X _ => by rw [htp X]
        exact (PrivAmpRenyi.lemma_10
          (SolTheorem8.tensorIdLin (E := E) (PrivAmpRenyi.unifChannel A C)) hcp htn η hη_norm).trans_eq hη1
      linarith [SolTheorem8.schattenNorm_one_add_le (PrivAmpRenyi.tensorId (R h) η)
        (-PrivAmpRenyi.tensorId (PrivAmpRenyi.unifChannel A C) η)]
    calc ∑' h, p h * ENNReal.ofReal
          (WHMultiplicativity.schattenNorm 1
            (PrivAmpRenyi.tensorId (R h - PrivAmpRenyi.unifChannel A C) η))
      _ ≤ ∑' h, p h * (2 : ℝ≥0∞) := ENNReal.tsum_le_tsum fun h => by
          gcongr; simpa using ENNReal.ofReal_le_ofReal (hpt h)
      _ = (∑' h, p h) * 2 := ENNReal.tsum_mul_right
      _ = 2 := by rw [p.tsum_coe, one_mul]
  constructor
  · intro R hR hrand
    haveI : Nonempty C := by
      obtain ⟨h₀⟩ := SolTheorem8.pmf_nonempty p
      by_contra hC
      haveI : IsEmpty C := not_nonempty_iff.mp hC
      have htr1 : (PrivAmpRenyi.tensorId (R h₀) ρ).trace = 1 :=
        (SolTheorem8.tensorId_isTracePreserving (hR h₀).2 ρ).trans hρ.2
      have htr0 : (PrivAmpRenyi.tensorId (R h₀) ρ).trace = 0 := by simp [Matrix.trace]
      rw [htr0] at htr1; norm_num at htr1
    refine hcommon R hR ?_
    have h7 := (PrivAmpRenyi.lemma_7 p (fun h => R h - PrivAmpRenyi.unifChannel A C) α hα1 hα2
      ρtilde σ hρtilde_psd hσ hYtilde_norm).1
    refine h7.trans ?_
    refine mul_le_mul' (ENNReal.rpow_le_rpow ?_ (by rw [sub_nonneg, one_le_div hα0]; exact hα2))
      (ENNReal.rpow_le_rpow ?_ (mul_nonneg (by norm_num) (div_nonneg hαm1.le hα0.le)))
    · exact iSup_le fun η => hM1_le2 R hR η.1 η.2.1 η.2.2
    · exact iSup_le fun η => (hrand η.1).trans_eq (by rw [η.2.2, mul_one])
  · intro hash hrand hcq
    haveI : Nonempty C := by
      obtain ⟨h₀⟩ := SolTheorem8.pmf_nonempty p
      have hAE : Nonempty (A × E) := by
        by_contra h
        haveI : IsEmpty (A × E) := not_nonempty_iff.mp h
        have htr := hρ.2
        have htr0 : ρ.trace = 0 := by simp [Matrix.trace]
        rw [htr0] at htr; norm_num at htr
      exact ⟨hash h₀ hAE.some.1⟩
    refine hcommon (fun h => PrivAmpRenyi.hashChannel (hash h))
      (fun h => SolTheorem8.hashChannel_isChannel (hash h)) ?_
    have hρtilde_cq : PrivAmpRenyi.IsCQ ρtilde := by
      have : ρtilde = (((WHMultiplicativity.schattenNorm (ENNReal.ofReal α) Y)⁻¹ : ℝ) : ℂ) • ρ :=
        SolTheorem8.real_smul_mat _ ρ
      rw [this]; exact SolTheorem8.isCQ_smul _ hcq
    have h7 := (PrivAmpRenyi.lemma_7 p
      (fun h => PrivAmpRenyi.hashChannel (hash h) - PrivAmpRenyi.unifChannel A C)
      α hα1 hα2 ρtilde σ hρtilde_psd hσ hYtilde_norm).2 hρtilde_cq
    refine h7.trans ?_
    refine mul_le_mul' (ENNReal.rpow_le_rpow ?_ (by rw [sub_nonneg, one_le_div hα0]; exact hα2))
      (ENNReal.rpow_le_rpow ?_ (mul_nonneg (by norm_num) (div_nonneg hαm1.le hα0.le)))
    · exact iSup_le fun η => hM1_le2 (fun h => PrivAmpRenyi.hashChannel (hash h))
        (fun h => SolTheorem8.hashChannel_isChannel (hash h)) η.1 η.2.1 η.2.2.2
    · exact iSup_le fun η => (hrand η.1 η.2.2.1).trans_eq (by rw [η.2.2.2, mul_one])
