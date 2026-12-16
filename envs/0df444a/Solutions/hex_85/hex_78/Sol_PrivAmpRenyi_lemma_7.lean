-- Prove2me | solution 1 for PrivAmpRenyi.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @mischa-thisness
-- created : 2026-12-16T08:25:44.133499+00:00
-- url     : https://prove2.me/submissions/b606c86f-3e9a-41be-a44e-cf738d17799c

import Definitions.hex_58.hex_b8.Def_WHMultiplicativity_schattenNorm
import Definitions.hex_81.hex_3d.Def_PrivAmpRenyi_Basic
import Definitions.hex_a8.hex_55.Def_PrivAmpRenyi_SandwichedRenyi
import Definitions.hex_56.hex_b3.Def_PrivAmpRenyi_Channels

open Matrix
open scoped Kronecker ComplexOrder ENNReal

namespace SolLemma7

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

lemma norm_trace_conjTranspose_mul_le_two {d : Type*} [Fintype d] [DecidableEq d]
    (X Y : Matrix d d ℂ) :
    ‖(Yᴴ * X).trace‖ ≤
      WHMultiplicativity.schattenNorm 2 X * WHMultiplicativity.schattenNorm 2 Y := by
  obtain ⟨U_X, V_X, s, hs, hX⟩ := svd_exists X
  obtain ⟨U_Y, V_Y, t, ht, hY⟩ := svd_exists Y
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
  have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2eq, schattenNorm_ofReal_eq_sum_rpow_of_svd hs hX (by norm_num),
    schattenNorm_ofReal_eq_sum_rpow_of_svd ht hY (by norm_num)]
  set A : ℝ := (∑ j : d, s j ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
  set B : ℝ := (∑ i : d, t i ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
  have hA_nn : 0 ≤ A := Real.rpow_nonneg (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hs j) _) _
  have hB_nn : 0 ≤ B := Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ht i) _) _
  by_cases hA0 : A = 0
  · have hsum0 : ∑ j : d, s j ^ (2 : ℝ) = 0 := by
      by_contra hne
      have hpos : 0 < ∑ j : d, s j ^ (2 : ℝ) :=
        lt_of_le_of_ne (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hs j) _) (Ne.symm hne)
      exact (Real.rpow_pos_of_pos hpos (1 / 2)).ne' hA0
    have hs0 : ∀ j, s j = 0 := fun j => by
      have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        Real.rpow_nonneg (hs k) (2 : ℝ)).mp hsum0 j (Finset.mem_univ j)
      by_contra hne
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hs j) (Ne.symm hne)) 2).ne' hj
    have hz : ∑ i : d, ∑ j : d, t i * s j * w i j = 0 := by simp [hs0]
    rw [hA0, zero_mul]; linarith
  · by_cases hB0 : B = 0
    · have hsum0 : ∑ i : d, t i ^ (2 : ℝ) = 0 := by
        by_contra hne
        have hpos : 0 < ∑ i : d, t i ^ (2 : ℝ) :=
          lt_of_le_of_ne (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ht i) _) (Ne.symm hne)
        exact (Real.rpow_pos_of_pos hpos (1 / 2)).ne' hB0
      have ht0 : ∀ i, t i = 0 := fun i => by
        have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
          Real.rpow_nonneg (ht k) (2 : ℝ)).mp hsum0 i (Finset.mem_univ i)
        by_contra hne
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (ht i) (Ne.symm hne)) 2).ne' hi
      have hz : ∑ i : d, ∑ j : d, t i * s j * w i j = 0 := by simp [ht0]
      rw [hB0, mul_zero]; linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hBpos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
      have hAp : A ^ (2 : ℝ) = ∑ j : d, s j ^ (2 : ℝ) := by
        rw [← Real.rpow_mul (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hs j) _)]; norm_num
      have hBq : B ^ (2 : ℝ) = ∑ i : d, t i ^ (2 : ℝ) := by
        rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ht i) _)]; norm_num
      have hpt : ∀ i j, t i / B * (s j / A) ≤
          (1 / 2 : ℝ) * (s j / A) ^ (2 : ℝ) + (1 / 2 : ℝ) * (t i / B) ^ (2 : ℝ) := fun i j => by
        have h1 : (s j / A) ^ (2 : ℝ) = (s j / A) ^ 2 := by exact_mod_cast Real.rpow_two (s j / A)
        have h2 : (t i / B) ^ (2 : ℝ) = (t i / B) ^ 2 := by exact_mod_cast Real.rpow_two (t i / B)
        rw [h1, h2]
        nlinarith [sq_nonneg (s j / A - t i / B)]
      have hsum_le : ∑ i : d, ∑ j : d, w i j * (t i / B * (s j / A)) ≤ 1 := by
        calc ∑ i : d, ∑ j : d, w i j * (t i / B * (s j / A))
          _ ≤ ∑ i : d, ∑ j : d, w i j * ((1 / 2 : ℝ) * (s j / A) ^ (2 : ℝ) +
                (1 / 2 : ℝ) * (t i / B) ^ (2 : ℝ)) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (hpt i j) (hw_nn i j)
          _ = (1 / 2 : ℝ) * (∑ j : d, (∑ i : d, w i j) * (s j / A) ^ (2 : ℝ)) +
              (1 / 2 : ℝ) * (∑ i : d, (∑ j : d, w i j) * (t i / B) ^ (2 : ℝ)) := by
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
          _ = (1 / 2 : ℝ) * ((∑ j : d, s j ^ (2 : ℝ)) / A ^ (2 : ℝ)) +
              (1 / 2 : ℝ) * ((∑ i : d, t i ^ (2 : ℝ)) / B ^ (2 : ℝ)) := by
              simp only [hw_col, hw_row, one_mul]
              congr 2
              · rw [Finset.sum_div]
                exact Finset.sum_congr rfl fun j _ => Real.div_rpow (hs j) hApos.le 2
              · rw [Finset.sum_div]
                exact Finset.sum_congr rfl fun i _ => Real.div_rpow (ht i) hBpos.le 2
          _ = 1 := by
              rw [← hAp, ← hBq, div_self (Real.rpow_pos_of_pos hApos 2).ne',
                div_self (Real.rpow_pos_of_pos hBpos 2).ne']
              norm_num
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

lemma norm_trace_conjTranspose_mul_le_one_of_svd_le {d : Type*} [Fintype d] [DecidableEq d]
    {X Y : Matrix d d ℂ} {U_Y V_Y : Matrix.unitaryGroup d ℂ} {t : d → ℝ} {M : ℝ}
    (ht : ∀ i, 0 ≤ t i) (hM : ∀ i, t i ≤ M)
    (hY : Y = U_Y.val * Matrix.diagonal (fun i => (t i : ℂ)) * V_Y.valᴴ) :
    ‖(Yᴴ * X).trace‖ ≤ M * WHMultiplicativity.schattenNorm 1 X := by
  obtain ⟨U_X, V_X, s, hs, hX⟩ := svd_exists X
  let W₁ : Matrix.unitaryGroup d ℂ := star U_Y * U_X
  let W₂ : Matrix.unitaryGroup d ℂ := star V_Y * V_X
  let w : d → d → ℝ := fun i j => (‖W₁.val i j‖ ^ 2 + ‖W₂.val i j‖ ^ 2) / 2
  have hw_nn : ∀ i j, 0 ≤ w i j := fun i j => by positivity
  have hw_col : ∀ j, ∑ i : d, w i j = 1 := fun j => by
    simp only [w, ← Finset.sum_div, Finset.sum_add_distrib, unitary_col_norm_sq W₁ j,
      unitary_col_norm_sq W₂ j]
    norm_num
  have hbase : ‖(Yᴴ * X).trace‖ ≤ ∑ i : d, ∑ j : d, t i * s j * w i j :=
    norm_trace_conjTranspose_mul_le_svd hs ht hX hY
  have h1eq : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by norm_num
  rw [h1eq, schattenNorm_ofReal_eq_sum_rpow_of_svd hs hX zero_le_one]
  simp only [Real.rpow_one, div_one]
  calc ‖(Yᴴ * X).trace‖
    _ ≤ ∑ i : d, ∑ j : d, t i * s j * w i j := hbase
    _ ≤ ∑ i : d, ∑ j : d, M * s j * w i j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM i) (hs j)) (hw_nn i j)
    _ = M * ∑ j : d, s j * (∑ i : d, w i j) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = M * ∑ j : d, s j := by simp [hw_col]

lemma trace_svd_dual_mul {d : Type*} [Fintype d] [DecidableEq d]
    (U V : Matrix.unitaryGroup d ℂ) (a b : d → ℂ) :
    (V.val * Matrix.diagonal a * U.valᴴ * (U.val * Matrix.diagonal b * V.valᴴ)).trace =
      ∑ i : d, a i * b i := by
  have h1 : V.val * Matrix.diagonal a * U.valᴴ * (U.val * Matrix.diagonal b * V.valᴴ) =
      V.val * (Matrix.diagonal a * ((U.valᴴ * U.val) * Matrix.diagonal b)) * V.valᴴ := by
    simp only [Matrix.mul_assoc]
  rw [h1, unitary_conj_mul U, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
    Matrix.trace_mul_cycle, unitary_conj_mul V, Matrix.one_mul, Matrix.trace_diagonal]

lemma entry_le_double_sum {ι : Type*} [Fintype ι] (f : ι → ι → ℝ)
    (hf : ∀ i j, 0 ≤ f i j) (i j : ι) : f i j ≤ ∑ i' : ι, ∑ j' : ι, f i' j' :=
  (Finset.single_le_sum (fun j' _ => hf i j') (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => hf i' j') (Finset.mem_univ i))

lemma matrix_eq_sum_single {A : Type*} [Fintype A] [DecidableEq A] (M : Matrix A A ℂ) :
    M = ∑ i : A, ∑ j : A, M i j • Matrix.single i j (1 : ℂ) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro i' _ hne
    exact Finset.sum_eq_zero fun j' _ => by simp [hne]
  · intro h; exact absurd (Finset.mem_univ i) h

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

lemma isCQ_one {A E : Type*} [DecidableEq A] [DecidableEq E] :
    PrivAmpRenyi.IsCQ (1 : Matrix (A × E) (A × E) ℂ) := by
  intro a a' e e' hne
  have hp : (a, e) ≠ (a', e') := fun h => hne (congrArg Prod.fst h)
  simp [Matrix.one_apply, hp]

lemma isCQ_add {A E : Type*} {X Y : Matrix (A × E) (A × E) ℂ}
    (hX : PrivAmpRenyi.IsCQ X) (hY : PrivAmpRenyi.IsCQ Y) : PrivAmpRenyi.IsCQ (X + Y) := by
  intro a a' e e' hne; simp [hX a a' e e' hne, hY a a' e e' hne]

lemma isCQ_sub {A E : Type*} {X Y : Matrix (A × E) (A × E) ℂ}
    (hX : PrivAmpRenyi.IsCQ X) (hY : PrivAmpRenyi.IsCQ Y) : PrivAmpRenyi.IsCQ (X - Y) := by
  intro a a' e e' hne; simp [hX a a' e e' hne, hY a a' e e' hne]

lemma isCQ_smul {A E : Type*} (c : ℂ) {X : Matrix (A × E) (A × E) ℂ}
    (hX : PrivAmpRenyi.IsCQ X) : PrivAmpRenyi.IsCQ (c • X) := by
  intro a a' e e' hne; simp [hX a a' e e' hne]

lemma isCQ_mul {A E : Type*} [Fintype A] [Fintype E]
    {X Y : Matrix (A × E) (A × E) ℂ} (hX : PrivAmpRenyi.IsCQ X) (hY : PrivAmpRenyi.IsCQ Y) :
    PrivAmpRenyi.IsCQ (X * Y) := by
  intro a a' e e' hne
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun a'' _ => Finset.sum_eq_zero fun e'' _ => ?_
  by_cases h1 : a = a''
  · subst h1; rw [hY a a' e'' e' hne, mul_zero]
  · rw [hX a a'' e e'' h1, zero_mul]

lemma isCQ_sum {A E ι : Type*} (s : Finset ι) (f : ι → Matrix (A × E) (A × E) ℂ)
    (hf : ∀ i ∈ s, PrivAmpRenyi.IsCQ (f i)) : PrivAmpRenyi.IsCQ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro a a' e e' _; simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact isCQ_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma isCQ_list_prod {A E : Type*} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]
    (l : List (Matrix (A × E) (A × E) ℂ)) (hl : ∀ M ∈ l, PrivAmpRenyi.IsCQ M) :
    PrivAmpRenyi.IsCQ l.prod := by
  induction l with
  | nil => simpa using isCQ_one
  | cons M tl ih =>
    rw [List.prod_cons]
    exact isCQ_mul (hl M (by simp)) (ih fun N hN => hl N (by simp [hN]))

lemma isCQ_conj_one_kron {A E : Type*} [Fintype A] [DecidableEq A] [Fintype E]
    (K : Matrix E E ℂ) {X : Matrix (A × E) (A × E) ℂ} (hX : PrivAmpRenyi.IsCQ X) :
    PrivAmpRenyi.IsCQ (((1 : Matrix A A ℂ) ⊗ₖ K) * X * ((1 : Matrix A A ℂ) ⊗ₖ K)) := by
  have hK : PrivAmpRenyi.IsCQ ((1 : Matrix A A ℂ) ⊗ₖ K) := by
    intro a a' e e' hne
    simp [Matrix.kronecker_apply, Matrix.one_apply, hne]
  exact isCQ_mul (isCQ_mul hK hX) hK

lemma isCQ_spectral_func {A E : Type*} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]
    {Y : Matrix (A × E) (A × E) ℂ} (hY : Y.IsHermitian) (hcq : PrivAmpRenyi.IsCQ Y)
    (g : ℝ → ℂ) :
    PrivAmpRenyi.IsCQ (hY.eigenvectorUnitary.val *
      Matrix.diagonal (fun i => g (hY.eigenvalues i)) * hY.eigenvectorUnitary.valᴴ) := by
  classical
  let U := hY.eigenvectorUnitary
  let ev := hY.eigenvalues
  let S : Finset ℝ := Finset.univ.image ev
  have hYspec : Y = U.val * Matrix.diagonal (fun i => (ev i : ℂ)) * U.valᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hY.spectral_theorem
  let Q : ℝ → Matrix (A × E) (A × E) ℂ := fun μ =>
    ((S.erase μ).toList.map fun (ν : ℝ) =>
      (((μ : ℂ) - (ν : ℂ))⁻¹) • (Y - (ν : ℂ) • (1 : Matrix (A × E) (A × E) ℂ))).prod
  have hQ_cq : ∀ μ, PrivAmpRenyi.IsCQ (Q μ) := fun μ => by
    apply isCQ_list_prod
    intro M hM
    rcases List.mem_map.mp hM with ⟨ν, _, rfl⟩
    exact isCQ_smul _ (isCQ_sub hcq (isCQ_smul _ isCQ_one))
  have hQ_eq : ∀ μ, Q μ = U.val * Matrix.diagonal (fun i => if ev i = μ then (1 : ℂ) else 0) * U.valᴴ := fun μ => by
    have hfac : ∀ ν : ℝ, (((μ : ℂ) - (ν : ℂ))⁻¹) • (Y - (ν : ℂ) • (1 : Matrix (A × E) (A × E) ℂ)) =
        U.val * Matrix.diagonal (fun i => (((μ : ℂ) - (ν : ℂ))⁻¹) * ((ev i : ℂ) - (ν : ℂ))) * U.valᴴ := fun ν => by
      have h1 : (1 : Matrix (A × E) (A × E) ℂ) = U.val * Matrix.diagonal (fun _ => (1 : ℂ)) * U.valᴴ := by
        simp [Matrix.diagonal_one, unitary_mul_conj U]
      have hsub : Y - (ν : ℂ) • (1 : Matrix (A × E) (A × E) ℂ) =
          U.val * Matrix.diagonal (fun i => (ev i : ℂ) - (ν : ℂ)) * U.valᴴ := by
        rw [hYspec, h1, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
        split_ifs <;> simp
      rw [hsub, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j
      simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> simp
    have hprod_conj : ∀ (L : List ℝ) (f : ℝ → (A × E) → ℂ),
        (L.map fun ν => U.val * Matrix.diagonal (f ν) * U.valᴴ).prod =
          U.val * Matrix.diagonal (fun i => (L.map fun ν => f ν i).prod) * U.valᴴ := fun L f => by
      induction L with
      | nil => simp [Matrix.diagonal_one, unitary_mul_conj U]
      | cons a L ih =>
        rw [List.map_cons, List.prod_cons, ih]
        calc U.val * Matrix.diagonal (f a) * U.valᴴ *
              (U.val * Matrix.diagonal (fun i => (L.map fun ν => f ν i).prod) * U.valᴴ)
          _ = U.val * (Matrix.diagonal (f a) *
                ((U.valᴴ * U.val) * Matrix.diagonal (fun i => (L.map fun ν => f ν i).prod))) * U.valᴴ := by
              simp only [Matrix.mul_assoc]
          _ = U.val * Matrix.diagonal (fun i => f a i * (L.map fun ν => f ν i).prod) * U.valᴴ := by
              rw [unitary_conj_mul U, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
          _ = U.val * Matrix.diagonal (fun i => ((a :: L).map fun ν => f ν i).prod) * U.valᴴ := by
              rfl
    have hmap : ((S.erase μ).toList.map fun (ν : ℝ) =>
        (((μ : ℂ) - (ν : ℂ))⁻¹) • (Y - (ν : ℂ) • (1 : Matrix (A × E) (A × E) ℂ))) =
        (S.erase μ).toList.map fun (ν : ℝ) =>
          U.val * Matrix.diagonal (fun i => (((μ : ℂ) - (ν : ℂ))⁻¹) * ((ev i : ℂ) - (ν : ℂ))) * U.valᴴ :=
      List.map_congr_left fun ν _ => hfac ν
    simp only [Q]
    rw [hmap, hprod_conj]
    congr 2; congr 1; funext i
    by_cases hi : ev i = μ
    · rw [if_pos hi]
      refine List.prod_eq_one fun x hx => ?_
      rcases List.mem_map.mp hx with ⟨ν, hν, rfl⟩
      have hneR : ν ≠ μ := (Finset.mem_erase.mp (Finset.mem_toList.mp hν)).1
      have hneC : (μ : ℂ) - (ν : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hneR.symm)
      rw [hi, inv_mul_cancel₀ hneC]
    · rw [if_neg hi]
      have hmem : ev i ∈ (S.erase μ).toList :=
        Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hi, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
      have h0mem : (0 : ℂ) ∈ ((S.erase μ).toList.map fun (ν : ℝ) => (((μ : ℂ) - (ν : ℂ))⁻¹) * ((ev i : ℂ) - (ν : ℂ))) :=
        List.mem_map.mpr ⟨ev i, hmem, by simp⟩
      exact List.prod_eq_zero h0mem
  have hlin : U.val * Matrix.diagonal (fun i => g (ev i)) * U.valᴴ = ∑ μ ∈ S, g μ • Q μ := by
    have hsm : ∀ μ : ℝ, g μ • Q μ =
        U.val * Matrix.diagonal (fun i => if ev i = μ then g μ else 0) * U.valᴴ := fun μ => by
      rw [hQ_eq μ, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j
      simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> simp
    simp_rw [hsm]
    rw [← Finset.sum_mul, ← Matrix.mul_sum]
    congr 2
    ext i j
    simp only [Matrix.sum_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      rw [Finset.sum_eq_single (ev i)]
      · simp
      · intro μ _ hne; simp [hne.symm]
      · intro hm; exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) hm
    · simp [hij]
  rw [hlin]
  exact isCQ_sum S _ fun μ _ => isCQ_smul _ (hQ_cq μ)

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

lemma genPow_isHermitian {d : Type*} [Fintype d] [DecidableEq d]
    (s : ℝ) {σ : Matrix d d ℂ} (hσ : σ.IsHermitian) :
    (PrivAmpRenyi.genPow s σ).IsHermitian := by
  unfold PrivAmpRenyi.genPow
  rw [cfc_hermitian_eq hσ]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2; congr 1; funext i; simp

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

lemma interpolation_core {A B E : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] {H : Type*} (p : PMF H)
    (N : H → (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)) (α : ℝ) (hα1 : 1 < α) (hα2 : α ≤ 2)
    (Y : Matrix (A × E) (A × E) ℂ) (hY : Y.PosSemidef)
    (hnorm : WHMultiplicativity.schattenNorm (ENNReal.ofReal α) Y = 1)
    (U_Y : Matrix.unitaryGroup (A × E) ℂ) (ev : (A × E) → ℝ) (hev_nn : ∀ i, 0 ≤ ev i)
    (hY_spec : Y = U_Y.val * Matrix.diagonal (fun i => (ev i : ℂ)) * U_Y.valᴴ)
    (P : Matrix (A × E) (A × E) ℂ → Prop)
    (hPY : ∀ g : ℝ → ℂ, P (U_Y.val * Matrix.diagonal (fun i => g (ev i)) * U_Y.valᴴ)) :
    ∑' h, p h * ENNReal.ofReal
        (WHMultiplicativity.schattenNorm (ENNReal.ofReal α) (PrivAmpRenyi.tensorId (N h) Y)) ≤
      (⨆ η : {η : Matrix (A × E) (A × E) ℂ //
            PrivAmpRenyi.IsNormal η ∧ P η ∧ WHMultiplicativity.schattenNorm 1 η = 1},
          ∑' h, p h * ENNReal.ofReal
            (WHMultiplicativity.schattenNorm 1 (PrivAmpRenyi.tensorId (N h) η.1))) ^ (2 / α - 1) *
        (⨆ η : {η : Matrix (A × E) (A × E) ℂ //
            PrivAmpRenyi.IsNormal η ∧ P η ∧ WHMultiplicativity.schattenNorm 2 η = 1},
          ∑' h, p h * ENNReal.ofReal
            (WHMultiplicativity.schattenNorm 2 (PrivAmpRenyi.tensorId (N h) η.1))) ^ (2 * ((α - 1) / α)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have h1eq : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by norm_num
  have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  set M₁ := ⨆ η : {η : Matrix (A × E) (A × E) ℂ //
      PrivAmpRenyi.IsNormal η ∧ P η ∧ WHMultiplicativity.schattenNorm 1 η = 1},
    ∑' h, p h * ENNReal.ofReal (WHMultiplicativity.schattenNorm 1 (PrivAmpRenyi.tensorId (N h) η.1))
  set M₂ := ⨆ η : {η : Matrix (A × E) (A × E) ℂ //
      PrivAmpRenyi.IsNormal η ∧ P η ∧ WHMultiplicativity.schattenNorm 2 η = 1},
    ∑' h, p h * ENNReal.ofReal (WHMultiplicativity.schattenNorm 2 (PrivAmpRenyi.tensorId (N h) η.1))
  have hH : Y.IsHermitian := hY.isHermitian
  have hY_norm_sum : ∑ i : A × E, ev i ^ α = 1 := by
    have hs := schattenNorm_ofReal_eq_sum_rpow_of_svd (p := α) hev_nn hY_spec hα0.le
    rw [hnorm] at hs
    have h1 := congrArg (fun x : ℝ => x ^ α) hs
    simp only [Real.one_rpow] at h1
    rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hev_nn i) α),
      one_div_mul_cancel hα0.ne', Real.rpow_one] at h1
    exact h1.symm
  have hY_ne0 : Y ≠ 0 := by
    intro h0; rw [h0, schattenNorm_ofReal_zero hα0] at hnorm; norm_num at hnorm
  have hY_normal : PrivAmpRenyi.IsNormal Y := by
    unfold PrivAmpRenyi.IsNormal; rw [hH.eq]
  have hY_P : P Y := by
    rw [hY_spec]; exact hPY (fun x => (x : ℂ))
  rcases eq_or_lt_of_le hα2 with rfl | hα2_lt
  · have he1 : (2 : ℝ) / 2 - 1 = 0 := by norm_num
    have he2 : 2 * (((2 : ℝ) - 1) / 2) = 1 := by norm_num
    rw [he1, he2, ENNReal.rpow_zero, one_mul, ENNReal.rpow_one]
    have hnorm2 : WHMultiplicativity.schattenNorm 2 Y = 1 := by rwa [h2eq]
    have hrew : ∑' h, p h * ENNReal.ofReal
          (WHMultiplicativity.schattenNorm (ENNReal.ofReal 2) (PrivAmpRenyi.tensorId (N h) Y)) =
        ∑' h, p h * ENNReal.ofReal
          (WHMultiplicativity.schattenNorm 2 (PrivAmpRenyi.tensorId (N h) Y)) := by
      rw [← h2eq]
    rw [hrew]
    exact le_iSup (fun η : {η : Matrix (A × E) (A × E) ℂ //
      PrivAmpRenyi.IsNormal η ∧ P η ∧ WHMultiplicativity.schattenNorm 2 η = 1} =>
      ∑' h, p h * ENNReal.ofReal
        (WHMultiplicativity.schattenNorm 2 (PrivAmpRenyi.tensorId (N h) η.1)))
      ⟨Y, hY_normal, hY_P, hnorm2⟩
  · have hθ1_pos : 0 < 2 / α - 1 := by rw [sub_pos, one_lt_div hα0]; exact hα2_lt
    have hθ2_pos : 0 < 2 * ((α - 1) / α) := mul_pos (by norm_num) (div_pos (sub_pos.mpr hα1) hα0)
    by_cases hM1_0 : M₁ = 0
    · have hY1_pos : 0 < WHMultiplicativity.schattenNorm 1 Y := by
        rw [h1eq]
        exact lt_of_le_of_ne (schattenNorm_ofReal_nonneg zero_le_one Y)
          (Ne.symm ((schattenNorm_ofReal_eq_zero_iff zero_lt_one Y).not.mpr hY_ne0))
      let η₁ : Matrix (A × E) (A × E) ℂ := ((WHMultiplicativity.schattenNorm 1 Y)⁻¹ : ℂ) • Y
      have hη₁_norm : WHMultiplicativity.schattenNorm 1 η₁ = 1 := by
        rw [h1eq, schattenNorm_ofReal_smul zero_lt_one, ← h1eq, norm_inv, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hY1_pos, inv_mul_cancel₀ hY1_pos.ne']
      have hη₁_normal : PrivAmpRenyi.IsNormal η₁ := by
        unfold PrivAmpRenyi.IsNormal
        have hYn : Y * Yᴴ = Yᴴ * Y := hY_normal
        simp only [η₁, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hYn]
        rw [smul_comm]
      have hη₁_P : P η₁ := by
        have heq : η₁ = U_Y.val *
            Matrix.diagonal (fun i => ((WHMultiplicativity.schattenNorm 1 Y)⁻¹ : ℂ) * (ev i : ℂ)) *
            U_Y.valᴴ := by
          simp only [η₁, hY_spec]
          rw [← Matrix.smul_mul, ← Matrix.mul_smul]
          congr 2; ext i j; simp [Matrix.smul_apply, Matrix.diagonal_apply]
        rw [heq]; exact hPY (fun x => ((WHMultiplicativity.schattenNorm 1 Y)⁻¹ : ℂ) * (x : ℂ))
      have hle0 : ∑' h, p h * ENNReal.ofReal
          (WHMultiplicativity.schattenNorm 1 (PrivAmpRenyi.tensorId (N h) η₁)) = 0 :=
        le_antisymm ((le_iSup (fun η : {η // PrivAmpRenyi.IsNormal η ∧ P η ∧
            WHMultiplicativity.schattenNorm 1 η = 1} =>
          ∑' h, p h * ENNReal.ofReal
            (WHMultiplicativity.schattenNorm 1 (PrivAmpRenyi.tensorId (N h) η.1)))
          ⟨η₁, hη₁_normal, hη₁_P, hη₁_norm⟩).trans_eq hM1_0) bot_le
      have hterm0 : ∀ h, p h * ENNReal.ofReal
          (WHMultiplicativity.schattenNorm (ENNReal.ofReal α) (PrivAmpRenyi.tensorId (N h) Y)) = 0 := fun h => by
        by_cases hp0 : p h = 0
        · simp [hp0]
        · have hterm1 : p h * ENNReal.ofReal
              (WHMultiplicativity.schattenNorm 1 (PrivAmpRenyi.tensorId (N h) η₁)) = 0 :=
            le_antisymm ((ENNReal.le_tsum h).trans_eq hle0) bot_le
          have hof0 : ENNReal.ofReal
              (WHMultiplicativity.schattenNorm 1 (PrivAmpRenyi.tensorId (N h) η₁)) = 0 :=
            (mul_eq_zero.mp hterm1).resolve_left hp0
          have hsn0 : WHMultiplicativity.schattenNorm 1 (PrivAmpRenyi.tensorId (N h) η₁) = 0 := by
            rw [h1eq]
            exact le_antisymm (by rwa [← h1eq, ← ENNReal.ofReal_eq_zero])
              (schattenNorm_ofReal_nonneg zero_le_one _)
          have hNη0 : PrivAmpRenyi.tensorId (N h) η₁ = 0 := by
            rw [h1eq] at hsn0
            exact (schattenNorm_ofReal_eq_zero_iff zero_lt_one _).mp hsn0
          have hNY0 : PrivAmpRenyi.tensorId (N h) Y = 0 := by
            have hlin : PrivAmpRenyi.tensorId (N h) η₁ =
                ((WHMultiplicativity.schattenNorm 1 Y)⁻¹ : ℂ) • PrivAmpRenyi.tensorId (N h) Y :=
              (tensorIdLin (N h)).map_smul _ Y
            rw [hlin] at hNη0
            exact (smul_eq_zero.mp hNη0).resolve_left
              (inv_ne_zero (Complex.ofReal_ne_zero.mpr hY1_pos.ne'))
          rw [hNY0, schattenNorm_ofReal_zero hα0, ENNReal.ofReal_zero, mul_zero]
      rw [tsum_congr hterm0, tsum_zero]; exact bot_le
    · by_cases hM2_0 : M₂ = 0
      · have hY2_pos : 0 < WHMultiplicativity.schattenNorm 2 Y := by
          rw [h2eq]
          exact lt_of_le_of_ne (schattenNorm_ofReal_nonneg (by norm_num) Y)
            (Ne.symm ((schattenNorm_ofReal_eq_zero_iff (by norm_num) Y).not.mpr hY_ne0))
        let η₂ : Matrix (A × E) (A × E) ℂ := ((WHMultiplicativity.schattenNorm 2 Y)⁻¹ : ℂ) • Y
        have hη₂_norm : WHMultiplicativity.schattenNorm 2 η₂ = 1 := by
          rw [h2eq, schattenNorm_ofReal_smul (by norm_num), ← h2eq, norm_inv, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hY2_pos, inv_mul_cancel₀ hY2_pos.ne']
        have hη₂_normal : PrivAmpRenyi.IsNormal η₂ := by
          unfold PrivAmpRenyi.IsNormal
          have hYn : Y * Yᴴ = Yᴴ * Y := hY_normal
          simp only [η₂, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hYn]
          rw [smul_comm]
        have hη₂_P : P η₂ := by
          have heq : η₂ = U_Y.val *
              Matrix.diagonal (fun i => ((WHMultiplicativity.schattenNorm 2 Y)⁻¹ : ℂ) * (ev i : ℂ)) *
              U_Y.valᴴ := by
            simp only [η₂, hY_spec]
            rw [← Matrix.smul_mul, ← Matrix.mul_smul]
            congr 2; ext i j; simp [Matrix.smul_apply, Matrix.diagonal_apply]
          rw [heq]; exact hPY (fun x => ((WHMultiplicativity.schattenNorm 2 Y)⁻¹ : ℂ) * (x : ℂ))
        have hle0 : ∑' h, p h * ENNReal.ofReal
            (WHMultiplicativity.schattenNorm 2 (PrivAmpRenyi.tensorId (N h) η₂)) = 0 :=
          le_antisymm ((le_iSup (fun η : {η // PrivAmpRenyi.IsNormal η ∧ P η ∧
              WHMultiplicativity.schattenNorm 2 η = 1} =>
            ∑' h, p h * ENNReal.ofReal
              (WHMultiplicativity.schattenNorm 2 (PrivAmpRenyi.tensorId (N h) η.1)))
            ⟨η₂, hη₂_normal, hη₂_P, hη₂_norm⟩).trans_eq hM2_0) bot_le
        have hterm0 : ∀ h, p h * ENNReal.ofReal
            (WHMultiplicativity.schattenNorm (ENNReal.ofReal α) (PrivAmpRenyi.tensorId (N h) Y)) = 0 := fun h => by
          by_cases hp0 : p h = 0
          · simp [hp0]
          · have hterm2 : p h * ENNReal.ofReal
                (WHMultiplicativity.schattenNorm 2 (PrivAmpRenyi.tensorId (N h) η₂)) = 0 :=
              le_antisymm ((ENNReal.le_tsum h).trans_eq hle0) bot_le
            have hof0 : ENNReal.ofReal
                (WHMultiplicativity.schattenNorm 2 (PrivAmpRenyi.tensorId (N h) η₂)) = 0 :=
              (mul_eq_zero.mp hterm2).resolve_left hp0
            have hsn0 : WHMultiplicativity.schattenNorm 2 (PrivAmpRenyi.tensorId (N h) η₂) = 0 := by
              rw [h2eq]
              exact le_antisymm (by rwa [← h2eq, ← ENNReal.ofReal_eq_zero])
                (schattenNorm_ofReal_nonneg (by norm_num) _)
            have hNη0 : PrivAmpRenyi.tensorId (N h) η₂ = 0 := by
              rw [h2eq] at hsn0
              exact (schattenNorm_ofReal_eq_zero_iff (by norm_num) _).mp hsn0
            have hNY0 : PrivAmpRenyi.tensorId (N h) Y = 0 := by
              have hlin : PrivAmpRenyi.tensorId (N h) η₂ =
                  ((WHMultiplicativity.schattenNorm 2 Y)⁻¹ : ℂ) • PrivAmpRenyi.tensorId (N h) Y :=
                (tensorIdLin (N h)).map_smul _ Y
              rw [hlin] at hNη0
              exact (smul_eq_zero.mp hNη0).resolve_left
                (inv_ne_zero (Complex.ofReal_ne_zero.mpr hY2_pos.ne'))
            rw [hNY0, schattenNorm_ofReal_zero hα0, ENNReal.ofReal_zero, mul_zero]
        rw [tsum_congr hterm0, tsum_zero]; exact bot_le
      · by_cases hM1_top : M₁ = ⊤
        · rw [hM1_top, ENNReal.top_rpow_of_pos hθ1_pos]
          have h2ne : M₂ ^ (2 * ((α - 1) / α)) ≠ 0 := by
            intro h0
            exact hM2_0 ((ENNReal.rpow_eq_zero_iff.mp h0).resolve_right
              (fun ⟨_, hlt⟩ => by linarith)).1
          rw [ENNReal.top_mul h2ne]; exact le_top
        · by_cases hM2_top : M₂ = ⊤
          · rw [hM2_top, ENNReal.top_rpow_of_pos hθ2_pos]
            have h1ne : M₁ ^ (2 / α - 1) ≠ 0 := by
              intro h0
              exact hM1_0 ((ENNReal.rpow_eq_zero_iff.mp h0).resolve_right
                (fun ⟨_, hlt⟩ => by linarith)).1
            rw [ENNReal.mul_top h1ne]; exact le_top
          · set m₁ : ℝ := M₁.toReal
            set m₂ : ℝ := M₂.toReal
            have hm₁ : 0 < m₁ := ENNReal.toReal_pos hM1_0 hM1_top
            have hm₂ : 0 < m₂ := ENNReal.toReal_pos hM2_0 hM2_top
            rw [ENNReal.tsum_eq_iSup_sum]
            refine iSup_le fun S => ?_
            let Xz : ℂ → Matrix (A × E) (A × E) ℂ := fun z =>
              U_Y.val * Matrix.diagonal (fun i =>
                if ev i = 0 then 0
                else Complex.exp ((α : ℂ) * (1 - z / 2) * (Real.log (ev i) : ℂ))) * U_Y.valᴴ
            have hXz_normal : ∀ z, PrivAmpRenyi.IsNormal (Xz z) := fun z => by
              unfold PrivAmpRenyi.IsNormal
              let dz : A × E → ℂ := fun i =>
                if ev i = 0 then 0
                else Complex.exp ((α : ℂ) * (1 - z / 2) * (Real.log (ev i) : ℂ))
              have hXz_eq : Xz z = U_Y.val * Matrix.diagonal dz * U_Y.valᴴ := rfl
              have hXz_adj : (Xz z)ᴴ = U_Y.val * Matrix.diagonal (star dz) * U_Y.valᴴ := by
                rw [hXz_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
                  Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
              rw [hXz_eq, hXz_adj]
              calc U_Y.val * Matrix.diagonal dz * U_Y.valᴴ * (U_Y.val * Matrix.diagonal (star dz) * U_Y.valᴴ)
                _ = U_Y.val * (Matrix.diagonal dz * ((U_Y.valᴴ * U_Y.val) * Matrix.diagonal (star dz))) * U_Y.valᴴ := by
                    simp only [Matrix.mul_assoc]
                _ = U_Y.val * (Matrix.diagonal dz * Matrix.diagonal (star dz)) * U_Y.valᴴ := by
                    rw [unitary_conj_mul U_Y, Matrix.one_mul]
                _ = U_Y.val * (Matrix.diagonal (star dz) * Matrix.diagonal dz) * U_Y.valᴴ := by
                    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
                    congr 2; congr 1; funext i; exact mul_comm _ _
                _ = U_Y.val * (Matrix.diagonal (star dz) * ((U_Y.valᴴ * U_Y.val) * Matrix.diagonal dz)) * U_Y.valᴴ := by
                    rw [unitary_conj_mul U_Y, Matrix.one_mul]
                _ = U_Y.val * Matrix.diagonal (star dz) * U_Y.valᴴ * (U_Y.val * Matrix.diagonal dz * U_Y.valᴴ) := by
                    simp only [Matrix.mul_assoc]
            have hXz_P : ∀ z, P (Xz z) := fun z =>
              hPY (fun x => if x = 0 then 0
                else Complex.exp ((α : ℂ) * (1 - z / 2) * (Real.log x : ℂ)))
            let R : H → Matrix (B × E) (B × E) ℂ := fun h => PrivAmpRenyi.tensorId (N h) Y
            choose U_h V_h s_h hs_h_nn hR_svd using fun h => svd_exists (R h)
            let u_h : H → (B × E) → ℝ := fun h i =>
              if R h = 0 then 0 else s_h h i / WHMultiplicativity.schattenNorm (ENNReal.ofReal α) (R h)
            let Zh : H → ℂ → Matrix (B × E) (B × E) ℂ := fun h z =>
              (V_h h).val * Matrix.diagonal (fun i =>
                if u_h h i = 0 then 0
                else Complex.exp (((α : ℂ) * z / 2) * (Real.log (u_h h i) : ℂ))) * (U_h h).valᴴ
            let F : ℂ → ℂ := fun z =>
              ∑ h ∈ S, ((p h).toReal : ℂ) * (Zh h z * PrivAmpRenyi.tensorId (N h) (Xz z)).trace
            have hXz_apply : ∀ z i j, Xz z i j = ∑ k : A × E, U_Y.val i k *
                (if ev k = 0 then 0
                  else Complex.exp ((α : ℂ) * (1 - z / 2) * (Real.log (ev k) : ℂ))) *
                star (U_Y.val j k) := fun z i j => by
              simp only [Xz]
              rw [Matrix.mul_apply]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
            have hZh_apply : ∀ h z i j, Zh h z i j = ∑ k : B × E, (V_h h).val i k *
                (if u_h h k = 0 then 0
                  else Complex.exp (((α : ℂ) * z / 2) * (Real.log (u_h h k) : ℂ))) *
                star ((U_h h).val j k) := fun h z i j => by
              simp only [Zh]
              rw [Matrix.mul_apply]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
            have hXz_diff : ∀ i j, Differentiable ℂ (fun z => Xz z i j) := fun i j => by
              simp_rw [hXz_apply]
              refine Differentiable.fun_sum fun k _ => ?_
              by_cases he0 : ev k = 0
              · simp only [if_pos he0, mul_zero, zero_mul]; exact differentiable_const 0
              · simp only [if_neg he0]
                have h1 : Differentiable ℂ (fun z : ℂ =>
                    Complex.exp ((α : ℂ) * (1 - z / 2) * (Real.log (ev k) : ℂ))) :=
                  ((((differentiable_const (1 : ℂ)).sub (differentiable_id.div_const 2)).const_mul _).mul_const _).cexp
                exact (h1.const_mul _).mul_const _
            have hZh_diff : ∀ h i j, Differentiable ℂ (fun z => Zh h z i j) := fun h i j => by
              simp_rw [hZh_apply]
              refine Differentiable.fun_sum fun k _ => ?_
              by_cases hu0 : u_h h k = 0
              · simp only [if_pos hu0, mul_zero, zero_mul]; exact differentiable_const 0
              · simp only [if_neg hu0]
                have h1 : Differentiable ℂ (fun z : ℂ =>
                    Complex.exp (((α : ℂ) * z / 2) * (Real.log (u_h h k) : ℂ))) :=
                  (((differentiable_id.const_mul _).div_const 2).mul_const _).cexp
                exact (h1.const_mul _).mul_const _
            have hNX_diff : ∀ h i j, Differentiable ℂ (fun z => PrivAmpRenyi.tensorId (N h) (Xz z) i j) := fun h i j => by
              have hlin : ∀ z, PrivAmpRenyi.tensorId (N h) (Xz z) i j =
                  ∑ a₁ : A, ∑ a₂ : A, Xz z (a₁, i.2) (a₂, j.2) *
                    (N h) (Matrix.single a₁ a₂ (1 : ℂ)) i.1 j.1 := fun z => by
                change (N h) (fun a₁ a₂ => Xz z (a₁, i.2) (a₂, j.2)) i.1 j.1 = _
                conv_lhs => rw [matrix_eq_sum_single (fun a₁ a₂ => Xz z (a₁, i.2) (a₂, j.2))]
                simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
              simp_rw [hlin]
              exact Differentiable.fun_sum fun a₁ _ => Differentiable.fun_sum fun a₂ _ =>
                (hXz_diff _ _).mul (differentiable_const _)
            have hF_diff : Differentiable ℂ F := by
              refine Differentiable.fun_sum fun h _ => (differentiable_const _).mul ?_
              simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
              exact Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ =>
                (hZh_diff h i j).mul (hNX_diff h j i)
            have hF_bdd : ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖F z‖ ≤ C := by
              have hX_bdd : ∃ C_X : ℝ, 0 ≤ C_X ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ∀ i j, ‖Xz z i j‖ ≤ C_X := by
                let K_X : ℝ := ∑ i : A × E, ∑ j : A × E, ∑ k : A × E,
                  ‖U_Y.val i k‖ * max (ev k ^ α) (ev k ^ (α / 2)) * ‖U_Y.val j k‖
                have hKX_term_nn : ∀ i j k : A × E,
                    0 ≤ ‖U_Y.val i k‖ * max (ev k ^ α) (ev k ^ (α / 2)) * ‖U_Y.val j k‖ := fun i j k =>
                  mul_nonneg (mul_nonneg (norm_nonneg _)
                    (le_max_of_le_left (Real.rpow_nonneg (hev_nn k) _))) (norm_nonneg _)
                have hKX_nn : 0 ≤ K_X :=
                  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
                    Finset.sum_nonneg fun k _ => hKX_term_nn i j k
                refine ⟨K_X, hKX_nn, fun z hz0 hz1 i j => ?_⟩
                have h1 : ‖Xz z i j‖ ≤ ∑ k : A × E, ‖U_Y.val i k‖ * max (ev k ^ α) (ev k ^ (α / 2)) * ‖U_Y.val j k‖ := by
                  rw [hXz_apply]
                  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
                  rw [norm_mul, norm_mul, norm_star]
                  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (norm_nonneg _)
                  by_cases he0 : ev k = 0
                  · rw [if_pos he0, norm_zero]; exact le_max_of_le_left (Real.rpow_nonneg (hev_nn k) _)
                  · rw [if_neg he0, Complex.norm_exp]
                    have hek : 0 < ev k := lt_of_le_of_ne (hev_nn k) (Ne.symm he0)
                    have hre : ((α : ℂ) * (1 - z / 2) * (Real.log (ev k) : ℂ)).re =
                        Real.log (ev k) * (α * (1 - z.re / 2)) := by
                      simp [Complex.mul_re, Complex.sub_re, Complex.div_ofNat_re]; ring
                    rw [hre, ← Real.rpow_def_of_pos hek]
                    rcases le_total 1 (ev k) with hge | hle
                    · exact le_trans (Real.rpow_le_rpow_of_exponent_le hge (by nlinarith)) (le_max_left _ _)
                    · exact le_trans (Real.rpow_le_rpow_of_exponent_ge hek hle (by nlinarith)) (le_max_right _ _)
                exact h1.trans (entry_le_double_sum
                  (fun i' j' => ∑ k : A × E, ‖U_Y.val i' k‖ * max (ev k ^ α) (ev k ^ (α / 2)) * ‖U_Y.val j' k‖)
                  (fun i' j' => Finset.sum_nonneg fun k _ => hKX_term_nn i' j' k) i j)
              obtain ⟨C_X, hC_X_nn, hC_X⟩ := hX_bdd
              have hterm_bdd : ∀ h : H, ∃ C_h : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 →
                  ‖((p h).toReal : ℂ) * (Zh h z * PrivAmpRenyi.tensorId (N h) (Xz z)).trace‖ ≤ C_h := fun h => by
                let fZ : (B × E) → (B × E) → ℝ := fun i j =>
                  ∑ k : B × E, ‖(V_h h).val i k‖ * max 1 (u_h h k ^ (α / 2)) * ‖(U_h h).val j k‖
                let fN : (B × E) → (B × E) → ℝ := fun i j =>
                  ∑ a₁ : A, ∑ a₂ : A, C_X * ‖(N h) (Matrix.single a₁ a₂ (1 : ℂ)) i.1 j.1‖
                let K_Z : ℝ := ∑ i : B × E, ∑ j : B × E, fZ i j
                let K_N : ℝ := ∑ i : B × E, ∑ j : B × E, fN i j
                have hfZ_nn : ∀ i j, 0 ≤ fZ i j := fun i j =>
                  Finset.sum_nonneg fun k _ =>
                    mul_nonneg (mul_nonneg (norm_nonneg _) (le_max_of_le_left zero_le_one)) (norm_nonneg _)
                have hfN_nn : ∀ i j, 0 ≤ fN i j := fun i j =>
                  Finset.sum_nonneg fun a₁ _ => Finset.sum_nonneg fun a₂ _ =>
                    mul_nonneg hC_X_nn (norm_nonneg _)
                have hKZ_nn : 0 ≤ K_Z :=
                  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hfZ_nn i j
                refine ⟨(p h).toReal * ((Fintype.card (B × E) : ℝ) ^ 2 * K_Z * K_N), fun z hz0 hz1 => ?_⟩
                have hZ_ent : ∀ i j, ‖Zh h z i j‖ ≤ K_Z := fun i j => by
                  have h1 : ‖Zh h z i j‖ ≤ fZ i j := by
                    rw [hZh_apply]
                    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
                    rw [norm_mul, norm_mul, norm_star]
                    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (norm_nonneg _)
                    by_cases hu0 : u_h h k = 0
                    · rw [if_pos hu0, norm_zero]; exact le_max_of_le_left zero_le_one
                    · rw [if_neg hu0, Complex.norm_exp]
                      have huk_nn : 0 ≤ u_h h k := by
                        simp only [u_h]; split_ifs
                        · exact le_rfl
                        · exact div_nonneg (hs_h_nn h k) (schattenNorm_ofReal_nonneg hα0.le _)
                      have huk : 0 < u_h h k := lt_of_le_of_ne huk_nn (Ne.symm hu0)
                      have hre : (((α : ℂ) * z / 2) * (Real.log (u_h h k) : ℂ)).re =
                          Real.log (u_h h k) * (α * z.re / 2) := by
                        simp [Complex.mul_re, Complex.div_ofNat_re]; ring
                      rw [hre, ← Real.rpow_def_of_pos huk]
                      rcases le_total 1 (u_h h k) with hge | hle
                      · exact le_trans (Real.rpow_le_rpow_of_exponent_le hge (by nlinarith)) (le_max_right _ _)
                      · exact le_trans (Real.rpow_le_rpow_of_exponent_ge huk hle (by nlinarith : (0 : ℝ) ≤ α * z.re / 2))
                          (by rw [Real.rpow_zero]; exact le_max_left _ _)
                  exact h1.trans (entry_le_double_sum fZ hfZ_nn i j)
                have hN_ent : ∀ i j, ‖PrivAmpRenyi.tensorId (N h) (Xz z) i j‖ ≤ K_N := fun i j => by
                  have hlin : PrivAmpRenyi.tensorId (N h) (Xz z) i j =
                      ∑ a₁ : A, ∑ a₂ : A, Xz z (a₁, i.2) (a₂, j.2) *
                        (N h) (Matrix.single a₁ a₂ (1 : ℂ)) i.1 j.1 := by
                    change (N h) (fun a₁ a₂ => Xz z (a₁, i.2) (a₂, j.2)) i.1 j.1 = _
                    conv_lhs => rw [matrix_eq_sum_single (fun a₁ a₂ => Xz z (a₁, i.2) (a₂, j.2))]
                    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
                  rw [hlin]
                  have h1 : ‖∑ a₁ : A, ∑ a₂ : A, Xz z (a₁, i.2) (a₂, j.2) *
                        (N h) (Matrix.single a₁ a₂ (1 : ℂ)) i.1 j.1‖ ≤ fN i j := by
                    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a₁ _ =>
                      (norm_sum_le _ _).trans (Finset.sum_le_sum fun a₂ _ => ?_))
                    rw [norm_mul]
                    exact mul_le_mul_of_nonneg_right (hC_X z hz0 hz1 _ _) (norm_nonneg _)
                  exact h1.trans (entry_le_double_sum fN hfN_nn i j)
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
                refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
                calc ‖∑ i : B × E, ∑ j : B × E, Zh h z i j * PrivAmpRenyi.tensorId (N h) (Xz z) j i‖
                  _ ≤ ∑ i : B × E, ∑ j : B × E, ‖Zh h z i j‖ * ‖PrivAmpRenyi.tensorId (N h) (Xz z) j i‖ :=
                      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
                        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by rw [norm_mul]))
                  _ ≤ ∑ i : B × E, ∑ j : B × E, K_Z * K_N :=
                      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                        mul_le_mul (hZ_ent i j) (hN_ent j i) (norm_nonneg _) hKZ_nn
                  _ = (Fintype.card (B × E) : ℝ) ^ 2 * K_Z * K_N := by
                      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
              choose C_h hC_h using hterm_bdd
              refine ⟨∑ h ∈ S, C_h h, fun z hz0 hz1 => ?_⟩
              exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => hC_h h z hz0 hz1)
            obtain ⟨C_F, hF_unif⟩ := hF_bdd
            have hleft : ∀ t : ℝ, ‖F (Complex.I * (t : ℂ))‖ ≤ m₁ := fun t => by
              let z := Complex.I * (t : ℂ)
              have hX1 : WHMultiplicativity.schattenNorm 1 (Xz z) = 1 := by
                rw [h1eq, schattenNorm_ofReal_unitary_diag_unitary U_Y U_Y _ zero_le_one]
                simp only [Real.rpow_one, div_one]
                have hterm : ∀ i : A × E,
                    ‖if ev i = 0 then (0 : ℂ)
                      else Complex.exp ((α : ℂ) * (1 - z / 2) * (Real.log (ev i) : ℂ))‖ =
                      ev i ^ α := fun i => by
                  by_cases he0 : ev i = 0
                  · simp [he0, Real.zero_rpow hα0.ne']
                  · rw [if_neg he0, Complex.norm_exp]
                    have hei : 0 < ev i := lt_of_le_of_ne (hev_nn i) (Ne.symm he0)
                    have hre : ((α : ℂ) * (1 - z / 2) * (Real.log (ev i) : ℂ)).re =
                        Real.log (ev i) * α := by
                      simp [z, Complex.mul_re, Complex.sub_re, Complex.div_ofNat_re]; ring
                    rw [hre, ← Real.rpow_def_of_pos hei]
                simp_rw [hterm]
                exact hY_norm_sum
              have hstep : ‖F z‖ ≤ ∑ h ∈ S, (p h).toReal *
                  WHMultiplicativity.schattenNorm 1 (PrivAmpRenyi.tensorId (N h) (Xz z)) := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
                refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                let dZ : (B × E) → ℂ := fun i =>
                  star (if u_h h i = 0 then (0 : ℂ)
                    else Complex.exp (((α : ℂ) * z / 2) * (Real.log (u_h h i) : ℂ)))
                let αZ : (B × E) → ℂ := fun i => if dZ i = 0 then 1 else dZ i / (‖dZ i‖ : ℂ)
                have hαZ : ∀ i, star (αZ i) * αZ i = 1 := fun i => by
                  by_cases hi : dZ i = 0
                  · simp [αZ, hi]
                  · have hn : ‖αZ i‖ = 1 := by simp [αZ, hi, div_self (norm_ne_zero_iff.mpr hi)]
                    rw [Complex.star_def, Complex.conj_mul', hn]; simp
                let Dα : Matrix.unitaryGroup (B × E) ℂ := ⟨Matrix.diagonal αZ, unitary_diag_norm αZ hαZ⟩
                have hZsvd : (Zh h z)ᴴ = (U_h h * Dα).val *
                    Matrix.diagonal (fun i => (‖dZ i‖ : ℂ)) * (V_h h).valᴴ := by
                  have hZh : (Zh h z)ᴴ = (U_h h).val * Matrix.diagonal dZ * (V_h h).valᴴ := by
                    simp only [Zh, dZ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]; rfl
                  rw [hZh]
                  change (U_h h).val * Matrix.diagonal dZ * (V_h h).valᴴ =
                    (U_h h).val * Matrix.diagonal αZ * Matrix.diagonal (fun i => (‖dZ i‖ : ℂ)) * (V_h h).valᴴ
                  rw [Matrix.mul_assoc (U_h h).val (Matrix.diagonal αZ), Matrix.diagonal_mul_diagonal]
                  congr 2; congr 1; funext i
                  by_cases hi : dZ i = 0
                  · simp [αZ, hi]
                  · simp only [αZ, if_neg hi]
                    exact (div_mul_cancel₀ (dZ i) (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hi))).symm
                have hdZ_le : ∀ i, ‖dZ i‖ ≤ 1 := fun i => by
                  simp only [dZ, norm_star]
                  by_cases hu0 : u_h h i = 0
                  · simp [hu0]
                  · rw [if_neg hu0, Complex.norm_exp]
                    have hre : (((α : ℂ) * z / 2) * (Real.log (u_h h i) : ℂ)).re = 0 := by
                      simp [z, Complex.mul_re, Complex.div_ofNat_re]
                    rw [hre, Real.exp_zero]
                simpa [Matrix.conjTranspose_conjTranspose] using
                  norm_trace_conjTranspose_mul_le_one_of_svd_le
                    (X := PrivAmpRenyi.tensorId (N h) (Xz z)) (Y := (Zh h z)ᴴ)
                    (t := fun i => ‖dZ i‖) (M := 1) (fun i => norm_nonneg _) hdZ_le hZsvd
              have hS_le : ENNReal.ofReal (∑ h ∈ S, (p h).toReal *
                  WHMultiplicativity.schattenNorm 1 (PrivAmpRenyi.tensorId (N h) (Xz z))) ≤ M₁ := by
                rw [ENNReal.ofReal_sum_of_nonneg fun h _ =>
                  mul_nonneg ENNReal.toReal_nonneg (by rw [h1eq]; exact schattenNorm_ofReal_nonneg zero_le_one _)]
                have hconv : ∑ h ∈ S, ENNReal.ofReal ((p h).toReal *
                      WHMultiplicativity.schattenNorm 1 (PrivAmpRenyi.tensorId (N h) (Xz z))) =
                    ∑ h ∈ S, p h * ENNReal.ofReal
                      (WHMultiplicativity.schattenNorm 1 (PrivAmpRenyi.tensorId (N h) (Xz z))) :=
                  Finset.sum_congr rfl fun h _ => by
                    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top h)]
                rw [hconv]
                exact (ENNReal.sum_le_tsum S).trans
                  (le_iSup (fun η : {η // PrivAmpRenyi.IsNormal η ∧ P η ∧
                      WHMultiplicativity.schattenNorm 1 η = 1} =>
                    ∑' h, p h * ENNReal.ofReal
                      (WHMultiplicativity.schattenNorm 1 (PrivAmpRenyi.tensorId (N h) η.1)))
                    ⟨Xz z, hXz_normal z, hXz_P z, hX1⟩)
              have hreal := ENNReal.toReal_mono hM1_top hS_le
              rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun h _ =>
                mul_nonneg ENNReal.toReal_nonneg (by rw [h1eq]; exact schattenNorm_ofReal_nonneg zero_le_one _))] at hreal
              exact hstep.trans hreal
            have hright : ∀ t : ℝ, ‖F (1 + Complex.I * (t : ℂ))‖ ≤ m₂ := fun t => by
              let z := 1 + Complex.I * (t : ℂ)
              have hX2 : WHMultiplicativity.schattenNorm 2 (Xz z) = 1 := by
                rw [h2eq, schattenNorm_ofReal_unitary_diag_unitary U_Y U_Y _ (by norm_num)]
                have hterm : ∀ i : A × E,
                    ‖if ev i = 0 then (0 : ℂ)
                      else Complex.exp ((α : ℂ) * (1 - z / 2) * (Real.log (ev i) : ℂ))‖ ^ (2 : ℝ) =
                      ev i ^ α := fun i => by
                  by_cases he0 : ev i = 0
                  · simp [he0, Real.zero_rpow hα0.ne']
                  · rw [if_neg he0, Complex.norm_exp]
                    have hei : 0 < ev i := lt_of_le_of_ne (hev_nn i) (Ne.symm he0)
                    have hre : ((α : ℂ) * (1 - z / 2) * (Real.log (ev i) : ℂ)).re =
                        Real.log (ev i) * (α / 2) := by
                      simp only [z, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.one_im,
                        Complex.add_re, Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
                        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
                        mul_zero, zero_mul, sub_zero, add_zero, zero_add, one_mul]
                      ring
                    rw [hre, ← Real.rpow_def_of_pos hei, ← Real.rpow_mul hei.le]
                    congr 1; ring
                simp_rw [hterm, hY_norm_sum, Real.one_rpow]
              have hstep : ‖F z‖ ≤ ∑ h ∈ S, (p h).toReal *
                  WHMultiplicativity.schattenNorm 2 (PrivAmpRenyi.tensorId (N h) (Xz z)) := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
                refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                have hcs : ‖(Zh h z * PrivAmpRenyi.tensorId (N h) (Xz z)).trace‖ ≤
                    WHMultiplicativity.schattenNorm 2 (PrivAmpRenyi.tensorId (N h) (Xz z)) *
                      WHMultiplicativity.schattenNorm 2 (Zh h z)ᴴ := by
                  simpa [Matrix.conjTranspose_conjTranspose] using
                    norm_trace_conjTranspose_mul_le_two (PrivAmpRenyi.tensorId (N h) (Xz z)) (Zh h z)ᴴ
                have hZ2_le : WHMultiplicativity.schattenNorm 2 (Zh h z)ᴴ ≤ 1 := by
                  by_cases hR0 : R h = 0
                  · have hZ0 : Zh h z = 0 := by
                      have hd0 : Matrix.diagonal (fun i =>
                          if u_h h i = 0 then (0 : ℂ)
                          else Complex.exp (((α : ℂ) * z / 2) * (Real.log (u_h h i) : ℂ))) = 0 := by
                        ext i j; simp [Matrix.diagonal_apply, u_h, hR0]
                      simp only [Zh, hd0, Matrix.mul_zero, Matrix.zero_mul]
                    rw [hZ0, Matrix.conjTranspose_zero, h2eq, schattenNorm_ofReal_zero (by norm_num)]
                    exact zero_le_one
                  · have hZh : (Zh h z)ᴴ = (U_h h).val * Matrix.diagonal (fun i =>
                        star (if u_h h i = 0 then (0 : ℂ)
                          else Complex.exp (((α : ℂ) * z / 2) * (Real.log (u_h h i) : ℂ)))) * (V_h h).valᴴ := by
                      simp only [Zh, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                        Matrix.diagonal_conjTranspose, Matrix.mul_assoc]; rfl
                    rw [hZh, h2eq, schattenNorm_ofReal_unitary_diag_unitary (U_h h) (V_h h) _ (by norm_num)]
                    have hRpos : 0 < WHMultiplicativity.schattenNorm (ENNReal.ofReal α) (R h) :=
                      lt_of_le_of_ne (schattenNorm_ofReal_nonneg hα0.le _)
                        (Ne.symm ((schattenNorm_ofReal_eq_zero_iff hα0 _).not.mpr hR0))
                    have hterm : ∀ i : B × E,
                        ‖star (if u_h h i = 0 then (0 : ℂ)
                          else Complex.exp (((α : ℂ) * z / 2) * (Real.log (u_h h i) : ℂ)))‖ ^ (2 : ℝ) =
                          u_h h i ^ α := fun i => by
                      rw [norm_star]
                      by_cases hu0 : u_h h i = 0
                      · simp [hu0, Real.zero_rpow hα0.ne']
                      · rw [if_neg hu0, Complex.norm_exp]
                        have hui : 0 < u_h h i := by
                          have hnn : 0 ≤ u_h h i := by
                            simp only [u_h, if_neg hR0]; exact div_nonneg (hs_h_nn h i) hRpos.le
                          exact lt_of_le_of_ne hnn (Ne.symm hu0)
                        have hre : (((α : ℂ) * z / 2) * (Real.log (u_h h i) : ℂ)).re =
                            Real.log (u_h h i) * (α / 2) := by
                          simp only [z, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.one_re,
                            Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
                            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
                            mul_zero, zero_mul, sub_zero, add_zero, zero_add, one_mul]
                          ring
                        rw [hre, ← Real.rpow_def_of_pos hui, ← Real.rpow_mul hui.le]
                        congr 1; ring
                    have hu_sum1 : ∑ i : B × E, u_h h i ^ α = 1 := by
                      have hRN : WHMultiplicativity.schattenNorm (ENNReal.ofReal α) (R h) ^ α =
                          ∑ i : B × E, s_h h i ^ α := by
                        rw [schattenNorm_ofReal_eq_sum_rpow_of_svd (hs_h_nn h) (hR_svd h) hα0.le,
                          ← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hs_h_nn h i) α),
                          one_div_mul_cancel hα0.ne', Real.rpow_one]
                      simp only [u_h, if_neg hR0]
                      have hdiv : ∑ i : B × E,
                            (s_h h i / WHMultiplicativity.schattenNorm (ENNReal.ofReal α) (R h)) ^ α =
                          (∑ i : B × E, s_h h i ^ α) /
                            WHMultiplicativity.schattenNorm (ENNReal.ofReal α) (R h) ^ α := by
                        rw [Finset.sum_div]
                        exact Finset.sum_congr rfl fun i _ => Real.div_rpow (hs_h_nn h i) hRpos.le α
                      rw [hdiv, ← hRN, div_self (Real.rpow_pos_of_pos hRpos α).ne']
                    simp_rw [hterm, hu_sum1, Real.one_rpow, le_refl]
                exact hcs.trans (mul_le_of_le_one_right
                  (by rw [h2eq]; exact schattenNorm_ofReal_nonneg (by norm_num) _) hZ2_le)
              have hS_le : ENNReal.ofReal (∑ h ∈ S, (p h).toReal *
                  WHMultiplicativity.schattenNorm 2 (PrivAmpRenyi.tensorId (N h) (Xz z))) ≤ M₂ := by
                rw [ENNReal.ofReal_sum_of_nonneg fun h _ =>
                  mul_nonneg ENNReal.toReal_nonneg (by rw [h2eq]; exact schattenNorm_ofReal_nonneg (by norm_num) _)]
                have hconv : ∑ h ∈ S, ENNReal.ofReal ((p h).toReal *
                      WHMultiplicativity.schattenNorm 2 (PrivAmpRenyi.tensorId (N h) (Xz z))) =
                    ∑ h ∈ S, p h * ENNReal.ofReal
                      (WHMultiplicativity.schattenNorm 2 (PrivAmpRenyi.tensorId (N h) (Xz z))) :=
                  Finset.sum_congr rfl fun h _ => by
                    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top h)]
                rw [hconv]
                exact (ENNReal.sum_le_tsum S).trans
                  (le_iSup (fun η : {η // PrivAmpRenyi.IsNormal η ∧ P η ∧
                      WHMultiplicativity.schattenNorm 2 η = 1} =>
                    ∑' h, p h * ENNReal.ofReal
                      (WHMultiplicativity.schattenNorm 2 (PrivAmpRenyi.tensorId (N h) η.1)))
                    ⟨Xz z, hXz_normal z, hXz_P z, hX2⟩)
              have hreal := ENNReal.toReal_mono hM2_top hS_le
              rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun h _ =>
                mul_nonneg ENNReal.toReal_nonneg (by rw [h2eq]; exact schattenNorm_ofReal_nonneg (by norm_num) _))] at hreal
              exact hstep.trans hreal
            let θ : ℝ := 2 * ((α - 1) / α)
            have hθ0 : 0 ≤ θ := hθ2_pos.le
            have hθ1 : θ ≤ 1 := by
              have h1 : 1 - θ = 2 / α - 1 := by simp only [θ]; field_simp [hα0.ne']; ring
              linarith
            have h1mθ : 1 - θ = 2 / α - 1 := by simp only [θ]; field_simp [hα0.ne']; ring
            have h3l := hadamard_three_lines_unit_strip hm₁ hm₂ hF_diff hF_unif hleft hright hθ0 hθ1
            have hXz_θ : Xz (θ : ℂ) = Y := by
              rw [hY_spec]
              apply congrArg (fun M => U_Y.val * M * U_Y.valᴴ)
              apply congrArg Matrix.diagonal
              funext i
              by_cases he0 : ev i = 0
              · simp [he0]
              · rw [if_neg he0]
                have hei : 0 < ev i := lt_of_le_of_ne (hev_nn i) (Ne.symm he0)
                have hexp : (α : ℂ) * (1 - (θ : ℂ) / 2) = 1 := by
                  have h1 : α * (1 - θ / 2) = 1 := by simp only [θ]; field_simp [hα0.ne']; ring
                  exact_mod_cast h1
                rw [hexp, one_mul, ← Complex.ofReal_exp, Real.exp_log hei]
            have hF_eval : F (θ : ℂ) = ((∑ h ∈ S, (p h).toReal *
                WHMultiplicativity.schattenNorm (ENNReal.ofReal α) (R h) : ℝ) : ℂ) := by
              simp only [F, hXz_θ, Complex.ofReal_sum, Complex.ofReal_mul]
              refine Finset.sum_congr rfl fun h _ => ?_
              congr 1
              change (Zh h (θ : ℂ) * R h).trace =
                (WHMultiplicativity.schattenNorm (ENNReal.ofReal α) (R h) : ℂ)
              by_cases hR0 : R h = 0
              · simp [hR0, schattenNorm_ofReal_zero hα0]
              · have hRpos : 0 < WHMultiplicativity.schattenNorm (ENNReal.ofReal α) (R h) :=
                  lt_of_le_of_ne (schattenNorm_ofReal_nonneg hα0.le _)
                    (Ne.symm ((schattenNorm_ofReal_eq_zero_iff hα0 _).not.mpr hR0))
                have hZh_θ : Zh h (θ : ℂ) = (V_h h).val *
                    Matrix.diagonal (fun i => ((u_h h i ^ (α - 1) : ℝ) : ℂ)) * (U_h h).valᴴ := by
                  apply congrArg (fun M => (V_h h).val * M * (U_h h).valᴴ)
                  apply congrArg Matrix.diagonal
                  funext i
                  by_cases hu0 : u_h h i = 0
                  · simp [hu0, Real.zero_rpow (sub_pos.mpr hα1).ne']
                  · rw [if_neg hu0]
                    have hui : 0 < u_h h i := by
                      have hnn : 0 ≤ u_h h i := by
                        simp only [u_h, if_neg hR0]; exact div_nonneg (hs_h_nn h i) hRpos.le
                      exact lt_of_le_of_ne hnn (Ne.symm hu0)
                    have hexp : ((α : ℂ) * (θ : ℂ) / 2) = ((α - 1 : ℝ) : ℂ) := by
                      have h1 : α * θ / 2 = α - 1 := by simp only [θ]; field_simp [hα0.ne']
                      exact_mod_cast h1
                    rw [hexp, ← Complex.ofReal_mul, mul_comm (α - 1), ← Complex.ofReal_exp,
                      ← Real.rpow_def_of_pos hui]
                rw [hZh_θ, hR_svd h, trace_svd_dual_mul]
                have htr_real : ∑ i : B × E, ((u_h h i ^ (α - 1) : ℝ) : ℂ) * (s_h h i : ℂ) =
                    ((∑ i : B × E, u_h h i ^ (α - 1) * s_h h i : ℝ) : ℂ) := by
                  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum]
                rw [htr_real]
                congr 1
                have hsum_u : ∑ i : B × E, u_h h i ^ (α - 1) * s_h h i =
                    WHMultiplicativity.schattenNorm (ENNReal.ofReal α) (R h) *
                      ∑ i : B × E, u_h h i ^ α := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  have hsu : s_h h i =
                      WHMultiplicativity.schattenNorm (ENNReal.ofReal α) (R h) * u_h h i := by
                    simp only [u_h, if_neg hR0]; field_simp [hRpos.ne']
                  rw [hsu]
                  by_cases hu0 : u_h h i = 0
                  · simp [hu0, Real.zero_rpow hα0.ne']
                  · have hui : 0 < u_h h i := by
                      have hnn : 0 ≤ u_h h i := by
                        simp only [u_h, if_neg hR0]; exact div_nonneg (hs_h_nn h i) hRpos.le
                      exact lt_of_le_of_ne hnn (Ne.symm hu0)
                    have hpow : u_h h i ^ (α - 1) * u_h h i = u_h h i ^ α := by
                      conv_lhs => rhs; rw [← Real.rpow_one (u_h h i)]
                      rw [← Real.rpow_add hui, sub_add_cancel]
                    linear_combination WHMultiplicativity.schattenNorm (ENNReal.ofReal α) (R h) * hpow
                have hu_sum1 : ∑ i : B × E, u_h h i ^ α = 1 := by
                  have hRN : WHMultiplicativity.schattenNorm (ENNReal.ofReal α) (R h) ^ α =
                      ∑ i : B × E, s_h h i ^ α := by
                    rw [schattenNorm_ofReal_eq_sum_rpow_of_svd (hs_h_nn h) (hR_svd h) hα0.le,
                      ← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hs_h_nn h i) α),
                      one_div_mul_cancel hα0.ne', Real.rpow_one]
                  simp only [u_h, if_neg hR0]
                  have hdiv : ∑ i : B × E,
                        (s_h h i / WHMultiplicativity.schattenNorm (ENNReal.ofReal α) (R h)) ^ α =
                      (∑ i : B × E, s_h h i ^ α) /
                        WHMultiplicativity.schattenNorm (ENNReal.ofReal α) (R h) ^ α := by
                    rw [Finset.sum_div]
                    exact Finset.sum_congr rfl fun i _ => Real.div_rpow (hs_h_nn h i) hRpos.le α
                  rw [hdiv, ← hRN, div_self (Real.rpow_pos_of_pos hRpos α).ne']
                rw [hsum_u, hu_sum1, mul_one, ← hR_svd h]
            rw [hF_eval, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Finset.sum_nonneg fun h _ =>
                mul_nonneg ENNReal.toReal_nonneg (schattenNorm_ofReal_nonneg hα0.le _)),
              h1mθ] at h3l
            have hS_conv : ∑ h ∈ S, p h * ENNReal.ofReal
                (WHMultiplicativity.schattenNorm (ENNReal.ofReal α) (R h)) =
                ENNReal.ofReal (∑ h ∈ S, (p h).toReal *
                  WHMultiplicativity.schattenNorm (ENNReal.ofReal α) (R h)) := by
              rw [ENNReal.ofReal_sum_of_nonneg fun h _ =>
                mul_nonneg ENNReal.toReal_nonneg (schattenNorm_ofReal_nonneg hα0.le _)]
              refine Finset.sum_congr rfl fun h _ => ?_
              rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top h)]
            rw [hS_conv]
            have hrhs : ENNReal.ofReal (m₁ ^ (2 / α - 1) * m₂ ^ θ) =
                M₁ ^ (2 / α - 1) * M₂ ^ θ := by
              rw [ENNReal.ofReal_mul (Real.rpow_nonneg hm₁.le _),
                ← ENNReal.ofReal_rpow_of_pos hm₁, ← ENNReal.ofReal_rpow_of_pos hm₂,
                ENNReal.ofReal_toReal hM1_top, ENNReal.ofReal_toReal hM2_top]
            exact (ENNReal.ofReal_le_ofReal h3l).trans_eq hrhs

end SolLemma7

theorem solution {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] {H : Type*} (p : PMF H)
    (N : H → (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)) (α : ℝ) (hα1 : 1 < α) (hα2 : α ≤ 2)
    (ρ : Matrix (A × E) (A × E) ℂ) (σ : Matrix E E ℂ) (hρ : ρ.PosSemidef)
    (hσ : PrivAmpRenyi.IsDensity σ)
    (hnorm : WHMultiplicativity.schattenNorm (ENNReal.ofReal α) (PrivAmpRenyi.sandwichedOp α σ ρ) = 1) :
    (∑' h, p h * ENNReal.ofReal
        (WHMultiplicativity.schattenNorm (ENNReal.ofReal α)
          (PrivAmpRenyi.tensorId (N h) (PrivAmpRenyi.sandwichedOp α σ ρ))) ≤
      (⨆ η : {η : Matrix (A × E) (A × E) ℂ //
            PrivAmpRenyi.IsNormal η ∧ WHMultiplicativity.schattenNorm 1 η = 1},
          ∑' h, p h * ENNReal.ofReal
            (WHMultiplicativity.schattenNorm 1 (PrivAmpRenyi.tensorId (N h) η.1)))
          ^ (2 / α - 1) *
        (⨆ η : {η : Matrix (A × E) (A × E) ℂ //
            PrivAmpRenyi.IsNormal η ∧ WHMultiplicativity.schattenNorm 2 η = 1},
          ∑' h, p h * ENNReal.ofReal
            (WHMultiplicativity.schattenNorm 2 (PrivAmpRenyi.tensorId (N h) η.1)))
          ^ (2 * ((α - 1) / α))) ∧
    (PrivAmpRenyi.IsCQ ρ →
      ∑' h, p h * ENNReal.ofReal
          (WHMultiplicativity.schattenNorm (ENNReal.ofReal α)
            (PrivAmpRenyi.tensorId (N h) (PrivAmpRenyi.sandwichedOp α σ ρ))) ≤
        (⨆ η : {η : Matrix (A × E) (A × E) ℂ //
              PrivAmpRenyi.IsNormal η ∧ PrivAmpRenyi.IsCQ η ∧
                WHMultiplicativity.schattenNorm 1 η = 1},
            ∑' h, p h * ENNReal.ofReal
              (WHMultiplicativity.schattenNorm 1 (PrivAmpRenyi.tensorId (N h) η.1)))
            ^ (2 / α - 1) *
          (⨆ η : {η : Matrix (A × E) (A × E) ℂ //
              PrivAmpRenyi.IsNormal η ∧ PrivAmpRenyi.IsCQ η ∧
                WHMultiplicativity.schattenNorm 2 η = 1},
            ∑' h, p h * ENNReal.ofReal
              (WHMultiplicativity.schattenNorm 2 (PrivAmpRenyi.tensorId (N h) η.1)))
            ^ (2 * ((α - 1) / α))) := by
  have hY_psd : (PrivAmpRenyi.sandwichedOp α σ ρ).PosSemidef :=
    SolLemma7.sandwichedOp_posSemidef α hσ.1.isHermitian hρ
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hY_spec : PrivAmpRenyi.sandwichedOp α σ ρ =
      hY_psd.isHermitian.eigenvectorUnitary.val *
        Matrix.diagonal (fun i => (hY_psd.isHermitian.eigenvalues i : ℂ)) *
        hY_psd.isHermitian.eigenvectorUnitary.valᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hY_psd.isHermitian.spectral_theorem
  constructor
  · have h := SolLemma7.interpolation_core p N α hα1 hα2 (PrivAmpRenyi.sandwichedOp α σ ρ)
      hY_psd hnorm hY_psd.isHermitian.eigenvectorUnitary hY_psd.isHermitian.eigenvalues
      hY_psd.eigenvalues_nonneg hY_spec (fun _ => True) (fun _ => trivial)
    refine h.trans ?_
    refine mul_le_mul'
      (ENNReal.rpow_le_rpow ?_ (by rw [sub_nonneg, one_le_div hα0]; exact hα2))
      (ENNReal.rpow_le_rpow ?_ (mul_nonneg (by norm_num) (div_nonneg (sub_pos.mpr hα1).le hα0.le)))
    · refine iSup_le fun η => le_iSup_of_le
        (⟨η.1, η.2.1, η.2.2.2⟩ :
          {η : Matrix (A × E) (A × E) ℂ //
            PrivAmpRenyi.IsNormal η ∧ WHMultiplicativity.schattenNorm 1 η = 1})
        le_rfl
    · refine iSup_le fun η => le_iSup_of_le
        (⟨η.1, η.2.1, η.2.2.2⟩ :
          {η : Matrix (A × E) (A × E) ℂ //
            PrivAmpRenyi.IsNormal η ∧ WHMultiplicativity.schattenNorm 2 η = 1})
        le_rfl
  · intro hcq
    have hY_cq : PrivAmpRenyi.IsCQ (PrivAmpRenyi.sandwichedOp α σ ρ) :=
      SolLemma7.isCQ_conj_one_kron _ hcq
    exact SolLemma7.interpolation_core p N α hα1 hα2 (PrivAmpRenyi.sandwichedOp α σ ρ)
      hY_psd hnorm hY_psd.isHermitian.eigenvectorUnitary hY_psd.isHermitian.eigenvalues
      hY_psd.eigenvalues_nonneg hY_spec PrivAmpRenyi.IsCQ
      (fun g => SolLemma7.isCQ_spectral_func hY_psd.isHermitian hY_cq g)
