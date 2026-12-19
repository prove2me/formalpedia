-- Prove2me | solution 1 for RennerSymIndep.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-18T16:07:42.874474+00:00
-- url     : https://prove2.me/submissions/834045c2-fde5-42bf-a8d4-58baee665b7d

import Mathlib
import Definitions.hex_13.hex_7a.Def_RennerSymIndep_Operators

set_option autoImplicit false

open scoped Matrix ComplexOrder
open MeasureTheory
open RennerSymIndep

private lemma inner_toEuclideanLin_conjTranspose {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J ℂ) (u v : EuclideanSpace ℂ J) :
    @inner ℂ _ _ (Matrix.toEuclideanLin A u) v =
      @inner ℂ _ _ u (Matrix.toEuclideanLin Aᴴ v) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', Matrix.conjTranspose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma toEuclideanLin_mul_apply {J : Type*} [Fintype J] [DecidableEq J]
    (A B : Matrix J J ℂ) (u : EuclideanSpace ℂ J) :
    Matrix.toEuclideanLin (A * B) u = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B u) := by
  apply WithLp.ofLp_injective 2
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma euclid_norm_sq_eq_re_inner {J : Type*} [Fintype J] (u : EuclideanSpace ℂ J) :
    ‖u‖ ^ 2 = (@inner ℂ _ _ u u).re := by
  have h : @inner ℂ _ _ u u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    simpa [RCLike.ofReal_pow] using inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
  rw [h, Complex.ofReal_re]

private lemma unitary_norm_map {J : Type*} [Fintype J] [DecidableEq J]
    (U : Matrix.unitaryGroup J ℂ) (u : EuclideanSpace ℂ J) :
    ‖Matrix.toEuclideanLin (U : Matrix J J ℂ) u‖ = ‖u‖ := by
  have hsq : ‖Matrix.toEuclideanLin (U : Matrix J J ℂ) u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [euclid_norm_sq_eq_re_inner, euclid_norm_sq_eq_re_inner, inner_toEuclideanLin_conjTranspose,
      ← toEuclideanLin_mul_apply]
    have hU : (U : Matrix J J ℂ)ᴴ * (U : Matrix J J ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp U.2
    rw [hU]
    simp
  nlinarith [norm_nonneg (Matrix.toEuclideanLin (U : Matrix J J ℂ) u), norm_nonneg u]

private lemma colsMatrix_conjTranspose_mul {J : Type*} [Fintype J] [DecidableEq J]
    (f : J → EuclideanSpace ℂ J) (hf : Orthonormal ℂ f) :
    let F : Matrix J J ℂ := Matrix.of fun j i => (f i).ofLp j
    Fᴴ * F = 1 := by
  intro F
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hinner : ∑ x : J, Fᴴ i x * F x j = @inner ℂ _ _ (f i) (f j) := by
    simp only [Matrix.conjTranspose_apply, F, Matrix.of_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [hinner, orthonormal_iff_ite.mp hf i j]

private lemma trace_eq_sum_inner_orthonormal {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix J J ℂ) (f : J → EuclideanSpace ℂ J) (hf : Orthonormal ℂ f) :
    M.trace = ∑ i : J, @inner ℂ _ _ (f i) (Matrix.toEuclideanLin M (f i)) := by
  let F : Matrix J J ℂ := Matrix.of fun j i => (f i).ofLp j
  have hF1 : Fᴴ * F = 1 := colsMatrix_conjTranspose_mul f hf
  have hF2 : F * Fᴴ = 1 := mul_eq_one_comm.mp hF1
  have htr : M.trace = (Fᴴ * M * F).trace := by
    rw [Matrix.trace_mul_cycle, hF2, Matrix.one_mul]
  rw [htr, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, F, Matrix.of_apply,
    EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

private lemma norm_trace_unitary_mul_le_traceNorm {J : Type*} [Fintype J] [DecidableEq J]
    (U : Matrix.unitaryGroup J ℂ) (X : Matrix J J ℂ) :
    ‖((U : Matrix J J ℂ) * X).trace‖ ≤ traceNorm X := by
  let hH := Matrix.isHermitian_conjTranspose_mul_self X
  let e := hH.eigenvectorBasis
  let lam := hH.eigenvalues
  rw [trace_eq_sum_inner_orthonormal ((U : Matrix J J ℂ) * X) (fun i => e i) e.orthonormal]
  refine le_trans (norm_sum_le _ _) ?_
  rw [traceNorm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [toEuclideanLin_mul_apply]
  refine le_trans (norm_inner_le_norm _ _) ?_
  rw [e.orthonormal.1 i, one_mul, unitary_norm_map]
  have hnorm_sq : ‖Matrix.toEuclideanLin X (e i)‖ ^ 2 = lam i := by
    rw [euclid_norm_sq_eq_re_inner, inner_toEuclideanLin_conjTranspose, ← toEuclideanLin_mul_apply]
    have heig : Matrix.toEuclideanLin (Xᴴ * X) (e i) = (lam i : ℂ) • e i := by
      apply WithLp.ofLp_injective 2
      simpa [Matrix.toLpLin_apply] using hH.mulVec_eigenvectorBasis i
    rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]
    simp
  have hnorm : ‖Matrix.toEuclideanLin X (e i)‖ = Real.sqrt (lam i) := by
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm]

private lemma exists_unitary_trace_eq_traceNorm {J : Type*} [Fintype J] [DecidableEq J]
    (X : Matrix J J ℂ) :
    ∃ U : Matrix.unitaryGroup J ℂ,
      ((U : Matrix J J ℂ) * X).trace = (traceNorm X : ℂ) := by
  let hH := Matrix.isHermitian_conjTranspose_mul_self X
  let e := hH.eigenvectorBasis
  let lam := hH.eigenvalues
  let σ : J → ℝ := fun i => Real.sqrt (lam i)
  have hlam : ∀ i, 0 ≤ lam i := (Matrix.posSemidef_conjTranspose_mul_self X).eigenvalues_nonneg
  have hσ_nonneg : ∀ i, 0 ≤ σ i := fun i => Real.sqrt_nonneg (lam i)
  have hXe_inner : ∀ i j,
      @inner ℂ _ _ (Matrix.toEuclideanLin X (e i)) (Matrix.toEuclideanLin X (e j)) =
      if i = j then (lam j : ℂ) else 0 := by
    intro i j
    rw [inner_toEuclideanLin_conjTranspose, ← toEuclideanLin_mul_apply]
    have heig : Matrix.toEuclideanLin (Xᴴ * X) (e j) = (lam j : ℂ) • e j := by
      apply WithLp.ofLp_injective 2
      simpa [Matrix.toLpLin_apply] using hH.mulVec_eigenvectorBasis j
    rw [heig, inner_smul_right, orthonormal_iff_ite.mp e.orthonormal i j]
    split_ifs <;> simp
  have hXe_norm : ∀ i, ‖Matrix.toEuclideanLin X (e i)‖ = σ i := by
    intro i
    have hsq : ‖Matrix.toEuclideanLin X (e i)‖ ^ 2 = lam i := by
      rw [euclid_norm_sq_eq_re_inner, hXe_inner i i]; simp
    change ‖Matrix.toEuclideanLin X (e i)‖ = Real.sqrt (lam i)
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  let S : Finset J := Finset.univ.filter fun i => 0 < σ i
  let f₀ : S → EuclideanSpace ℂ J :=
    fun i => ((σ i.1)⁻¹ : ℂ) • Matrix.toEuclideanLin X (e i.1)
  have hf₀ : Orthonormal ℂ f₀ := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [f₀, inner_smul_left, inner_smul_right, hXe_inner]
    by_cases hij : i = j
    · subst hij
      have hpos : 0 < σ i.1 := (Finset.mem_filter.mp i.2).2
      have hne : (σ i.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      have hsq : ((σ i.1 : ℂ) * (σ i.1 : ℂ)) = (lam i.1 : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam i.1)]
      simp only [↓reduceIte, map_inv₀, Complex.conj_ofReal]
      rw [← hsq]
      field_simp [hne]
    · have hij' : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      simp [hij, hij']
  let W : Submodule ℂ (EuclideanSpace ℂ J) := Submodule.span ℂ (Set.range f₀)
  let g := stdOrthonormalBasis ℂ Wᗮ
  have hcard_W : Module.finrank ℂ W = Fintype.card S := by
    have hli : LinearIndependent ℂ f₀ := hf₀.linearIndependent
    rw [finrank_span_eq_card hli]
  have hcard_sum : Module.finrank ℂ W + Module.finrank ℂ Wᗮ = Fintype.card J := by
    have h := Submodule.finrank_add_finrank_orthogonal W
    simpa [finrank_euclideanSpace] using h
  have hcard_compl : Fintype.card {i : J // i ∉ S} = Module.finrank ℂ Wᗮ := by
    have h1 : Fintype.card S + Fintype.card {i : J // i ∉ S} = Fintype.card J := by
      have hS : Fintype.card S = S.card := Fintype.card_coe S
      have hSc : Fintype.card {i : J // i ∉ S} = Sᶜ.card := by
        rw [← Fintype.card_coe Sᶜ]
        refine Fintype.card_congr ?_
        exact Equiv.subtypeEquivRight fun i => by simp
      rw [hS, hSc, Finset.card_add_card_compl]
    omega
  let e_comp : {i : J // i ∉ S} ≃ Fin (Module.finrank ℂ Wᗮ) :=
    Fintype.equivFinOfCardEq hcard_compl
  let f : J → EuclideanSpace ℂ J := fun i =>
    if h : i ∈ S then f₀ ⟨i, h⟩ else (g (e_comp ⟨i, h⟩) : EuclideanSpace ℂ J)
  have hf : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp only [f, dif_pos hi, dif_pos hj]
      rw [orthonormal_iff_ite.mp hf₀ ⟨i, hi⟩ ⟨j, hj⟩]
      by_cases hij : i = j
      · subst hij; simp
      · have : (⟨i, hi⟩ : S) ≠ ⟨j, hj⟩ := fun h => hij (congr_arg Subtype.val h)
        simp [hij, this]
    · simp only [f, dif_pos hi, dif_neg hj]
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      rw [if_neg hij]
      have h1 : f₀ ⟨i, hi⟩ ∈ W := Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      have h2 : (g (e_comp ⟨j, hj⟩) : EuclideanSpace ℂ J) ∈ Wᗮ := (g (e_comp ⟨j, hj⟩)).2
      exact (Submodule.inner_right_of_mem_orthogonal h1 h2)
    · simp only [f, dif_neg hi, dif_pos hj]
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      rw [if_neg hij]
      have h1 : (g (e_comp ⟨i, hi⟩) : EuclideanSpace ℂ J) ∈ Wᗮ := (g (e_comp ⟨i, hi⟩)).2
      have h2 : f₀ ⟨j, hj⟩ ∈ W := Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
      exact Submodule.inner_left_of_mem_orthogonal h2 h1
    · simp only [f, dif_neg hi, dif_neg hj]
      have hinner : @inner ℂ _ _ ((g (e_comp ⟨i, hi⟩) : EuclideanSpace ℂ J))
          ((g (e_comp ⟨j, hj⟩) : EuclideanSpace ℂ J)) =
          @inner ℂ _ _ (g (e_comp ⟨i, hi⟩)) (g (e_comp ⟨j, hj⟩)) := rfl
      rw [hinner, orthonormal_iff_ite.mp g.orthonormal]
      by_cases hij : i = j
      · subst hij; simp
      · have : e_comp ⟨i, hi⟩ ≠ e_comp ⟨j, hj⟩ := by
          intro h
          have := e_comp.injective h
          exact hij (congr_arg Subtype.val this)
        simp [hij, this]
  let E : Matrix J J ℂ := Matrix.of fun j i => (e i).ofLp j
  let F : Matrix J J ℂ := Matrix.of fun j i => (f i).ofLp j
  have hE1 : Eᴴ * E = 1 := colsMatrix_conjTranspose_mul (fun i => e i) e.orthonormal
  have hE2 : E * Eᴴ = 1 := mul_eq_one_comm.mp hE1
  have hF1 : Fᴴ * F = 1 := colsMatrix_conjTranspose_mul f hf
  let Umat : Matrix J J ℂ := E * Fᴴ
  have hU_mem : Umat ∈ Matrix.unitaryGroup J ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    calc Umat * Umatᴴ = (E * Fᴴ) * (F * Eᴴ) := by
            simp [Umat, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = E * (Fᴴ * F) * Eᴴ := by simp [Matrix.mul_assoc]
      _ = E * 1 * Eᴴ := by rw [hF1]
      _ = E * Eᴴ := by simp
      _ = 1 := hE2
  let U : Matrix.unitaryGroup J ℂ := ⟨Umat, hU_mem⟩
  refine ⟨U, ?_⟩
  rw [trace_eq_sum_inner_orthonormal (Umat * X) (fun i => e i) e.orthonormal]
  rw [traceNorm, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toEuclideanLin_mul_apply]
  have hUf : ∀ j, Matrix.toEuclideanLin Umat (f j) = e j := by
    intro j
    apply WithLp.ofLp_injective 2
    ext x
    have hUF : Umat * F = E := by
      calc Umat * F = E * (Fᴴ * F) := by simp [Umat, Matrix.mul_assoc]
        _ = E * 1 := by rw [hF1]
        _ = E := by simp
    have hmul := congr_fun (congr_fun hUF x) j
    rw [Matrix.mul_apply] at hmul
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, F, E] using hmul
  by_cases hi : i ∈ S
  · have hpos : 0 < σ i := (Finset.mem_filter.mp hi).2
    have hne : (σ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have hXe_eq : Matrix.toEuclideanLin X (e i) = (σ i : ℂ) • f i := by
      simp only [f, dif_pos hi, f₀, smul_smul]
      rw [mul_inv_cancel₀ hne, one_smul]
    rw [hXe_eq, map_smul, hUf i, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]
    simp [σ, lam, hH]
  · have hσ0 : σ i = 0 := by
      have hle : σ i ≤ 0 := by
        by_contra hlt
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_le.mp hlt⟩)
      linarith [hσ_nonneg i]
    have hXe0 : Matrix.toEuclideanLin X (e i) = 0 := by
      rw [← norm_eq_zero, hXe_norm i, hσ0]
    rw [hXe0, map_zero, inner_zero_right]
    change (0 : ℂ) = (σ i : ℂ)
    rw [hσ0]
    simp

private lemma traceNorm_add_le {J : Type*} [Fintype J] [DecidableEq J]
    (X Y : Matrix J J ℂ) :
    traceNorm (X + Y) ≤ traceNorm X + traceNorm Y := by
  obtain ⟨U, hU⟩ := exists_unitary_trace_eq_traceNorm (X + Y)
  have hre : traceNorm (X + Y) = (((U : Matrix J J ℂ) * (X + Y)).trace).re := by
    rw [hU]; simp
  rw [hre, mul_add, Matrix.trace_add, Complex.add_re]
  have h1 : (((U : Matrix J J ℂ) * X).trace).re ≤ traceNorm X :=
    le_trans (Complex.re_le_norm _) (norm_trace_unitary_mul_le_traceNorm U X)
  have h2 : (((U : Matrix J J ℂ) * Y).trace).re ≤ traceNorm Y :=
    le_trans (Complex.re_le_norm _) (norm_trace_unitary_mul_le_traceNorm U Y)
  linarith

private lemma traceNorm_neg {J : Type*} [Fintype J] [DecidableEq J]
    (X : Matrix J J ℂ) :
    traceNorm (-X) = traceNorm X := by
  simp only [traceNorm, Matrix.conjTranspose_neg, neg_mul, mul_neg, neg_neg]

private lemma traceNorm_sub_le {J : Type*} [Fintype J] [DecidableEq J]
    (X Y : Matrix J J ℂ) :
    traceNorm (X - Y) ≤ traceNorm X + traceNorm Y := by
  rw [sub_eq_add_neg]
  simpa [traceNorm_neg] using traceNorm_add_le X (-Y)

private lemma traceNorm_conjTranspose {J : Type*} [Fintype J] [DecidableEq J]
    (X : Matrix J J ℂ) :
    traceNorm Xᴴ = traceNorm X := by
  have hle : ∀ A : Matrix J J ℂ, traceNorm Aᴴ ≤ traceNorm A := by
    intro A
    obtain ⟨U, hU⟩ := exists_unitary_trace_eq_traceNorm Aᴴ
    have hre : traceNorm Aᴴ = (((U : Matrix J J ℂ) * Aᴴ).trace).re := by
      rw [hU]; simp
    have hconj : (((U : Matrix J J ℂ) * Aᴴ).trace).re =
        (((U⁻¹ : Matrix.unitaryGroup J ℂ) : Matrix J J ℂ) * A).trace.re := by
      have h1 : ((U : Matrix J J ℂ) * Aᴴ)ᴴ = A * (U : Matrix J J ℂ)ᴴ := by
        simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      have h2 : (((U : Matrix J J ℂ) * Aᴴ).trace).re = ((A * (U : Matrix J J ℂ)ᴴ).trace).re := by
        rw [← h1, Matrix.trace_conjTranspose]
        simp
      rw [h2, Matrix.trace_mul_comm]
      have hinv : ((U⁻¹ : Matrix.unitaryGroup J ℂ) : Matrix J J ℂ) = (U : Matrix J J ℂ)ᴴ := rfl
      rw [hinv]
    rw [hre, hconj]
    exact le_trans (Complex.re_le_norm _) (norm_trace_unitary_mul_le_traceNorm U⁻¹ A)
  exact le_antisymm (hle X) (by simpa [Matrix.conjTranspose_conjTranspose] using hle Xᴴ)

private lemma re_trace_le_traceNorm {J : Type*} [Fintype J] [DecidableEq J]
    (X : Matrix J J ℂ) :
    (X.trace).re ≤ traceNorm X := by
  have h := norm_trace_unitary_mul_le_traceNorm (1 : Matrix.unitaryGroup J ℂ) X
  simp only [OneMemClass.coe_one, Matrix.one_mul] at h
  exact le_trans (Complex.re_le_norm _) h

private lemma traceNorm_posSemidef {J : Type*} [Fintype J] [DecidableEq J]
    {C : Matrix J J ℂ} (hC : C.PosSemidef) :
    traceNorm C = (C.trace).re := by
  apply le_antisymm
  · obtain ⟨U, hU⟩ := exists_unitary_trace_eq_traceNorm C
    have hre : traceNorm C = (((U : Matrix J J ℂ) * C).trace).re := by
      rw [hU]; simp
    let e := hC.isHermitian.eigenvectorBasis
    let lam := hC.isHermitian.eigenvalues
    have hlam : ∀ i, 0 ≤ lam i := hC.eigenvalues_nonneg
    rw [hre, trace_eq_sum_inner_orthonormal ((U : Matrix J J ℂ) * C) (fun i => e i) e.orthonormal,
      trace_eq_sum_inner_orthonormal C (fun i => e i) e.orthonormal]
    simp only [Complex.re_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have heig : Matrix.toEuclideanLin C (e i) = (lam i : ℂ) • e i := by
      apply WithLp.ofLp_injective 2
      simpa [Matrix.toLpLin_apply] using hC.isHermitian.mulVec_eigenvectorBasis i
    rw [toEuclideanLin_mul_apply, heig, map_smul, inner_smul_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]
    have h1re : (((1 : ℝ) : ℂ) ^ 2).re = 1 := by simp
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      RCLike.ofReal_eq_complex_ofReal, h1re, mul_one]
    have hinner_le : (@inner ℂ _ _ (e i) (Matrix.toEuclideanLin (U : Matrix J J ℂ) (e i))).re ≤ 1 := by
      refine le_trans (Complex.re_le_norm _) ?_
      refine le_trans (norm_inner_le_norm _ _) ?_
      rw [unitary_norm_map, e.orthonormal.1 i, mul_one]
    nlinarith [hlam i, hinner_le]
  · exact re_trace_le_traceNorm C

private lemma matIntegral_posSemidef {J T : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace T]
    (μ : Measure T) (F : T → Matrix J J ℂ) (hF : ∀ τ, (F τ).PosSemidef)
    (hint : MatIntegrable μ F) :
    (matIntegral μ F).PosSemidef := by
  have hHerm : (matIntegral μ F).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, matIntegral]
    have hstar : (fun τ => star (F τ j i)) = (fun τ => F τ i j) := by
      funext τ
      exact congr_fun (congr_fun (hF τ).isHermitian i) j
    rw [← hstar]
    exact (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (hint j i)).symm
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, ?_⟩
  intro v
  have hquad_eq : star v ⬝ᵥ (matIntegral μ F) *ᵥ v =
      ∫ τ, (star v ⬝ᵥ (F τ) *ᵥ v) ∂μ := by
    simp only [dotProduct, Matrix.mulVec, matIntegral, Pi.star_apply, Finset.mul_sum]
    have h1 : ∀ i : J, Integrable (fun τ => ∑ j : J, star (v i) * (F τ i j * v j)) μ := by
      intro i
      refine integrable_finsetSum _ fun j _ => ?_
      have h := (hint i j).mul_const (v j)
      simpa [mul_assoc] using h.const_mul (star (v i))
    rw [integral_finsetSum _ fun i _ => h1 i]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : ∀ j : J, Integrable (fun τ => star (v i) * (F τ i j * v j)) μ := fun j =>
      ((hint i j).mul_const (v j)).const_mul (star (v i))
    rw [integral_finsetSum _ fun j _ => h2 j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_mul_const]
  rw [hquad_eq]
  have hpt : ∀ τ, 0 ≤ star v ⬝ᵥ (F τ) *ᵥ v := fun τ =>
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hF τ)).2 v
  have hint_q : Integrable (fun τ => star v ⬝ᵥ (F τ) *ᵥ v) μ := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    exact ((hint i j).mul_const (v j)).const_mul (star (v i))
  have hre : 0 ≤ (∫ τ, (star v ⬝ᵥ (F τ) *ᵥ v) ∂μ).re := by
    have hre_eq : (∫ τ, (star v ⬝ᵥ (F τ) *ᵥ v) ∂μ).re =
        ∫ τ, (star v ⬝ᵥ (F τ) *ᵥ v).re ∂μ :=
      (Complex.reCLM.integral_comp_comm hint_q).symm
    rw [hre_eq]
    exact integral_nonneg fun τ => (Complex.le_def.mp (hpt τ)).1
  have him : (∫ τ, (star v ⬝ᵥ (F τ) *ᵥ v) ∂μ).im = 0 := by
    have him_eq : (∫ τ, (star v ⬝ᵥ (F τ) *ᵥ v) ∂μ).im =
        ∫ τ, (star v ⬝ᵥ (F τ) *ᵥ v).im ∂μ :=
      (Complex.imCLM.integral_comp_comm hint_q).symm
    rw [him_eq]
    have h0 : (fun τ => (star v ⬝ᵥ (F τ) *ᵥ v).im) = fun _ => (0 : ℝ) := by
      funext τ
      exact (Complex.le_def.mp (hpt τ)).2.symm
    rw [h0, integral_zero]
  rw [Complex.le_def]
  exact ⟨hre, him.symm⟩

theorem solution {J T : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace T]
    (μ : Measure T) (ρ P : T → Matrix J J ℂ)
    (hρ : ∀ τ, (ρ τ).PosSemidef) (hP : ∀ τ, (P τ).IsHermitian ∧ P τ * P τ = P τ)
    (hint₁ : MatIntegrable μ fun τ => ρ τ - P τ * ρ τ * P τ)
    (hint₂ : MatIntegrable μ fun τ => (1 - P τ) * ρ τ) :
    traceNorm (matIntegral μ fun τ => ρ τ - P τ * ρ τ * P τ) ≤
      3 * traceNorm (matIntegral μ fun τ => (1 - P τ) * ρ τ) := by
  let Q : T → Matrix J J ℂ := fun τ => 1 - P τ
  have hQ_herm : ∀ τ, (Q τ).IsHermitian := fun τ =>
    Matrix.isHermitian_one.sub (hP τ).1
  have hQ_idem : ∀ τ, Q τ * Q τ = Q τ := by
    intro τ
    simp only [Q, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, (hP τ).2]
    abel
  have hident : ∀ τ, ρ τ - P τ * ρ τ * P τ =
      Q τ * ρ τ + ρ τ * Q τ - Q τ * ρ τ * Q τ := by
    intro τ
    have hP_eq : P τ = 1 - Q τ := by simp [Q]
    rw [hP_eq]
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  have hint_Qρ : MatIntegrable μ fun τ => Q τ * ρ τ := hint₂
  have hint_adj : MatIntegrable μ fun τ => ρ τ * Q τ := by
    intro i j
    have hstar : (fun τ => (ρ τ * Q τ) i j) = fun τ => star ((Q τ * ρ τ) j i) := by
      funext τ
      have h : (Q τ * ρ τ)ᴴ = ρ τ * Q τ := by
        rw [Matrix.conjTranspose_mul, (hρ τ).isHermitian.eq, (hQ_herm τ).eq]
      rw [← h, Matrix.conjTranspose_apply]
    rw [hstar]
    exact Complex.conjCLE.toContinuousLinearMap.integrable_comp (hint_Qρ j i)
  have hint_QρQ : MatIntegrable μ fun τ => Q τ * ρ τ * Q τ := by
    intro i j
    have heq : (fun τ => (Q τ * ρ τ * Q τ) i j) =
        fun τ => (Q τ * ρ τ) i j + (ρ τ * Q τ) i j - (ρ τ - P τ * ρ τ * P τ) i j := by
      funext τ
      have h := congr_fun (congr_fun (hident τ) i) j
      simp only [Matrix.sub_apply, Matrix.add_apply] at h ⊢
      linear_combination h
    rw [heq]
    exact ((hint_Qρ i j).add (hint_adj i j)).sub (hint₁ i j)
  let A : Matrix J J ℂ := matIntegral μ fun τ => Q τ * ρ τ
  let C : Matrix J J ℂ := matIntegral μ fun τ => Q τ * ρ τ * Q τ
  have hB_eq : matIntegral μ (fun τ => ρ τ * Q τ) = Aᴴ := by
    ext i j
    simp only [Matrix.conjTranspose_apply, matIntegral, A]
    have hstar : (fun τ => (ρ τ * Q τ) i j) = fun τ => star ((Q τ * ρ τ) j i) := by
      funext τ
      have h : (Q τ * ρ τ)ᴴ = ρ τ * Q τ := by
        rw [Matrix.conjTranspose_mul, (hρ τ).isHermitian.eq, (hQ_herm τ).eq]
      rw [← h, Matrix.conjTranspose_apply]
    rw [hstar]
    exact Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (hint_Qρ j i)
  have hM_eq : matIntegral μ (fun τ => ρ τ - P τ * ρ τ * P τ) = A + Aᴴ - C := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply]
    rw [← hB_eq]
    simp only [matIntegral, A, C]
    have hfun : (fun τ => (ρ τ - P τ * ρ τ * P τ) i j) =
        fun τ => ((Q τ * ρ τ) i j + (ρ τ * Q τ) i j) - (Q τ * ρ τ * Q τ) i j := by
      funext τ
      have h := congr_fun (congr_fun (hident τ) i) j
      simpa [Matrix.add_apply, Matrix.sub_apply] using h
    rw [hfun]
    have h1 : Integrable (fun τ => (Q τ * ρ τ) i j) μ := hint_Qρ i j
    have h2 : Integrable (fun τ => (ρ τ * Q τ) i j) μ := hint_adj i j
    have h3 : Integrable (fun τ => (Q τ * ρ τ * Q τ) i j) μ := hint_QρQ i j
    have h12 : Integrable (fun τ => (Q τ * ρ τ) i j + (ρ τ * Q τ) i j) μ := h1.add h2
    rw [integral_sub h12 h3, integral_add h1 h2]
  have hC_psd : C.PosSemidef := by
    refine matIntegral_posSemidef μ (fun τ => Q τ * ρ τ * Q τ) ?_ hint_QρQ
    intro τ
    have h := (hρ τ).conjTranspose_mul_mul_same (Q τ)
    simpa [(hQ_herm τ).eq, Matrix.mul_assoc] using h
  have hC_tr : C.trace = A.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, C, A, matIntegral]
    rw [← integral_finsetSum _ fun i _ => hint_QρQ i i,
      ← integral_finsetSum _ fun i _ => hint_Qρ i i]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    change (Q τ * ρ τ * Q τ).trace = (Q τ * ρ τ).trace
    rw [Matrix.trace_mul_cycle, hQ_idem τ]
  have h1 : traceNorm (A + Aᴴ - C) ≤ traceNorm A + traceNorm Aᴴ + traceNorm C :=
    le_trans (traceNorm_sub_le (A + Aᴴ) C) (by linarith [traceNorm_add_le A Aᴴ])
  have h2 : traceNorm Aᴴ = traceNorm A := traceNorm_conjTranspose A
  have h3 : traceNorm C = (A.trace).re := by
    rw [traceNorm_posSemidef hC_psd, hC_tr]
  have h4 : (A.trace).re ≤ traceNorm A := re_trace_le_traceNorm A
  rw [hM_eq]
  linarith
