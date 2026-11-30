-- Prove2me | solution 1 for MuirheadMST.wishart_inv_projection
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-28T17:57:17.442139+00:00
-- url     : https://prove2.me/submissions/4dc04b69-8361-4923-9361-b2ae7f53786b

import Mathlib
import Definitions.hex_de.hex_8e.Def_MuirheadMST_Wishart
import Definitions.hex_77.hex_91.Def_MuirheadMST_WishartBlocks
import Theorems.hex_49.hex_f5.Thm_MuirheadMST_wishart_congr
import Theorems.hex_81.hex_49.Thm_MuirheadMST_wishart_schur_complement

-- vendored from Solutions.Lib.MuirheadGram
section Solutions_Lib_MuirheadGram

open MeasureTheory ProbabilityTheory
open MuirheadMST

namespace P2mLib.MuirheadGram


/-- A Gaussian with positive definite covariance gives measure zero to every proper subspace:
the subspace lies in a hyperplane `⟪a, x⟫ = 0`, and `⟪a, x⟫` is a nondegenerate real Gaussian. -/
lemma multivariateGaussian_submodule_null {l : ℕ} (T : Matrix (Fin l) (Fin l) ℝ) (hT : T.PosDef)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin l))) (hV : V ≠ ⊤) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin l)) T (V : Set _) = 0 := by
  obtain ⟨a, ha, ha0⟩ : ∃ a ∈ Vᗮ, a ≠ 0 := by
    by_contra h
    push Not at h
    exact hV (Submodule.orthogonal_eq_bot_iff.mp ((Submodule.eq_bot_iff _).mpr h))
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin l)) T
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin l)) := innerSL ℝ a
  have hsub : (V : Set _) ⊆ L ⁻¹' {0} := fun x hx => by
    simpa [L] using Submodule.inner_left_of_mem_orthogonal hx ha
  have hvar : Var[L; μ] = a.ofLp ⬝ᵥ Matrix.mulVec T a.ofLp := by
    have hL : (⇑L) = fun u => inner ℝ a u := rfl
    rw [hL, ← covarianceBilin_self IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hT.posSemidef]
  have hpos : 0 < a.ofLp ⬝ᵥ Matrix.mulVec T a.ofLp := by
    have := hT.dotProduct_mulVec_pos (x := a.ofLp) (by simpa using ha0)
    simpa using this
  have hne : (Var[L; μ]).toNNReal ≠ 0 := by
    rw [hvar]; simpa using hpos
  have := nullSingletonClass_gaussianReal (μ := μ[L]) hne
  refine measure_mono_null hsub ?_
  rw [← Measure.map_apply L.continuous.measurable (measurableSet_singleton 0),
    IsGaussian.map_eq_gaussianReal L]
  exact measure_singleton 0

/-- If `μ` charges no proper subspace, then for `k ≤ n` and `k ≤ dim E`, the first `k` of `n`
i.i.d. `μ`-vectors are almost surely linearly independent. Induction on `n`, splitting off the
first vector and using Fubini. -/
lemma ae_linearIndependent_castLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : ∀ V : Submodule ℝ E, V ≠ ⊤ → μ V = 0) :
    ∀ (n k : ℕ) (hk : k ≤ n), k ≤ Module.finrank ℝ E →
      ∀ᵐ v ∂(Measure.pi fun _ : Fin n => μ),
        LinearIndependent ℝ (fun j : Fin k => v (Fin.castLE hk j)) := by
  intro n
  induction n with
  | zero =>
    intro k hk _
    obtain rfl : k = 0 := by omega
    exact Filter.Eventually.of_forall fun v => linearIndependent_empty_type
  | succ n ih =>
    intro k hk hkE
    cases k with
    | zero => exact Filter.Eventually.of_forall fun v => linearIndependent_empty_type
    | succ k =>
      have hk' : k ≤ n := by omega
      have h1 := ih k hk' (by omega)
      let P : E × (Fin n → E) → Prop := fun p =>
        LinearIndependent ℝ (Fin.cons p.1 (fun j : Fin k => p.2 (Fin.castLE hk' j)) : Fin (k + 1) → E)
      have hcont : Continuous fun p : E × (Fin n → E) =>
          (Fin.cons p.1 (fun j : Fin k => p.2 (Fin.castLE hk' j)) : Fin (k + 1) → E) := by
        refine continuous_pi fun j => ?_
        refine Fin.cases ?_ (fun j => ?_) j
        · simpa using continuous_fst
        · simp only [Fin.cons_succ]; fun_prop
      have hmeas : MeasurableSet {p : E × (Fin n → E) | P p} :=
        (isOpen_setOfPred_linearIndependent.preimage hcont).measurableSet
      have hP : ∀ᵐ p ∂(μ.prod (Measure.pi fun _ : Fin n => μ)), P p := by
        rw [Measure.ae_prod_iff_ae_ae hmeas, Measure.ae_ae_comm hmeas]
        filter_upwards [h1] with y hy
        have hspan : Submodule.span ℝ (Set.range fun j : Fin k => y (Fin.castLE hk' j)) ≠ ⊤ := by
          intro htop
          have := finrank_range_le_card (R := ℝ) (fun j : Fin k => y (Fin.castLE hk' j))
          unfold Set.finrank at this
          rw [htop, finrank_top] at this
          simp at this
          omega
        filter_upwards [(measure_eq_zero_iff_ae_notMem).mp (hμ _ hspan)] with x hx
        exact linearIndependent_finCons.mpr ⟨hy, hx⟩
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
      filter_upwards [hmp.quasiMeasurePreserving.ae hP] with v hv
      convert hv using 1
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simp; rfl

/-- If the first `l` rows of `Z` are linearly independent, then `Z'Z` is invertible:
`a'Z'Za = ‖Za‖² = 0` forces `a` orthogonal to every row, hence to all of `ℝ^l`. -/
lemma gram_det_ne_zero_of_linearIndependent {n l : ℕ} (hn : l ≤ n)
    (Z : Fin n → EuclideanSpace ℝ (Fin l))
    (h : LinearIndependent ℝ (fun j : Fin l => Z (Fin.castLE hn j))) :
    (Matrix.of (gram Z)).det ≠ 0 := by
  intro hdet
  obtain ⟨a, ha0, ha⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let M : Matrix (Fin n) (Fin l) ℝ := Matrix.of fun i j => (Z i).ofLp j
  have hG : Matrix.of (gram Z) = M.transpose * M := by
    ext j k; simp [M, gram, Matrix.mul_apply]
  have hMa : M.mulVec a = 0 := by
    have h0 : a ⬝ᵥ (M.transpose * M).mulVec a = 0 := by rw [← hG, ha, dotProduct_zero]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h0
    exact dotProduct_self_eq_zero.mp h0
  set b : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 a
  have horth : ∀ i, inner ℝ b (Z i) = 0 := fun i => by
    simpa [b, M, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm] using congrFun hMa i
  have htop := h.span_eq_top_of_card_eq_finrank' (by simp)
  have hle : Submodule.span ℝ (Set.range fun j : Fin l => Z (Fin.castLE hn j)) ≤ (ℝ ∙ b)ᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr (horth _)
  rw [htop] at hle
  have hb : b ∈ (ℝ ∙ b)ᗮ := hle Submodule.mem_top
  have : b = 0 := inner_self_eq_zero.mp ((Submodule.mem_orthogonal_singleton_iff_inner_right).mp hb)
  exact ha0 (by simpa [b] using this)

theorem gram_det_ae_ne_zero (l n : ℕ) (hn : l ≤ n) (T : Matrix (Fin l) (Fin l) ℝ) (hT : T.PosDef) :
    ∀ᵐ Z ∂(Measure.pi fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin l)) T),
      (Matrix.of (gram Z)).det ≠ 0 := by
  filter_upwards [ae_linearIndependent_castLE _ (multivariateGaussian_submodule_null T hT) n l hn
    (by simp)] with Z hZ
  exact gram_det_ne_zero_of_linearIndependent hn Z hZ

end P2mLib.MuirheadGram

end Solutions_Lib_MuirheadGram

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace WishartInvAux

open MuirheadMST

/-- The `k × (k + l)` matrix `[I_k 0]`, so `normalForm k l * M * (normalForm k l)ᵀ` is the top-left block of `M`. -/
def normalForm (k l : ℕ) : Matrix (Fin k) (Fin (k + l)) ℝ :=
  Matrix.of fun i j => if j = Fin.castAdd l i then 1 else 0

lemma normalForm_mul_mul_transpose {k l : ℕ} (M : Matrix (Fin (k + l)) (Fin (k + l)) ℝ) :
    normalForm k l * M * (normalForm k l)ᵀ = block11 M := by
  ext i j
  simp [normalForm, block11, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_ite_eq']

/-- Some `P` with `C * P = [I_k 0]`, for `C` of full row rank. -/
lemma exists_normal_form {k l : ℕ} (C : Matrix (Fin k) (Fin (k + l)) ℝ) (hC : C.rank = k) :
    ∃ P : Matrix (Fin (k + l)) (Fin (k + l)) ℝ, IsUnit P ∧ C * P = normalForm k l := by
  let f := C.mulVecLin
  have hrange : LinearMap.range f = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa [Matrix.rank] using hC
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective hrange
  have hker : Module.finrank ℝ (LinearMap.ker f) = l := by
    have := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, finrank_top] at this
    simp at this
    omega
  let e : (Fin l → ℝ) ≃ₗ[ℝ] LinearMap.ker f := LinearEquiv.ofFinrankEq _ _ (by simp [hker])
  let φ : (Fin (k + l) → ℝ) →ₗ[ℝ] (Fin (k + l) → ℝ) :=
    g ∘ₗ LinearMap.funLeft ℝ ℝ (Fin.castAdd l) +
      (LinearMap.ker f).subtype ∘ₗ e.toLinearMap ∘ₗ LinearMap.funLeft ℝ ℝ (Fin.natAdd k)
  have hfφ : ∀ x, f (φ x) = fun i => x (Fin.castAdd l i) := by
    intro x
    have h1 : f (g (fun i => x (Fin.castAdd l i))) = fun i => x (Fin.castAdd l i) :=
      LinearMap.congr_fun hg _
    have h2 := (e (fun i => x (Fin.natAdd k i))).2
    rw [LinearMap.mem_ker] at h2
    change f (g (fun i => x (Fin.castAdd l i)) + (e (fun i => x (Fin.natAdd k i)) : _)) = _
    rw [map_add]
    rw [h2, add_zero]
    exact h1
  refine ⟨LinearMap.toMatrix' φ, ?_, ?_⟩
  · rw [← Matrix.mulVec_injective_iff_isUnit]
    have : (LinearMap.toMatrix' φ).mulVec = φ := funext fun x => LinearMap.toMatrix'_mulVec φ x
    rw [this, injective_iff_map_eq_zero]
    intro x hx
    have ha : (fun i => x (Fin.castAdd l i)) = 0 := by
      rw [← hfφ, hx, map_zero]
    have hb : e (fun i => x (Fin.natAdd k i)) = 0 := by
      have : φ x = g (fun i => x (Fin.castAdd l i)) + (e (fun i => x (Fin.natAdd k i)) : _) := rfl
      rw [ha, map_zero, zero_add, hx] at this
      exact Subtype.ext this.symm
    rw [map_eq_zero_iff _ e.injective] at hb
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · exact congr_fun ha i
    · exact congr_fun hb i
  · unfold normalForm
    ext i j
    have := congr_fun (hfφ (Pi.single j 1)) i
    rw [Matrix.mul_apply, Matrix.of_apply]
    simp only [f, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at this
    simp only [LinearMap.toMatrix'_apply]
    rw [this, Pi.single_apply]
    exact if_congr eq_comm rfl rfl

open Matrix in
/-- The inverse of the top-left block of a positive definite `B` is the Schur complement of `B`. -/
lemma block11_inv_inv {k l : ℕ} (B : Matrix (Fin (k + l)) (Fin (k + l)) ℝ) (hB : B.PosDef) :
    (block11 B⁻¹)⁻¹ = schur11 B := by
  set e : Fin k ⊕ Fin l ≃ Fin (k + l) := finSumFinEquiv
  have hblocks : ∀ M : Matrix (Fin (k + l)) (Fin (k + l)) ℝ,
      M.submatrix e e = fromBlocks (block11 M) (block12 M) (block21 M) (block22 M) := by
    intro M
    ext (i | i) (j | j) <;> simp [e, block11, block12, block21, block22]
  have hD : (block22 B).PosDef := hB.submatrix (fun a b h => by simpa using h)
  let : Invertible (block22 B) := hD.isUnit.invertible
  let : Invertible (fromBlocks (block11 B) (block12 B) (block21 B) (block22 B)) :=
    (hblocks B ▸ (hB.submatrix e.injective).isUnit).invertible
  have hS : schur11 B = block11 B - block12 B * ⅟(block22 B) * block21 B := by
    simp [schur11, invOf_eq_nonsing_inv]
  let := invertibleOfFromBlocks₂₂Invertible (block11 B) (block12 B) (block21 B) (block22 B)
  have h := invOf_fromBlocks₂₂_eq (block11 B) (block12 B) (block21 B) (block22 B)
  rw [invOf_eq_nonsing_inv, ← hblocks, inv_submatrix_equiv, hblocks] at h
  have h11 := congrArg toBlocks₁₁ h
  simp only [toBlocks_fromBlocks₁₁] at h11
  rw [h11, invOf_eq_nonsing_inv, inv_inv_of_invertible, hS]

/-- `wishart m n S` is a probability measure. -/
lemma wishart_isProbabilityMeasure (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) :
    IsProbabilityMeasure (wishart m n S) := by
  unfold wishart normalDataMatrix
  have : Measurable (gram : (Fin n → EuclideanSpace ℝ (Fin m)) → Fin m → Fin m → ℝ) := by
    unfold gram; fun_prop
  exact Measure.isProbabilityMeasure_map this.aemeasurable

/-- Matrix inversion, as a map on `k × k` arrays. -/
lemma measurable_inv_arr (p : ℕ) :
    Measurable (fun M : Fin p → Fin p → ℝ => Matrix.of.symm ((Matrix.of M)⁻¹)) := by
  have h : (fun M : Fin p → Fin p → ℝ => Matrix.of.symm ((Matrix.of M)⁻¹)) =
      fun M => Matrix.of.symm (((Matrix.of M).det)⁻¹ • (Matrix.of M).adjugate) := by
    funext M
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [h]
  have hd : Continuous (fun M : Fin p → Fin p → ℝ => (Matrix.of M).det) :=
    continuous_id.matrix_det
  have ha : Continuous (fun M : Fin p → Fin p → ℝ => (Matrix.of M).adjugate) :=
    continuous_id.matrix_adjugate
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  simp only [Matrix.smul_apply, Matrix.of_symm_apply, smul_eq_mul]
  exact hd.measurable.inv.mul ((continuous_apply j).comp ((continuous_apply i).comp ha)).measurable

/-- The Schur complement, as a map on `(k + l) × (k + l)` arrays. -/
lemma measurable_schur11_arr (k l : ℕ) :
    Measurable (fun B : Fin (k + l) → Fin (k + l) → ℝ => Matrix.of.symm (schur11 (Matrix.of B))) := by
  have hX : Measurable (fun B : Fin (k + l) → Fin (k + l) → ℝ =>
      fun i j : Fin l => B (Fin.natAdd k i) (Fin.natAdd k j)) := by
    refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
    exact (measurable_pi_apply _).comp ((measurable_pi_apply _))
  have hInv := (measurable_inv_arr l).comp hX
  have hc : ∀ (a b : Fin (k + l)), Measurable (fun B : Fin (k + l) → Fin (k + l) → ℝ => B a b) :=
    fun a b => (measurable_pi_apply b).comp (measurable_pi_apply a)
  have hi : ∀ (c d : Fin l), Measurable (fun B : Fin (k + l) → Fin (k + l) → ℝ =>
      Matrix.of.symm ((Matrix.of (fun i j => B (Fin.natAdd k i) (Fin.natAdd k j)))⁻¹) d c) :=
    fun c d => (measurable_pi_apply c).comp ((measurable_pi_apply d).comp hInv)
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  simp only [schur11, block11, block12, block21, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.submatrix_apply, Matrix.of_symm_apply, Matrix.of_apply]
  refine Measurable.sub (hc _ _) (Finset.measurable_sum _ fun c _ => ?_)
  refine Measurable.mul (Finset.measurable_sum _ fun d _ => ?_) (hc _ _)
  exact (hc _ _).mul (hi _ _)

/-- Congruence by fixed matrices, as a map on `p × p` arrays. -/
lemma measurable_mul_arr {a b p : ℕ} (Q : Matrix (Fin a) (Fin p) ℝ) (R : Matrix (Fin p) (Fin b) ℝ) :
    Measurable (fun A : Fin p → Fin p → ℝ => Matrix.of.symm (Q * Matrix.of A * R)) := by
  have hc : ∀ (x y : Fin p), Measurable (fun A : Fin p → Fin p → ℝ => A x y) :=
    fun x y => (measurable_pi_apply y).comp (measurable_pi_apply x)
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.of_symm_apply]
  exact Finset.measurable_sum _ fun c _ =>
    (Finset.measurable_sum _ fun x _ => measurable_const.mul (hc x c)).mul measurable_const

/-- Congruence by fixed matrices of an inverse, as a map on `p × p` arrays. -/
lemma measurable_mul_inv_arr {a b p : ℕ} (Q : Matrix (Fin a) (Fin p) ℝ) (R : Matrix (Fin p) (Fin b) ℝ) :
    Measurable (fun A : Fin p → Fin p → ℝ => Matrix.of.symm (Q * (Matrix.of A)⁻¹ * R)) :=
  (measurable_mul_arr Q R).comp (measurable_inv_arr p)

/-- The pair of off-diagonal and bottom-right blocks, as a map on `(k + l) × (k + l)` arrays. -/
lemma measurable_block_pair {k l : ℕ} :
    Measurable (fun A : Fin (k + l) → Fin (k + l) → ℝ =>
      (Matrix.of.symm (block12 (Matrix.of A)), Matrix.of.symm (block22 (Matrix.of A)))) := by
  have hc : ∀ (a b : Fin (k + l)), Measurable (fun A : Fin (k + l) → Fin (k + l) → ℝ => A a b) :=
    fun a b => (measurable_pi_apply b).comp (measurable_pi_apply a)
  refine Measurable.prodMk ?_ ?_
  · refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
    simp only [block12, Matrix.submatrix_apply, Matrix.of_apply, Matrix.of_symm_apply]
    exact hc _ _
  · refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
    simp only [block22, Matrix.submatrix_apply, Matrix.of_apply, Matrix.of_symm_apply]
    exact hc _ _

/-- A Gram matrix is positive semidefinite. -/
lemma gram_posSemidef {m n : ℕ} (Z : Fin n → EuclideanSpace ℝ (Fin m)) :
    (Matrix.of (gram Z)).PosSemidef := by
  have h : Matrix.of (gram Z) =
      ∑ i, Matrix.vecMulVec (fun a => (Z i).ofLp a) (star fun a => (Z i).ofLp a) := by
    ext a b
    simp [gram, Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [h]
  exact Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_vecMulVec_self_star _

/-- Almost surely, the Gram matrix of `n` rows of `N_m(0, S)` is positive definite (`m ≤ n`). -/
lemma gram_ae_posDef {m n : ℕ} (hmn : m ≤ n) {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) :
    ∀ᵐ Z ∂(Measure.pi fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) S),
      (Matrix.of (gram Z)).PosDef := by
  filter_upwards [P2mLib.MuirheadGram.gram_det_ae_ne_zero m n hmn S hS] with Z hZ
  exact (gram_posSemidef Z).posDef_iff_det_ne_zero.mpr hZ

end WishartInvAux

open WishartInvAux MuirheadMST in
theorem solution (m n k : ℕ) (hmn : m ≤ n) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (C : Matrix (Fin k) (Fin m) ℝ) (hC : C.rank = k) :
    (wishart m n S).map (fun A => Matrix.of.symm ((C * (Matrix.of A)⁻¹ * C.transpose)⁻¹)) =
      wishart k (n - m + k) (C * S⁻¹ * C.transpose)⁻¹ := by
  have hkm : k ≤ m := by
    rw [← hC]
    exact Matrix.rank_le_width C
  obtain ⟨l, rfl⟩ : ∃ l, m = k + l := ⟨m - k, by omega⟩
  obtain ⟨P, hPu, hCP⟩ := exists_normal_form C hC
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hPu
  have hCeq : C = normalForm k l * P⁻¹ := by
    rw [← hCP, Matrix.mul_assoc, Matrix.mul_nonsing_inv P hdet, Matrix.mul_one]
  have hPt : IsUnit Pᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact hdet
  have hinv : ∀ A : Matrix (Fin (k + l)) (Fin (k + l)) ℝ,
      (Pᵀ * A * P)⁻¹ = P⁻¹ * A⁻¹ * (P⁻¹)ᵀ := by
    intro A
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv, Matrix.mul_assoc]
  have hblock : ∀ A : Matrix (Fin (k + l)) (Fin (k + l)) ℝ,
      C * A⁻¹ * Cᵀ = block11 (Pᵀ * A * P)⁻¹ := by
    intro A
    rw [← normalForm_mul_mul_transpose, hinv, hCeq, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hcong : ∀ M : Matrix (Fin (k + l)) (Fin (k + l)) ℝ, M.PosDef → (Pᵀ * M * P).PosDef := by
    intro M hM
    have := hM.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr hPu)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hPtr : (Pᵀ).rank = k + l := by
    rw [Matrix.rank_of_isUnit _ hPt, Fintype.card_fin]
  -- milestone 0 with the matrix Pᵀ
  have hcongr := MuirheadMST.wishart_congr (k + l) n (k + l) S hS Pᵀ hPtr
  simp only [Matrix.transpose_transpose] at hcongr
  -- milestone 1 and its first marginal
  have hT := hcong S hS
  have hschur := MuirheadMST.wishart_schur_complement k l n hmn (Pᵀ * S * P) hT
  have hmeasSch := (measurable_schur11_arr k l).prodMk (measurable_block_pair (k := k) (l := l))
  have hmarg : (wishart (k + l) n (Pᵀ * S * P)).map
      (fun A => Matrix.of.symm (schur11 (Matrix.of A))) =
      wishart k (n - l) (schur11 (Pᵀ * S * P)) := by
    have := wishart_isProbabilityMeasure (k + l) n (Pᵀ * S * P)
    have : IsProbabilityMeasure ((wishart (k + l) n (Pᵀ * S * P)).map
        (fun A => (Matrix.of.symm (block12 (Matrix.of A)), Matrix.of.symm (block22 (Matrix.of A))))) :=
      Measure.isProbabilityMeasure_map (measurable_block_pair (k := k) (l := l)).aemeasurable
    have h := congrArg (Measure.map Prod.fst) hschur
    rw [Measure.map_map measurable_fst hmeasSch, Measure.map_fst_prod, measure_univ, one_smul] at h
    exact h
  -- the scale is the target scale
  have hscale : schur11 (Pᵀ * S * P) = (C * S⁻¹ * Cᵀ)⁻¹ := by
    rw [← block11_inv_inv _ hT]
    congr 1
    rw [hinv, ← normalForm_mul_mul_transpose, hCeq, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  -- the root map equals the milestone-1 map almost surely, on the sample space
  have hgram : Measurable (gram : (Fin n → EuclideanSpace ℝ (Fin (k + l))) → Fin (k + l) → Fin (k + l) → ℝ) := by
    unfold gram; fun_prop
  have hmap_eq : (wishart (k + l) n S).map (fun A => Matrix.of.symm ((C * (Matrix.of A)⁻¹ * Cᵀ)⁻¹)) =
      (wishart (k + l) n S).map (fun A => Matrix.of.symm (schur11 (Pᵀ * Matrix.of A * P))) := by
    have hF : Measurable (fun A : Fin (k + l) → Fin (k + l) → ℝ =>
        Matrix.of.symm ((C * (Matrix.of A)⁻¹ * Cᵀ)⁻¹)) :=
      (measurable_inv_arr k).comp (measurable_mul_inv_arr C Cᵀ)
    have hG : Measurable (fun A : Fin (k + l) → Fin (k + l) → ℝ =>
        Matrix.of.symm (schur11 (Pᵀ * Matrix.of A * P))) :=
      (measurable_schur11_arr k l).comp (measurable_mul_arr Pᵀ P)
    unfold wishart normalDataMatrix
    rw [Measure.map_map hF hgram, Measure.map_map hG hgram]
    apply Measure.map_congr
    filter_upwards [gram_ae_posDef hmn hS] with Z hZ
    simp only [Function.comp]
    rw [hblock, block11_inv_inv _ (hcong _ hZ)]
  rw [hmap_eq]
  calc (wishart (k + l) n S).map (fun A => Matrix.of.symm (schur11 (Pᵀ * Matrix.of A * P)))
      = ((wishart (k + l) n S).map (fun A => Matrix.of.symm (Pᵀ * Matrix.of A * P))).map
          (fun B => Matrix.of.symm (schur11 (Matrix.of B))) := by
        rw [Measure.map_map (measurable_schur11_arr k l) (measurable_mul_arr Pᵀ P)]
        rfl
    _ = (wishart (k + l) n (Pᵀ * S * P)).map (fun B => Matrix.of.symm (schur11 (Matrix.of B))) := by
        rw [hcongr]
    _ = wishart k (n - l) (schur11 (Pᵀ * S * P)) := hmarg
    _ = wishart k (n - (k + l) + k) (C * S⁻¹ * Cᵀ)⁻¹ := by
        rw [hscale]
        congr 1
        omega
