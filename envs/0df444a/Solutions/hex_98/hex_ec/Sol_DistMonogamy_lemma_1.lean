-- Prove2me | solution 1 for DistMonogamy.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:26:43.756513+00:00
-- url     : https://prove2.me/submissions/78018955-5f23-4bdd-a12a-e70839c30100

import Mathlib
import Definitions.hex_cd.hex_8c.Def_DistMonogamy_Theta

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Matrix
open scoped InnerProductSpace ComplexOrder

namespace DistMonogamy
namespace L1

variable {V : Type*} [Fintype V] [DecidableEq V]

section Spectral

variable {M : Matrix V V ℂ} (hM : M.IsHermitian)

lemma T_eig (k : V) : Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) M (hM.eigenvectorBasis k) =
    ((hM.eigenvalues k : ℝ) : ℂ) • hM.eigenvectorBasis k := by
  apply WithLp.ofLp_injective
  rw [Matrix.ofLp_toEuclideanCLM, hM.mulVec_eigenvectorBasis]
  ext i
  simp [Complex.real_smul]

lemma coef_T (j : V) (x : EuclideanSpace ℂ V) :
    ⟪hM.eigenvectorBasis j, Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) M x⟫_ℂ =
      ((hM.eigenvalues j : ℝ) : ℂ) * ⟪hM.eigenvectorBasis j, x⟫_ℂ := by
  have ho := orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal
  have hT : ∀ k, Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) M (hM.eigenvectorBasis k) =
      ((hM.eigenvalues k : ℝ) : ℂ) • hM.eigenvectorBasis k := T_eig hM
  conv_lhs => rw [← hM.eigenvectorBasis.sum_repr' x]
  rw [map_sum, inner_sum]
  simp only [map_smul, hT, inner_smul_right, ho]
  rw [Finset.sum_eq_single j]
  · simp only [if_true, mul_one]
    ring
  · intro k _ hk
    rw [if_neg (Ne.symm hk)]
    ring
  · simp

lemma inner_T_re (x : EuclideanSpace ℂ V) :
    (⟪x, Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) M x⟫_ℂ).re =
      ∑ j, hM.eigenvalues j * ‖⟪hM.eigenvectorBasis j, x⟫_ℂ‖ ^ 2 := by
  set b := hM.eigenvectorBasis
  rw [← b.sum_inner_mul_inner x (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) M x), Complex.re_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [coef_T hM, ← inner_conj_symm x (b j)]
  have h : (starRingEnd ℂ) ⟪b j, x⟫_ℂ * (((hM.eigenvalues j : ℝ) : ℂ) * ⟪b j, x⟫_ℂ) =
      ((hM.eigenvalues j * ‖⟪b j, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_left_comm, Complex.conj_mul']
    push_cast
    ring
  rw [h, Complex.ofReal_re]

lemma norm_T_sq (x : EuclideanSpace ℂ V) :
    ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) M x‖ ^ 2 =
      ∑ j, hM.eigenvalues j ^ 2 * ‖⟪hM.eigenvectorBasis j, x⟫_ℂ‖ ^ 2 := by
  rw [← hM.eigenvectorBasis.sum_sq_norm_inner_right]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [coef_T hM, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

lemma eig_le_sup (j : V) : hM.eigenvalues j ≤ ⨆ k, hM.eigenvalues k :=
  le_ciSup (Finite.bddAbove_range _) j

lemma rayleigh_up (x : EuclideanSpace ℂ V) :
    (⟪x, Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) M x⟫_ℂ).re ≤ (⨆ k, hM.eigenvalues k) * ‖x‖ ^ 2 := by
  rw [inner_T_re hM, ← hM.eigenvectorBasis.sum_sq_norm_inner_right x, Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ =>
    mul_le_mul_of_nonneg_right (eig_le_sup hM j) (sq_nonneg _))

lemma sup_nonneg [Nonempty V] (hpsd : M.PosSemidef) : 0 ≤ ⨆ k, hM.eigenvalues k := by
  obtain ⟨j⟩ := ‹Nonempty V›
  exact (hpsd.eigenvalues_nonneg j).trans (eig_le_sup hM j)

lemma norm_T_le [Nonempty V] (hpsd : M.PosSemidef) (x : EuclideanSpace ℂ V) :
    ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) M x‖ ≤ (⨆ k, hM.eigenvalues k) * ‖x‖ := by
  have h0 := sup_nonneg hM hpsd
  have h1 : ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) M x‖ ^ 2 ≤
      ((⨆ k, hM.eigenvalues k) * ‖x‖) ^ 2 := by
    rw [norm_T_sq hM, mul_pow, ← hM.eigenvectorBasis.sum_sq_norm_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have e1 := hpsd.eigenvalues_nonneg j
    have e2 := eig_le_sup hM j
    nlinarith
  have h2 : 0 ≤ (⨆ k, hM.eigenvalues k) * ‖x‖ := mul_nonneg h0 (norm_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) h2 (by norm_num)).mp h1

lemma norm_eq_sup [Nonempty V] (hpsd : M.PosSemidef) :
    ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) M‖ = ⨆ k, hM.eigenvalues k := by
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ (sup_nonneg hM hpsd) (norm_T_le hM hpsd)
  · obtain ⟨j0, hj0⟩ := exists_eq_ciSup_of_finite (f := hM.eigenvalues)
    rw [← hj0]
    have h1 := (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) M).le_opNorm (hM.eigenvectorBasis j0)
    rw [T_eig hM, norm_smul, hM.eigenvectorBasis.orthonormal.1 j0, mul_one, mul_one,
      Complex.norm_real, Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans h1

lemma lambdaMax_eq : lambdaMax M = ⨆ k, hM.eigenvalues k := by
  rw [lambdaMax, dif_pos hM]

end Spectral

section Gram

lemma gram_rep {M : Matrix V V ℂ} (hpsd : M.PosSemidef) :
    ∃ (m : ℕ) (w : V → EuclideanSpace ℂ (Fin m)), ∀ i j, M i j = ⟪w i, w j⟫_ℂ := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hpsd
  refine ⟨m, fun i => WithLp.toLp 2 (fun k => star (v k i)), fun i j => ?_⟩
  rw [hv, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, dotProduct, star_star]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

lemma norm_of_diag {m : ℕ} (w : EuclideanSpace ℂ (Fin m)) (h : ⟪w, w⟫_ℂ = 1) : ‖w‖ = 1 := by
  have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w
  rw [h] at h1
  have h2' : ((‖w‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
    push_cast
    exact h1.symm
  have h2 : ‖w‖ ^ 2 = 1 := Complex.ofReal_injective h2'
  have h3 : 0 ≤ ‖w‖ := norm_nonneg _
  nlinarith

lemma entry_bound {M : Matrix V V ℂ} (hpsd : M.PosSemidef) (hdiag : ∀ i, M i i = 1) (i j : V) :
    ‖M i j‖ ≤ 1 := by
  obtain ⟨m, w, hw⟩ := gram_rep hpsd
  have hi : ‖w i‖ = 1 := norm_of_diag _ ((hw i i).symm.trans (hdiag i))
  have hj : ‖w j‖ = 1 := norm_of_diag _ ((hw j j).symm.trans (hdiag j))
  rw [hw i j]
  calc ‖⟪w i, w j⟫_ℂ‖ ≤ ‖w i‖ * ‖w j‖ := norm_inner_le_norm _ _
    _ = 1 := by rw [hi, hj, mul_one]

end Gram

section Values

variable (G : SimpleGraph V) (μ : ℝ)

/-- every value of Eq. (2) is at most `λ_max` of the Gram matrix of the representation -/
lemma value_le [Nonempty V] {m : ℕ} (v : V → EuclideanSpace ℂ (Fin m)) (ψ : EuclideanSpace ℂ (Fin m))
    (hψ : ‖ψ‖ = 1) : ∑ i, ‖⟪ψ, v i⟫_ℂ‖ ^ 2 ≤ lambdaMax (Matrix.gram ℂ v) := by
  have hpsd : (Matrix.gram ℂ v).PosSemidef := Matrix.posSemidef_gram ℂ v
  have hG : (Matrix.gram ℂ v).IsHermitian := hpsd.1
  rw [lambdaMax_eq hG]
  set y : V → ℂ := fun i => ⟪v i, ψ⟫_ℂ with hy
  set t := ∑ i, ‖⟪ψ, v i⟫_ℂ‖ ^ 2 with htdef
  have ht : t = ∑ i, ‖y i‖ ^ 2 := by
    rw [htdef]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hy, norm_inner_symm]
  have ht0 : 0 ≤ t := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  set w : EuclideanSpace ℂ (Fin m) := ∑ i, y i • v i with hw
  have hψw : ⟪ψ, w⟫_ℂ = (t : ℂ) := by
    rw [hw, inner_sum, ht]
    push_cast
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [inner_smul_right, ← inner_conj_symm ψ (v i)]
    show y i * (starRingEnd ℂ) (y i) = _
    rw [Complex.mul_conj']
  have ht_le : t ≤ ‖w‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) ψ w
    rw [hψw, hψ, one_mul, Complex.norm_real, Real.norm_eq_abs] at h
    exact (le_abs_self t).trans h
  set Y : EuclideanSpace ℂ V := WithLp.toLp 2 y with hYdef
  have hwY : ‖w‖ ^ 2 =
      (⟪Y, Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) (Matrix.gram ℂ v) Y⟫_ℂ).re := by
    have h1 : ‖w‖ ^ 2 = (⟪w, w⟫_ℂ).re := by
      rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]
    rw [h1]
    congr 1
    have hR' : ⟪Y, Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) (Matrix.gram ℂ v) Y⟫_ℂ =
        ∑ i, ∑ j, (starRingEnd ℂ) (y i) * (y j * ⟪v i, v j⟫_ℂ) := by
      rw [hYdef, Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, mulVec, Matrix.gram_apply, Pi.star_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      simp only [Complex.star_def]
      ring
    have hL' : ⟪w, w⟫_ℂ = ∑ i, ∑ j, (starRingEnd ℂ) (y i) * (y j * ⟪v i, v j⟫_ℂ) := by
      rw [hw, sum_inner]
      simp only [inner_sum, inner_smul_left, inner_smul_right]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      ring
    rw [hL', hR']
  have hYn : ‖Y‖ ^ 2 = t := by
    rw [ht, EuclideanSpace.norm_sq_eq]
  have hR := rayleigh_up hG Y
  rw [← hwY, hYn] at hR
  have h2 : t ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ ht0 ht_le 2
  have hl0 := sup_nonneg hG hpsd
  rcases eq_or_lt_of_le ht0 with h0 | hpos
  · rw [← h0]
    exact hl0
  · nlinarith

end Values

section Construct

variable (G : SimpleGraph V) (μ : ℝ)

/-- a feasible matrix yields a µ-OR whose value is `λ_max` -/
lemma value_of_feasible [Nonempty V] (M : Matrix V V ℂ) (hpsd : M.PosSemidef)
    (hdiag : ∀ i, M i i = 1) (hedge : ∀ i j, G.Adj i j → ‖M i j‖ ≤ μ) :
    lambdaMax M ∈ thetaValues G μ := by
  have hM : M.IsHermitian := hpsd.1
  rw [lambdaMax_eq hM]
  set lam := ⨆ k, hM.eigenvalues k with hlam
  obtain ⟨j0, hj0⟩ := exists_eq_ciSup_of_finite (f := hM.eigenvalues)
  set u := hM.eigenvectorBasis j0 with hu
  have hTu : Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) M u = ((lam : ℝ) : ℂ) • u := by
    rw [hu, T_eig hM, hj0]
  -- coordinates of the eigen-equation
  have heq : ∀ i, ∑ j, M i j * u j = (lam : ℂ) * u i := by
    intro i
    have h := congrArg (fun z : EuclideanSpace ℂ V => z.ofLp i) hTu
    simp only [Matrix.ofLp_toEuclideanCLM] at h
    simpa [mulVec, dotProduct] using h
  -- `λ ≥ 1`
  have hlam1 : 1 ≤ lam := by
    obtain ⟨i0⟩ := ‹Nonempty V›
    have hR := rayleigh_up hM (EuclideanSpace.single i0 (1 : ℂ))
    have h1 : ⟪EuclideanSpace.single i0 (1 : ℂ),
        Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) M (EuclideanSpace.single i0 (1 : ℂ))⟫_ℂ = 1 := by
      rw [EuclideanSpace.inner_single_left]
      have h2 : (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) M (EuclideanSpace.single i0 (1 : ℂ))) i0 =
          M i0 i0 := by
        rw [Matrix.ofLp_toEuclideanCLM]
        simp [mulVec, dotProduct, PiLp.single_apply]
      rw [h2, hdiag i0]
      simp
    rw [h1, PiLp.norm_single, norm_one] at hR
    simpa using hR
  have hlam0 : 0 < lam := by linarith
  obtain ⟨m, w, hw⟩ := gram_rep hpsd
  have hmu : IsMuOR G μ w := by
    refine ⟨fun i => norm_of_diag _ ((hw i i).symm.trans (hdiag i)), fun i j hij => ?_⟩
    rw [← hw i j]
    exact hedge i j hij
  set φ : EuclideanSpace ℂ (Fin m) := ∑ j, u j • w j with hφ
  have hφw : ∀ i, ⟪φ, w i⟫_ℂ = (starRingEnd ℂ) ((lam : ℂ) * u i) := by
    intro i
    rw [hφ, sum_inner, ← heq i, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [inner_smul_left, ← hw j i, map_mul]
    have hji : M j i = (starRingEnd ℂ) (M i j) := by
      have := hM.apply i j
      rw [← this, Complex.star_def, Complex.conj_conj]
    rw [hji, mul_comm]
  have hu1 : ∑ i, ‖u i‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq u
    rw [hu, hM.eigenvectorBasis.orthonormal.1 j0] at h
    rw [← hu] at h
    simpa using h.symm
  have hφφ : ‖φ‖ ^ 2 = lam := by
    have h1 : ‖φ‖ ^ 2 = (⟪φ, φ⟫_ℂ).re := by
      rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]
    rw [h1]
    have e : ⟪φ, φ⟫_ℂ = ⟪φ, ∑ j, u j • w j⟫_ℂ := by rw [← hφ]
    rw [e, inner_sum, Complex.re_sum]
    simp only [inner_smul_right, hφw]
    have : ∀ i, (u i * (starRingEnd ℂ) ((lam : ℂ) * u i)).re = lam * ‖u i‖ ^ 2 := by
      intro i
      rw [map_mul, Complex.conj_ofReal, mul_left_comm, Complex.mul_conj', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    simp only [this, ← Finset.mul_sum, hu1, mul_one]
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam0.le
  have hsqpos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
  set ψ : EuclideanSpace ℂ (Fin m) := (((Real.sqrt lam)⁻¹ : ℝ) : ℂ) • φ with hψ
  have hψn : ‖ψ‖ = 1 := by
    rw [hψ, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_pos hsqpos]
    have hφn : ‖φ‖ = Real.sqrt lam := by
      rw [← hφφ, Real.sqrt_sq (norm_nonneg _)]
    rw [hφn, inv_mul_cancel₀ hsqpos.ne']
  refine ⟨m, w, ψ, hmu, hψn, ?_⟩
  have hval : ∀ i, ‖⟪ψ, w i⟫_ℂ‖ ^ 2 = lam * ‖u i‖ ^ 2 := by
    intro i
    rw [hψ, inner_smul_left, Complex.conj_ofReal, hφw i, norm_mul, Complex.norm_real,
      RCLike.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_inv, abs_of_pos hsqpos, abs_of_pos hlam0]
    field_simp
    rw [hsq]
  simp only [hval, ← Finset.mul_sum, hu1, mul_one]

end Construct

section Compact

variable (G : SimpleGraph V) (μ : ℝ)

/-- the feasible set of Lemma 13 -/
def Feas : Set (Matrix V V ℂ) :=
  {M | M.PosSemidef ∧ (∀ i, M i i = 1) ∧ ∀ i j, G.Adj i j → ‖M i j‖ ≤ μ}

lemma isClosed_psd : IsClosed {M : Matrix V V ℂ | M.PosSemidef} := by
  have h : {M : Matrix V V ℂ | M.PosSemidef} =
      {M | Mᴴ = M} ∩ ⋂ x : V → ℂ, {M | 0 ≤ star x ⬝ᵥ (M *ᵥ x)} := by
    ext M
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    rfl
  rw [h]
  apply IsClosed.inter
  · exact isClosed_eq (by fun_prop) continuous_id
  · apply isClosed_iInter
    intro x
    exact isClosed_le continuous_const (by fun_prop)

lemma isClosed_feas : IsClosed (Feas G μ) := by
  have h : Feas G μ = {M : Matrix V V ℂ | M.PosSemidef} ∩
      ((⋂ i, {M : Matrix V V ℂ | M i i = 1}) ∩
        ⋂ i, ⋂ j, ⋂ (_ : G.Adj i j), {M : Matrix V V ℂ | ‖M i j‖ ≤ μ}) := by
    ext M
    simp [Feas]
  rw [h]
  refine isClosed_psd.inter (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter (fun i => isClosed_eq (by fun_prop) continuous_const)
  · exact isClosed_iInter (fun i => isClosed_iInter (fun j => isClosed_iInter (fun _ =>
      isClosed_le (by fun_prop) continuous_const)))

lemma isCompact_feas : IsCompact (Feas G μ) := by
  have hK : IsCompact (Set.pi Set.univ (fun _ : V => Set.pi Set.univ
      (fun _ : V => Metric.closedBall (0 : ℂ) 1)) : Set (V → V → ℂ)) :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_closedBall _ _))
  have hK' : IsCompact ((Matrix.of '' (Set.pi Set.univ (fun _ : V => Set.pi Set.univ
      (fun _ : V => Metric.closedBall (0 : ℂ) 1)))) : Set (Matrix V V ℂ)) :=
    hK.image (by fun_prop)
  apply hK'.of_isClosed_subset (isClosed_feas G μ)
  intro M hM
  obtain ⟨hpsd, hdiag, _⟩ := hM
  refine ⟨fun i j => M i j, ?_, rfl⟩
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
  intro i j
  exact entry_bound hpsd hdiag i j

lemma one_mem_feas (hμ : 0 ≤ μ) : (1 : Matrix V V ℂ) ∈ Feas G μ := by
  refine ⟨Matrix.PosSemidef.one, fun i => by simp, fun i j hij => ?_⟩
  rw [Matrix.one_apply_ne (G.ne_of_adj hij), norm_zero]
  exact hμ

lemma continuous_opnorm :
    Continuous (fun M : Matrix V V ℂ => ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) M‖) := by
  have h : Continuous (fun M : Matrix V V ℂ => Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) M) :=
    ((Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv.toLinearMap
      ).continuous_of_finiteDimensional
  exact continuous_norm.comp h

end Compact

lemma bddAbove_values (G : SimpleGraph V) (μ : ℝ) : BddAbove (thetaValues G μ) := by
  refine ⟨Fintype.card V, ?_⟩
  rintro t ⟨m, v, ψ, ⟨hv1, _⟩, hψ, rfl⟩
  calc ∑ i, ‖⟪ψ, v i⟫_ℂ‖ ^ 2 ≤ ∑ _i : V, (1 : ℝ) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        have h := norm_inner_le_norm (𝕜 := ℂ) ψ (v i)
        rw [hψ, hv1 i, mul_one] at h
        have h0 : 0 ≤ ‖⟪ψ, v i⟫_ℂ‖ := norm_nonneg _
        nlinarith
    _ = Fintype.card V := by simp

theorem main (G : SimpleGraph V) (μ : ℝ) (hμ : 0 ≤ μ) :
    IsGreatest
      {t : ℝ | ∃ M : Matrix V V ℂ, M.PosSemidef ∧ (∀ i, M i i = 1) ∧
        (∀ i j, G.Adj i j → ‖M i j‖ ≤ μ) ∧ t = lambdaMax M}
      (theta G μ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · -- empty vertex set: everything is `0`
    have hlm : ∀ M : Matrix V V ℂ, lambdaMax M = 0 := by
      intro M
      unfold lambdaMax
      split_ifs with h
      · exact Real.iSup_of_isEmpty _
      · rfl
    have hvals : thetaValues G μ = {0} := by
      ext t
      simp only [Set.mem_singleton_iff]
      constructor
      · rintro ⟨m, v, ψ, _, _, rfl⟩
        simp
      · rintro rfl
        refine ⟨1, fun i => isEmptyElim i, EuclideanSpace.single 0 1, ⟨fun i => isEmptyElim i,
          fun i => isEmptyElim i⟩, ?_, by simp⟩
        rw [PiLp.norm_single, norm_one]
    have htheta : theta G μ = 0 := by
      unfold theta
      rw [hvals, csSup_singleton]
    rw [htheta]
    refine ⟨⟨1, Matrix.PosSemidef.one, fun i => isEmptyElim i, fun i => isEmptyElim i,
      (hlm 1).symm⟩, ?_⟩
    rintro t ⟨M, _, _, _, rfl⟩
    rw [hlm M]
  · -- nonempty: compactness
    have hfeq : ∀ M ∈ Feas G μ, lambdaMax M = ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) M‖ := by
      intro M hM
      rw [lambdaMax_eq hM.1.1, norm_eq_sup hM.1.1 hM.1]
    obtain ⟨Mstar, hMstar, hmax⟩ := (isCompact_feas G μ).exists_isMaxOn
      ⟨1, one_mem_feas G μ hμ⟩ continuous_opnorm.continuousOn
    have hbdd := bddAbove_values G μ
    have hle : ∀ M ∈ Feas G μ, lambdaMax M ≤ theta G μ := by
      intro M hM
      exact le_csSup hbdd (value_of_feasible G μ M hM.1 hM.2.1 hM.2.2)
    have hge : theta G μ ≤ lambdaMax Mstar := by
      apply csSup_le ⟨_, value_of_feasible G μ 1 Matrix.PosSemidef.one (fun i => by simp)
        (fun i j hij => by rw [Matrix.one_apply_ne (G.ne_of_adj hij), norm_zero]; exact hμ)⟩
      rintro t ⟨m, v, ψ, ⟨hv1, hv2⟩, hψ, rfl⟩
      have hgram : Matrix.gram ℂ v ∈ Feas G μ := by
        refine ⟨Matrix.posSemidef_gram ℂ v, fun i => ?_, fun i j hij => ?_⟩
        · rw [Matrix.gram_apply, inner_self_eq_norm_sq_to_K, hv1 i]
          simp
        · rw [Matrix.gram_apply]
          exact hv2 i j hij
      calc ∑ i, ‖⟪ψ, v i⟫_ℂ‖ ^ 2 ≤ lambdaMax (Matrix.gram ℂ v) := value_le v ψ hψ
        _ = ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) (Matrix.gram ℂ v)‖ := hfeq _ hgram
        _ ≤ ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) Mstar‖ := hmax hgram
        _ = lambdaMax Mstar := (hfeq _ hMstar).symm
    have heq : theta G μ = lambdaMax Mstar := le_antisymm hge (hle Mstar hMstar)
    refine ⟨⟨Mstar, hMstar.1, hMstar.2.1, hMstar.2.2, heq⟩, ?_⟩
    rintro t ⟨M, h1, h2, h3, rfl⟩
    exact hle M ⟨h1, h2, h3⟩

end L1
end DistMonogamy

namespace DistMonogamy
namespace L1

open Filter Topology

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma theta_empty [IsEmpty V] (G : SimpleGraph V) (μ : ℝ) : theta G μ = 0 := by
  have hvals : thetaValues G μ = {0} := by
    ext t
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨m, v, ψ, _, _, rfl⟩
      simp
    · rintro rfl
      refine ⟨1, fun i => isEmptyElim i, EuclideanSpace.single 0 1, ⟨fun i => isEmptyElim i,
        fun i => isEmptyElim i⟩, ?_, by simp⟩
      rw [PiLp.norm_single, norm_one]
  unfold theta
  rw [hvals, csSup_singleton]

lemma theta_mono [Nonempty V] (G : SimpleGraph V) {μ₁ μ₂ : ℝ} (h1 : 0 ≤ μ₁) (h12 : μ₁ ≤ μ₂) :
    theta G μ₁ ≤ theta G μ₂ := by
  apply csSup_le_csSup (bddAbove_values G μ₂)
  · exact ⟨_, value_of_feasible G μ₁ 1 Matrix.PosSemidef.one (fun i => by simp)
      (fun i j hij => by rw [Matrix.one_apply_ne (G.ne_of_adj hij), norm_zero]; exact h1)⟩
  · rintro t ⟨m, v, ψ, ⟨hv1, hv2⟩, hψ, rfl⟩
    exact ⟨m, v, ψ, ⟨hv1, fun i j hij => (hv2 i j hij).trans h12⟩, hψ, rfl⟩

theorem lim (G : SimpleGraph V) :
    Tendsto (fun μ => theta G μ) (𝓝[≥] 0) (𝓝 (theta G 0)) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp only [theta_empty]
    exact tendsto_const_nhds
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with μ hμ
    exact ha.trans_le (theta_mono G le_rfl hμ)
  · intro a ha
    by_contra hne
    -- a sequence `μ_k → 0` with `θ_{μ_k} ≥ a`
    have hseq : ∀ k : ℕ, ∃ μ : ℝ, 0 ≤ μ ∧ μ < 1 / ((k : ℝ) + 1) ∧ a ≤ theta G μ := by
      intro k
      by_contra hk
      push Not at hk
      apply hne
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds hpos)] with μ hμ0 hμ1
      exact hk μ hμ0 hμ1
    choose μs hμs0 hμs1 hμsa using hseq
    have hS : ∀ k, ∃ M : Matrix V V ℂ, M.PosSemidef ∧ (∀ i, M i i = 1) ∧
        (∀ i j, G.Adj i j → ‖M i j‖ ≤ μs k) ∧ theta G (μs k) = lambdaMax M :=
      fun k => (main G (μs k) (hμs0 k)).1
    choose Ms hMs1 hMs2 hMs3 hMs4 using hS
    have hle1 : ∀ k, μs k ≤ 1 := by
      intro k
      have : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      linarith [hμs1 k]
    have hmem : ∀ k, Ms k ∈ Feas G 1 :=
      fun k => ⟨hMs1 k, hMs2 k, fun i j hij => (hMs3 k i j hij).trans (hle1 k)⟩
    haveI : FirstCountableTopology (Matrix V V ℂ) :=
      inferInstanceAs (FirstCountableTopology (V → V → ℂ))
    obtain ⟨Mstar, hMstar, φ, hφ, hlim⟩ := (isCompact_feas G 1).tendsto_subseq hmem
    have hμs_lim : Tendsto μs atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun k => hμs0 k) (fun k => (hμs1 k).le)
    have hμφ : Tendsto (μs ∘ φ) atTop (𝓝 0) := hμs_lim.comp hφ.tendsto_atTop
    have hfeas0 : Mstar ∈ Feas G 0 := by
      refine ⟨hMstar.1, hMstar.2.1, fun i j hij => ?_⟩
      have hc : Continuous (fun M : Matrix V V ℂ => ‖M i j‖) := by fun_prop
      have h1 : Tendsto (fun k => ‖Ms (φ k) i j‖) atTop (𝓝 ‖Mstar i j‖) :=
        (hc.tendsto Mstar).comp hlim
      exact le_of_tendsto_of_tendsto' h1 hμφ (fun k => hMs3 (φ k) i j hij)
    have hf : ∀ M ∈ Feas G 1, lambdaMax M = ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) M‖ := by
      intro M hM
      rw [lambdaMax_eq hM.1.1, norm_eq_sup hM.1.1 hM.1]
    have hlimf : Tendsto (fun k => ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) (Ms (φ k))‖) atTop
        (𝓝 ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) Mstar‖) :=
      (continuous_opnorm.tendsto Mstar).comp hlim
    have hge : a ≤ ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) Mstar‖ := by
      apply ge_of_tendsto' hlimf
      intro k
      rw [← hf _ (hmem (φ k)), ← hMs4 (φ k)]
      exact hμsa (φ k)
    have hle0 : lambdaMax Mstar ≤ theta G 0 :=
      (main G 0 le_rfl).2 ⟨Mstar, hfeas0.1, hfeas0.2.1, hfeas0.2.2, rfl⟩
    rw [hf Mstar hMstar] at hle0
    linarith

end L1
end DistMonogamy

open Filter Topology

open DistMonogamy

theorem solution {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Tendsto (fun μ => theta G μ) (𝓝[≥] 0) (𝓝 (theta G 0)) := by
  classical
  exact L1.lim G
