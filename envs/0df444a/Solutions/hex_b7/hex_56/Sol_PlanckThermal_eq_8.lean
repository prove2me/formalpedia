-- Prove2me | solution 1 for PlanckThermal.eq_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:52:35.213346+00:00
-- url     : https://prove2.me/submissions/e2b78c05-3ce0-49f8-84a6-2d17e3685b48

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic
import Definitions.hex_35.hex_67.Def_PlanckThermal_Machine
import Theorems.hex_51.hex_34.Thm_PlanckThermal_seminorm_props
import Theorems.hex_67.hex_7c.Thm_WildeQIT_Gentle_theorem_9_2_1

open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

set_option linter.unusedSectionVars false

namespace A4Bures

open WildeQIT WildeQIT.Gentle

lemma cs {ι : Type} [Fintype ι] (u v : ι → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ (star u ⬝ᵥ u).re * (star v ⬝ᵥ v).re := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h
  have hu : ‖(WithLp.toLp 2 u : EuclideanSpace ℂ ι)‖ ^ 2 = (star u ⬝ᵥ u).re := by
    rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]; rfl
  have hv : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ ^ 2 = (star v ⬝ᵥ v).re := by
    rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]; rfl
  rw [← hu, ← hv, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

variable {a : Type} [Fintype a] [DecidableEq a]

lemma sqrt_conjTranspose (A : Matrix a a ℂ) : (CFC.sqrt A)ᴴ = CFC.sqrt A := by
  change star (CFC.sqrt A) = CFC.sqrt A
  exact (CFC.sqrt_nonneg A).star_eq

lemma traceNorm_nonneg' {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) : 0 ≤ WildeQIT.traceNorm M := by
  unfold WildeQIT.traceNorm
  have h : (CFC.sqrt (Mᴴ * M)).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  exact (Complex.nonneg_iff.mp h.trace_nonneg).1

/-- canonical purification on the reference system `a` -/
noncomputable def pur (ρ : Matrix a a ℂ) : a × a → ℂ := fun p => CFC.sqrt ρ p.2 p.1

/-- reshape of a vector on `r × a` into an `a × r` matrix -/
def resh {r : Type} (ψ : r × a → ℂ) : Matrix a r ℂ := fun i j => ψ (j, i)

lemma isPurification_iff {r : Type} [Fintype r] (ψ : r × a → ℂ) (ρ : Matrix a a ℂ) :
    IsPurification ψ ρ ↔ resh ψ * (resh ψ)ᴴ = ρ := by
  unfold IsPurification
  constructor
  · intro h
    rw [← h]
    ext i j
    simp [resh, partialTraceLeft, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
  · intro h
    rw [← h]
    ext i j
    simp [resh, partialTraceLeft, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]

lemma pur_isPurification (ρ : Matrix a a ℂ) (hρ : ρ.PosSemidef) : IsPurification (pur ρ) ρ := by
  rw [isPurification_iff]
  have h1 : resh (pur ρ) = CFC.sqrt ρ := by
    ext i j; rfl
  rw [h1, sqrt_conjTranspose, CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]

lemma resh_kron {r : Type} [Fintype r] [DecidableEq r] (ψ : r × a → ℂ) (U : Matrix r r ℂ) :
    resh ((U ⊗ₖ (1 : Matrix a a ℂ)) *ᵥ ψ) = resh ψ * Uᵀ := by
  ext i j
  simp [resh, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, mul_comm]

lemma pur_unitary {r : Type} [Fintype r] [DecidableEq r] (ψ : r × a → ℂ) (ρ : Matrix a a ℂ)
    (h : IsPurification ψ ρ) (U : Matrix r r ℂ) (hU : U ∈ unitaryGroup r ℂ) :
    IsPurification ((U ⊗ₖ (1 : Matrix a a ℂ)) *ᵥ ψ) ρ := by
  rw [isPurification_iff] at h ⊢
  rw [resh_kron, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ]
  have hUT : Uᵀ * (Uᵀ)ᴴ = 1 := by
    have h2 : Uᵀ ∈ unitaryGroup r ℂ := Matrix.transpose_mem_unitaryGroup_iff.mpr hU
    exact Matrix.mem_unitaryGroup_iff.mp h2
  rw [hUT, Matrix.one_mul, h]

lemma pur_smul {r : Type} [Fintype r] (ψ : r × a → ℂ) (ρ : Matrix a a ℂ)
    (h : IsPurification ψ ρ) (c : ℂ) (hc : ‖c‖ = 1) : IsPurification (c • ψ) ρ := by
  rw [isPurification_iff] at h ⊢
  have : resh (c • ψ) = c • resh ψ := by ext i j; rfl
  rw [this, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h]
  have hc' : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; simp
  rw [hc', one_smul]

lemma pur_norm {r : Type} [Fintype r] (ψ : r × a → ℂ) (ρ : Matrix a a ℂ)
    (h : IsPurification ψ ρ) : star ψ ⬝ᵥ ψ = ρ.trace := by
  rw [isPurification_iff] at h
  rw [← h]
  simp [resh, dotProduct, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, mul_comm]
  exact Finset.sum_comm


lemma rf_ge {r : Type} [Fintype r] [DecidableEq r] (ρ σ : Matrix a a ℂ)
    (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ)
    (φ ψ : r × a → ℂ) (hφ : IsPurification φ ρ) (hψ : IsPurification ψ σ) :
    ‖star φ ⬝ᵥ ψ‖ ≤ traceNorm (CFC.sqrt ρ * CFC.sqrt σ) := by
  have hG := WildeQIT.Gentle.theorem_9_2_1 ρ σ hρ hσ φ ψ hφ hψ
  have h := hG.2 (show ‖star φ ⬝ᵥ (((1 : Matrix r r ℂ) ⊗ₖ (1 : Matrix a a ℂ)) *ᵥ ψ)‖ ^ 2 ∈ _ from
    ⟨1, one_mem _, rfl⟩)
  rw [one_kronecker_one, one_mulVec] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (traceNorm_nonneg' _) two_ne_zero).mp h

lemma rf_attained {r : Type} [Fintype r] [DecidableEq r] (ρ σ : Matrix a a ℂ)
    (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ)
    (φ ψ : r × a → ℂ) (hφ : IsPurification φ ρ) (hψ : IsPurification ψ σ) :
    ∃ ψ' : r × a → ℂ, IsPurification ψ' σ ∧
      star φ ⬝ᵥ ψ' = ((traceNorm (CFC.sqrt ρ * CFC.sqrt σ) : ℝ) : ℂ) := by
  obtain ⟨U, hU, hx⟩ := (WildeQIT.Gentle.theorem_9_2_1 ρ σ hρ hσ φ ψ hφ hψ).1
  set ψ0 := (U ⊗ₖ (1 : Matrix a a ℂ)) *ᵥ ψ with hψ0def
  have hψ0 : IsPurification ψ0 σ := pur_unitary ψ σ hψ U hU
  have hn : ‖star φ ⬝ᵥ ψ0‖ = traceNorm (CFC.sqrt ρ * CFC.sqrt σ) := by
    have := (pow_left_inj₀ (traceNorm_nonneg' _) (norm_nonneg _) two_ne_zero).mp hx
    exact this.symm
  set w := star φ ⬝ᵥ ψ0 with hwdef
  by_cases hw : w = 0
  · refine ⟨ψ0, hψ0, ?_⟩
    rw [← hn, ← hwdef, hw]; simp
  · have hwn : (‖w‖ : ℂ) ≠ 0 := by
      simpa using hw
    refine ⟨(star w / (‖w‖ : ℂ)) • ψ0, pur_smul _ _ hψ0 _ ?_, ?_⟩
    · rw [norm_div, norm_star]; simp [hw]
    · rw [dotProduct_smul, smul_eq_mul, ← hwdef, ← hn]
      rw [div_mul_eq_mul_div, mul_comm (star w) w, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      field_simp
      push_cast; ring

lemma dens_norm {r : Type} [Fintype r] (ψ : r × a → ℂ) (ρ : Matrix a a ℂ)
    (hρ : IsDensityOperator ρ) (h : IsPurification ψ ρ) : star ψ ⬝ᵥ ψ = 1 := by
  rw [pur_norm ψ ρ h, hρ.2]

lemma rf_le_one (ρ σ : Matrix a a ℂ) (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    traceNorm (CFC.sqrt ρ * CFC.sqrt σ) ≤ 1 := by
  obtain ⟨ψ', hψ', he⟩ := rf_attained ρ σ hρ hσ (pur ρ) (pur σ) (pur_isPurification ρ hρ.1)
    (pur_isPurification σ hσ.1)
  have hc := cs (pur ρ) ψ'
  rw [he, dens_norm _ _ hρ (pur_isPurification ρ hρ.1), dens_norm _ _ hσ hψ'] at hc
  simp only [Complex.one_re, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hc
  nlinarith [traceNorm_nonneg' (CFC.sqrt ρ * CFC.sqrt σ)]

lemma rf_le_symm (ρ σ : Matrix a a ℂ) (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    traceNorm (CFC.sqrt ρ * CFC.sqrt σ) ≤ traceNorm (CFC.sqrt σ * CFC.sqrt ρ) := by
  obtain ⟨ψ', hψ', he⟩ := rf_attained ρ σ hρ hσ (pur ρ) (pur σ) (pur_isPurification ρ hρ.1)
    (pur_isPurification σ hσ.1)
  have h := rf_ge σ ρ hσ hρ ψ' (pur ρ) hψ' (pur_isPurification ρ hρ.1)
  rw [Matrix.star_dotProduct, norm_star, he, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (traceNorm_nonneg' _)] at h
  exact h

lemma rf_symm (ρ σ : Matrix a a ℂ) (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    traceNorm (CFC.sqrt ρ * CFC.sqrt σ) = traceNorm (CFC.sqrt σ * CFC.sqrt ρ) :=
  le_antisymm (rf_le_symm ρ σ hρ hσ) (rf_le_symm σ ρ hσ hρ)


lemma key_ineq {ι : Type} [Fintype ι] (x y z : ι → ℂ) (hx : star x ⬝ᵥ x = 1)
    (hy : star y ⬝ᵥ y = 1) (hz : star z ⬝ᵥ z = 1) :
    ‖star x ⬝ᵥ y‖ * ‖star y ⬝ᵥ z‖ -
      Real.sqrt (1 - ‖star x ⬝ᵥ y‖ ^ 2) * Real.sqrt (1 - ‖star y ⬝ᵥ z‖ ^ 2) ≤ ‖star x ⬝ᵥ z‖ := by
  set c := star y ⬝ᵥ x with hc
  set e := star y ⬝ᵥ z with he
  have hcx : star x ⬝ᵥ y = star c := by rw [hc, Matrix.star_dotProduct]
  have hzy : star z ⬝ᵥ y = star e := by rw [he, Matrix.star_dotProduct]
  set x' := x - c • y with hx'
  set z' := z - e • y with hz'
  have h1 : star x' ⬝ᵥ z' = star x ⬝ᵥ z - star c * e := by
    simp only [hx', hz', star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hy, ← he, hcx]
    ring
  have h2 : star x' ⬝ᵥ x' = 1 - star c * c := by
    simp only [hx', star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hy, hx, ← hc, hcx]
    ring
  have h3 : star z' ⬝ᵥ z' = 1 - star e * e := by
    simp only [hz', star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hy, hz, ← he, hzy]
    ring
  have hnc : ‖star x ⬝ᵥ y‖ = ‖c‖ := by rw [hcx, norm_star]
  have hsc : (star c * c).re = ‖c‖ ^ 2 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
  have hse : (star e * e).re = ‖e‖ ^ 2 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
  have hcs := cs x' z'
  rw [h1, h2, h3] at hcs
  simp only [Complex.sub_re, Complex.one_re, hsc, hse] at hcs
  rw [hnc]
  -- ‖⟨x,z⟩ - star c e‖ ≤ sqrt((1-‖c‖²)(1-‖e‖²))
  have he1 : ‖e‖ ^ 2 ≤ 1 := by
    have := cs y z
    rw [hy, hz] at this
    simpa [← he] using this
  have hb : ‖star x ⬝ᵥ z - star c * e‖ ≤ Real.sqrt (1 - ‖c‖ ^ 2) * Real.sqrt (1 - ‖e‖ ^ 2) := by
    rw [← Real.sqrt_mul' _ (by linarith : (0:ℝ) ≤ 1 - ‖e‖ ^ 2)]
    exact Real.le_sqrt_of_sq_le hcs
  have htri : ‖star c * e‖ ≤ ‖star x ⬝ᵥ z‖ + ‖star x ⬝ᵥ z - star c * e‖ := by
    have := norm_sub_le (star x ⬝ᵥ z) (star x ⬝ᵥ z - star c * e)
    simpa using this
  rw [norm_mul, norm_star] at htri
  linarith

lemma arccos_tri (p q s : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hs : p * q - Real.sqrt (1 - p ^ 2) * Real.sqrt (1 - q ^ 2) ≤ s) :
    Real.arccos s ≤ Real.arccos p + Real.arccos q := by
  have hα := Real.arccos_le_pi_div_two.mpr hp0
  have hβ := Real.arccos_le_pi_div_two.mpr hq0
  have hcos : Real.cos (Real.arccos p + Real.arccos q) =
      p * q - Real.sqrt (1 - p ^ 2) * Real.sqrt (1 - q ^ 2) := by
    rw [Real.cos_add, Real.cos_arccos (by linarith) hp1, Real.cos_arccos (by linarith) hq1,
      Real.sin_arccos, Real.sin_arccos]
  calc Real.arccos s ≤ Real.arccos (Real.cos (Real.arccos p + Real.arccos q)) :=
        Real.arccos_le_arccos (by rw [hcos]; exact hs)
    _ = Real.arccos p + Real.arccos q :=
        Real.arccos_cos (add_nonneg (Real.arccos_nonneg _) (Real.arccos_nonneg _)) (by linarith)

lemma buresAngle_eq (ρ σ : Matrix a a ℂ) :
    PlanckThermal.buresAngle ρ σ = Real.arccos (traceNorm (CFC.sqrt ρ * CFC.sqrt σ)) := by
  unfold PlanckThermal.buresAngle WildeQIT.fidelity WildeQIT.rootFidelity
  rw [Real.sqrt_sq (traceNorm_nonneg' _)]

lemma buresAngle_symm (ρ σ : Matrix a a ℂ) (hρ : IsDensityOperator ρ)
    (hσ : IsDensityOperator σ) : PlanckThermal.buresAngle ρ σ = PlanckThermal.buresAngle σ ρ := by
  rw [buresAngle_eq, buresAngle_eq, rf_symm ρ σ hρ hσ]

lemma buresAngle_triangle (ρ σ κ : Matrix a a ℂ) (hρ : IsDensityOperator ρ)
    (hσ : IsDensityOperator σ) (hκ : IsDensityOperator κ) :
    PlanckThermal.buresAngle ρ κ ≤ PlanckThermal.buresAngle ρ σ + PlanckThermal.buresAngle σ κ := by
  have pσ := pur_isPurification σ hσ.1
  obtain ⟨ψρ, hψρ, hρe⟩ := rf_attained σ ρ hσ hρ (pur σ) (pur ρ) pσ (pur_isPurification ρ hρ.1)
  obtain ⟨ψκ, hψκ, hκe⟩ := rf_attained σ κ hσ hκ (pur σ) (pur κ) pσ (pur_isPurification κ hκ.1)
  have key := key_ineq ψρ (pur σ) ψκ (dens_norm _ _ hρ hψρ) (dens_norm _ _ hσ pσ)
    (dens_norm _ _ hκ hψκ)
  have h1 : ‖star ψρ ⬝ᵥ pur σ‖ = traceNorm (CFC.sqrt σ * CFC.sqrt ρ) := by
    rw [Matrix.star_dotProduct, norm_star, hρe, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (traceNorm_nonneg' _)]
  have h2 : ‖star (pur σ) ⬝ᵥ ψκ‖ = traceNorm (CFC.sqrt σ * CFC.sqrt κ) := by
    rw [hκe, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (traceNorm_nonneg' _)]
  have h3 : ‖star ψρ ⬝ᵥ ψκ‖ ≤ traceNorm (CFC.sqrt ρ * CFC.sqrt κ) :=
    rf_ge ρ κ hρ hκ ψρ ψκ hψρ hψκ
  rw [h1, h2] at key
  have hA := arccos_tri _ _ _ (traceNorm_nonneg' _) (rf_le_one _ _ hσ hρ) (traceNorm_nonneg' _)
    (rf_le_one _ _ hσ hκ) key
  rw [buresAngle_eq, buresAngle_eq, buresAngle_eq, rf_symm ρ σ hρ hσ]
  calc Real.arccos (traceNorm (CFC.sqrt ρ * CFC.sqrt κ))
      ≤ Real.arccos ‖star ψρ ⬝ᵥ ψκ‖ := Real.arccos_le_arccos h3
    _ ≤ _ := hA


lemma rf_self (ρ : Matrix a a ℂ) (hρ : IsDensityOperator ρ) :
    traceNorm (CFC.sqrt ρ * CFC.sqrt ρ) = 1 := by
  rw [CFC.sqrt_mul_sqrt_self ρ hρ.1.nonneg]
  unfold WildeQIT.traceNorm
  have hH : ρᴴ = ρ := hρ.1.isHermitian.eq
  rw [hH, CFC.sqrt_mul_self ρ hρ.1.nonneg, hρ.2]
  simp

lemma rf_eq_one_imp (ρ σ : Matrix a a ℂ) (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ)
    (h : traceNorm (CFC.sqrt ρ * CFC.sqrt σ) = 1) : ρ = σ := by
  have pρ := pur_isPurification ρ hρ.1
  obtain ⟨ψ', hψ', he⟩ := rf_attained ρ σ hρ hσ (pur ρ) (pur σ) pρ (pur_isPurification σ hσ.1)
  rw [h] at he
  have n1 := dens_norm _ _ hρ pρ
  have n2 := dens_norm _ _ hσ hψ'
  have he' : star ψ' ⬝ᵥ pur ρ = 1 := by
    rw [show star ψ' ⬝ᵥ pur ρ = star (star (pur ρ) ⬝ᵥ ψ') by
      rw [Matrix.star_dotProduct], he]
    simp
  have hz : star (pur ρ - ψ') ⬝ᵥ (pur ρ - ψ') = 0 := by
    simp only [star_sub, sub_dotProduct, dotProduct_sub, n1, n2, he, he']
    simp only [Complex.ofReal_one]
    ring
  have heq : pur ρ = ψ' := sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp hz)
  rw [isPurification_iff] at pρ hψ'
  rw [← pρ, ← hψ', heq]

lemma rf_eq_one_iff (ρ σ : Matrix a a ℂ) (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    1 ≤ traceNorm (CFC.sqrt ρ * CFC.sqrt σ) ↔ ρ = σ := by
  constructor
  · intro h
    exact rf_eq_one_imp ρ σ hρ hσ (le_antisymm (rf_le_one ρ σ hρ hσ) h)
  · rintro rfl
    rw [rf_self ρ hρ]

lemma buresDist_eq (ρ σ : Matrix a a ℂ) :
    PlanckThermal.buresDist ρ σ = Real.sqrt (2 * (1 - traceNorm (CFC.sqrt ρ * CFC.sqrt σ))) := by
  unfold PlanckThermal.buresDist WildeQIT.fidelity WildeQIT.rootFidelity
  rw [Real.sqrt_sq (traceNorm_nonneg' _)]

lemma vec_dist_sq {ι : Type} [Fintype ι] (x y : ι → ℂ) (hx : star x ⬝ᵥ x = 1)
    (hy : star y ⬝ᵥ y = 1) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι) - WithLp.toLp 2 y‖ ^ 2 =
      2 - 2 * (star x ⬝ᵥ y).re := by
  rw [← WithLp.toLp_sub, @norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  have hyx : star y ⬝ᵥ x = star (star x ⬝ᵥ y) := by
    rw [Matrix.star_dotProduct]
  simp only [star_sub, sub_dotProduct, dotProduct_sub, hx, hy, hyx]
  simp only [Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re]
  simp only [RCLike.re_to_complex, Complex.sub_re, Complex.one_re, Complex.conj_re]
  ring

lemma buresDist_triangle (ρ σ κ : Matrix a a ℂ) (hρ : IsDensityOperator ρ)
    (hσ : IsDensityOperator σ) (hκ : IsDensityOperator κ) :
    PlanckThermal.buresDist ρ κ ≤ PlanckThermal.buresDist ρ σ + PlanckThermal.buresDist σ κ := by
  have pσ := pur_isPurification σ hσ.1
  obtain ⟨ψρ, hψρ, hρe⟩ := rf_attained σ ρ hσ hρ (pur σ) (pur ρ) pσ (pur_isPurification ρ hρ.1)
  obtain ⟨ψκ, hψκ, hκe⟩ := rf_attained σ κ hσ hκ (pur σ) (pur κ) pσ (pur_isPurification κ hκ.1)
  have nρ := dens_norm _ _ hρ hψρ
  have nσ := dens_norm _ _ hσ pσ
  have nκ := dens_norm _ _ hκ hψκ
  have h1 : ‖(WithLp.toLp 2 ψρ : EuclideanSpace ℂ (a × a)) - WithLp.toLp 2 (pur σ)‖ =
      PlanckThermal.buresDist ρ σ := by
    rw [buresDist_eq, ← Real.sqrt_sq (norm_nonneg _), vec_dist_sq _ _ nρ nσ]
    congr 1
    rw [show star ψρ ⬝ᵥ pur σ = star (star (pur σ) ⬝ᵥ ψρ) by
      rw [Matrix.star_dotProduct], hρe, rf_symm ρ σ hρ hσ]
    simp only [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_re]
    ring
  have h2 : ‖(WithLp.toLp 2 (pur σ) : EuclideanSpace ℂ (a × a)) - WithLp.toLp 2 ψκ‖ =
      PlanckThermal.buresDist σ κ := by
    rw [buresDist_eq, ← Real.sqrt_sq (norm_nonneg _), vec_dist_sq _ _ nσ nκ, hκe,
      Complex.ofReal_re]
    ring_nf
  have h3 : PlanckThermal.buresDist ρ κ ≤
      ‖(WithLp.toLp 2 ψρ : EuclideanSpace ℂ (a × a)) - WithLp.toLp 2 ψκ‖ := by
    rw [buresDist_eq, ← Real.sqrt_sq (norm_nonneg ((WithLp.toLp 2 ψρ : EuclideanSpace ℂ (a × a)) -
      WithLp.toLp 2 ψκ))]
    apply Real.sqrt_le_sqrt
    rw [vec_dist_sq _ _ nρ nκ]
    have hg := rf_ge ρ κ hρ hκ ψρ ψκ hψρ hψκ
    have hr := Complex.re_le_norm (star ψρ ⬝ᵥ ψκ)
    linarith
  calc PlanckThermal.buresDist ρ κ
      ≤ ‖(WithLp.toLp 2 ψρ : EuclideanSpace ℂ (a × a)) - WithLp.toLp 2 ψκ‖ := h3
    _ ≤ ‖(WithLp.toLp 2 ψρ : EuclideanSpace ℂ (a × a)) - WithLp.toLp 2 (pur σ)‖ +
        ‖(WithLp.toLp 2 (pur σ) : EuclideanSpace ℂ (a × a)) - WithLp.toLp 2 ψκ‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = _ := by rw [h1, h2]

end A4Bures

open PlanckThermal

namespace ChiAux

variable {d : Type} [Fintype d] [DecidableEq d]

/-- `U diag(f) U†`. -/
noncomputable def cd (U : Matrix d d ℂ) (f : d → ℂ) : Matrix d d ℂ := U * diagonal f * Uᴴ

lemma unitary_mul_conj {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) : U * Uᴴ = 1 := by
  have := Matrix.mem_unitaryGroup_iff.mp hU
  simpa [Matrix.star_eq_conjTranspose] using this

lemma conj_mul_unitary {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) : Uᴴ * U = 1 := by
  have := Matrix.mem_unitaryGroup_iff'.mp hU
  simpa [Matrix.star_eq_conjTranspose] using this

lemma cd_mul {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (f g : d → ℂ) :
    cd U f * cd U g = cd U (fun i => f i * g i) := by
  unfold cd
  calc U * diagonal f * Uᴴ * (U * diagonal g * Uᴴ)
      = U * diagonal f * (Uᴴ * U) * diagonal g * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i => f i * g i) * Uᴴ := by
        rw [conj_mul_unitary hU, Matrix.mul_one, Matrix.mul_assoc U (diagonal f),
          diagonal_mul_diagonal]

lemma cd_add (U : Matrix d d ℂ) (f g : d → ℂ) :
    cd U f + cd U g = cd U (fun i => f i + g i) := by
  unfold cd
  rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]

lemma cd_sub (U : Matrix d d ℂ) (f g : d → ℂ) :
    cd U f - cd U g = cd U (fun i => f i - g i) := by
  unfold cd
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]

lemma cd_smul (U : Matrix d d ℂ) (c : ℂ) (f : d → ℂ) :
    c • cd U f = cd U (fun i => c * f i) := by
  unfold cd
  have h : diagonal (fun i => c * f i) = c • diagonal f := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [diagonal_apply_ne _ hij]
  rw [h, Matrix.mul_smul, Matrix.smul_mul]

lemma cd_neg (U : Matrix d d ℂ) (f : d → ℂ) : -cd U f = cd U (fun i => -f i) := by
  unfold cd
  have h : diagonal (fun i => -f i) = -diagonal f := by
    rw [← diagonal_neg]
  rw [h, Matrix.mul_neg, Matrix.neg_mul]

lemma cd_conjTranspose (U : Matrix d d ℂ) (f : d → ℂ) :
    (cd U f)ᴴ = cd U (fun i => star (f i)) := by
  unfold cd
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
    Matrix.mul_assoc]
  rfl

lemma cd_trace {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (f : d → ℂ) :
    (cd U f).trace = ∑ i, f i := by
  unfold cd
  rw [Matrix.trace_mul_cycle, conj_mul_unitary hU, Matrix.one_mul, trace_diagonal]

lemma cd_exp {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (f : d → ℂ) :
    NormedSpace.exp (cd U f) = cd U (fun i => Complex.exp (f i)) := by
  unfold cd
  have hinv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv (unitary_mul_conj hU)
  have hunit : IsUnit U := ⟨⟨U, Uᴴ, unitary_mul_conj hU, conj_mul_unitary hU⟩, rfl⟩
  rw [← hinv, Matrix.exp_conj U _ hunit, Matrix.exp_diagonal, Pi.exp_def]
  congr 2
  ext i
  rw [Complex.exp_eq_exp_ℂ]

lemma gibbs_cd {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (β : ℝ) (g : d → ℝ) :
    gibbs β (cd U (fun i => (g i : ℂ))) =
      cd U (fun i => ((Real.exp (-β * g i) / ∑ j, Real.exp (-β * g j) : ℝ) : ℂ)) := by
  unfold gibbs
  have h1 : -((β : ℂ) • cd U (fun i => (g i : ℂ))) = cd U (fun i => ((-β * g i : ℝ) : ℂ)) := by
    rw [cd_smul, cd_neg]
    congr 1
    ext i
    push_cast
    ring
  rw [h1, cd_exp hU, cd_trace hU, cd_smul]
  congr 1
  ext i
  push_cast
  rw [div_eq_inv_mul]

lemma cd_nonneg (U : Matrix d d ℂ) (g : d → ℝ) (hg : ∀ i, 0 ≤ g i) :
    0 ≤ cd U (fun i => (g i : ℂ)) := by
  rw [Matrix.nonneg_iff_posSemidef]
  unfold cd
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  exact_mod_cast hg i

lemma cd_sqrt {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (g : d → ℝ) (hg : ∀ i, 0 ≤ g i) :
    CFC.sqrt (cd U (fun i => (g i : ℂ))) = cd U (fun i => ((Real.sqrt (g i) : ℝ) : ℂ)) := by
  apply CFC.sqrt_unique
  · rw [cd_mul hU]
    congr 1
    ext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hg i)]
  · exact cd_nonneg U _ (fun i => Real.sqrt_nonneg _)

lemma traceNorm_cd {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (g : d → ℝ)
    (hg : ∀ i, 0 ≤ g i) :
    WildeQIT.traceNorm (cd U (fun i => (g i : ℂ))) = ∑ i, g i := by
  unfold WildeQIT.traceNorm
  rw [cd_conjTranspose, cd_mul hU]
  have h : (fun i => star ((g i : ℂ)) * (g i : ℂ)) = fun i => ((g i * g i : ℝ) : ℂ) := by
    ext i
    simp
  rw [h, cd_sqrt hU _ (fun i => mul_self_nonneg _), cd_trace hU]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_re, Real.sqrt_mul_self (hg i)]

lemma cd_isHermitian (U : Matrix d d ℂ) (g : d → ℝ) : (cd U (fun i => (g i : ℂ))).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [cd_conjTranspose]
  congr 1
  ext i
  simp

lemma rayleigh_cd (U : Matrix d d ℂ) (g : d → ℝ) (v : d → ℂ) :
    (star v ⬝ᵥ (cd U (fun i => (g i : ℂ)) *ᵥ v)).re = ∑ i, g i * ‖(Uᴴ *ᵥ v) i‖ ^ 2 := by
  unfold cd
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have h : star v ᵥ* U = star (Uᴴ *ᵥ v) := by
    rw [Matrix.star_mulVec, conjTranspose_conjTranspose]
  rw [h]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, Complex.re_ofReal_mul]
  congr 1
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma cd_one (U : Matrix d d ℂ) (hU : U ∈ unitaryGroup d ℂ) :
    cd U (fun _ => ((1 : ℝ) : ℂ)) = 1 := by
  unfold cd
  simp only [Complex.ofReal_one]
  rw [show (diagonal fun _ : d => (1 : ℂ)) = 1 from rfl, Matrix.mul_one, unitary_mul_conj hU]

lemma unit_sum (U : Matrix d d ℂ) (hU : U ∈ unitaryGroup d ℂ) (v : d → ℂ)
    (hv : star v ⬝ᵥ v = 1) : ∑ i, ‖(Uᴴ *ᵥ v) i‖ ^ 2 = 1 := by
  have h := rayleigh_cd U (fun _ => 1) v
  rw [cd_one U hU, Matrix.one_mulVec, hv] at h
  simpa using h.symm

/-- The `i`-th column of `U`. -/
lemma col_props (U : Matrix d d ℂ) (hU : U ∈ unitaryGroup d ℂ) (i : d) :
    star (U *ᵥ Pi.single i 1) ⬝ᵥ (U *ᵥ Pi.single i 1) = 1 ∧
      Uᴴ *ᵥ (U *ᵥ Pi.single i 1) = Pi.single i 1 := by
  have h2 : Uᴴ *ᵥ (U *ᵥ Pi.single i 1) = Pi.single i 1 := by
    rw [Matrix.mulVec_mulVec, conj_mul_unitary hU, Matrix.one_mulVec]
  refine ⟨?_, h2⟩
  rw [Matrix.dotProduct_mulVec]
  have h : star (U *ᵥ Pi.single i 1) ᵥ* U = star (Pi.single i (1 : ℂ)) := by
    rw [Matrix.star_mulVec, Matrix.vecMul_vecMul, conj_mul_unitary hU, Matrix.vecMul_one]
  rw [h]
  simp [dotProduct, Pi.single_apply]

lemma rayleigh_col (U : Matrix d d ℂ) (hU : U ∈ unitaryGroup d ℂ) (g : d → ℝ) (i : d) :
    g i ∈ rayleighSet (cd U (fun i => (g i : ℂ))) := by
  obtain ⟨h1, h2⟩ := col_props U hU i
  refine ⟨U *ᵥ Pi.single i 1, h1, ?_⟩
  rw [rayleigh_cd, h2]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma seminorm_ind (U : Matrix d d ℂ) (hU : U ∈ unitaryGroup d ℂ) (I₁ : Finset d)
    (hI₁ : I₁.Nonempty) (hI₀ : I₁ᶜ.Nonempty) (c : ℝ) :
    specSeminorm (cd U (fun i => ((if i ∈ I₁ then c else 0 : ℝ) : ℂ))) = |c| := by
  obtain ⟨g, hg⟩ : ∃ g : d → ℝ, g = fun i => if i ∈ I₁ then c else 0 := ⟨_, rfl⟩
  rw [show (fun i => ((if i ∈ I₁ then c else 0 : ℝ) : ℂ)) = fun i => (g i : ℂ) by rw [hg]]
  have hval : ∀ r ∈ rayleighSet (cd U (fun i => (g i : ℂ))),
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ r = c * t := by
    rintro r ⟨v, hv, rfl⟩
    refine ⟨∑ i, (if i ∈ I₁ then 1 else 0) * ‖(Uᴴ *ᵥ v) i‖ ^ 2, ?_, ?_, ?_⟩
    · exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
    · calc ∑ i, (if i ∈ I₁ then (1 : ℝ) else 0) * ‖(Uᴴ *ᵥ v) i‖ ^ 2
            ≤ ∑ i, ‖(Uᴴ *ᵥ v) i‖ ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases hi : i ∈ I₁
              · rw [if_pos hi, one_mul]
              · rw [if_neg hi, zero_mul]; positivity
        _ = 1 := unit_sum U hU v hv
    · rw [rayleigh_cd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hg]
      beta_reduce
      split_ifs <;> ring
  obtain ⟨i₁, hi₁⟩ := hI₁
  obtain ⟨i₀, hi₀⟩ := hI₀
  have hm1 : c ∈ rayleighSet (cd U (fun i => (g i : ℂ))) := by
    have := rayleigh_col U hU g i₁
    simpa [hg, hi₁] using this
  have hm0 : (0 : ℝ) ∈ rayleighSet (cd U (fun i => (g i : ℂ))) := by
    have := rayleigh_col U hU g i₀
    have hi₀' : i₀ ∉ I₁ := Finset.mem_compl.mp hi₀
    simpa [hg, hi₀'] using this
  unfold specSeminorm lamMax lamMin
  rcases le_total 0 c with hc | hc
  · have hmax : IsGreatest (rayleighSet (cd U (fun i => (g i : ℂ)))) c := by
      refine ⟨hm1, fun r hr => ?_⟩
      obtain ⟨t, ht0, ht1, rfl⟩ := hval r hr
      nlinarith
    have hmin : IsLeast (rayleighSet (cd U (fun i => (g i : ℂ)))) 0 := by
      refine ⟨hm0, fun r hr => ?_⟩
      obtain ⟨t, ht0, ht1, rfl⟩ := hval r hr
      positivity
    rw [hmax.csSup_eq, hmin.csInf_eq, abs_of_nonneg hc, sub_zero]
  · have hmax : IsGreatest (rayleighSet (cd U (fun i => (g i : ℂ)))) 0 := by
      refine ⟨hm0, fun r hr => ?_⟩
      obtain ⟨t, ht0, ht1, rfl⟩ := hval r hr
      nlinarith
    have hmin : IsLeast (rayleighSet (cd U (fun i => (g i : ℂ)))) c := by
      refine ⟨hm1, fun r hr => ?_⟩
      obtain ⟨t, ht0, ht1, rfl⟩ := hval r hr
      nlinarith
    rw [hmax.csSup_eq, hmin.csInf_eq, abs_of_nonpos hc, zero_sub]


lemma cd_apply (U : Matrix d d ℂ) (f : d → ℂ) (i j : d) :
    cd U f i j = ∑ k, U i k * f k * star (U j k) := by
  unfold cd
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma cd_const {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (c : ℂ) :
    cd U (fun _ => c) = c • (1 : Matrix d d ℂ) := by
  unfold cd
  rw [show (diagonal fun _ : d => c) = c • (1 : Matrix d d ℂ) by
    ext i j; by_cases h : i = j
    · subst h; simp
    · simp [diagonal_apply_ne _ h, h]]
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, unitary_mul_conj hU]

lemma cd_pow {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (f : d → ℂ) (n : ℕ) :
    cd U f ^ n = cd U (fun i => f i ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    rw [cd_const hU, one_smul]
  | succ n ih =>
    rw [pow_succ, ih, cd_mul hU]
    simp only [← pow_succ]

lemma aeval_cd {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (q : Polynomial ℝ) :
    Polynomial.aeval (cd U (fun i => (p i : ℂ))) q = cd U (fun i => ((q.eval (p i) : ℝ) : ℂ)) := by
  induction q using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    simp only [Polynomial.eval_C]
    rw [cd_const hU]
    rw [show (a • (1 : Matrix d d ℂ)) = ((a : ℂ) • (1 : Matrix d d ℂ)) from by
      rw [← Complex.coe_smul]]
  | add q₁ q₂ h₁ h₂ =>
    rw [map_add, h₁, h₂, cd_add]
    congr 1
    ext i
    simp
  | monomial n a _ =>
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, cd_pow hU,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul,
      show (a • cd U fun i => (p i : ℂ) ^ (n + 1)) = ((a : ℂ) • cd U fun i => (p i : ℂ) ^ (n + 1))
        from by rw [← Complex.coe_smul], cd_smul]
    congr 1
    ext i
    simp

lemma spectrum_cd {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) :
    spectrum ℝ (cd U (fun i => (p i : ℂ))) ⊆ Set.range p := by
  intro x hx
  have hx' : (algebraMap ℝ ℂ x) ∈ spectrum ℂ (cd U (fun i => (p i : ℂ))) :=
    (spectrum.algebraMap_mem_iff ℂ).mpr hx
  have hconj : spectrum ℂ (cd U (fun i => (p i : ℂ))) =
      spectrum ℂ (diagonal (fun i => (p i : ℂ))) := by
    unfold cd
    have := Unitary.spectrum_star_right_conjugate (R := ℂ)
      (a := diagonal (fun i => (p i : ℂ))) (U := ⟨U, hU⟩)
    simpa [Matrix.star_eq_conjTranspose] using this
  rw [hconj, spectrum_diagonal] at hx'
  obtain ⟨i, hi⟩ := hx'
  refine ⟨i, ?_⟩
  have : ((p i : ℝ) : ℂ) = ((x : ℝ) : ℂ) := by simpa using hi
  exact_mod_cast this

lemma cfc_cd {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (f : ℝ → ℝ) :
    cfc f (cd U (fun i => (p i : ℂ))) = cd U (fun i => ((f (p i) : ℝ) : ℂ)) := by
  have hA : IsSelfAdjoint (cd U (fun i => (p i : ℂ))) := cd_isHermitian U p
  let S : Finset ℝ := Finset.univ.image p
  let q : Polynomial ℝ := Lagrange.interpolate S id f
  have hq : ∀ x ∈ S, q.eval x = f x := fun x hx =>
    Lagrange.eval_interpolate_at_node (r := f) (Set.injOn_id _) hx
  have hcong : (spectrum ℝ (cd U (fun i => (p i : ℂ)))).EqOn f q.eval := by
    intro x hx
    obtain ⟨i, rfl⟩ := spectrum_cd hU p hx
    exact (hq (p i) (Finset.mem_image_of_mem p (Finset.mem_univ i))).symm
  rw [cfc_congr hcong, cfc_polynomial q _ hA, aeval_cd hU]
  congr 1
  ext i
  rw [hq (p i) (Finset.mem_image_of_mem p (Finset.mem_univ i))]

lemma cd_posDef {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (hp : ∀ i, 0 < p i) :
    (cd U (fun i => (p i : ℂ))).PosDef := by
  unfold cd
  have h := Matrix.PosDef.conjTranspose_mul_mul_same (B := Uᴴ)
    (A := diagonal (fun i => (p i : ℂ)))
    (Matrix.posDef_diagonal_iff.mpr (fun i => by exact_mod_cast hp i))
    (by
      intro x y hxy
      have := congrArg (fun v => U *ᵥ v) hxy
      simpa [Matrix.mulVec_mulVec, unitary_mul_conj hU] using this)
  simpa [conjTranspose_conjTranspose] using h

lemma cd_quad_col {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (g : d → ℂ) (i : d) :
    star (U *ᵥ Pi.single i 1) ⬝ᵥ (cd U g *ᵥ (U *ᵥ Pi.single i 1)) = g i := by
  have h2 : Uᴴ *ᵥ (U *ᵥ Pi.single i 1) = Pi.single i 1 := by
    rw [Matrix.mulVec_mulVec, conj_mul_unitary hU, Matrix.one_mulVec]
  have hv : cd U g *ᵥ (U *ᵥ Pi.single i 1) = U *ᵥ (diagonal g *ᵥ Pi.single i 1) := by
    unfold cd
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h2]
  have h : star (U *ᵥ Pi.single i 1) ᵥ* U = star (Pi.single i (1 : ℂ)) := by
    rw [Matrix.star_mulVec, Matrix.vecMul_vecMul, conj_mul_unitary hU, Matrix.vecMul_one]
  rw [hv, Matrix.dotProduct_mulVec, h]
  simp [dotProduct, Pi.single_apply, mulVec_diagonal]

end ChiAux

namespace IsoAux

variable {n : Type} [Fintype n] [DecidableEq n]

lemma vmv_mulVec (a b z : n → ℂ) : vecMulVec a (star b) *ᵥ z = (star b ⬝ᵥ z) • a := by
  rw [vecMulVec_mulVec, op_smul_eq_smul]

lemma vmv_conjTranspose (a b : n → ℂ) : (vecMulVec a (star b))ᴴ = vecMulVec b (star a) := by
  rw [conjTranspose_vecMulVec, star_star]

lemma vmv_mul (a b c e : n → ℂ) :
    vecMulVec a (star b) * vecMulVec c (star e) = (star b ⬝ᵥ c) • vecMulVec a (star e) := by
  rw [vecMulVec_mul_vecMulVec]
  ext i j
  simp [vecMulVec_apply]
  ring

lemma star_dot_smul (a b : n → ℂ) (c : ℂ) : star (c • a) ⬝ᵥ b = star c * (star a ⬝ᵥ b) := by
  rw [star_smul, smul_dotProduct, smul_eq_mul]

/-- A phase rotation of one unit vector. -/
lemma phase_unitary (p : n → ℂ) (hp : star p ⬝ᵥ p = 1) (ζ : ℂ) (hζ : star ζ * ζ = 1) :
    (1 + (ζ - 1) • vecMulVec p (star p))ᴴ * (1 + (ζ - 1) • vecMulVec p (star p)) = 1 := by
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
    vmv_conjTranspose]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, vmv_mul, hp, one_smul, smul_smul]
  rw [add_assoc, ← add_smul, ← add_smul]
  have : (ζ - 1 + (star (ζ - 1) + star (ζ - 1) * (ζ - 1))) = 0 := by
    rw [star_sub, star_one]
    linear_combination hζ
  rw [this, zero_smul, add_zero]

/-- A Householder reflection is unitary. -/
lemma refl_unitary (w : n → ℂ) (hw : (star w ⬝ᵥ w).re ≠ 0) :
    (1 - ((2 / (star w ⬝ᵥ w).re : ℝ) : ℂ) • vecMulVec w (star w))ᴴ *
      (1 - ((2 / (star w ⬝ᵥ w).re : ℝ) : ℂ) • vecMulVec w (star w)) = 1 := by
  set N := (star w ⬝ᵥ w).re with hN
  have hww : star w ⬝ᵥ w = (N : ℂ) := by
    apply Complex.ext
    · simp [hN]
    · simp only [Complex.ofReal_im]
      have : (star w ⬝ᵥ w).im = 0 := by
        simp only [dotProduct, Pi.star_apply, Complex.im_sum]
        apply Finset.sum_eq_zero
        intro i _
        rw [Complex.star_def, mul_comm, Complex.mul_conj]
        simp
      exact this
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
    vmv_conjTranspose, Complex.star_def, Complex.conj_ofReal]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, vmv_mul, hww, smul_smul, smul_smul]
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hw
  have : ((2 / N : ℝ) : ℂ) * ((2 / N : ℝ) : ℂ) * (N : ℂ) = ((2 / N : ℝ) : ℂ) + ((2 / N : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  rw [this, add_smul]
  abel

/-- A unitary mapping one unit vector to another and fixing everything orthogonal to both. -/
lemma householder (p q : n → ℂ) (hp : star p ⬝ᵥ p = 1) (hq : star q ⬝ᵥ q = 1) :
    ∃ W : Matrix n n ℂ, Wᴴ * W = 1 ∧ W *ᵥ p = q ∧
      ∀ z, star p ⬝ᵥ z = 0 → star q ⬝ᵥ z = 0 → W *ᵥ z = z := by
  set c := star q ⬝ᵥ p with hc
  set ζ : ℂ := if c = 0 then 1 else star c / (‖c‖ : ℂ) with hζ
  have hζ1 : star ζ * ζ = 1 := by
    rw [hζ]
    split_ifs with h0
    · simp
    · have hn : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
      simp only [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
      rw [div_mul_div_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      field_simp
      push_cast
      ring
  have hζc : ζ * c = (‖c‖ : ℂ) := by
    rw [hζ]
    split_ifs with h0
    · rw [h0]; simp
    · have hn : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
      rw [div_mul_eq_mul_div, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      field_simp
      push_cast
      ring
  set Φ : Matrix n n ℂ := 1 + (ζ - 1) • vecMulVec p (star p) with hΦ
  have hΦu : Φᴴ * Φ = 1 := phase_unitary p hp ζ hζ1
  have hΦp : Φ *ᵥ p = ζ • p := by
    rw [hΦ, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vmv_mulVec, hp, one_smul]
    rw [sub_smul, one_smul]; abel
  have hΦz : ∀ z, star p ⬝ᵥ z = 0 → Φ *ᵥ z = z := by
    intro z hz
    rw [hΦ, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vmv_mulVec, hz, zero_smul,
      smul_zero, add_zero]
  set w := ζ • p - q with hw
  by_cases hw0 : w = 0
  · refine ⟨Φ, hΦu, ?_, fun z hz _ => hΦz z hz⟩
    rw [hΦp]
    exact sub_eq_zero.mp hw0
  · -- Householder reflection
    set N := (star w ⬝ᵥ w).re with hN
    have hpp : star (ζ • p) ⬝ᵥ (ζ • p) = 1 := by
      rw [star_dot_smul, dotProduct_smul, smul_eq_mul, hp, mul_one, hζ1]
    have hqp : star q ⬝ᵥ (ζ • p) = (‖c‖ : ℂ) := by
      rw [dotProduct_smul, smul_eq_mul, ← hc, hζc]
    have hpq : star (ζ • p) ⬝ᵥ q = (‖c‖ : ℂ) := by
      rw [Matrix.star_dotProduct, hqp, Complex.star_def, Complex.conj_ofReal]
    have hww : star w ⬝ᵥ w = ((2 - 2 * ‖c‖ : ℝ) : ℂ) := by
      rw [hw, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hpp, hpq, hqp, hq]
      push_cast; ring
    have hN' : N = 2 - 2 * ‖c‖ := by rw [hN, hww, Complex.ofReal_re]
    have hNpos : N ≠ 0 := by
      intro h0
      apply hw0
      have : star w ⬝ᵥ w = 0 := by rw [hww, ← hN', h0, Complex.ofReal_zero]
      exact dotProduct_star_self_eq_zero.mp this
    set R : Matrix n n ℂ := 1 - ((2 / N : ℝ) : ℂ) • vecMulVec w (star w) with hR
    have hRu : Rᴴ * R = 1 := refl_unitary w hNpos
    refine ⟨R * Φ, ?_, ?_, ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᴴ, hRu, Matrix.one_mul,
        hΦu]
    · rw [← Matrix.mulVec_mulVec, hΦp, hR, Matrix.sub_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, vmv_mulVec]
      have hwp : star w ⬝ᵥ (ζ • p) = ((1 - ‖c‖ : ℝ) : ℂ) := by
        rw [hw, star_sub, sub_dotProduct, hpp, hqp]; push_cast; ring
      rw [hwp, smul_smul]
      have hcoef : ((2 / N : ℝ) : ℂ) * ((1 - ‖c‖ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, hN']
        have h2 : (2 - 2 * ‖c‖ : ℝ) ≠ 0 := by rw [← hN']; exact hNpos
        have h1 : (1 - ‖c‖ : ℝ) ≠ 0 := by intro h; apply h2; linarith
        rw [show (2 / (2 - 2 * ‖c‖) * (1 - ‖c‖) : ℝ) = 1 by
          rw [div_mul_eq_mul_div, div_eq_one_iff_eq h2]; ring]
        simp
      rw [hcoef, one_smul, hw]
      abel
    · intro z hz1 hz2
      rw [← Matrix.mulVec_mulVec, hΦz z hz1, hR, Matrix.sub_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, vmv_mulVec]
      have hwz : star w ⬝ᵥ z = 0 := by
        rw [hw, star_sub, sub_dotProduct, star_dot_smul, hz1, hz2]; ring
      rw [hwz, zero_smul, smul_zero, sub_zero]


lemma dot_self_real (u : n → ℂ) : star u ⬝ᵥ u = (((star u ⬝ᵥ u).re : ℝ) : ℂ) := by
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    simp only [dotProduct, Pi.star_apply, Complex.im_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
    simp

lemma dot_self_nonneg (u : n → ℂ) : 0 ≤ (star u ⬝ᵥ u).re := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [Complex.star_def, mul_comm, Complex.mul_conj]
  simp [Complex.normSq_nonneg]

lemma iso_inner {N : Type} [Fintype N] (V : Matrix N n ℂ) (hV : Vᴴ * V = 1) (x y : n → ℂ) :
    star (V *ᵥ x) ⬝ᵥ (V *ᵥ y) = star x ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.vecMul_vecMul, hV, Matrix.vecMul_one]

lemma iso_two {N : Type} [Fintype N] [DecidableEq N] (E : Matrix N n ℂ) (hE : Eᴴ * E = 1)
    (x₁ x₂ : n → ℂ) (y₁ y₂ : N → ℂ) (hx₁ : star x₁ ⬝ᵥ x₁ = 1) (hx₂ : star x₂ ⬝ᵥ x₂ = 1)
    (hy₁ : star y₁ ⬝ᵥ y₁ = 1) (hy₂ : star y₂ ⬝ᵥ y₂ = 1) (hg : star x₁ ⬝ᵥ x₂ = star y₁ ⬝ᵥ y₂) :
    ∃ V : Matrix N n ℂ, Vᴴ * V = 1 ∧ V *ᵥ x₁ = y₁ ∧ V *ᵥ x₂ = y₂ := by
  have hEx : star (E *ᵥ x₁) ⬝ᵥ (E *ᵥ x₁) = 1 := by rw [iso_inner E hE, hx₁]
  obtain ⟨W₁, hW₁u, hW₁p, -⟩ := householder (E *ᵥ x₁) y₁ hEx hy₁
  set V₁ := W₁ * E with hV₁
  have hV₁u : V₁ᴴ * V₁ = 1 := by
    rw [hV₁, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W₁ᴴ, hW₁u,
      Matrix.one_mul, hE]
  have hV₁x : V₁ *ᵥ x₁ = y₁ := by rw [hV₁, ← Matrix.mulVec_mulVec, hW₁p]
  set g := star x₁ ⬝ᵥ x₂ with hgdef
  set u := x₂ - g • x₁ with hu
  set v := y₂ - g • y₁ with hv
  have hx2 : x₂ = g • x₁ + u := by rw [hu]; abel
  have hy2 : y₂ = g • y₁ + v := by rw [hv]; abel
  have hux : star x₁ ⬝ᵥ u = 0 := by
    rw [hu, dotProduct_sub, dotProduct_smul, hx₁, smul_eq_mul, mul_one, ← hgdef, sub_self]
  have hvy : star y₁ ⬝ᵥ v = 0 := by
    rw [hv, dotProduct_sub, dotProduct_smul, hy₁, smul_eq_mul, mul_one, ← hg, sub_self]
  have huu : star u ⬝ᵥ u = 1 - star g * g := by
    rw [hu, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hx₂]
    simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, hx₁]
    rw [← hgdef, Matrix.star_dotProduct x₂ x₁, ← hgdef]
    ring
  have hvv : star v ⬝ᵥ v = 1 - star g * g := by
    rw [hv, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hy₂]
    simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, hy₁]
    rw [Matrix.star_dotProduct y₂ y₁, ← hg]
    ring
  set u' := V₁ *ᵥ u with hu'
  have hu'y : star y₁ ⬝ᵥ u' = 0 := by rw [← hV₁x, hu', iso_inner V₁ hV₁u, hux]
  have hu'u' : star u' ⬝ᵥ u' = 1 - star g * g := by rw [hu', iso_inner V₁ hV₁u, huu]
  set s2 := (star u ⬝ᵥ u).re with hs2
  have hs2' : (star v ⬝ᵥ v).re = s2 := by rw [hs2, hvv, huu]
  by_cases hs0 : s2 = 0
  · -- `u = v = 0`
    have hu0 : u = 0 := by
      apply dotProduct_star_self_eq_zero.mp
      rw [dot_self_real u, ← hs2, hs0, Complex.ofReal_zero]
    have hv0 : v = 0 := by
      apply dotProduct_star_self_eq_zero.mp
      rw [dot_self_real v, hs2', hs0, Complex.ofReal_zero]
    refine ⟨V₁, hV₁u, hV₁x, ?_⟩
    rw [hx2, hy2, hu0, hv0, add_zero, add_zero, Matrix.mulVec_smul, hV₁x]
  · have hs2pos : 0 < s2 := lt_of_le_of_ne (dot_self_nonneg u) (Ne.symm hs0)
    set k : ℂ := (((Real.sqrt s2)⁻¹ : ℝ) : ℂ) with hk
    have hsq : 0 < Real.sqrt s2 := Real.sqrt_pos.mpr hs2pos
    have hkk : star k * k * ((s2 : ℝ) : ℂ) = 1 := by
      rw [hk, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      rw [show (Real.sqrt s2)⁻¹ * (Real.sqrt s2)⁻¹ * s2 = 1 by
        rw [← mul_inv, Real.mul_self_sqrt hs2pos.le, inv_mul_cancel₀ hs0]]
      simp
    have hu'n : star (k • u') ⬝ᵥ (k • u') = 1 := by
      rw [star_dot_smul, dotProduct_smul, smul_eq_mul, hu'u', ← huu, dot_self_real u, ← hs2]
      linear_combination hkk
    have hvn : star (k • v) ⬝ᵥ (k • v) = 1 := by
      rw [star_dot_smul, dotProduct_smul, smul_eq_mul, dot_self_real v, hs2']
      linear_combination hkk
    obtain ⟨W₂, hW₂u, hW₂p, hW₂z⟩ := householder (k • u') (k • v) hu'n hvn
    have hW₂y : W₂ *ᵥ y₁ = y₁ := by
      apply hW₂z
      · rw [star_dot_smul, Matrix.star_dotProduct u' y₁, hu'y, star_zero, mul_zero]
      · rw [star_dot_smul, Matrix.star_dotProduct v y₁, hvy, star_zero, mul_zero]
    refine ⟨W₂ * V₁, ?_, ?_, ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W₂ᴴ, hW₂u,
        Matrix.one_mul, hV₁u]
    · rw [← Matrix.mulVec_mulVec, hV₁x, hW₂y]
    · have hkne : k ≠ 0 := by
        rw [hk]; exact_mod_cast (inv_ne_zero hsq.ne')
      have hWu : W₂ *ᵥ u' = v := by
        have h1 : W₂ *ᵥ (k • u') = k • v := hW₂p
        rw [Matrix.mulVec_smul] at h1
        exact smul_right_injective _ hkne h1
      rw [← Matrix.mulVec_mulVec, hx2, Matrix.mulVec_add, Matrix.mulVec_smul, hV₁x, ← hu',
        Matrix.mulVec_add, Matrix.mulVec_smul, hW₂y, hWu, hy2]

end IsoAux

namespace E8Iso


variable {d : Type} [Fintype d] [DecidableEq d]

open ChiAux

lemma herm_spec {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    ∃ U : Matrix d d ℂ, U ∈ unitaryGroup d ℂ ∧ ∃ E : d → ℝ, H = cd U (fun i => (E i : ℂ)) := by
  refine ⟨hH.eigenvectorUnitary, hH.eigenvectorUnitary.2, hH.eigenvalues, ?_⟩
  have := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at this
  exact this

lemma exp_eigen {κ : Matrix d d ℂ} (hκ : κ.IsHermitian) (c : ℂ) (v : d → ℂ) (lam : ℝ)
    (hv : κ *ᵥ v = (lam : ℂ) • v) :
    NormedSpace.exp (c • κ) *ᵥ v = Complex.exp (c * lam) • v := by
  obtain ⟨W, hW, μ, hμ⟩ := herm_spec hκ
  have hWW : Wᴴ * W = 1 := conj_mul_unitary hW
  have hWW' : W * Wᴴ = 1 := unitary_mul_conj hW
  set a := Wᴴ *ᵥ v with ha
  have hva : v = W *ᵥ a := by rw [ha, Matrix.mulVec_mulVec, hWW', Matrix.one_mulVec]
  have hda : ∀ k, (μ k : ℂ) * a k = (lam : ℂ) * a k := by
    intro k
    have h1 := congrArg (fun x => Wᴴ *ᵥ x) hv
    rw [hμ] at h1
    unfold cd at h1
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← ha, Matrix.mulVec_mulVec, hWW,
      Matrix.one_mulVec, Matrix.mulVec_smul, ← ha] at h1
    have := congrFun h1 k
    simpa [Matrix.mulVec_diagonal] using this
  rw [hμ, cd_smul, cd_exp hW]
  unfold cd
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← ha]
  have hd : diagonal (fun i => Complex.exp (c * (μ i : ℂ))) *ᵥ a = Complex.exp (c * lam) • a := by
    ext k
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hk : a k = 0
    · rw [hk, mul_zero, mul_zero]
    · have : (μ k : ℂ) = lam := mul_right_cancel₀ hk (hda k)
      rw [this]
  rw [hd, Matrix.mulVec_smul, ← hva]

lemma eig_orth {κ : Matrix d d ℂ} (hκ : κ.IsHermitian) (u w : d → ℂ) (l₁ l₂ : ℝ)
    (hu : κ *ᵥ u = (l₁ : ℂ) • u) (hw : κ *ᵥ w = (l₂ : ℂ) • w) (hne : l₁ ≠ l₂) :
    star u ⬝ᵥ w = 0 := by
  have h1 : star u ⬝ᵥ (κ *ᵥ w) = (l₂ : ℂ) * (star u ⬝ᵥ w) := by
    rw [hw, dotProduct_smul, smul_eq_mul]
  have h2 : star u ⬝ᵥ (κ *ᵥ w) = (l₁ : ℂ) * (star u ⬝ᵥ w) := by
    rw [Matrix.dotProduct_mulVec]
    have : star u ᵥ* κ = star (κ *ᵥ u) := by
      rw [Matrix.star_mulVec, hκ.eq]
    rw [this, hu, star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
  have h3 : ((l₁ : ℂ) - l₂) * (star u ⬝ᵥ w) = 0 := by rw [sub_mul, ← h2, ← h1, sub_self]
  rcases mul_eq_zero.mp h3 with h | h
  · exfalso; apply hne; exact_mod_cast sub_eq_zero.mp h
  · exact h


lemma exp_sum_norm (t a b : ℝ) :
    ‖(Complex.exp (-(Complex.I * (t : ℂ)) * (a : ℂ)) +
        Complex.exp (-(Complex.I * (t : ℂ)) * (b : ℂ))) / 2‖ ^ 2 =
      Real.cos (t * (a - b) / 2) ^ 2 := by
  set m : ℝ := (a + b) / 2
  set δ : ℝ := t * (a - b) / 2
  have h1 : Complex.exp (-(Complex.I * (t : ℂ)) * (a : ℂ)) +
      Complex.exp (-(Complex.I * (t : ℂ)) * (b : ℂ)) =
      Complex.exp (-(Complex.I * ((t * m : ℝ) : ℂ))) * (2 * Complex.cos (δ : ℂ)) := by
    rw [Complex.cos, show (2 : ℂ) * ((Complex.exp (↑δ * Complex.I) + Complex.exp (-↑δ * Complex.I)) / 2)
      = Complex.exp (↑δ * Complex.I) + Complex.exp (-↑δ * Complex.I) by ring,
      mul_add, ← Complex.exp_add, ← Complex.exp_add, add_comm]
    congr 1
    · congr 1; simp only [m, δ]; push_cast; ring
    · congr 1; simp only [m, δ]; push_cast; ring
  rw [h1, norm_div, norm_mul, norm_mul, Complex.norm_exp]
  have hre : (-(Complex.I * ((t * m : ℝ) : ℂ))).re = 0 := by simp
  rw [hre, Real.exp_zero, one_mul, ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
  simp only [Complex.norm_ofNat]
  rw [show (2 : ℝ) * |Real.cos δ| / 2 = |Real.cos δ| by ring, sq_abs]

lemma part1 (ℏ : ℝ) (H₁ H₂ : Matrix d d ℂ) (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian)
    (hκ : specSeminorm (H₂ - H₁) ≠ 0) (up dn : d → ℂ) (hup : star up ⬝ᵥ up = 1)
    (hdn : star dn ⬝ᵥ dn = 1)
    (hupe : (H₂ - H₁) *ᵥ up = (lamMax (H₂ - H₁) : ℂ) • up)
    (hdne : (H₂ - H₁) *ᵥ dn = (lamMin (H₂ - H₁) : ℂ) • dn) (τ : ℝ) :
    star (NormedSpace.exp (-((Complex.I * (τ / ℏ : ℝ)) • (H₁ - H₁))) *ᵥ
        (((1 / Real.sqrt 2 : ℝ) : ℂ) • (up + dn))) ⬝ᵥ
      (NormedSpace.exp (-((Complex.I * (τ / ℏ : ℝ)) • (H₂ - H₁))) *ᵥ
        (((1 / Real.sqrt 2 : ℝ) : ℂ) • (up + dn))) =
    (Complex.exp (-(Complex.I * ((τ / ℏ : ℝ) : ℂ)) * (lamMax (H₂ - H₁) : ℂ)) +
        Complex.exp (-(Complex.I * ((τ / ℏ : ℝ) : ℂ)) * (lamMin (H₂ - H₁) : ℂ))) / 2 := by
  have hκh : (H₂ - H₁).IsHermitian := h₂.sub h₁
  have hne : lamMax (H₂ - H₁) ≠ lamMin (H₂ - H₁) := by
    intro h; apply hκ; unfold specSeminorm; rw [h, sub_self]
  have horth : star up ⬝ᵥ dn = 0 := eig_orth hκh up dn _ _ hupe hdne hne
  have horth' : star dn ⬝ᵥ up = 0 := by rw [Matrix.star_dotProduct, horth, star_zero]
  rw [sub_self, smul_zero, neg_zero, NormedSpace.exp_zero, Matrix.one_mulVec]
  rw [← neg_smul, Matrix.mulVec_smul, Matrix.mulVec_add,
    exp_eigen hκh _ up _ hupe, exp_eigen hκh _ dn _ hdne]
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, star_add,
    add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_smul, dotProduct_smul, hup, hdn, horth, horth']
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  rw [Complex.star_def, Complex.conj_ofReal]
  have h2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  linear_combination (Complex.exp (-(Complex.I * ((τ / ℏ : ℝ) : ℂ)) * (lamMax (H₂ - H₁) : ℂ)) +
      Complex.exp (-(Complex.I * ((τ / ℏ : ℝ) : ℂ)) * (lamMin (H₂ - H₁) : ℂ))) * h2


lemma gibbs_density [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    WildeQIT.IsDensityOperator (gibbs β H) := by
  obtain ⟨U, hU, E, rfl⟩ := herm_spec hH
  rw [gibbs_cd hU β E]
  have hZ : 0 < ∑ j, Real.exp (-β * E j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  constructor
  · exact (cd_posDef hU _ (fun i => div_pos (Real.exp_pos _) hZ)).posSemidef
  · rw [cd_trace hU, ← Complex.ofReal_sum, ← Finset.sum_div, div_self hZ.ne', Complex.ofReal_one]

/-- A purification of `ω` on the reference `m`, through an embedding `d ↪ m`. -/
noncomputable def purM {m : Type} [Fintype m] [DecidableEq m] (ι : d ↪ m) (ω : Matrix d d ℂ) :
    m × d → ℂ :=
  fun p => (CFC.sqrt ω * Matrix.of (fun k j => if ι k = j then (1 : ℂ) else 0)) p.2 p.1

lemma purM_isPurification {m : Type} [Fintype m] [DecidableEq m] (ι : d ↪ m)
    (ω : Matrix d d ℂ) (hω : ω.PosSemidef) : WildeQIT.Gentle.IsPurification (purM ι ω) ω := by
  rw [A4Bures.isPurification_iff]
  set J : Matrix d m ℂ := Matrix.of (fun k j => if ι k = j then (1 : ℂ) else 0) with hJ
  have h1 : A4Bures.resh (purM ι ω) = CFC.sqrt ω * J := by ext i j; rfl
  have hJJ : J * Jᴴ = 1 := by
    ext k k'
    simp only [hJ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hk : k = k'
    · subst hk
      rw [Finset.sum_eq_single (ι k)]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hk]
      apply Finset.sum_eq_zero
      intro j _
      by_cases h1 : ι k = j
      · have h2 : ¬ ι k' = j := fun h => hk (ι.injective (h1.trans h.symm))
        simp [h1, h2]
      · simp [h1]
  rw [h1, conjTranspose_mul, A4Bures.sqrt_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc J, hJJ, Matrix.one_mul, CFC.sqrt_mul_sqrt_self ω hω.nonneg]

/-- Swap the factors of a vector on `m × d`. -/
def swapV {m : Type} (φ : m × d → ℂ) : d × m → ℂ := fun p => φ (p.2, p.1)

lemma swapV_dot {m : Type} [Fintype m] (φ ψ : m × d → ℂ) :
    star (swapV φ) ⬝ᵥ swapV ψ = star φ ⬝ᵥ ψ := by
  simp only [dotProduct, swapV, Pi.star_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

lemma swapV_ptr {m : Type} [Fintype m] (φ : m × d → ℂ) (ω : Matrix d d ℂ)
    (h : WildeQIT.Gentle.IsPurification φ ω) :
    WildeQIT.partialTraceRight (Matrix.vecMulVec (swapV φ) (star (swapV φ))) = ω := by
  unfold WildeQIT.Gentle.IsPurification at h
  rw [← h]
  ext i j
  simp [WildeQIT.partialTraceRight, WildeQIT.partialTraceLeft, Matrix.vecMulVec_apply, swapV]

lemma iso_vmv {m : Type} [Fintype m] (V : Matrix (d × m) d ℂ) (x : d → ℂ) :
    V * Matrix.vecMulVec x (star x) * Vᴴ = Matrix.vecMulVec (V *ᵥ x) (star (V *ᵥ x)) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]


lemma exp_I_norm (t l : ℝ) :
    Complex.exp (-(Complex.I * (t : ℂ)) * (l : ℂ)) *
      (starRingEnd ℂ) (Complex.exp (-(Complex.I * (t : ℂ)) * (l : ℂ))) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp]
  have : (-(Complex.I * (t : ℂ)) * (l : ℂ)).re = 0 := by simp
  rw [this, Real.exp_zero]; norm_num

lemma psi_unit (ℏ τ : ℝ) (H₁ H₂ : Matrix d d ℂ) (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian)
    (hκ : specSeminorm (H₂ - H₁) ≠ 0) (up dn : d → ℂ) (hup : star up ⬝ᵥ up = 1)
    (hdn : star dn ⬝ᵥ dn = 1)
    (hupe : (H₂ - H₁) *ᵥ up = (lamMax (H₂ - H₁) : ℂ) • up)
    (hdne : (H₂ - H₁) *ᵥ dn = (lamMin (H₂ - H₁) : ℂ) • dn) (H : Matrix d d ℂ)
    (hH : H = H₁ ∨ H = H₂) :
    star (NormedSpace.exp (-((Complex.I * (τ / ℏ : ℝ)) • (H - H₁))) *ᵥ
        (((1 / Real.sqrt 2 : ℝ) : ℂ) • (up + dn))) ⬝ᵥ
      (NormedSpace.exp (-((Complex.I * (τ / ℏ : ℝ)) • (H - H₁))) *ᵥ
        (((1 / Real.sqrt 2 : ℝ) : ℂ) • (up + dn))) = 1 := by
  have hκh : (H₂ - H₁).IsHermitian := h₂.sub h₁
  have hne : lamMax (H₂ - H₁) ≠ lamMin (H₂ - H₁) := by
    intro h; apply hκ; unfold specSeminorm; rw [h, sub_self]
  have horth : star up ⬝ᵥ dn = 0 := eig_orth hκh up dn _ _ hupe hdne hne
  have horth' : star dn ⬝ᵥ up = 0 := by rw [Matrix.star_dotProduct, horth, star_zero]
  have h2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  rcases hH with hH | hH <;> rw [hH]
  · rw [sub_self, smul_zero, neg_zero, NormedSpace.exp_zero, Matrix.one_mulVec]
    rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, star_add,
      add_dotProduct, dotProduct_add, dotProduct_add, hup, hdn, horth, horth']
    rw [Complex.star_def, Complex.conj_ofReal]
    linear_combination 2 * h2
  · rw [← neg_smul, Matrix.mulVec_smul, Matrix.mulVec_add,
      exp_eigen hκh _ up _ hupe, exp_eigen hκh _ dn _ hdne]
    rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, star_add,
      add_dotProduct, dotProduct_add, dotProduct_add]
    simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, hup, hdn, horth, horth',
      mul_zero, mul_one, add_zero, zero_add]
    rw [Complex.star_def, Complex.conj_ofReal]
    have e1 := exp_I_norm (τ / ℏ) (lamMax (H₂ - H₁))
    have e2 := exp_I_norm (τ / ℏ) (lamMin (H₂ - H₁))
    linear_combination (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * e1 +
      (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * e2 + 2 * h2

lemma seminorm_zero' : specSeminorm (0 : Matrix d d ℂ) = 0 :=
  ((PlanckThermal.seminorm_props (d := d)).2.2.1 0 Matrix.isHermitian_zero).mpr ⟨0, by simp⟩

lemma seminorm_swap {A B : Matrix d d ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    specSeminorm (A - B) = specSeminorm (B - A) := by
  have := (PlanckThermal.seminorm_props (d := d)).1 (B - A) (hB.sub hA) (-1)
  rw [show ((-1 : ℝ) : ℂ) • (B - A) = A - B by
    rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, neg_sub]] at this
  rw [this, abs_neg, abs_one, one_mul]

end E8Iso

open PlanckThermal in
theorem solution {d : Type} [Fintype d] [DecidableEq d] (ℏ β : ℝ) (hℏ : 0 < ℏ) (hβ : 0 < β)
    (H₁ H₂ : Matrix d d ℂ) (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian)
    (hκ : specSeminorm (H₂ - H₁) ≠ 0) (up dn : d → ℂ) (hup : star up ⬝ᵥ up = 1)
    (hdn : star dn ⬝ᵥ dn = 1)
    (hupe : (H₂ - H₁) *ᵥ up = (lamMax (H₂ - H₁) : ℂ) • up)
    (hdne : (H₂ - H₁) *ᵥ dn = (lamMin (H₂ - H₁) : ℂ) • dn) :
    let ψ0 : d → ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (up + dn)
    let ψ : Matrix d d ℂ → ℝ → d → ℂ := fun H τ =>
      NormedSpace.exp (-((Complex.I * (τ / ℏ : ℝ)) • (H - H₁))) *ᵥ ψ0
    let τs : ℝ := 2 * ℏ * buresAngle (gibbs β H₁) (gibbs β H₂) / specSeminorm (H₁ - H₂)
    (∀ τ : ℝ, ‖star (ψ H₁ τ) ⬝ᵥ ψ H₂ τ‖ ^ 2 =
        Real.cos (τ * specSeminorm (H₂ - H₁) / (2 * ℏ)) ^ 2) ∧
    (∀ (m : Type) [Fintype m] [DecidableEq m], Fintype.card d ≤ Fintype.card m →
      ∃ V : Matrix (d × m) d ℂ, Vᴴ * V = 1 ∧
        WildeQIT.partialTraceRight (V * Matrix.vecMulVec (ψ H₁ τs) (star (ψ H₁ τs)) * Vᴴ) =
          gibbs β H₁ ∧
        WildeQIT.partialTraceRight (V * Matrix.vecMulVec (ψ H₂ τs) (star (ψ H₂ τs)) * Vᴴ) =
          gibbs β H₂) ∧
    ((ℏ * β : ℝ) : EReal) * chi β {H₁, H₂} 0 = (τs : EReal) := by
  intro ψ0 ψ τs
  have hκh : (H₂ - H₁).IsHermitian := h₂.sub h₁
  have hsym : specSeminorm (H₁ - H₂) = specSeminorm (H₂ - H₁) := E8Iso.seminorm_swap h₁ h₂
  have hsn : specSeminorm (H₂ - H₁) = lamMax (H₂ - H₁) - lamMin (H₂ - H₁) := rfl
  -- part (a)
  have hA : ∀ τ : ℝ, ‖star (ψ H₁ τ) ⬝ᵥ ψ H₂ τ‖ ^ 2 =
      Real.cos (τ * specSeminorm (H₂ - H₁) / (2 * ℏ)) ^ 2 := by
    intro τ
    show ‖star (NormedSpace.exp (-((Complex.I * (τ / ℏ : ℝ)) • (H₁ - H₁))) *ᵥ
        (((1 / Real.sqrt 2 : ℝ) : ℂ) • (up + dn))) ⬝ᵥ
      (NormedSpace.exp (-((Complex.I * (τ / ℏ : ℝ)) • (H₂ - H₁))) *ᵥ
        (((1 / Real.sqrt 2 : ℝ) : ℂ) • (up + dn)))‖ ^ 2 = _
    rw [E8Iso.part1 ℏ H₁ H₂ h₁ h₂ hκ up dn hup hdn hupe hdne τ, E8Iso.exp_sum_norm, hsn]
    congr 2
    field_simp
  -- densities
  haveI : Nonempty d := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [dotProduct] at hup
  have hω₁ := E8Iso.gibbs_density h₁ β
  have hω₂ := E8Iso.gibbs_density h₂ β
  set F := WildeQIT.traceNorm (CFC.sqrt (gibbs β H₁) * CFC.sqrt (gibbs β H₂)) with hF
  have hF0 : 0 ≤ F := A4Bures.traceNorm_nonneg' _
  have hF1 : F ≤ 1 := A4Bures.rf_le_one _ _ hω₁ hω₂
  have hD : buresAngle (gibbs β H₁) (gibbs β H₂) = Real.arccos F := A4Bures.buresAngle_eq _ _
  refine ⟨hA, ?_, ?_⟩
  · intro m _ _ hcard
    have hzF : ‖star (ψ H₁ τs) ⬝ᵥ ψ H₂ τs‖ = F := by
      have h := hA τs
      have harg : τs * specSeminorm (H₂ - H₁) / (2 * ℏ) = Real.arccos F := by
        show 2 * ℏ * buresAngle (gibbs β H₁) (gibbs β H₂) / specSeminorm (H₁ - H₂) *
          specSeminorm (H₂ - H₁) / (2 * ℏ) = Real.arccos F
        rw [hsym, hD]
        field_simp
      rw [harg, Real.cos_arccos (by linarith) hF1] at h
      exact (pow_left_inj₀ (norm_nonneg _) hF0 two_ne_zero).mp h
    have hψ₁ : star (ψ H₁ τs) ⬝ᵥ ψ H₁ τs = 1 :=
      E8Iso.psi_unit ℏ τs H₁ H₂ h₁ h₂ hκ up dn hup hdn hupe hdne H₁ (Or.inl rfl)
    have hψ₂ : star (ψ H₂ τs) ⬝ᵥ ψ H₂ τs = 1 :=
      E8Iso.psi_unit ℏ τs H₁ H₂ h₁ h₂ hκ up dn hup hdn hupe hdne H₂ (Or.inr rfl)
    obtain ⟨ι⟩ : Nonempty (d ↪ m) := Function.Embedding.nonempty_of_card_le hcard
    have hφ₁ := E8Iso.purM_isPurification ι (gibbs β H₁) hω₁.1
    have hφ₂ := E8Iso.purM_isPurification ι (gibbs β H₂) hω₂.1
    obtain ⟨φ₂', hφ₂', hov⟩ := A4Bures.rf_attained _ _ hω₁ hω₂ _ _ hφ₁ hφ₂
    set z := star (ψ H₁ τs) ⬝ᵥ ψ H₂ τs with hz
    set ζ : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ) with hζ
    have hζn : ‖ζ‖ = 1 := by
      rw [hζ]
      split_ifs with h0
      · simp
      · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self]
        exact norm_ne_zero_iff.mpr h0
    have hζF : ζ * (F : ℂ) = z := by
      rw [hζ]
      split_ifs with h0
      · rw [h0] at hzF
        rw [h0, one_mul, ← hzF, norm_zero, Complex.ofReal_zero]
      · rw [← hzF]
        have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
        field_simp
    have hφ₂'' := A4Bures.pur_smul _ _ hφ₂' ζ hζn
    have hgram : star (ψ H₁ τs) ⬝ᵥ ψ H₂ τs =
        star (E8Iso.swapV (E8Iso.purM ι (gibbs β H₁))) ⬝ᵥ E8Iso.swapV (ζ • φ₂') := by
      rw [E8Iso.swapV_dot, dotProduct_smul, hov, smul_eq_mul, ← hF, hζF]
    obtain ⟨j₀⟩ : Nonempty m := ⟨ι (Classical.arbitrary d)⟩
    set E : Matrix (d × m) d ℂ := Matrix.of fun p k => if p.1 = k ∧ p.2 = j₀ then 1 else 0 with hEdef
    have hE : Eᴴ * E = 1 := by
      ext k k'
      simp only [hEdef, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single j₀]
        · by_cases hk : k = k' <;> simp [hk]
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi; apply Finset.sum_eq_zero; intro j _
        have : ¬ (i = k ∧ j = j₀) := fun h => hi h.1
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hu₁ : star (E8Iso.swapV (E8Iso.purM ι (gibbs β H₁))) ⬝ᵥ
        E8Iso.swapV (E8Iso.purM ι (gibbs β H₁)) = 1 := by
      rw [E8Iso.swapV_dot]; exact A4Bures.dens_norm _ _ hω₁ hφ₁
    have hu₂ : star (E8Iso.swapV (ζ • φ₂')) ⬝ᵥ E8Iso.swapV (ζ • φ₂') = 1 := by
      rw [E8Iso.swapV_dot]; exact A4Bures.dens_norm _ _ hω₂ hφ₂''
    obtain ⟨V, hV, hV1, hV2⟩ := IsoAux.iso_two E hE _ _ _ _ hψ₁ hψ₂ hu₁ hu₂ hgram
    refine ⟨V, hV, ?_, ?_⟩
    · rw [E8Iso.iso_vmv, hV1]; exact E8Iso.swapV_ptr _ _ hφ₁
    · rw [E8Iso.iso_vmv, hV2]; exact E8Iso.swapV_ptr _ _ hφ₂''
  · -- part (c)
    have hne12 : specSeminorm (H₁ - H₂) ≠ 0 := by rw [hsym]; exact hκ
    have h11 : ¬ specSeminorm (H₁ - H₁) ≠ 0 := by rw [sub_self, E8Iso.seminorm_zero']; simp
    have h22 : ¬ specSeminorm (H₂ - H₂) ≠ 0 := by rw [sub_self, E8Iso.seminorm_zero']; simp
    have hDsym : buresAngle (gibbs β H₂) (gibbs β H₁) = buresAngle (gibbs β H₁) (gibbs β H₂) :=
      A4Bures.buresAngle_symm _ _ hω₂ hω₁
    have hchi : chi β {H₁, H₂} 0 =
        (((2 * buresAngle (gibbs β H₁) (gibbs β H₂) - 4 * 0) /
          (β * specSeminorm (H₁ - H₂)) : ℝ) : EReal) := by
      unfold chi
      simp only [iSup_insert, iSup_singleton]
      rw [iSup_neg h11, iSup_pos hne12, iSup_pos hκ, iSup_neg h22, hDsym, ← hsym]
      simp
    rw [hchi, ← EReal.coe_mul]
    congr 1
    show ℏ * β * ((2 * buresAngle (gibbs β H₁) (gibbs β H₂) - 4 * 0) /
      (β * specSeminorm (H₁ - H₂))) =
      2 * ℏ * buresAngle (gibbs β H₁) (gibbs β H₂) / specSeminorm (H₁ - H₂)
    field_simp
    ring
