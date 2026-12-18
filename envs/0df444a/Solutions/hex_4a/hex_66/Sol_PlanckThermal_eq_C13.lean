-- Prove2me | solution 1 for PlanckThermal.eq_C13
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:19:18.828586+00:00
-- url     : https://prove2.me/submissions/ccb1b905-c3fa-4729-914c-c2bac2ee927b

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic
import Definitions.hex_35.hex_67.Def_PlanckThermal_Machine
import Definitions.hex_da.hex_09.Def_PlanckThermal_ChiTilde
import Theorems.hex_51.hex_34.Thm_PlanckThermal_seminorm_props
import Theorems.hex_67.hex_7c.Thm_WildeQIT_Gentle_theorem_9_2_1

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace A5Bures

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


lemma sin_mul_le (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ Real.pi) :
    x * Real.sin y ≤ y * Real.sin x := by
  have hy0 : 0 < y := lt_of_lt_of_le hx hxy
  have hc := strictConcaveOn_sin_Icc.concaveOn
  have h := hc.2 (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_refl 0, Real.pi_pos.le⟩)
    (show y ∈ Set.Icc 0 Real.pi from ⟨hy0.le, hy⟩)
    (show (0 : ℝ) ≤ 1 - x / y by rw [sub_nonneg, div_le_one hy0]; exact hxy)
    (show (0 : ℝ) ≤ x / y by positivity) (show 1 - x / y + x / y = 1 by ring)
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, zero_add] at h
  rw [div_mul_cancel₀ x hy0.ne'] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ hy0] at h
  linarith

lemma convexOn_arccos_sq : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x => Real.arccos x ^ 2) := by
  apply MonotoneOn.convexOn_of_deriv (convex_Icc 0 1)
  · exact (Real.continuous_arccos.pow 2).continuousOn
  · rw [interior_Icc]
    intro x hx
    exact ((Real.hasDerivAt_arccos (by linarith [hx.1]) (by linarith [hx.2])).pow 2
      ).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    have hd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv (fun x => Real.arccos x ^ 2) x =
        -(2 * Real.arccos x / Real.sqrt (1 - x ^ 2)) := by
      intro x hx
      have := (Real.hasDerivAt_arccos (x := x) (by linarith [hx.1]) (by linarith [hx.2])).pow 2
      rw [show (fun x => Real.arccos x ^ 2) = Real.arccos ^ 2 from rfl, this.deriv]
      field_simp
      ring
    intro x hx y hy hxy
    rw [hd x hx, hd y hy, neg_le_neg_iff, ← Real.sin_arccos, ← Real.sin_arccos]
    have hAB : Real.arccos y ≤ Real.arccos x := Real.arccos_le_arccos hxy
    have hA0 : 0 < Real.arccos y := Real.arccos_pos.mpr hy.2
    have hB0 : 0 < Real.arccos x := Real.arccos_pos.mpr hx.2
    have hBpi : Real.arccos x ≤ Real.pi := Real.arccos_le_pi x
    have hApi2 : Real.arccos y ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hy.1.le
    have hBpi2 : Real.arccos x ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hx.1.le
    have hsA : 0 < Real.sin (Real.arccos y) :=
      Real.sin_pos_of_pos_of_lt_pi hA0 (by linarith [Real.pi_pos])
    have hsB : 0 < Real.sin (Real.arccos x) :=
      Real.sin_pos_of_pos_of_lt_pi hB0 (by linarith [Real.pi_pos])
    rw [div_le_div_iff₀ hsA hsB]
    have := sin_mul_le _ _ hA0 hAB hBpi
    linarith

/-- Two purifications glued on the reference system `Bool × a` with weights `√s`, `√t`. -/
noncomputable def glue (s t : ℝ) (φ₁ φ₂ : a × a → ℂ) : (Bool × a) × a → ℂ :=
  fun p => if p.1.1 then ((Real.sqrt s : ℝ) : ℂ) * φ₁ (p.1.2, p.2)
    else ((Real.sqrt t : ℝ) : ℂ) * φ₂ (p.1.2, p.2)

lemma glue_pur (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (φ₁ φ₂ : a × a → ℂ) (ρ₁ ρ₂ : Matrix a a ℂ)
    (h₁ : IsPurification φ₁ ρ₁) (h₂ : IsPurification φ₂ ρ₂) :
    IsPurification (glue s t φ₁ φ₂) ((s : ℂ) • ρ₁ + (t : ℂ) • ρ₂) := by
  rw [isPurification_iff] at h₁ h₂ ⊢
  rw [← h₁, ← h₂]
  have hs' : ((Real.sqrt s : ℝ) : ℂ) * star ((Real.sqrt s : ℝ) : ℂ) = (s : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hs]
  have ht' : ((Real.sqrt t : ℝ) : ℂ) * star ((Real.sqrt t : ℝ) : ℂ) = (t : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt ht]
  ext i j
  simp only [resh, glue, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum, star_mul']
  congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [← hs']
    ring
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [← ht']
    ring

lemma glue_inner (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (φ₁ φ₂ ψ₁ ψ₂ : a × a → ℂ) :
    star (glue s t φ₁ φ₂) ⬝ᵥ glue s t ψ₁ ψ₂ =
      (s : ℂ) * (star φ₁ ⬝ᵥ ψ₁) + (t : ℂ) * (star φ₂ ⬝ᵥ ψ₂) := by
  have hs' : star ((Real.sqrt s : ℝ) : ℂ) * ((Real.sqrt s : ℝ) : ℂ) = (s : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hs]
  have ht' : star ((Real.sqrt t : ℝ) : ℂ) * ((Real.sqrt t : ℝ) : ℂ) = (t : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt ht]
  simp only [dotProduct, glue, Pi.star_apply, Fintype.sum_prod_type, Fintype.sum_bool, if_true,
    Bool.false_eq_true, if_false, star_mul', Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => ?_
    rw [← hs']
    ring
  · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => ?_
    rw [← ht']
    ring

lemma mix_density (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (ρ₁ ρ₂ : Matrix a a ℂ)
    (h₁ : IsDensityOperator ρ₁) (h₂ : IsDensityOperator ρ₂) :
    IsDensityOperator ((s : ℂ) • ρ₁ + (t : ℂ) • ρ₂) := by
  refine ⟨(h₁.1.smul (by exact_mod_cast hs)).add (h₂.1.smul (by exact_mod_cast ht)), ?_⟩
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, h₁.2, h₂.2, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add, hst, Complex.ofReal_one]

lemma rf_concave (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (ρ₁ ρ₂ σ₁ σ₂ : Matrix a a ℂ) (dρ₁ : IsDensityOperator ρ₁) (dρ₂ : IsDensityOperator ρ₂)
    (dσ₁ : IsDensityOperator σ₁) (dσ₂ : IsDensityOperator σ₂) :
    s * traceNorm (CFC.sqrt ρ₁ * CFC.sqrt σ₁) + t * traceNorm (CFC.sqrt ρ₂ * CFC.sqrt σ₂) ≤
      traceNorm (CFC.sqrt ((s : ℂ) • ρ₁ + (t : ℂ) • ρ₂) *
        CFC.sqrt ((s : ℂ) • σ₁ + (t : ℂ) • σ₂)) := by
  have p₁ := pur_isPurification ρ₁ dρ₁.1
  have p₂ := pur_isPurification ρ₂ dρ₂.1
  obtain ⟨ψ₁, hψ₁, he₁⟩ := rf_attained ρ₁ σ₁ dρ₁ dσ₁ (pur ρ₁) (pur σ₁) p₁
    (pur_isPurification σ₁ dσ₁.1)
  obtain ⟨ψ₂, hψ₂, he₂⟩ := rf_attained ρ₂ σ₂ dρ₂ dσ₂ (pur ρ₂) (pur σ₂) p₂
    (pur_isPurification σ₂ dσ₂.1)
  have hP := glue_pur s t hs ht (pur ρ₁) (pur ρ₂) ρ₁ ρ₂ p₁ p₂
  have hQ := glue_pur s t hs ht ψ₁ ψ₂ σ₁ σ₂ hψ₁ hψ₂
  have hg := rf_ge _ _ (mix_density s t hs ht hst ρ₁ ρ₂ dρ₁ dρ₂)
    (mix_density s t hs ht hst σ₁ σ₂ dσ₁ dσ₂) _ _ hP hQ
  rw [glue_inner s t hs ht, he₁, he₂, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at hg
  calc s * traceNorm (CFC.sqrt ρ₁ * CFC.sqrt σ₁) + t * traceNorm (CFC.sqrt ρ₂ * CFC.sqrt σ₂)
      ≤ |s * traceNorm (CFC.sqrt ρ₁ * CFC.sqrt σ₁) + t * traceNorm (CFC.sqrt ρ₂ * CFC.sqrt σ₂)| :=
        le_abs_self _
    _ ≤ _ := hg

end A5Bures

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

/-- The SLD metric of a direction commuting with a full-rank state. -/
lemma sld_commuting {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p c : d → ℝ)
    (hp : ∀ i, 0 < p i) :
    sldMetric (cd U (fun i => (p i : ℂ))) (cd U (fun i => ((p i * c i : ℝ) : ℂ))) =
      ∑ i, p i * c i ^ 2 := by
  have hH : (cd U (fun i => (p i : ℂ))).IsHermitian := cd_isHermitian U p
  have hPD := cd_posDef hU p hp
  unfold sldMetric
  rw [dif_pos hH]
  have hW : (hH.eigenvectorUnitary : Matrix d d ℂ) ∈ unitaryGroup d ℂ := hH.eigenvectorUnitary.2
  have hspec : cd U (fun i => (p i : ℂ)) = (hH.eigenvectorUnitary : Matrix d d ℂ) *
      diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) *
        (hH.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hlam : ∀ i, 0 < hH.eigenvalues i := fun i => hPD.eigenvalues_pos i
  obtain ⟨W, hWdef⟩ : ∃ W, W = (hH.eigenvectorUnitary : Matrix d d ℂ) := ⟨_, rfl⟩
  obtain ⟨lam, hlamdef⟩ : ∃ lam, lam = hH.eigenvalues := ⟨_, rfl⟩
  rw [← hWdef, ← hlamdef]
  rw [← hWdef, ← hlamdef] at hspec
  rw [← hWdef] at hW
  rw [← hlamdef] at hlam
  have hWW : Wᴴ * W = 1 := conj_mul_unitary hW
  have hWW' : W * Wᴴ = 1 := unitary_mul_conj hW
  set Γ := Wᴴ * cd U (fun i => ((c i : ℝ) : ℂ)) * W with hΓ
  have hΛ : Wᴴ * cd U (fun i => (p i : ℂ)) * W = diagonal (fun i => ((lam i : ℝ) : ℂ)) := by
    rw [hspec]
    calc Wᴴ * (W * diagonal (fun i => ((lam i : ℝ) : ℂ)) * Wᴴ) * W
        = (Wᴴ * W) * diagonal (fun i => ((lam i : ℝ) : ℂ)) * (Wᴴ * W) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hWW, Matrix.one_mul, Matrix.mul_one]
  have hA1 : cd U (fun i => ((p i * c i : ℝ) : ℂ)) =
      cd U (fun i => (p i : ℂ)) * cd U (fun i => ((c i : ℝ) : ℂ)) := by
    rw [cd_mul hU]; congr 1; ext i; push_cast; ring
  have hA2 : cd U (fun i => ((p i * c i : ℝ) : ℂ)) =
      cd U (fun i => ((c i : ℝ) : ℂ)) * cd U (fun i => (p i : ℂ)) := by
    rw [cd_mul hU]; congr 1; ext i; push_cast; ring
  have hB1 : Wᴴ * cd U (fun i => ((p i * c i : ℝ) : ℂ)) * W =
      diagonal (fun i => ((lam i : ℝ) : ℂ)) * Γ := by
    rw [hA1, ← hΛ, hΓ]
    calc Wᴴ * (cd U (fun i => (p i : ℂ)) * cd U (fun i => ((c i : ℝ) : ℂ))) * W
        = Wᴴ * cd U (fun i => (p i : ℂ)) * (W * Wᴴ) * cd U (fun i => ((c i : ℝ) : ℂ)) * W := by
          rw [hWW']; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hB2 : Wᴴ * cd U (fun i => ((p i * c i : ℝ) : ℂ)) * W =
      Γ * diagonal (fun i => ((lam i : ℝ) : ℂ)) := by
    rw [hA2, ← hΛ, hΓ]
    calc Wᴴ * (cd U (fun i => ((c i : ℝ) : ℂ)) * cd U (fun i => (p i : ℂ))) * W
        = Wᴴ * cd U (fun i => ((c i : ℝ) : ℂ)) * (W * Wᴴ) * cd U (fun i => (p i : ℂ)) * W := by
          rw [hWW']; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  -- termwise identity
  have hterm : ∀ i j, (if lam i + lam j = 0 then (0 : ℝ) else
      2 * ‖(Wᴴ * cd U (fun i => ((p i * c i : ℝ) : ℂ)) * W) i j‖ ^ 2 / (lam i + lam j)) =
      lam i * ‖Γ i j‖ ^ 2 := by
    intro i j
    have hne : lam i + lam j ≠ 0 := (add_pos (hlam i) (hlam j)).ne'
    rw [if_neg hne]
    have e1 : (Wᴴ * cd U (fun i => ((p i * c i : ℝ) : ℂ)) * W) i j = (lam i : ℂ) * Γ i j := by
      rw [hB1, Matrix.diagonal_mul]
    have e2 : (Wᴴ * cd U (fun i => ((p i * c i : ℝ) : ℂ)) * W) i j = Γ i j * (lam j : ℂ) := by
      rw [hB2, Matrix.mul_diagonal]
    by_cases hg : Γ i j = 0
    · rw [e1, hg]; simp
    · have hij : lam i = lam j := by
        have := e1.symm.trans e2
        have h2 : ((lam i : ℂ) - (lam j : ℂ)) * Γ i j = 0 := by linear_combination this
        rcases mul_eq_zero.mp h2 with h3 | h3
        · exact_mod_cast sub_eq_zero.mp h3
        · exact absurd h3 hg
      rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hlam i), ← hij]
      have := hlam i
      field_simp
      ring
  simp only [hterm]
  -- Σ_i Σ_j λ_i ‖Γ_ij‖² = Re Tr(Λ Γ Γᴴ) = Σ p c²
  have htrace : (Matrix.trace (diagonal (fun i => ((lam i : ℝ) : ℂ)) * Γ * Γᴴ)).re =
      ∑ i, ∑ j, lam i * ‖Γ i j‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, Complex.re_ofReal_mul, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  rw [← htrace]
  have hprod : diagonal (fun i => ((lam i : ℝ) : ℂ)) * Γ * Γᴴ =
      Wᴴ * (cd U (fun i => ((p i * c i * c i : ℝ) : ℂ))) * W := by
    rw [← hΛ, hΓ, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      cd_conjTranspose]
    have hc : (fun i => star ((c i : ℝ) : ℂ)) = fun i => ((c i : ℝ) : ℂ) := by ext i; simp
    rw [hc]
    have : cd U (fun i => ((p i * c i * c i : ℝ) : ℂ)) =
        cd U (fun i => (p i : ℂ)) * cd U (fun i => ((c i : ℝ) : ℂ)) *
          cd U (fun i => ((c i : ℝ) : ℂ)) := by
      rw [cd_mul hU, cd_mul hU]; congr 1; ext i; push_cast; ring
    rw [this]
    calc Wᴴ * cd U (fun i => (p i : ℂ)) * W * (Wᴴ * cd U (fun i => ((c i : ℝ) : ℂ)) * W) *
          (Wᴴ * (cd U (fun i => ((c i : ℝ) : ℂ)) * W))
        = Wᴴ * cd U (fun i => (p i : ℂ)) * (W * Wᴴ) * cd U (fun i => ((c i : ℝ) : ℂ)) *
            (W * Wᴴ) * cd U (fun i => ((c i : ℝ) : ℂ)) * W := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hWW']; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hprod, Matrix.trace_mul_cycle, hWW', Matrix.one_mul, cd_trace hU, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_re]
  ring

lemma matDeriv_cd (U : Matrix d d ℂ) (q : d → ℝ → ℝ) (q' : d → ℝ)
    (h : ∀ k, HasDerivAt (q k) (q' k) 0) :
    matDeriv (fun θ => cd U (fun k => ((q k θ : ℝ) : ℂ))) 0 = cd U (fun k => ((q' k : ℝ) : ℂ)) := by
  ext i j
  unfold matDeriv
  rw [Matrix.of_apply]
  simp only [cd_apply]
  apply HasDerivAt.deriv
  apply HasDerivAt.fun_sum
  intro k _
  exact (((h k).ofReal_comp).const_mul (U i k)).mul_const (star (U j k))

lemma qfi_ind {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (hp : ∀ i, 0 < p i)
    (hsum : ∑ i, p i = 1) (I : Finset d) :
    qfi (expFam (-(cfc Real.log (cd U (fun i => (p i : ℂ)))))
      (cd U (fun i => ((if i ∈ I then 1 else 0 : ℝ) : ℂ)))) 0 =
      (∑ i ∈ I, p i) * (1 - ∑ i ∈ I, p i) := by
  rw [cfc_cd hU p Real.log, cd_neg]
  obtain ⟨ind, hind⟩ : ∃ ind : d → ℝ, ind = fun i => if i ∈ I then 1 else 0 := ⟨_, rfl⟩
  rw [show (fun i => ((if i ∈ I then 1 else 0 : ℝ) : ℂ)) = fun i => ((ind i : ℝ) : ℂ) by
    rw [hind]]
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ → ℝ, Z = fun θ => ∑ j, p j * Real.exp (-θ * ind j) := ⟨_, rfl⟩
  have hZpos : ∀ θ, 0 < Z θ := by
    intro θ
    rw [hZ]
    have hne : (Finset.univ : Finset d).Nonempty := by
      by_contra hcon
      rw [Finset.not_nonempty_iff_eq_empty] at hcon
      rw [hcon, Finset.sum_empty] at hsum
      exact zero_ne_one hsum
    exact Finset.sum_pos (fun j _ => mul_pos (hp j) (Real.exp_pos _)) hne
  have hfam : ∀ θ : ℝ, expFam (cd U (fun i => -((Real.log (p i) : ℝ) : ℂ)))
      (cd U (fun i => ((ind i : ℝ) : ℂ))) θ =
      cd U (fun i => ((p i * Real.exp (-θ * ind i) / Z θ : ℝ) : ℂ)) := by
    intro θ
    unfold expFam
    have h1 : cd U (fun i => -((Real.log (p i) : ℝ) : ℂ)) + (θ : ℂ) • cd U (fun i => ((ind i : ℝ) : ℂ)) =
        cd U (fun i => ((-Real.log (p i) + θ * ind i : ℝ) : ℂ)) := by
      rw [cd_smul, cd_add]
      congr 1
      ext i
      push_cast
      ring
    rw [h1, gibbs_cd hU]
    have h2 : ∀ i, Real.exp (-1 * (-Real.log (p i) + θ * ind i)) = p i * Real.exp (-θ * ind i) := by
      intro i
      rw [show -1 * (-Real.log (p i) + θ * ind i) = Real.log (p i) + -θ * ind i by ring,
        Real.exp_add, Real.exp_log (hp i)]
    simp only [h2, hZ]
  unfold qfi
  rw [show expFam (cd U (fun i => -((Real.log (p i) : ℝ) : ℂ))) (cd U (fun i => ((ind i : ℝ) : ℂ))) =
    fun θ => cd U (fun i => ((p i * Real.exp (-θ * ind i) / Z θ : ℝ) : ℂ)) from funext hfam]
  have hZ0 : Z 0 = 1 := by
    rw [hZ]; simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]; exact hsum
  -- derivative
  have hderZ : HasDerivAt Z (∑ j, p j * (Real.exp (-0 * ind j) * (-1 * ind j))) 0 := by
    rw [hZ]
    apply HasDerivAt.fun_sum
    intro j _
    exact ((((hasDerivAt_id (0 : ℝ)).neg).mul_const (ind j)).exp).const_mul (p j)
  have hderq : ∀ k, HasDerivAt (fun θ => p k * Real.exp (-θ * ind k) / Z θ)
      (p k * (∑ j ∈ I, p j - ind k)) 0 := by
    intro k
    have hnum : HasDerivAt (fun θ => p k * Real.exp (-θ * ind k))
        (p k * (Real.exp (-0 * ind k) * (-1 * ind k))) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).neg).mul_const (ind k)).exp).const_mul (p k)
    refine (hnum.div hderZ (hZpos 0).ne').congr_deriv ?_
    rw [hZ0]
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, one_pow, div_one, one_mul]
    have hP : ∑ j, p j * (-1 * ind j) = -(∑ j ∈ I, p j) := by
      have h3 : ∀ j, p j * (-1 * ind j) = -(if j ∈ I then p j else 0) := by
        intro j; rw [hind]; dsimp only; split_ifs <;> ring
      simp only [h3, Finset.sum_neg_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hP]
    ring
  rw [matDeriv_cd U _ _ hderq]
  beta_reduce
  have hq0 : (fun i => ((p i * Real.exp (-(0 : ℝ) * ind i) / Z 0 : ℝ) : ℂ)) = fun i => (p i : ℂ) := by
    ext i
    rw [hZ0]
    simp
  rw [hq0]
  rw [show (fun k => ((p k * (∑ j ∈ I, p j - ind k) : ℝ) : ℂ)) =
    fun k => ((p k * (∑ j ∈ I, p j - ind k) : ℝ) : ℂ) from rfl]
  rw [sld_commuting hU p (fun k => ∑ j ∈ I, p j - ind k) hp]
  -- Σ p_k (P - ind_k)² = P (1 - P)
  have hind2 : ∀ k, ind k ^ 2 = ind k := by
    intro k; rw [hind]; dsimp only; split_ifs <;> norm_num
  have hsumind : ∑ k, p k * ind k = ∑ j ∈ I, p j := by
    rw [hind]
    simp only [mul_ite, mul_one, mul_zero]
    simp [Finset.sum_ite_mem]
  have : ∀ k, p k * (∑ j ∈ I, p j - ind k) ^ 2 =
      (∑ j ∈ I, p j) ^ 2 * p k - 2 * (∑ j ∈ I, p j) * (p k * ind k) + p k * ind k := by
    intro k
    have h := hind2 k
    calc p k * (∑ j ∈ I, p j - ind k) ^ 2
        = (∑ j ∈ I, p j) ^ 2 * p k - 2 * (∑ j ∈ I, p j) * (p k * ind k) + p k * ind k ^ 2 := by
          ring
      _ = _ := by rw [h]
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
    hsumind]
  ring

section DerivBound

noncomputable local instance instNRmat : NormedRing (Matrix d d ℂ) := Matrix.linftyOpNormedRing
noncomputable local instance instNAmat : NormedAlgebra ℂ (Matrix d d ℂ) :=
  Matrix.linftyOpNormedAlgebra

lemma entry_le_norm (M : Matrix d d ℂ) (i j : d) : ‖M i j‖ ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : ‖M i j‖₊ ≤ ∑ k, ‖M i k‖₊ :=
    Finset.single_le_sum (f := fun k => ‖M i k‖₊) (fun k _ => zero_le) (Finset.mem_univ j)
  have h2 : ∑ k, ‖M i k‖₊ ≤ (Finset.univ : Finset d).sup fun i => ∑ k, ‖M i k‖₊ :=
    Finset.le_sup (f := fun i => ∑ k, ‖M i k‖₊) (Finset.mem_univ i)
  have h3 := h1.trans h2
  exact_mod_cast h3

lemma norm_le_of_entries (M : Matrix d d ℂ) (K : ℝ) (hK : 0 ≤ K) (h : ∀ i j, ‖M i j‖ ≤ K) :
    ‖M‖ ≤ Fintype.card d * K := by
  rw [Matrix.linfty_opNorm_def]
  have hB : 0 ≤ (Fintype.card d : ℝ) * K := by positivity
  have hsup : ((Finset.univ : Finset d).sup fun i => ∑ k, ‖M i k‖₊) ≤
      ((Fintype.card d : ℝ) * K).toNNReal := by
    apply Finset.sup_le
    intro i _
    rw [Real.le_toNNReal_iff_coe_le hB, NNReal.coe_sum]
    calc ∑ k, (‖M i k‖₊ : ℝ) = ∑ k, ‖M i k‖ := rfl
      _ ≤ ∑ _k : d, K := Finset.sum_le_sum fun k _ => h i k
      _ = Fintype.card d * K := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc (((Finset.univ : Finset d).sup fun i => ∑ k, ‖M i k‖₊ : NNReal) : ℝ)
      ≤ (((Fintype.card d : ℝ) * K).toNNReal : ℝ) := NNReal.coe_le_coe.mpr hsup
    _ = _ := Real.coe_toNNReal _ hB

lemma deriv_bound {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (hp : ∀ i, 0 < p i)
    (hsum : ∑ i, p i = 1) :
    ∃ K : ℝ, ∀ Y : Matrix d d ℂ, (∀ i j, ‖Y i j‖ ≤ (Fintype.card d : ℝ)) →
      ∀ i j, ‖(matDeriv (expFam (cd U (fun i => -((Real.log (p i) : ℝ) : ℂ))) Y) 0) i j‖ ≤ K := by
  obtain ⟨X, hX⟩ : ∃ X, X = cd U (fun i => -((Real.log (p i) : ℝ) : ℂ)) := ⟨_, rfl⟩
  rw [← hX]
  have hE0 : NormedSpace.exp (-X) = cd U (fun i => (p i : ℂ)) := by
    rw [hX, cd_neg, cd_exp hU]
    congr 1
    ext i
    rw [neg_neg, ← Complex.ofReal_exp, Real.exp_log (hp i)]
  have hT0 : Matrix.trace (NormedSpace.exp (-X)) = 1 := by
    rw [hE0, cd_trace hU]; exact_mod_cast hsum
  have hL0 := ((NormedSpace.exp_analytic (𝕂 := ℂ) (-X)).differentiableAt).hasFDerivAt
  have hL := hL0.restrictScalars ℝ
  let ent : d → d → (Matrix d d ℂ →L[ℝ] ℂ) := fun i j =>
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
  let tr : Matrix d d ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap d ℝ ℂ)
  set c : ℝ := (Fintype.card d : ℝ) with hc
  obtain ⟨G, hG⟩ : ∃ G : d → d → Matrix d d ℂ,
      G = fun k l => fderiv ℂ NormedSpace.exp (-X) (Matrix.single k l 1) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ i, ∑ j, ∑ k, ∑ l, ‖G k l i j‖ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ∑ i, ∑ j, ‖cd U (fun i => (p i : ℂ)) i j‖ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => norm_nonneg _
  have hR0 : 0 ≤ R := by
    rw [hR]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  refine ⟨c * (c * M) * R + c * M, ?_⟩
  intro Y hY i j
  -- derivative of the exponent path
  have hγ : HasDerivAt (fun θ : ℝ => -(X + (θ : ℂ) • Y)) (-((1 : ℂ) • Y)) 0 :=
    ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).smul_const Y |>.const_add X).neg
  have hγ0 : -(X + ((0 : ℝ) : ℂ) • Y) = -X := by simp
  have hL' : HasFDerivAt NormedSpace.exp ((fderiv ℂ NormedSpace.exp (-X)).restrictScalars ℝ)
      (-(X + ((0 : ℝ) : ℂ) • Y)) := by
    rw [hγ0]; exact hL
  set E' := ((fderiv ℂ NormedSpace.exp (-X)).restrictScalars ℝ) (-((1 : ℂ) • Y)) with hE'
  have hE : HasDerivAt (fun θ : ℝ => NormedSpace.exp (-(X + (θ : ℂ) • Y))) E' 0 :=
    hL'.comp_hasDerivAt (0 : ℝ) hγ
  have hT : HasDerivAt (fun θ : ℝ => Matrix.trace (NormedSpace.exp (-(X + (θ : ℂ) • Y))))
      (Matrix.trace E') 0 :=
    (tr.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hE)
  have hEij : HasDerivAt (fun θ : ℝ => NormedSpace.exp (-(X + (θ : ℂ) • Y)) i j) (E' i j) 0 :=
    ((ent i j).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hE)
  have hT0' : Matrix.trace (NormedSpace.exp (-(X + ((0 : ℝ) : ℂ) • Y))) ≠ 0 := by
    rw [hγ0, hT0]; exact one_ne_zero
  have hg := (hT.fun_inv hT0').mul hEij
  have hfun : (fun θ : ℝ => expFam X Y θ i j) = fun θ : ℝ =>
      (Matrix.trace (NormedSpace.exp (-(X + (θ : ℂ) • Y))))⁻¹ *
        NormedSpace.exp (-(X + (θ : ℂ) • Y)) i j := by
    funext θ
    simp [expFam, gibbs, Matrix.smul_apply]
  have hderiv : (matDeriv (expFam X Y) 0) i j =
      -Matrix.trace E' / Matrix.trace (NormedSpace.exp (-(X + ((0 : ℝ) : ℂ) • Y))) ^ 2 *
          NormedSpace.exp (-(X + ((0 : ℝ) : ℂ) • Y)) i j +
        (Matrix.trace (NormedSpace.exp (-(X + ((0 : ℝ) : ℂ) • Y))))⁻¹ * E' i j := by
    unfold matDeriv
    rw [Matrix.of_apply, hfun]
    exact hg.deriv
  rw [hderiv, hγ0, hT0, hE0]
  simp only [one_pow, div_one, inv_one, one_mul]
  -- expand E' in the matrix-unit basis
  have hYsum : -((1 : ℂ) • Y) = ∑ k, ∑ l, (-Y k l) • Matrix.single k l (1 : ℂ) := by
    rw [one_smul]
    conv_lhs => rw [Matrix.matrix_eq_sum_single Y]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
    ext a b
    simp only [Matrix.neg_apply, Matrix.single_apply]
    split_ifs <;> simp
  have hE'ij : ∀ a b, E' a b = ∑ k, ∑ l, (-Y k l) * G k l a b := by
    intro a b
    rw [hE', ContinuousLinearMap.coe_restrictScalars', hYsum, map_sum]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hG]
  have hE'b : ∀ a b, ‖E' a b‖ ≤ c * M := by
    intro a b
    rw [hE'ij]
    calc ‖∑ k, ∑ l, (-Y k l) * G k l a b‖ ≤ ∑ k, ∑ l, ‖(-Y k l) * G k l a b‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => norm_sum_le _ _)
      _ ≤ ∑ k, ∑ l, c * ‖G k l a b‖ := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
          rw [norm_mul, norm_neg]
          exact mul_le_mul_of_nonneg_right (hY k l) (norm_nonneg _)
      _ = c * ∑ k, ∑ l, ‖G k l a b‖ := by simp only [Finset.mul_sum]
      _ ≤ c * M := by
          apply mul_le_mul_of_nonneg_left _ hc0
          have h1 : ∑ k, ∑ l, ‖G k l a b‖ ≤ ∑ j, ∑ k, ∑ l, ‖G k l a j‖ :=
            Finset.single_le_sum (f := fun j => ∑ k, ∑ l, ‖G k l a j‖)
              (fun j _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => norm_nonneg _)
              (Finset.mem_univ b)
          have h2 : ∑ j, ∑ k, ∑ l, ‖G k l a j‖ ≤ M := by
            rw [hM]
            exact Finset.single_le_sum (f := fun i => ∑ j, ∑ k, ∑ l, ‖G k l i j‖)
              (fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
                Finset.sum_nonneg fun l _ => norm_nonneg _) (Finset.mem_univ a)
          exact h1.trans h2
  have hTn : ‖Matrix.trace E'‖ ≤ c * (c * M) := by
    unfold Matrix.trace
    calc ‖∑ k, Matrix.diag E' k‖ ≤ ∑ k, ‖Matrix.diag E' k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : d, c * M := Finset.sum_le_sum fun k _ => hE'b k k
      _ = c * (c * M) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hρij : ‖cd U (fun i => (p i : ℂ)) i j‖ ≤ R := by
    have h1 : ‖cd U (fun i => (p i : ℂ)) i j‖ ≤ ∑ b, ‖cd U (fun i => (p i : ℂ)) i b‖ :=
      Finset.single_le_sum (f := fun b => ‖cd U (fun i => (p i : ℂ)) i b‖)
        (fun b _ => norm_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ b, ‖cd U (fun i => (p i : ℂ)) i b‖ ≤ R := by
      rw [hR]
      exact Finset.single_le_sum (f := fun a => ∑ b, ‖cd U (fun i => (p i : ℂ)) a b‖)
        (fun a _ => Finset.sum_nonneg fun b _ => norm_nonneg _) (Finset.mem_univ i)
    exact h1.trans h2
  calc ‖-Matrix.trace E' * cd U (fun i => (p i : ℂ)) i j + E' i j‖
      ≤ ‖Matrix.trace E'‖ * ‖cd U (fun i => (p i : ℂ)) i j‖ + ‖E' i j‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_neg]
    _ ≤ c * (c * M) * R + c * M := by
        have h2 : 0 ≤ ‖cd U (fun i => (p i : ℂ)) i j‖ := norm_nonneg _
        have := hE'b i j
        nlinarith [norm_nonneg (Matrix.trace E')]

end DerivBound

lemma unitary_entry_le {V : Matrix d d ℂ} (hV : V ∈ unitaryGroup d ℂ) (a b : d) : ‖V a b‖ ≤ 1 := by
  have h := congrFun (congrFun (conj_mul_unitary hV) b) b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
  have h2 : ∑ x, ‖V x b‖ ^ 2 = 1 := by
    have := congrArg Complex.re h
    rw [Complex.re_sum] at this
    simp only [Complex.one_re] at this
    rw [← this]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have h3 : ‖V a b‖ ^ 2 ≤ 1 := by
    rw [← h2]
    exact Finset.single_le_sum (f := fun x => ‖V x b‖ ^ 2) (fun x _ => sq_nonneg _)
      (Finset.mem_univ a)
  nlinarith [norm_nonneg (V a b)]

lemma rayleigh_bounds (V : Matrix d d ℂ) (hV : V ∈ unitaryGroup d ℂ) (μ : d → ℝ) (k0 k1 : d)
    (h0 : ∀ k, μ k0 ≤ μ k) (h1 : ∀ k, μ k ≤ μ k1) :
    IsLeast (rayleighSet (cd V (fun i => (μ i : ℂ)))) (μ k0) ∧
      IsGreatest (rayleighSet (cd V (fun i => (μ i : ℂ)))) (μ k1) := by
  refine ⟨⟨rayleigh_col V hV μ k0, ?_⟩, ⟨rayleigh_col V hV μ k1, ?_⟩⟩
  · rintro r ⟨v, hv, rfl⟩
    rw [rayleigh_cd]
    calc μ k0 = ∑ i, μ k0 * ‖(Vᴴ *ᵥ v) i‖ ^ 2 := by rw [← Finset.mul_sum, unit_sum V hV v hv, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h0 i) (sq_nonneg _)
  · rintro r ⟨v, hv, rfl⟩
    rw [rayleigh_cd]
    calc ∑ i, μ i * ‖(Vᴴ *ᵥ v) i‖ ^ 2 ≤ ∑ i, μ k1 * ‖(Vᴴ *ᵥ v) i‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h1 i) (sq_nonneg _)
      _ = μ k1 := by rw [← Finset.mul_sum, unit_sum V hV v hv, mul_one]

lemma reduce_dir (X : Matrix d d ℂ) (hX : X.IsHermitian) (X' : Matrix d d ℂ) (hX' : X'.IsHermitian)
    (hsn : specSeminorm X' = 1) :
    ∃ Y : Matrix d d ℂ, (∀ i j, ‖Y i j‖ ≤ (Fintype.card d : ℝ)) ∧ expFam X X' = expFam X Y := by
  have hspec0 : X' = (hX'.eigenvectorUnitary : Matrix d d ℂ) *
      diagonal (fun i => ((hX'.eigenvalues i : ℝ) : ℂ)) *
        (hX'.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
    have := hX'.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hV : (hX'.eigenvectorUnitary : Matrix d d ℂ) ∈ unitaryGroup d ℂ := hX'.eigenvectorUnitary.2
  obtain ⟨V, hVdef⟩ : ∃ V, V = (hX'.eigenvectorUnitary : Matrix d d ℂ) := ⟨_, rfl⟩
  obtain ⟨μ, hμdef⟩ : ∃ μ, μ = hX'.eigenvalues := ⟨_, rfl⟩
  rw [← hVdef, ← hμdef] at hspec0
  rw [← hVdef] at hV
  have hspec : X' = cd V (fun i => (μ i : ℂ)) := hspec0
  -- d is nonempty
  have hne : (Finset.univ : Finset d).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    have hemp : rayleighSet X' = ∅ := by
      ext r
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨v, hv, -⟩
      have : star v ⬝ᵥ v = 0 := by
        simp [dotProduct, hcon]
      rw [this] at hv
      exact zero_ne_one hv
    unfold specSeminorm lamMax lamMin at hsn
    rw [hemp, Real.sSup_empty, Real.sInf_empty] at hsn
    norm_num at hsn
  obtain ⟨k0, -, hk0⟩ := Finset.exists_min_image Finset.univ μ hne
  obtain ⟨k1, -, hk1⟩ := Finset.exists_max_image Finset.univ μ hne
  have hb := rayleigh_bounds V hV μ k0 k1 (fun k => hk0 k (Finset.mem_univ k))
    (fun k => hk1 k (Finset.mem_univ k))
  have hgap : μ k1 - μ k0 = 1 := by
    rw [hspec] at hsn
    unfold specSeminorm lamMax lamMin at hsn
    rw [hb.2.csSup_eq, hb.1.csInf_eq] at hsn
    exact hsn
  refine ⟨cd V (fun i => ((μ i - μ k0 : ℝ) : ℂ)), ?_, ?_⟩
  · intro i j
    rw [cd_apply]
    calc ‖∑ k, V i k * ((μ k - μ k0 : ℝ) : ℂ) * star (V j k)‖
        ≤ ∑ k, ‖V i k * ((μ k - μ k0 : ℝ) : ℂ) * star (V j k)‖ := norm_sum_le _ _
      _ ≤ ∑ _k : d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
          have e1 := unitary_entry_le hV i k
          have e2 := unitary_entry_le hV j k
          have e3 : |μ k - μ k0| ≤ 1 := by
            rw [abs_le]
            constructor
            · linarith [hk0 k (Finset.mem_univ k)]
            · linarith [hk1 k (Finset.mem_univ k)]
          have := norm_nonneg (V i k)
          have := norm_nonneg (V j k)
          have := abs_nonneg (μ k - μ k0)
          calc ‖V i k‖ * |μ k - μ k0| * ‖V j k‖ ≤ 1 * 1 * 1 := by gcongr
            _ = 1 := by ring
      _ = (Fintype.card d : ℝ) := by simp
  · funext θ
    unfold expFam
    have hX'Y : X' = cd V (fun i => ((μ i - μ k0 : ℝ) : ℂ)) + ((μ k0 : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
      rw [hspec, ← cd_const hV, cd_add]
      congr 1
      ext i
      push_cast
      ring
    have hHerm : (X + (θ : ℂ) • cd V (fun i => ((μ i - μ k0 : ℝ) : ℂ))).IsHermitian := by
      apply hX.add
      rw [cd_smul]
      have : (fun i => (θ : ℂ) * ((μ i - μ k0 : ℝ) : ℂ)) = fun i => ((θ * (μ i - μ k0) : ℝ) : ℂ) := by
        ext i; push_cast; ring
      rw [this]
      exact cd_isHermitian V _
    have := (PlanckThermal.seminorm_props (d := d)).2.2.2 1 (θ * μ k0) _ hHerm
    rw [← this, hX'Y]
    congr 1
    rw [smul_add, smul_smul, add_assoc]
    congr 2
    push_cast
    ring

lemma sld_bound {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (hp : ∀ i, 0 < p i)
    (K : ℝ) : ∃ C : ℝ, ∀ A : Matrix d d ℂ, (∀ i j, ‖A i j‖ ≤ K) →
      sldMetric (cd U (fun i => (p i : ℂ))) A ≤ C := by
  have hH : (cd U (fun i => (p i : ℂ))).IsHermitian := cd_isHermitian U p
  have hPD := cd_posDef hU p hp
  have hW : (hH.eigenvectorUnitary : Matrix d d ℂ) ∈ unitaryGroup d ℂ := hH.eigenvectorUnitary.2
  have hlam : ∀ i, 0 < hH.eigenvalues i := fun i => hPD.eigenvalues_pos i
  set c : ℝ := (Fintype.card d : ℝ)
  refine ⟨∑ i, ∑ j, 2 * (K * (c * c)) ^ 2 / (hH.eigenvalues i + hH.eigenvalues j), ?_⟩
  intro A hA
  unfold sldMetric
  rw [dif_pos hH]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hne : hH.eigenvalues i + hH.eigenvalues j ≠ 0 := (add_pos (hlam i) (hlam j)).ne'
  have hpos : 0 < hH.eigenvalues i + hH.eigenvalues j := add_pos (hlam i) (hlam j)
  rw [if_neg hne]
  apply div_le_div_of_nonneg_right _ hpos.le
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  have hK0 : 0 ≤ K := by
    by_contra hneg
    push Not at hneg
    obtain ⟨a⟩ : Nonempty d := ⟨i⟩
    have := hA a a
    linarith [norm_nonneg (A a a)]
  have hent : ‖(((hH.eigenvectorUnitary : Matrix d d ℂ))ᴴ * A *
      (hH.eigenvectorUnitary : Matrix d d ℂ)) i j‖ ≤ K * (c * c) := by
    simp only [Matrix.mul_apply]
    calc ‖∑ l, (∑ k, ((hH.eigenvectorUnitary : Matrix d d ℂ))ᴴ i k * A k l) *
          (hH.eigenvectorUnitary : Matrix d d ℂ) l j‖
        ≤ ∑ l, ∑ k, ‖((hH.eigenvectorUnitary : Matrix d d ℂ))ᴴ i k‖ * ‖A k l‖ *
            ‖(hH.eigenvectorUnitary : Matrix d d ℂ) l j‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [norm_mul]
          calc ‖∑ k, ((hH.eigenvectorUnitary : Matrix d d ℂ))ᴴ i k * A k l‖ *
                ‖(hH.eigenvectorUnitary : Matrix d d ℂ) l j‖
              ≤ (∑ k, ‖((hH.eigenvectorUnitary : Matrix d d ℂ))ᴴ i k * A k l‖) *
                ‖(hH.eigenvectorUnitary : Matrix d d ℂ) l j‖ :=
                mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)
            _ = _ := by rw [Finset.sum_mul]; simp only [norm_mul]
      _ ≤ ∑ _l : d, ∑ _k : d, K := by
          refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun k _ => ?_
          have e1 : ‖((hH.eigenvectorUnitary : Matrix d d ℂ))ᴴ i k‖ ≤ 1 := by
            rw [Matrix.conjTranspose_apply, norm_star]; exact unitary_entry_le hW k i
          have e2 := unitary_entry_le hW l j
          have := norm_nonneg (((hH.eigenvectorUnitary : Matrix d d ℂ))ᴴ i k)
          have := norm_nonneg (A k l)
          calc ‖((hH.eigenvectorUnitary : Matrix d d ℂ))ᴴ i k‖ * ‖A k l‖ *
                ‖(hH.eigenvectorUnitary : Matrix d d ℂ) l j‖ ≤ 1 * K * 1 := by
                gcongr
                exact hA k l
            _ = K := by ring
      _ = K * (c * c) := by simp [Finset.sum_const, Finset.card_univ]; ring
  have h0 := norm_nonneg ((((hH.eigenvectorUnitary : Matrix d d ℂ))ᴴ * A *
      (hH.eigenvectorUnitary : Matrix d d ℂ)) i j)
  exact pow_le_pow_left₀ h0 hent 2

lemma chiSet_bdd {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (hp : ∀ i, 0 < p i)
    (hsum : ∑ i, p i = 1) :
    BddAbove {x : ℝ | ∃ X' : Matrix d d ℂ, X'.IsHermitian ∧ specSeminorm X' = 1 ∧
      x = Real.sqrt (qfi (expFam (-(cfc Real.log (cd U (fun i => (p i : ℂ))))) X') 0)} := by
  rw [cfc_cd hU p Real.log, cd_neg]
  obtain ⟨K, hK⟩ := deriv_bound hU p hp hsum
  obtain ⟨C, hC⟩ := sld_bound hU p hp K
  refine ⟨Real.sqrt C, ?_⟩
  rintro x ⟨X', hX', hsn, rfl⟩
  have hXH : (cd U (fun i => -((Real.log (p i) : ℝ) : ℂ))).IsHermitian := by
    have : (fun i => -((Real.log (p i) : ℝ) : ℂ)) = fun i => ((-Real.log (p i) : ℝ) : ℂ) := by
      ext i; push_cast; ring
    rw [this]; exact cd_isHermitian U _
  obtain ⟨Y, hYb, hYeq⟩ := reduce_dir _ hXH X' hX' hsn
  unfold qfi
  rw [hYeq]
  have h0 : expFam (cd U (fun i => -((Real.log (p i) : ℝ) : ℂ))) Y 0 = cd U (fun i => (p i : ℂ)) := by
    unfold expFam
    rw [Complex.ofReal_zero, zero_smul, add_zero]
    have : (fun i => -((Real.log (p i) : ℝ) : ℂ)) = fun i => ((-Real.log (p i) : ℝ) : ℂ) := by
      ext i; push_cast; ring
    rw [this, gibbs_cd hU]
    congr 1
    ext i
    have h2 : ∀ j, Real.exp (-1 * -Real.log (p j)) = p j := by
      intro j; rw [show -1 * -Real.log (p j) = Real.log (p j) by ring, Real.exp_log (hp j)]
    simp only [h2, hsum, div_one]
  rw [h0]
  exact Real.sqrt_le_sqrt (hC _ (hK Y hYb))

/-- The diagonal bound `√(P(1−P)) ≤ χ̃(ρ)` for a full-rank `ρ = U diag(p) U†` and any coarse
graining `I`. -/
lemma chi_lower {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (hp : ∀ i, 0 < p i)
    (hsum : ∑ i, p i = 1) (I : Finset d) :
    Real.sqrt ((∑ i ∈ I, p i) * (1 - ∑ i ∈ I, p i)) ≤ chiTildeRho (cd U (fun i => (p i : ℂ))) := by
  unfold chiTildeRho
  by_cases hI : I.Nonempty ∧ Iᶜ.Nonempty
  · obtain ⟨hI₁, hI₀⟩ := hI
    apply le_csSup (chiSet_bdd hU p hp hsum)
    refine ⟨cd U (fun i => ((if i ∈ I then 1 else 0 : ℝ) : ℂ)), cd_isHermitian U _, ?_, ?_⟩
    · rw [seminorm_ind U hU I hI₁ hI₀ 1, abs_one]
    · rw [qfi_ind hU p hp hsum I]
  · -- P (1 - P) = 0
    have hP : (∑ i ∈ I, p i) * (1 - ∑ i ∈ I, p i) = 0 := by
      rcases not_and_or.mp hI with h | h
      · rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [h, Finset.sum_empty, zero_mul]
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h
        rw [h, hsum, sub_self, mul_zero]
    rw [hP, Real.sqrt_zero]
    apply Real.sSup_nonneg
    rintro x ⟨X', -, -, rfl⟩
    exact Real.sqrt_nonneg _

section PairDeriv

noncomputable local instance instNRmat2 : NormedRing (Matrix d d ℂ) := Matrix.linftyOpNormedRing
noncomputable local instance instNAmat2 : NormedAlgebra ℂ (Matrix d d ℂ) :=
  Matrix.linftyOpNormedAlgebra

/-- The symmetric pair of matrix units `|a⟩⟨b| + |b⟩⟨a|`. -/
def pm (a b : d) : Matrix d d ℂ := Matrix.single a b 1 + Matrix.single b a 1

lemma pm_apply (a b i j : d) :
    pm a b i j = (if a = i ∧ b = j then 1 else 0) + (if b = i ∧ a = j then 1 else 0) := by
  simp [pm, Matrix.single_apply]

/-- The divided difference of `exp`. -/
noncomputable def gdd (x y : ℝ) : ℝ :=
  if x = y then Real.exp x else (Real.exp x - Real.exp y) / (x - y)

lemma hasDerivAt_path (A C : Matrix d d ℂ) :
    HasDerivAt (fun θ : ℝ => A + (θ : ℂ) • C) C 0 := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).smul_const C).const_add A
  exact h.congr_deriv (by simp)

lemma hasDerivAt_exp_path (A C : Matrix d d ℂ) :
    HasDerivAt (fun θ : ℝ => NormedSpace.exp (A + (θ : ℂ) • C))
      (fderiv ℂ NormedSpace.exp A C) 0 := by
  have hL0 := ((NormedSpace.exp_analytic (𝕂 := ℂ) A).differentiableAt).hasFDerivAt
  have hL := hL0.restrictScalars ℝ
  have hγ := hasDerivAt_path A C
  have hγ0 : A + ((0 : ℝ) : ℂ) • C = A := by simp
  have hL' : HasFDerivAt NormedSpace.exp ((fderiv ℂ NormedSpace.exp A).restrictScalars ℝ)
      (A + ((0 : ℝ) : ℂ) • C) := by
    rw [hγ0]; exact hL
  exact hL'.comp_hasDerivAt (0 : ℝ) hγ

lemma conjU_mul {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (X Y : Matrix d d ℂ) :
    Uᴴ * (X * Y) * U = (Uᴴ * X * U) * (Uᴴ * Y * U) := by
  have hUU' : U * Uᴴ = 1 := unitary_mul_conj hU
  calc Uᴴ * (X * Y) * U = Uᴴ * X * (U * Uᴴ) * Y * U := by
        rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

lemma conjU_cd {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (f : d → ℂ) :
    Uᴴ * cd U f * U = diagonal f := by
  have hUU : Uᴴ * U = 1 := conj_mul_unitary hU
  unfold cd
  calc Uᴴ * (U * diagonal f * Uᴴ) * U = (Uᴴ * U) * diagonal f * (Uᴴ * U) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hUU, Matrix.one_mul, Matrix.mul_one]

lemma conjU_pm {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (M : Matrix d d ℂ) :
    Uᴴ * (U * M * Uᴴ) * U = M := by
  have hUU : Uᴴ * U = 1 := conj_mul_unitary hU
  calc Uᴴ * (U * M * Uᴴ) * U = (Uᴴ * U) * M * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hUU, Matrix.one_mul, Matrix.mul_one]

lemma fderiv_exp_pair {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (α : d → ℝ) (a b : d)
    (hab : a ≠ b) :
    fderiv ℂ NormedSpace.exp (cd U (fun i => (α i : ℂ))) (U * pm a b * Uᴴ) =
      U * (((gdd (α a) (α b) : ℝ) : ℂ) • pm a b) * Uᴴ := by
  obtain ⟨A, hA⟩ : ∃ A, A = cd U (fun i => (α i : ℂ)) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = U * pm a b * Uᴴ := ⟨_, rfl⟩
  rw [← hA, ← hC]
  obtain ⟨D, hD⟩ : ∃ D, D = fderiv ℂ NormedSpace.exp A C := ⟨_, rfl⟩
  rw [← hD]
  have hF : HasDerivAt (fun θ : ℝ => NormedSpace.exp (A + (θ : ℂ) • C)) D 0 := by
    rw [hD]; exact hasDerivAt_exp_path A C
  have hUU : Uᴴ * U = 1 := conj_mul_unitary hU
  have hUU' : U * Uᴴ = 1 := unitary_mul_conj hU
  have hE0 : NormedSpace.exp A = cd U (fun i => ((Real.exp (α i) : ℝ) : ℂ)) := by
    rw [hA, cd_exp hU]
    congr 1
    ext i
    rw [Complex.ofReal_exp]
  suffices hs : Uᴴ * D * U = ((gdd (α a) (α b) : ℝ) : ℂ) • pm a b by
    calc D = U * (Uᴴ * D * U) * Uᴴ := by
          calc D = (U * Uᴴ) * D * (U * Uᴴ) := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
            _ = _ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hs]
  have hCd : Uᴴ * C * U = pm a b := by rw [hC]; exact conjU_pm hU _
  have hAd : Uᴴ * A * U = diagonal (fun i => (α i : ℂ)) := by rw [hA]; exact conjU_cd hU _
  have hEd : Uᴴ * NormedSpace.exp A * U = diagonal (fun i => ((Real.exp (α i) : ℝ) : ℂ)) := by
    rw [hE0]; exact conjU_cd hU _
  by_cases heq : α a = α b
  · -- commuting case
    have hdiag_comm : diagonal (fun i => (α i : ℂ)) * pm a b = pm a b * diagonal (fun i => (α i : ℂ)) := by
      ext i j
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal, pm_apply]
      by_cases h1 : a = i ∧ b = j
      · obtain ⟨rfl, rfl⟩ := h1
        have h2 : ¬ (b = a ∧ a = b) := fun h => hab h.2
        simp [h2, heq]
      · by_cases h2 : b = i ∧ a = j
        · obtain ⟨rfl, rfl⟩ := h2
          simp [h1, heq]
        · simp [h1, h2]
    have hcomm : Commute A C := by
      show A * C = C * A
      have e1 : A * C = U * (diagonal (fun i => (α i : ℂ)) * pm a b) * Uᴴ := by
        rw [hA, hC]; unfold cd
        calc U * diagonal (fun i => (α i : ℂ)) * Uᴴ * (U * pm a b * Uᴴ)
            = U * diagonal (fun i => (α i : ℂ)) * (Uᴴ * U) * pm a b * Uᴴ := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      have e2 : C * A = U * (pm a b * diagonal (fun i => (α i : ℂ))) * Uᴴ := by
        rw [hA, hC]; unfold cd
        calc U * pm a b * Uᴴ * (U * diagonal (fun i => (α i : ℂ)) * Uᴴ)
            = U * pm a b * (Uᴴ * U) * diagonal (fun i => (α i : ℂ)) * Uᴴ := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [e1, e2, hdiag_comm]
    have hF2 : HasDerivAt (fun θ : ℝ => NormedSpace.exp (A + (θ : ℂ) • C))
        (NormedSpace.exp A * C) 0 := by
      have h1 : (fun θ : ℝ => NormedSpace.exp (A + (θ : ℂ) • C)) =
          fun θ : ℝ => NormedSpace.exp A * NormedSpace.exp ((θ : ℂ) • C) := by
        funext θ
        exact Matrix.exp_add_of_commute _ _ (hcomm.smul_right _)
      rw [h1]
      have h0 := hasDerivAt_exp_path (0 : Matrix d d ℂ) C
      have hz : fderiv ℂ NormedSpace.exp (0 : Matrix d d ℂ) = 1 :=
        (hasFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := Matrix d d ℂ)).fderiv
      rw [hz] at h0
      have h3 := h0.const_mul (NormedSpace.exp A)
      simp only [zero_add] at h3
      exact h3
    have hDeq : D = NormedSpace.exp A * C := hF.unique hF2
    rw [hDeq, conjU_mul hU, hEd, hCd]
    ext i j
    rw [Matrix.diagonal_mul, pm_apply, Matrix.smul_apply, pm_apply]
    unfold gdd
    rw [if_pos heq]
    by_cases h1 : a = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := h1
      simp
    · by_cases h2 : b = i ∧ a = j
      · obtain ⟨rfl, rfl⟩ := h2
        simp [h1, heq]
      · simp [h1, h2]
  · -- non-commuting case
    -- (i) the commutation identity
    have hγ := hasDerivAt_path A C
    have hcomθ : (fun θ : ℝ => (A + (θ : ℂ) • C) * NormedSpace.exp (A + (θ : ℂ) • C)) =
        fun θ : ℝ => NormedSpace.exp (A + (θ : ℂ) • C) * (A + (θ : ℂ) • C) := by
      funext θ
      exact ((Commute.refl (A + (θ : ℂ) • C)).exp_right).eq
    have hl := hγ.fun_mul hF
    have hr := hF.fun_mul hγ
    rw [hcomθ] at hl
    have hid := hl.unique hr
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at hid
    -- hid : C * exp A + A * D = D * A + exp A * C
    have hid' : pm a b * diagonal (fun i => ((Real.exp (α i) : ℝ) : ℂ)) +
        diagonal (fun i => (α i : ℂ)) * (Uᴴ * D * U) =
        (Uᴴ * D * U) * diagonal (fun i => (α i : ℂ)) +
          diagonal (fun i => ((Real.exp (α i) : ℝ) : ℂ)) * pm a b := by
      have := congrArg (fun M => Uᴴ * M * U) hid
      simp only [Matrix.mul_add, Matrix.add_mul] at this
      rw [conjU_mul hU, conjU_mul hU, conjU_mul hU, conjU_mul hU, hCd, hAd, hEd] at this
      exact this
    -- (ii) sign flips
    have hflip : ∀ c : d, (Uᴴ * D * U) = -(diagonal (fun i => if i = c then (-1 : ℂ) else 1) *
        (Uᴴ * D * U) * diagonal (fun i => if i = c then (-1 : ℂ) else 1)) ∨ ¬ (c = a ∨ c = b) := by
      intro c
      by_cases hc : c = a ∨ c = b
      · left
        set S : Matrix d d ℂ := cd U (fun i => if i = c then (-1 : ℂ) else 1) with hS
        have hSS : S * S = 1 := by
          rw [hS, cd_mul hU]
          rw [show (fun i => (if i = c then (-1 : ℂ) else 1) * (if i = c then (-1 : ℂ) else 1)) =
            fun _ => (1 : ℂ) by ext i; split_ifs <;> norm_num]
          rw [cd_const hU, one_smul]
        have hSinv : S⁻¹ = S := Matrix.inv_eq_right_inv hSS
        have hSunit : IsUnit S := ⟨⟨S, S, hSS, hSS⟩, rfl⟩
        have hSA : S * A * S = A := by
          rw [hS, hA, cd_mul hU, cd_mul hU]
          congr 1
          ext i
          split_ifs <;> ring
        have hSC : S * C * S = -C := by
          have : Uᴴ * (S * C * S) * U = -(pm a b) := by
            rw [conjU_mul hU, conjU_mul hU, hCd, hS, conjU_cd hU]
            ext i j
            rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply, pm_apply]
            rcases hc with rfl | rfl
            · by_cases h1 : c = i ∧ b = j
              · obtain ⟨rfl, rfl⟩ := h1
                simp [hab, Ne.symm hab]
              · by_cases h2 : b = i ∧ c = j
                · obtain ⟨rfl, rfl⟩ := h2
                  simp [hab, Ne.symm hab]
                · simp [h1, h2]
            · by_cases h1 : a = i ∧ c = j
              · obtain ⟨rfl, rfl⟩ := h1
                simp [hab, Ne.symm hab]
              · by_cases h2 : c = i ∧ a = j
                · obtain ⟨rfl, rfl⟩ := h2
                  simp [hab, Ne.symm hab]
                · simp [h1, h2]
          calc S * C * S = U * (Uᴴ * (S * C * S) * U) * Uᴴ := by
                calc S * C * S = (U * Uᴴ) * (S * C * S) * (U * Uᴴ) := by
                      rw [hUU', Matrix.one_mul, Matrix.mul_one]
                  _ = _ := by simp only [Matrix.mul_assoc]
            _ = -C := by
                rw [this, hC, Matrix.mul_neg, Matrix.neg_mul]
        have hfun : (fun θ : ℝ => NormedSpace.exp (A + ((-θ : ℝ) : ℂ) • C)) =
            fun θ : ℝ => S * NormedSpace.exp (A + (θ : ℂ) • C) * S := by
          funext θ
          have h1 : A + ((-θ : ℝ) : ℂ) • C = S * (A + (θ : ℂ) • C) * S⁻¹ := by
            rw [hSinv, Matrix.mul_add, Matrix.add_mul, hSA, Matrix.mul_smul, Matrix.smul_mul, hSC]
            push_cast
            rw [neg_smul, smul_neg]
          rw [h1, Matrix.exp_conj S _ hSunit, hSinv]
        have hneg : HasDerivAt (fun θ : ℝ => NormedSpace.exp (A + ((-θ : ℝ) : ℂ) • C)) (-D) 0 := by
          have h0 : HasDerivAt (fun θ : ℝ => NormedSpace.exp (A + (θ : ℂ) • C)) D (-(0 : ℝ)) := by
            rw [neg_zero]; exact hF
          refine (h0.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_deriv ?_
          simp
        have hconj := (hF.const_mul S).mul_const S
        rw [hfun] at hneg
        have hDS := hneg.unique hconj
        -- -D = S * D * S
        have := congrArg (fun M => Uᴴ * M * U) hDS
        rw [conjU_mul hU, conjU_mul hU, hS, conjU_cd hU] at this
        rw [Matrix.mul_neg, Matrix.neg_mul] at this
        rw [← this, neg_neg]
      · right; exact hc
    ext i j
    rw [Matrix.smul_apply, pm_apply, smul_eq_mul]
    have hid_ij := congrFun (congrFun hid' i) j
    simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, pm_apply] at hid_ij
    unfold gdd
    rw [if_neg heq]
    have hne' : (α a : ℂ) - (α b : ℂ) ≠ 0 := by
      intro h; apply heq; exact_mod_cast sub_eq_zero.mp h
    by_cases h1 : a = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := h1
      have h2 : ¬ (b = a ∧ a = b) := fun h => hab h.2
      simp only [and_self, if_true, h2, if_false, add_zero, mul_one] at hid_ij ⊢
      push_cast at hid_ij ⊢
      field_simp
      linear_combination hid_ij
    · by_cases h2 : b = i ∧ a = j
      · obtain ⟨rfl, rfl⟩ := h2
        simp only [h1, and_self, if_true, if_false, zero_add, mul_one] at hid_ij ⊢
        have hne'' : (α b : ℂ) - (α a : ℂ) ≠ 0 := by
          intro h; apply heq; exact_mod_cast (sub_eq_zero.mp h).symm
        push_cast at hid_ij ⊢
        field_simp
        linear_combination -hid_ij
      · simp only [h1, h2, if_false, add_zero, mul_zero]
        -- off-pair entries vanish by a sign flip
        by_cases hib : i ≠ b ∧ j ≠ b
        · rcases hflip b with hf | hf
          · have := congrFun (congrFun hf i) j
            simp only [Matrix.neg_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
              if_neg hib.1, if_neg hib.2, one_mul, mul_one] at this
            linear_combination this / 2
          · exact absurd (Or.inr rfl) hf
        · have hia : i ≠ a ∧ j ≠ a := by
            push Not at hib
            constructor
            · intro hia
              subst hia
              by_cases hjb : j = b
              · exact h1 ⟨rfl, hjb.symm⟩
              · have := hib (fun h => hab h)
                exact hjb this
            · intro hja
              subst hja
              by_cases hib' : i = b
              · exact h2 ⟨hib'.symm, rfl⟩
              · exact hab ((hib hib').symm ▸ rfl)
          rcases hflip a with hf | hf
          · have := congrFun (congrFun hf i) j
            simp only [Matrix.neg_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
              if_neg hia.1, if_neg hia.2, one_mul, mul_one] at this
            linear_combination this / 2
          · exact absurd (Or.inl rfl) hf

end PairDeriv

lemma conj_both {W : Matrix d d ℂ} (hW : W ∈ unitaryGroup d ℂ) (Z : Matrix d d ℂ) :
    W * (Wᴴ * Z * W) * Wᴴ = Z := by
  have h1 : W * Wᴴ = 1 := unitary_mul_conj hW
  calc W * (Wᴴ * Z * W) * Wᴴ = (W * Wᴴ) * Z * (W * Wᴴ) := by simp only [Matrix.mul_assoc]
    _ = Z := by rw [h1, Matrix.one_mul, Matrix.mul_one]

/-- Basis independence of the SLD metric of a full-rank state `ρ = U diag(p) U†`. -/
lemma sld_basis {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (hp : ∀ i, 0 < p i)
    (M : Matrix d d ℂ) :
    sldMetric (cd U (fun i => (p i : ℂ))) (U * M * Uᴴ) =
      ∑ k, ∑ l, 2 * ‖M k l‖ ^ 2 / (p k + p l) := by
  have hH : (cd U (fun i => (p i : ℂ))).IsHermitian := cd_isHermitian U p
  have hPD := cd_posDef hU p hp
  unfold sldMetric
  rw [dif_pos hH]
  have hW : (hH.eigenvectorUnitary : Matrix d d ℂ) ∈ unitaryGroup d ℂ := hH.eigenvectorUnitary.2
  have hspec : cd U (fun i => (p i : ℂ)) = (hH.eigenvectorUnitary : Matrix d d ℂ) *
      diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) *
        (hH.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hlam : ∀ i, 0 < hH.eigenvalues i := fun i => hPD.eigenvalues_pos i
  obtain ⟨W, hWdef⟩ : ∃ W, W = (hH.eigenvectorUnitary : Matrix d d ℂ) := ⟨_, rfl⟩
  obtain ⟨lam, hlamdef⟩ : ∃ lam, lam = hH.eigenvalues := ⟨_, rfl⟩
  rw [← hWdef, ← hlamdef]
  rw [← hWdef, ← hlamdef] at hspec
  rw [← hWdef] at hW
  rw [← hlamdef] at hlam
  have hWW : Wᴴ * W = 1 := conj_mul_unitary hW
  have hWW' : W * Wᴴ = 1 := unitary_mul_conj hW
  set ρ := cd U (fun i => (p i : ℂ)) with hρ
  set Aop := U * M * Uᴴ with hAop
  set B := Wᴴ * Aop * W with hB
  have hden : ∀ i j, (lam i : ℂ) + lam j ≠ 0 := by
    intro i j h
    have : lam i + lam j = 0 := by exact_mod_cast h
    linarith [hlam i, hlam j]
  have hdenp : ∀ k l, (p k : ℂ) + p l ≠ 0 := by
    intro k l h
    have : p k + p l = 0 := by exact_mod_cast h
    linarith [hp k, hp l]
  have hsum1 : (∑ i, ∑ j, (if lam i + lam j = 0 then (0 : ℝ) else
      2 * ‖B i j‖ ^ 2 / (lam i + lam j))) = ∑ i, ∑ j, 2 * ‖B i j‖ ^ 2 / (lam i + lam j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [if_neg (by linarith [hlam i, hlam j])]
  rw [hsum1]
  let Y' : Matrix d d ℂ := Matrix.of fun i j => 2 * B i j / ((lam i : ℂ) + lam j)
  let Yt : Matrix d d ℂ := Matrix.of fun k l => 2 * M k l / ((p k : ℂ) + p l)
  have hY1 : ρ * (U * Yt * Uᴴ) + (U * Yt * Uᴴ) * ρ = (2 : ℂ) • Aop := by
    have e : ρ * (U * Yt * Uᴴ) + (U * Yt * Uᴴ) * ρ =
        U * (diagonal (fun i => (p i : ℂ)) * Yt + Yt * diagonal (fun i => (p i : ℂ))) * Uᴴ := by
      rw [hρ]; unfold cd
      have hUU : Uᴴ * U = 1 := conj_mul_unitary hU
      simp only [Matrix.mul_add, Matrix.add_mul]
      congr 1
      · calc U * diagonal (fun i => (p i : ℂ)) * Uᴴ * (U * Yt * Uᴴ)
            = U * diagonal (fun i => (p i : ℂ)) * (Uᴴ * U) * Yt * Uᴴ := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      · calc U * Yt * Uᴴ * (U * diagonal (fun i => (p i : ℂ)) * Uᴴ)
            = U * Yt * (Uᴴ * U) * diagonal (fun i => (p i : ℂ)) * Uᴴ := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [e, hAop]
    have e2 : diagonal (fun i => (p i : ℂ)) * Yt + Yt * diagonal (fun i => (p i : ℂ)) =
        (2 : ℂ) • M := by
      ext k l
      simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
        smul_eq_mul, Yt, Matrix.of_apply]
      field_simp [hdenp k l]
    rw [e2, Matrix.mul_smul, Matrix.smul_mul]
  have hY2 : ρ * (W * Y' * Wᴴ) + (W * Y' * Wᴴ) * ρ = (2 : ℂ) • Aop := by
    have e : ρ * (W * Y' * Wᴴ) + (W * Y' * Wᴴ) * ρ =
        W * (diagonal (fun i => ((lam i : ℝ) : ℂ)) * Y' + Y' * diagonal (fun i => ((lam i : ℝ) : ℂ))) * Wᴴ := by
      rw [hspec]
      simp only [Matrix.mul_add, Matrix.add_mul]
      congr 1
      · calc W * diagonal (fun i => ((lam i : ℝ) : ℂ)) * Wᴴ * (W * Y' * Wᴴ)
            = W * diagonal (fun i => ((lam i : ℝ) : ℂ)) * (Wᴴ * W) * Y' * Wᴴ := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hWW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      · calc W * Y' * Wᴴ * (W * diagonal (fun i => ((lam i : ℝ) : ℂ)) * Wᴴ)
            = W * Y' * (Wᴴ * W) * diagonal (fun i => ((lam i : ℝ) : ℂ)) * Wᴴ := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hWW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [e]
    have e2 : diagonal (fun i => ((lam i : ℝ) : ℂ)) * Y' + Y' * diagonal (fun i => ((lam i : ℝ) : ℂ)) =
        (2 : ℂ) • B := by
      ext i j
      simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
        smul_eq_mul, Y', Matrix.of_apply]
      field_simp [hden i j]
    rw [e2, Matrix.mul_smul, Matrix.smul_mul, hB, conj_both hW]
  -- uniqueness of the Lyapunov solution
  have huniq : U * Yt * Uᴴ = W * Y' * Wᴴ := by
    set Z := U * Yt * Uᴴ - W * Y' * Wᴴ with hZ
    have hZ0 : ρ * Z + Z * ρ = 0 := by
      rw [hZ, Matrix.mul_sub, Matrix.sub_mul]
      have := hY1.trans hY2.symm
      rw [← sub_eq_zero] at this
      rw [← this]
      abel
    have hZ' : Wᴴ * Z * W = 0 := by
      have h1 : diagonal (fun i => ((lam i : ℝ) : ℂ)) * (Wᴴ * Z * W) +
          (Wᴴ * Z * W) * diagonal (fun i => ((lam i : ℝ) : ℂ)) = 0 := by
        have := congrArg (fun X => Wᴴ * X * W) hZ0
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul] at this
        rw [conjU_mul hW, conjU_mul hW, hspec, conjU_pm hW] at this
        exact this
      ext i j
      have := congrFun (congrFun h1 i) j
      simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply]
        at this
      rw [Matrix.zero_apply]
      have h2 : ((lam i : ℂ) + lam j) * (Wᴴ * Z * W) i j = 0 := by linear_combination this
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact absurd h3 (hden i j)
      · exact h3
    have : Z = 0 := by
      rw [← conj_both hW Z, hZ', Matrix.mul_zero, Matrix.zero_mul]
    exact sub_eq_zero.mp this
  -- evaluate both traces
  have htr1 : (Matrix.trace (Bᴴ * Y')).re = ∑ i, ∑ j, 2 * ‖B i j‖ ^ 2 / (lam i + lam j) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Y',
      Matrix.of_apply, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h1 : star (B i j) * (2 * B i j / ((lam i : ℂ) + lam j)) =
        ((2 * ‖B i j‖ ^ 2 / (lam i + lam j) : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_div_assoc', mul_left_comm, Complex.conj_mul']
      push_cast
      ring
    rw [h1, Complex.ofReal_re]
  have htr2 : (Matrix.trace (Mᴴ * Yt)).re = ∑ k, ∑ l, 2 * ‖M k l‖ ^ 2 / (p k + p l) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Yt,
      Matrix.of_apply, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have h1 : star (M k l) * (2 * M k l / ((p k : ℂ) + p l)) =
        ((2 * ‖M k l‖ ^ 2 / (p k + p l) : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_div_assoc', mul_left_comm, Complex.conj_mul']
      push_cast
      ring
    rw [h1, Complex.ofReal_re]
  have hlink1 : Matrix.trace (Bᴴ * Y') = Matrix.trace (Aopᴴ * (W * Y' * Wᴴ)) := by
    have e1 : Bᴴ * Y' = Wᴴ * (Aopᴴ * (W * Y')) := by
      rw [hB, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [e1, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
  have hlink2 : Matrix.trace (Aopᴴ * (U * Yt * Uᴴ)) = Matrix.trace (Mᴴ * Yt) := by
    have hUU : Uᴴ * U = 1 := conj_mul_unitary hU
    have e1 : Aopᴴ * (U * Yt * Uᴴ) = U * (Mᴴ * Yt) * Uᴴ := by
      rw [hAop, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      calc U * (Mᴴ * Uᴴ) * (U * Yt * Uᴴ) = U * Mᴴ * (Uᴴ * U) * Yt * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Mᴴ * Yt) * Uᴴ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [e1, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  rw [← htr1, hlink1, ← huniq, hlink2, htr2]

lemma pm_conjTranspose (a b : d) : (pm a b)ᴴ = pm a b := by
  rw [pm, Matrix.conjTranspose_add, Matrix.conjTranspose_single, Matrix.conjTranspose_single,
    star_one, add_comm]

lemma pm_trace (a b : d) (hab : a ≠ b) : Matrix.trace (pm a b) = 0 := by
  simp only [Matrix.trace, Matrix.diag, pm_apply]
  apply Finset.sum_eq_zero
  intro i _
  have h1 : ¬ (a = i ∧ b = i) := fun h => hab (h.1.trans h.2.symm)
  have h2 : ¬ (b = i ∧ a = i) := fun h => hab (h.2.trans h.1.symm)
  simp [h1, h2]

lemma pm_mulVec (a b : d) (w : d → ℂ) :
    pm a b *ᵥ w = w b • Pi.single a (1 : ℂ) + w a • Pi.single b (1 : ℂ) := by
  rw [pm, Matrix.add_mulVec, Matrix.single_mulVec_eq, Matrix.single_mulVec_eq, one_mul, one_mul]

lemma pm_quad (a b : d) (w : d → ℂ) :
    star w ⬝ᵥ (pm a b *ᵥ w) = star (w a) * w b + star (w b) * w a := by
  rw [pm_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_single,
    dotProduct_single, smul_eq_mul, smul_eq_mul, Pi.star_apply, Pi.star_apply]
  ring

/-- The real entries of a pair matrix. -/
noncomputable def pq (a b k l : d) : ℝ :=
  (if a = k ∧ b = l then 1 else 0) + (if b = k ∧ a = l then 1 else 0)

lemma pm_apply_real (a b k l : d) : pm a b k l = ((pq a b k l : ℝ) : ℂ) := by
  rw [pm_apply, pq]
  split_ifs <;> simp

lemma pq_ne_zero_mem (a b k l : d) (h : pq a b k l ≠ 0) : k ∈ ({a, b} : Finset d) := by
  unfold pq at h
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : a = k ∧ b = l
  · exact Or.inl h1.1.symm
  · by_cases h2 : b = k ∧ a = l
    · exact Or.inr h2.1.symm
    · simp [h1, h2] at h

lemma pq_mul_eq_zero (P : Finset (d × d))
    (hdisj : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → Disjoint ({x.1, x.2} : Finset d) {y.1, y.2})
    (x y : d × d) (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) (k l : d) :
    pq x.1 x.2 k l * pq y.1 y.2 k l = 0 := by
  by_contra hne0
  have hx0 : pq x.1 x.2 k l ≠ 0 := left_ne_zero_of_mul hne0
  have hy0 : pq y.1 y.2 k l ≠ 0 := right_ne_zero_of_mul hne0
  exact Finset.disjoint_left.mp (hdisj x hx y hy hxy) (pq_ne_zero_mem _ _ _ _ hx0)
    (pq_ne_zero_mem _ _ _ _ hy0)

lemma pq_sq (a b k l : d) (hab : a ≠ b) : pq a b k l ^ 2 = pq a b k l := by
  unfold pq
  by_cases h1 : a = k ∧ b = l
  · have h2 : ¬ (b = k ∧ a = l) := fun h => hab (h1.1.trans h.1.symm)
    rw [if_pos h1, if_neg h2]; norm_num
  · rw [if_neg h1]
    by_cases h2 : b = k ∧ a = l
    · rw [if_pos h2]; norm_num
    · rw [if_neg h2]; norm_num

lemma sq_sum_of_mul_zero {ι : Type} (s : Finset ι) (t : ι → ℝ)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → t x * t y = 0) : (∑ x ∈ s, t x) ^ 2 = ∑ x ∈ s, t x ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_eq_single x]
  · ring
  · intro y hy hyx; exact h x hx y hy (Ne.symm hyx)
  · intro hcon; exact absurd hx hcon

lemma pair_sum_le (P : Finset (d × d)) (hne : ∀ x ∈ P, x.1 ≠ x.2)
    (hdisj : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → Disjoint ({x.1, x.2} : Finset d) {y.1, y.2})
    (f : d → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ x ∈ P, (f x.1 + f x.2) ≤ ∑ i, f i := by
  have hpd : (P : Set (d × d)).PairwiseDisjoint (fun x => ({x.1, x.2} : Finset d)) := by
    intro x hx y hy hxy
    exact hdisj x hx y hy hxy
  have h1 : ∑ x ∈ P, (f x.1 + f x.2) = ∑ i ∈ P.biUnion (fun x => ({x.1, x.2} : Finset d)), f i := by
    rw [Finset.sum_biUnion hpd]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_pair (hne x hx)]
  rw [h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hf i)

lemma seminorm_pairs {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (P : Finset (d × d))
    (hP : P.Nonempty) (hne : ∀ x ∈ P, x.1 ≠ x.2)
    (hdisj : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → Disjoint ({x.1, x.2} : Finset d) {y.1, y.2}) :
    specSeminorm (((1 / 2 : ℝ) : ℂ) • ∑ x ∈ P, U * pm x.1 x.2 * Uᴴ) = 1 := by
  set X' := ((1 / 2 : ℝ) : ℂ) • ∑ x ∈ P, U * pm x.1 x.2 * Uᴴ with hX'
  have hray : ∀ v : d → ℂ, (star v ⬝ᵥ (X' *ᵥ v)).re =
      ∑ x ∈ P, ((star ((Uᴴ *ᵥ v) x.1)) * (Uᴴ *ᵥ v) x.2).re := by
    intro v
    have hsv : star v ᵥ* U = star (Uᴴ *ᵥ v) := by
      rw [Matrix.star_mulVec, conjTranspose_conjTranspose]
    have h1 : star v ⬝ᵥ (X' *ᵥ v) = ((1 / 2 : ℝ) : ℂ) *
        ∑ x ∈ P, star (Uᴴ *ᵥ v) ⬝ᵥ (pm x.1 x.2 *ᵥ (Uᴴ *ᵥ v)) := by
      rw [hX', Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hsv]
    rw [h1]
    simp only [pm_quad]
    rw [Complex.re_ofReal_mul, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : (star ((Uᴴ *ᵥ v) x.2) * (Uᴴ *ᵥ v) x.1).re =
        (star ((Uᴴ *ᵥ v) x.1) * (Uᴴ *ᵥ v) x.2).re := by
      rw [show star ((Uᴴ *ᵥ v) x.2) * (Uᴴ *ᵥ v) x.1 =
        star (star ((Uᴴ *ᵥ v) x.1) * (Uᴴ *ᵥ v) x.2) by simp [mul_comm]]
      rw [Complex.star_def, Complex.conj_re]
    rw [Complex.add_re, this]
    ring
  obtain ⟨x₀, hx₀⟩ := hP
  have hab₀ := hne x₀ hx₀
  have hc2 : star ((Real.sqrt (1 / 2) : ℝ) : ℂ) * ((Real.sqrt (1 / 2) : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  have htest : ∀ σ : ℂ, star σ * σ = 1 → σ.re / 2 ∈ rayleighSet X' := by
    intro σ hσ
    set c : ℂ := ((Real.sqrt (1 / 2) : ℝ) : ℂ) with hcdef
    set w : d → ℂ := Pi.single x₀.1 c + Pi.single x₀.2 (c * σ) with hw
    have hwa : w x₀.1 = c := by simp [hw, Pi.single_apply, Ne.symm hab₀]
    have hwb : w x₀.2 = c * σ := by simp [hw, Pi.single_apply, hab₀]
    have hw0 : ∀ i, i ≠ x₀.1 → i ≠ x₀.2 → w i = 0 := by
      intro i h1 h2; simp [hw, Pi.single_apply, h1, h2]
    have hUw : Uᴴ *ᵥ (U *ᵥ w) = w := by
      rw [Matrix.mulVec_mulVec, conj_mul_unitary hU, Matrix.one_mulVec]
    refine ⟨U *ᵥ w, ?_, ?_⟩
    · rw [Matrix.dotProduct_mulVec]
      have h : star (U *ᵥ w) ᵥ* U = star w := by
        rw [Matrix.star_mulVec, Matrix.vecMul_vecMul, conj_mul_unitary hU, Matrix.vecMul_one]
      rw [h]
      unfold dotProduct
      rw [Finset.sum_eq_add x₀.1 x₀.2 hab₀
        (fun i _ hi => by simp only [Pi.star_apply, hw0 i hi.1 hi.2, star_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [Pi.star_apply, hwa, hwb, star_mul']
      calc star c * c + star c * star σ * (c * σ) = (star c * c) * (1 + star σ * σ) := by ring
        _ = 1 := by rw [hc2, hσ]; push_cast; norm_num
    · rw [hray, hUw]
      rw [Finset.sum_eq_single x₀]
      · rw [hwa, hwb, ← mul_assoc, hc2, Complex.re_ofReal_mul]
        ring
      · intro x hx hxx₀
        have hd := hdisj x hx x₀ hx₀ hxx₀
        have h1 : x.1 ∉ ({x₀.1, x₀.2} : Finset d) := fun h =>
          Finset.disjoint_left.mp hd (by simp) h
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1
        rw [hw0 x.1 h1.1 h1.2]
        simp
      · intro h; exact absurd hx₀ h
  have hup : 1 / 2 ∈ upperBounds (rayleighSet X') := by
    rintro r ⟨v, hv, rfl⟩
    rw [hray]
    have hsum := unit_sum U hU v hv
    have hb := pair_sum_le P hne hdisj (fun i => ‖(Uᴴ *ᵥ v) i‖ ^ 2) (fun i => sq_nonneg _)
    calc ∑ x ∈ P, (star ((Uᴴ *ᵥ v) x.1) * (Uᴴ *ᵥ v) x.2).re
        ≤ ∑ x ∈ P, (‖(Uᴴ *ᵥ v) x.1‖ ^ 2 + ‖(Uᴴ *ᵥ v) x.2‖ ^ 2) / 2 := by
          refine Finset.sum_le_sum fun x _ => ?_
          have h1 := Complex.re_le_norm (star ((Uᴴ *ᵥ v) x.1) * (Uᴴ *ᵥ v) x.2)
          rw [norm_mul, norm_star] at h1
          nlinarith [sq_nonneg (‖(Uᴴ *ᵥ v) x.1‖ - ‖(Uᴴ *ᵥ v) x.2‖)]
      _ = (∑ x ∈ P, (‖(Uᴴ *ᵥ v) x.1‖ ^ 2 + ‖(Uᴴ *ᵥ v) x.2‖ ^ 2)) / 2 := by
          rw [Finset.sum_div]
      _ ≤ 1 / 2 := by rw [← hsum]; linarith
  have hlow : -(1 / 2) ∈ lowerBounds (rayleighSet X') := by
    rintro r ⟨v, hv, rfl⟩
    rw [hray]
    have hsum := unit_sum U hU v hv
    have hb := pair_sum_le P hne hdisj (fun i => ‖(Uᴴ *ᵥ v) i‖ ^ 2) (fun i => sq_nonneg _)
    have : -(∑ x ∈ P, (star ((Uᴴ *ᵥ v) x.1) * (Uᴴ *ᵥ v) x.2).re) ≤ 1 / 2 := by
      rw [← Finset.sum_neg_distrib]
      calc ∑ x ∈ P, -(star ((Uᴴ *ᵥ v) x.1) * (Uᴴ *ᵥ v) x.2).re
          ≤ ∑ x ∈ P, (‖(Uᴴ *ᵥ v) x.1‖ ^ 2 + ‖(Uᴴ *ᵥ v) x.2‖ ^ 2) / 2 := by
            refine Finset.sum_le_sum fun x _ => ?_
            have h1 := Complex.abs_re_le_norm (star ((Uᴴ *ᵥ v) x.1) * (Uᴴ *ᵥ v) x.2)
            rw [norm_mul, norm_star] at h1
            have h2 := neg_abs_le (star ((Uᴴ *ᵥ v) x.1) * (Uᴴ *ᵥ v) x.2).re
            nlinarith [sq_nonneg (‖(Uᴴ *ᵥ v) x.1‖ - ‖(Uᴴ *ᵥ v) x.2‖)]
        _ = (∑ x ∈ P, (‖(Uᴴ *ᵥ v) x.1‖ ^ 2 + ‖(Uᴴ *ᵥ v) x.2‖ ^ 2)) / 2 := by
            rw [Finset.sum_div]
        _ ≤ 1 / 2 := by rw [← hsum]; linarith
    linarith
  have hmax : IsGreatest (rayleighSet X') (1 / 2) := by
    refine ⟨?_, hup⟩
    have := htest 1 (by simp)
    simpa using this
  have hmin : IsLeast (rayleighSet X') (-(1 / 2)) := by
    refine ⟨?_, hlow⟩
    have := htest (-1) (by simp)
    have e : ((-1 : ℂ).re / 2) = -(1 / 2) := by simp; ring
    rw [e] at this
    exact this
  unfold specSeminorm lamMax lamMin
  rw [hmax.csSup_eq, hmin.csInf_eq]
  ring

section PairQFI

noncomputable local instance instNRmat3 : NormedRing (Matrix d d ℂ) := Matrix.linftyOpNormedRing
noncomputable local instance instNAmat3 : NormedAlgebra ℂ (Matrix d d ℂ) :=
  Matrix.linftyOpNormedAlgebra

lemma gdd_log (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    gdd (Real.log x) (Real.log y) = if x = y then x else (x - y) / (Real.log x - Real.log y) := by
  unfold gdd
  by_cases h : x = y
  · subst h; simp [Real.exp_log hx]
  · have h2 : Real.log x ≠ Real.log y := fun e => h (Real.log_injOn_pos hx hy e)
    rw [if_neg h2, if_neg h, Real.exp_log hx, Real.exp_log hy]

lemma pairTerm_eq (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    pairTerm x y = (gdd (Real.log x) (Real.log y)) ^ 2 / (x + y) := by
  rw [gdd_log x y hx hy]
  unfold pairTerm
  by_cases h : x = y
  · subst h
    rw [if_pos rfl, if_pos rfl]
    field_simp
    ring
  · rw [if_neg h, if_neg h]
    have h2 : Real.log x - Real.log y ≠ 0 := by
      intro e; apply h; exact Real.log_injOn_pos hx hy (sub_eq_zero.mp e)
    field_simp

lemma sum_sum_ite_pair (a b : d) (f : d → d → ℝ) :
    ∑ k, ∑ l, (if a = k ∧ b = l then f k l else 0) = f a b := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro l _ hl; simp [Ne.symm hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro l _
    simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma qfi_pairs {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (hp : ∀ i, 0 < p i)
    (hsum : ∑ i, p i = 1) (P : Finset (d × d)) (hne : ∀ x ∈ P, x.1 ≠ x.2)
    (hdisj : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → Disjoint ({x.1, x.2} : Finset d) {y.1, y.2}) :
    qfi (expFam (-(cfc Real.log (cd U (fun i => (p i : ℂ)))))
      (((1 / 2 : ℝ) : ℂ) • ∑ x ∈ P, U * pm x.1 x.2 * Uᴴ)) 0 =
      ∑ x ∈ P, pairTerm (p x.1) (p x.2) := by
  rw [cfc_cd hU p Real.log]
  obtain ⟨X', hX'⟩ : ∃ X', X' = ((1 / 2 : ℝ) : ℂ) • ∑ x ∈ P, U * pm x.1 x.2 * Uᴴ := ⟨_, rfl⟩
  rw [← hX']
  obtain ⟨A, hA⟩ : ∃ A, A = cd U (fun i => ((Real.log (p i) : ℝ) : ℂ)) := ⟨_, rfl⟩
  rw [← hA]
  set g : d × d → ℝ := fun x => gdd (Real.log (p x.1)) (Real.log (p x.2)) with hg
  set M : Matrix d d ℂ := ∑ x ∈ P, ((-(1 / 2) * g x : ℝ) : ℂ) • pm x.1 x.2 with hM
  have hE0 : NormedSpace.exp A = cd U (fun i => (p i : ℂ)) := by
    rw [hA, cd_exp hU]
    congr 1
    ext i
    rw [← Complex.ofReal_exp, Real.exp_log (hp i)]
  have hT0 : Matrix.trace (NormedSpace.exp A) = 1 := by
    rw [hE0, cd_trace hU]; exact_mod_cast hsum
  have hpath : ∀ θ : ℝ, -(((1 : ℝ) : ℂ) • (-A + (θ : ℂ) • X')) = A + (θ : ℂ) • (-X') := by
    intro θ
    rw [Complex.ofReal_one, one_smul, neg_add, neg_neg, smul_neg]
  have hF := hasDerivAt_exp_path A (-X')
  -- the derivative
  have hD : fderiv ℂ NormedSpace.exp A (-X') = U * M * Uᴴ := by
    rw [hX', map_neg, map_smul, map_sum]
    have h1 : ∀ x ∈ P, fderiv ℂ NormedSpace.exp A (U * pm x.1 x.2 * Uᴴ) =
        U * (((g x : ℝ) : ℂ) • pm x.1 x.2) * Uᴴ := by
      intro x hx
      rw [hA]
      exact fderiv_exp_pair hU (fun i => Real.log (p i)) x.1 x.2 (hne x hx)
    rw [Finset.sum_congr rfl h1, hM, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← neg_smul]
    congr 1
    push_cast
    ring
  have htrD : Matrix.trace (U * M * Uᴴ) = 0 := by
    rw [Matrix.trace_mul_cycle, conj_mul_unitary hU, Matrix.one_mul, hM, Matrix.trace_sum]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Matrix.trace_smul, pm_trace _ _ (hne x hx), smul_zero]
  have hT : HasDerivAt (fun θ : ℝ => Matrix.trace (NormedSpace.exp (A + (θ : ℂ) • (-X'))))
      (Matrix.trace (U * M * Uᴴ)) 0 := by
    let tr : Matrix d d ℂ →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap (Matrix.traceLinearMap d ℝ ℂ)
    have := tr.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hF
    rw [hD] at this
    exact this
  have hγ0 : A + ((0 : ℝ) : ℂ) • (-X') = A := by simp
  have hmat : matDeriv (expFam (-A) X') 0 = U * M * Uᴴ := by
    ext i j
    have hEij : HasDerivAt (fun θ : ℝ => NormedSpace.exp (A + (θ : ℂ) • (-X')) i j)
        ((U * M * Uᴴ) i j) 0 := by
      let ent : Matrix d d ℂ →L[ℝ] ℂ :=
        LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
      have := ent.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hF
      rw [hD] at this
      exact this
    have hT0' : Matrix.trace (NormedSpace.exp (A + ((0 : ℝ) : ℂ) • (-X'))) ≠ 0 := by
      rw [hγ0, hT0]; exact one_ne_zero
    have hgd := (hT.fun_inv hT0').fun_mul hEij
    have hfun : (fun θ : ℝ => expFam (-A) X' θ i j) =
        fun θ : ℝ => (Matrix.trace (NormedSpace.exp (A + (θ : ℂ) • (-X'))))⁻¹ *
          NormedSpace.exp (A + (θ : ℂ) • (-X')) i j := by
      funext θ
      simp only [expFam, gibbs, Matrix.smul_apply, smul_eq_mul]
      rw [hpath θ]
    unfold matDeriv
    rw [Matrix.of_apply, hfun, hgd.deriv, htrD, hγ0, hT0]
    simp
  unfold qfi
  rw [hmat]
  have h0 : expFam (-A) X' 0 = cd U (fun i => (p i : ℂ)) := by
    unfold expFam gibbs
    rw [hpath 0, hγ0, hT0, inv_one, one_smul, hE0]
  rw [h0, sld_basis hU p hp M]
  -- evaluate the sum
  have hMkl : ∀ k l, M k l = ((∑ x ∈ P, (-(1 / 2) * g x) * pq x.1 x.2 k l : ℝ) : ℂ) := by
    intro k l
    rw [hM, Matrix.sum_apply]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.smul_apply, pm_apply_real, smul_eq_mul]
  have hsq : ∀ k l, ‖M k l‖ ^ 2 = ∑ x ∈ P, (-(1 / 2) * g x) ^ 2 * pq x.1 x.2 k l := by
    intro k l
    rw [hMkl, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [sq_sum_of_mul_zero]
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [mul_pow, pq_sq _ _ _ _ (hne x hx)]
    · intro x hx y hy hxy
      have := pq_mul_eq_zero P hdisj x y hx hy hxy k l
      calc (-(1 / 2) * g x * pq x.1 x.2 k l) * (-(1 / 2) * g y * pq y.1 y.2 k l)
          = (-(1 / 2) * g x) * (-(1 / 2) * g y) * (pq x.1 x.2 k l * pq y.1 y.2 k l) := by ring
        _ = 0 := by rw [this, mul_zero]
  simp only [hsq]
  have hpair : ∀ x ∈ P, ∑ k, ∑ l, 2 * ((-(1 / 2) * g x) ^ 2 * pq x.1 x.2 k l) / (p k + p l) =
      pairTerm (p x.1) (p x.2) := by
    intro x hx
    have hab := hne x hx
    have hsplit : ∀ k l, 2 * ((-(1 / 2) * g x) ^ 2 * pq x.1 x.2 k l) / (p k + p l) =
        (if x.1 = k ∧ x.2 = l then (g x) ^ 2 / (2 * (p k + p l)) else 0) +
          (if x.2 = k ∧ x.1 = l then (g x) ^ 2 / (2 * (p k + p l)) else 0) := by
      intro k l
      have hkl : p k + p l ≠ 0 := (add_pos (hp k) (hp l)).ne'
      unfold pq
      by_cases h1 : x.1 = k ∧ x.2 = l
      · have h2 : ¬ (x.2 = k ∧ x.1 = l) := fun h => hab (h1.1.trans h.1.symm)
        rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2]; field_simp; ring
      · by_cases h2 : x.2 = k ∧ x.1 = l
        · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]; field_simp; ring
        · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]; ring
    simp only [hsplit, Finset.sum_add_distrib]
    rw [sum_sum_ite_pair x.1 x.2 (fun k l => (g x) ^ 2 / (2 * (p k + p l))),
      sum_sum_ite_pair x.2 x.1 (fun k l => (g x) ^ 2 / (2 * (p k + p l))),
      pairTerm_eq _ _ (hp x.1) (hp x.2)]
    have hpos : 0 < p x.1 + p x.2 := add_pos (hp x.1) (hp x.2)
    rw [add_comm (p x.2) (p x.1)]
    field_simp
    ring
  have hswap : ∑ k, ∑ l, 2 * (∑ x ∈ P, (-(1 / 2) * g x) ^ 2 * pq x.1 x.2 k l) / (p k + p l) =
      ∑ x ∈ P, ∑ k, ∑ l, 2 * ((-(1 / 2) * g x) ^ 2 * pq x.1 x.2 k l) / (p k + p l) := by
    simp only [Finset.mul_sum, Finset.sum_div]
    calc _ = ∑ k, ∑ x ∈ P, ∑ l, 2 * ((-(1 / 2) * g x) ^ 2 * pq x.1 x.2 k l) / (p k + p l) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap]
  exact Finset.sum_congr rfl hpair

end PairQFI

lemma pairTerm_nonneg (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 ≤ pairTerm x y := by
  unfold pairTerm
  split_ifs
  · linarith
  · have : 0 < x + y := add_pos hx hy
    positivity

lemma chi_nonneg' {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (hp : ∀ i, 0 < p i)
    (hsum : ∑ i, p i = 1) : 0 ≤ chiTildeRho (cd U (fun i => (p i : ℂ))) := by
  have := chi_lower hU p hp hsum ∅
  simp only [Finset.sum_empty, zero_mul, Real.sqrt_zero] at this
  exact this

lemma chi_pairs {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (hp : ∀ i, 0 < p i)
    (hsum : ∑ i, p i = 1) (P : Finset (d × d)) (hne : ∀ x ∈ P, x.1 ≠ x.2)
    (hdisj : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → Disjoint ({x.1, x.2} : Finset d) {y.1, y.2}) :
    ∑ x ∈ P, pairTerm (p x.1) (p x.2) ≤ chiTildeRho (cd U (fun i => (p i : ℂ))) ^ 2 := by
  have hchi0 := chi_nonneg' hU p hp hsum
  rcases P.eq_empty_or_nonempty with hP | hP
  · rw [hP, Finset.sum_empty]; positivity
  · have hherm : (((1 / 2 : ℝ) : ℂ) • ∑ x ∈ P, U * pm x.1 x.2 * Uᴴ).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, Complex.star_def, Complex.conj_ofReal]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, pm_conjTranspose,
        Matrix.mul_assoc]
    have hsn := seminorm_pairs hU P hP hne hdisj
    have hq := qfi_pairs hU p hp hsum P hne hdisj
    have hle : Real.sqrt (∑ x ∈ P, pairTerm (p x.1) (p x.2)) ≤
        chiTildeRho (cd U (fun i => (p i : ℂ))) := by
      unfold chiTildeRho
      apply le_csSup (chiSet_bdd hU p hp hsum)
      exact ⟨_, hherm, hsn, by rw [hq]⟩
    have hnn : 0 ≤ ∑ x ∈ P, pairTerm (p x.1) (p x.2) :=
      Finset.sum_nonneg fun x _ => pairTerm_nonneg _ _ (hp x.1) (hp x.2)
    calc ∑ x ∈ P, pairTerm (p x.1) (p x.2) = (Real.sqrt (∑ x ∈ P, pairTerm (p x.1) (p x.2))) ^ 2 :=
          (Real.sq_sqrt hnn).symm
      _ ≤ chiTildeRho (cd U (fun i => (p i : ℂ))) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2

section DK

noncomputable local instance instNRmat4 : NormedRing (Matrix d d ℂ) := Matrix.linftyOpNormedRing
noncomputable local instance instNAmat4 : NormedAlgebra ℂ (Matrix d d ℂ) :=
  Matrix.linftyOpNormedAlgebra

lemma gdd_symm (x y : ℝ) : gdd x y = gdd y x := by
  unfold gdd
  by_cases h : x = y
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]
    have h1 : x - y ≠ 0 := sub_ne_zero.mpr h
    have h2 : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    field_simp
    ring

/-- Derivative of `exp` at a matrix diagonal in the basis `U`, in a direction supported on one
pair of entries: multiplication by the divided difference. -/
lemma fderiv_exp_supp {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (α : d → ℝ) (a b : d)
    (Cp : Matrix d d ℂ) (hsupp : ∀ i j, Cp i j ≠ 0 → (i = a ∧ j = b) ∨ (i = b ∧ j = a)) :
    fderiv ℂ NormedSpace.exp (cd U (fun i => (α i : ℂ))) (U * Cp * Uᴴ) =
      U * (((gdd (α a) (α b) : ℝ) : ℂ) • Cp) * Uᴴ := by
  obtain ⟨A, hA⟩ : ∃ A, A = cd U (fun i => (α i : ℂ)) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = U * Cp * Uᴴ := ⟨_, rfl⟩
  rw [← hA, ← hC]
  obtain ⟨D, hD⟩ : ∃ D, D = fderiv ℂ NormedSpace.exp A C := ⟨_, rfl⟩
  rw [← hD]
  have hF : HasDerivAt (fun θ : ℝ => NormedSpace.exp (A + (θ : ℂ) • C)) D 0 := by
    rw [hD]; exact hasDerivAt_exp_path A C
  have hUU : Uᴴ * U = 1 := conj_mul_unitary hU
  have hUU' : U * Uᴴ = 1 := unitary_mul_conj hU
  have hE0 : NormedSpace.exp A = cd U (fun i => ((Real.exp (α i) : ℝ) : ℂ)) := by
    rw [hA, cd_exp hU]
    congr 1
    ext i
    rw [Complex.ofReal_exp]
  suffices hs : Uᴴ * D * U = ((gdd (α a) (α b) : ℝ) : ℂ) • Cp by
    calc D = U * (Uᴴ * D * U) * Uᴴ := (conj_both hU D).symm
      _ = _ := by rw [hs]
  have hCd : Uᴴ * C * U = Cp := by rw [hC]; exact conjU_pm hU _
  have hAd : Uᴴ * A * U = diagonal (fun i => (α i : ℂ)) := by rw [hA]; exact conjU_cd hU _
  have hEd : Uᴴ * NormedSpace.exp A * U = diagonal (fun i => ((Real.exp (α i) : ℝ) : ℂ)) := by
    rw [hE0]; exact conjU_cd hU _
  have hconjC : ∀ M : Matrix d d ℂ, U * (Uᴴ * M * U) * Uᴴ = M := fun M => conj_both hU M
  by_cases heq : α a = α b
  · -- commuting case
    have hdiag_comm : diagonal (fun i => (α i : ℂ)) * Cp = Cp * diagonal (fun i => (α i : ℂ)) := by
      ext i j
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases h0 : Cp i j = 0
      · rw [h0, mul_zero, zero_mul]
      · rcases hsupp i j h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [heq, mul_comm]
        · rw [heq, mul_comm]
    have hcomm : Commute A C := by
      show A * C = C * A
      have e1 : Uᴴ * (A * C) * U = Uᴴ * (C * A) * U := by
        rw [conjU_mul hU, conjU_mul hU, hAd, hCd, hdiag_comm]
      calc A * C = U * (Uᴴ * (A * C) * U) * Uᴴ := (hconjC _).symm
        _ = U * (Uᴴ * (C * A) * U) * Uᴴ := by rw [e1]
        _ = C * A := hconjC _
    have hF2 : HasDerivAt (fun θ : ℝ => NormedSpace.exp (A + (θ : ℂ) • C))
        (NormedSpace.exp A * C) 0 := by
      have h1 : (fun θ : ℝ => NormedSpace.exp (A + (θ : ℂ) • C)) =
          fun θ : ℝ => NormedSpace.exp A * NormedSpace.exp ((θ : ℂ) • C) := by
        funext θ
        exact Matrix.exp_add_of_commute _ _ (hcomm.smul_right _)
      rw [h1]
      have h0 := hasDerivAt_exp_path (0 : Matrix d d ℂ) C
      have hz : fderiv ℂ NormedSpace.exp (0 : Matrix d d ℂ) = 1 :=
        (hasFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := Matrix d d ℂ)).fderiv
      rw [hz] at h0
      have h3 := h0.const_mul (NormedSpace.exp A)
      simp only [zero_add] at h3
      exact h3
    have hDeq : D = NormedSpace.exp A * C := hF.unique hF2
    rw [hDeq, conjU_mul hU, hEd, hCd]
    ext i j
    rw [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    unfold gdd
    rw [if_pos heq]
    by_cases h0 : Cp i j = 0
    · rw [h0, mul_zero, mul_zero]
    · rcases hsupp i j h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rw [heq]
  · -- non-commuting case
    have hab : a ≠ b := fun h => heq (by rw [h])
    have hγ := hasDerivAt_path A C
    have hcomθ : (fun θ : ℝ => (A + (θ : ℂ) • C) * NormedSpace.exp (A + (θ : ℂ) • C)) =
        fun θ : ℝ => NormedSpace.exp (A + (θ : ℂ) • C) * (A + (θ : ℂ) • C) := by
      funext θ
      exact ((Commute.refl (A + (θ : ℂ) • C)).exp_right).eq
    have hl := hγ.fun_mul hF
    have hr := hF.fun_mul hγ
    rw [hcomθ] at hl
    have hid := hl.unique hr
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at hid
    have hid' : Cp * diagonal (fun i => ((Real.exp (α i) : ℝ) : ℂ)) +
        diagonal (fun i => (α i : ℂ)) * (Uᴴ * D * U) =
        (Uᴴ * D * U) * diagonal (fun i => (α i : ℂ)) +
          diagonal (fun i => ((Real.exp (α i) : ℝ) : ℂ)) * Cp := by
      have := congrArg (fun M => Uᴴ * M * U) hid
      simp only [Matrix.mul_add, Matrix.add_mul] at this
      rw [conjU_mul hU, conjU_mul hU, conjU_mul hU, conjU_mul hU, hCd, hAd, hEd] at this
      exact this
    have hflip : ∀ c : d, (c = a ∨ c = b) → (Uᴴ * D * U) =
        -(diagonal (fun i => if i = c then (-1 : ℂ) else 1) *
          (Uᴴ * D * U) * diagonal (fun i => if i = c then (-1 : ℂ) else 1)) := by
      intro c hc
      set S : Matrix d d ℂ := cd U (fun i => if i = c then (-1 : ℂ) else 1) with hS
      have hSS : S * S = 1 := by
        rw [hS, cd_mul hU]
        rw [show (fun i => (if i = c then (-1 : ℂ) else 1) * (if i = c then (-1 : ℂ) else 1)) =
          fun _ => (1 : ℂ) by ext i; split_ifs <;> norm_num]
        rw [cd_const hU, one_smul]
      have hSinv : S⁻¹ = S := Matrix.inv_eq_right_inv hSS
      have hSunit : IsUnit S := ⟨⟨S, S, hSS, hSS⟩, rfl⟩
      have hSA : S * A * S = A := by
        rw [hS, hA, cd_mul hU, cd_mul hU]
        congr 1
        ext i
        split_ifs <;> ring
      have hSC : S * C * S = -C := by
        have : Uᴴ * (S * C * S) * U = Uᴴ * (-C) * U := by
          rw [conjU_mul hU, conjU_mul hU, hCd, hS, conjU_cd hU, Matrix.mul_neg, Matrix.neg_mul, hCd]
          ext i j
          rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply]
          by_cases h0 : Cp i j = 0
          · rw [h0]; simp
          · have hij := hsupp i j h0
            rcases hc with rfl | rfl
            · rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · simp [hab, Ne.symm hab]
              · simp [hab, Ne.symm hab]
            · rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · simp [hab, Ne.symm hab]
              · simp [hab, Ne.symm hab]
        calc S * C * S = U * (Uᴴ * (S * C * S) * U) * Uᴴ := (hconjC _).symm
          _ = U * (Uᴴ * (-C) * U) * Uᴴ := by rw [this]
          _ = -C := hconjC _
      have hfun : (fun θ : ℝ => NormedSpace.exp (A + ((-θ : ℝ) : ℂ) • C)) =
          fun θ : ℝ => S * NormedSpace.exp (A + (θ : ℂ) • C) * S := by
        funext θ
        have h1 : A + ((-θ : ℝ) : ℂ) • C = S * (A + (θ : ℂ) • C) * S⁻¹ := by
          rw [hSinv, Matrix.mul_add, Matrix.add_mul, hSA, Matrix.mul_smul, Matrix.smul_mul, hSC]
          push_cast
          rw [neg_smul, smul_neg]
        rw [h1, Matrix.exp_conj S _ hSunit, hSinv]
      have hneg : HasDerivAt (fun θ : ℝ => NormedSpace.exp (A + ((-θ : ℝ) : ℂ) • C)) (-D) 0 := by
        have h0 : HasDerivAt (fun θ : ℝ => NormedSpace.exp (A + (θ : ℂ) • C)) D (-(0 : ℝ)) := by
          rw [neg_zero]; exact hF
        refine (h0.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_deriv ?_
        simp
      have hconj := (hF.const_mul S).mul_const S
      rw [hfun] at hneg
      have hDS := hneg.unique hconj
      have := congrArg (fun M => Uᴴ * M * U) hDS
      rw [conjU_mul hU, conjU_mul hU, hS, conjU_cd hU] at this
      rw [Matrix.mul_neg, Matrix.neg_mul] at this
      rw [← this, neg_neg]
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul]
    have hid_ij := congrFun (congrFun hid' i) j
    simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul] at hid_ij
    unfold gdd
    rw [if_neg heq]
    by_cases hon : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
    · rcases hon with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hne' : (α i : ℂ) - (α j : ℂ) ≠ 0 := by
          intro h; apply heq; exact_mod_cast sub_eq_zero.mp h
        push_cast at hid_ij ⊢
        field_simp
        linear_combination hid_ij
      · have hne' : (α j : ℂ) - (α i : ℂ) ≠ 0 := by
          intro h; apply heq; exact_mod_cast sub_eq_zero.mp h
        have hne'' : (α i : ℂ) - (α j : ℂ) ≠ 0 := by
          intro h; apply heq; exact_mod_cast (sub_eq_zero.mp h).symm
        push_cast at hid_ij ⊢
        field_simp
        linear_combination -hid_ij
    · have hC0 : Cp i j = 0 := by
        by_contra h0; exact hon (hsupp i j h0)
      rw [hC0, mul_zero]
      push Not at hon
      by_cases hib : i ≠ b ∧ j ≠ b
      · have hf := congrFun (congrFun (hflip b (Or.inr rfl)) i) j
        simp only [Matrix.neg_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
          if_neg hib.1, if_neg hib.2, one_mul, mul_one] at hf
        linear_combination hf / 2
      · have hib' : i = b ∨ j = b := by
          by_contra hcon; push Not at hcon; exact hib hcon
        have hia : i ≠ a ∧ j ≠ a := by
          constructor
          · intro hia
            rcases hib' with h | h
            · exact hab (hia.symm.trans h)
            · exact hon.1 hia h
          · intro hja
            rcases hib' with h | h
            · exact hon.2 h hja
            · exact hab (hja.symm.trans h)
        have hf := congrFun (congrFun (hflip a (Or.inl rfl)) i) j
        simp only [Matrix.neg_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
          if_neg hia.1, if_neg hia.2, one_mul, mul_one] at hf
        linear_combination hf / 2

/-- Daleckii–Krein formula: the derivative of `exp` at `U diag(α) U†` acts in the eigenbasis as
the Hadamard product with the divided differences of `exp`. -/
lemma fderiv_exp_DK {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (α : d → ℝ)
    (N : Matrix d d ℂ) :
    fderiv ℂ NormedSpace.exp (cd U (fun i => (α i : ℂ))) (U * N * Uᴴ) =
      U * (Matrix.of fun i j => ((gdd (α i) (α j) : ℝ) : ℂ) * N i j) * Uᴴ := by
  have hN : U * N * Uᴴ = ∑ i, ∑ j, U * Matrix.single i j (N i j) * Uᴴ := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single N]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  have hR : U * (Matrix.of fun i j => ((gdd (α i) (α j) : ℝ) : ℂ) * N i j) * Uᴴ =
      ∑ i, ∑ j, U * ((((gdd (α i) (α j)) : ℝ) : ℂ) • Matrix.single i j (N i j)) * Uᴴ := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (Matrix.of fun i j => ((gdd (α i) (α j) : ℝ) : ℂ) * N i j)]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_single, Matrix.of_apply, smul_eq_mul]
  rw [hN, map_sum, hR]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  apply fderiv_exp_supp hU α i j
  intro k l hkl
  left
  rw [Matrix.single_apply] at hkl
  by_contra hcon
  apply hkl
  rw [if_neg (fun h => hcon ⟨h.1.symm, h.2.symm⟩)]

lemma hasDerivAt_curve (X : ℝ → Matrix d d ℂ) (θ : ℝ)
    (hdiff : ∀ i j, DifferentiableAt ℝ (fun x => X x i j) θ) :
    HasDerivAt X (matDeriv X θ) θ := by
  have hX : X = fun x => ∑ i, ∑ j, (X x i j) • Matrix.single i j (1 : ℂ) := by
    funext x
    conv_lhs => rw [Matrix.matrix_eq_sum_single (X x)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have hD : matDeriv X θ = ∑ i, ∑ j, (deriv (fun x => X x i j) θ) • Matrix.single i j (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (matDeriv X θ)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rfl
  rw [hD]
  conv => enter [1]; rw [hX]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  exact (hdiff i j).hasDerivAt.smul_const (Matrix.single i j (1 : ℂ))

lemma gdd_log_scale (T x y : ℝ) (hT : 0 < T) (hx : 0 < x) (hy : 0 < y) :
    gdd (Real.log (T * x)) (Real.log (T * y)) = T * gdd (Real.log x) (Real.log y) := by
  rw [gdd_log _ _ (mul_pos hT hx) (mul_pos hT hy), gdd_log x y hx hy]
  by_cases h : x = y
  · subst h; simp
  · have h' : T * x ≠ T * y := fun e => h (mul_left_cancel₀ hT.ne' e)
    rw [if_neg h', if_neg h, Real.log_mul hT.ne' hx.ne', Real.log_mul hT.ne' hy.ne']
    have h2 : Real.log x - Real.log y ≠ 0 := by
      intro e; apply h; exact Real.log_injOn_pos hx hy (sub_eq_zero.mp e)
    rw [show Real.log T + Real.log x - (Real.log T + Real.log y) = Real.log x - Real.log y by ring]
    field_simp

lemma Lfun_eq (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Lfun x y = 2 * (gdd (Real.log x) (Real.log y)) ^ 2 / (x + y) := by
  rw [gdd_log x y hx hy]
  unfold Lfun
  by_cases h : x = y
  · subst h
    rw [if_pos rfl, if_pos rfl]
    field_simp
    ring
  · rw [if_neg h, if_neg h]
    have h2 : Real.log x - Real.log y ≠ 0 := by
      intro e; apply h; exact Real.log_injOn_pos hx hy (sub_eq_zero.mp e)
    field_simp

lemma matDeriv_isHermitian (X : ℝ → Matrix d d ℂ) (θ : ℝ) (hX : ∀ x, (X x).IsHermitian)
    (hdiff : ∀ i j, DifferentiableAt ℝ (fun x => X x i j) θ) : (matDeriv X θ).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  unfold matDeriv
  rw [Matrix.of_apply, Matrix.of_apply]
  have h1 : (fun x => X x i j) = fun x => star (X x j i) := by
    funext x
    have := congrFun (congrFun (hX x) i) j
    rw [Matrix.conjTranspose_apply] at this
    exact this.symm
  rw [h1]
  exact ((hdiff j i).hasDerivAt.star.deriv).symm

lemma qfi_gibbs_curve (X : ℝ → Matrix d d ℂ) (θ : ℝ) (hX : ∀ x, (X x).IsHermitian)
    (hdiff : ∀ i j, DifferentiableAt ℝ (fun x => X x i j) θ)
    (U : Matrix d d ℂ) (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ)
    (hdiag : gibbs 1 (X θ) = U * diagonal (fun i => (p i : ℂ)) * Uᴴ) :
    qfi (fun x => gibbs 1 (X x)) θ =
      ∑ i, ∑ j, Lfun (p i) (p j) * ‖(Uᴴ * matDeriv X θ * U) i j‖ ^ 2 -
        (∑ i, p i * ((Uᴴ * matDeriv X θ * U) i i).re) ^ 2 := by
  rcases isEmpty_or_nonempty d with hd | hd
  · unfold qfi sldMetric
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    split_ifs <;> simp
  have hdiag' : gibbs 1 (X θ) = cd U (fun i => (p i : ℂ)) := hdiag
  -- spectral data of `X θ`
  have hY := hX θ
  have hW : (hY.eigenvectorUnitary : Matrix d d ℂ) ∈ unitaryGroup d ℂ := hY.eigenvectorUnitary.2
  have hspec : X θ = cd (hY.eigenvectorUnitary : Matrix d d ℂ)
      (fun i => ((hY.eigenvalues i : ℝ) : ℂ)) := by
    have := hY.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  obtain ⟨W, hWdef⟩ : ∃ W, W = (hY.eigenvectorUnitary : Matrix d d ℂ) := ⟨_, rfl⟩
  obtain ⟨μ, hμdef⟩ : ∃ μ, μ = hY.eigenvalues := ⟨_, rfl⟩
  rw [← hWdef, ← hμdef] at hspec
  rw [← hWdef] at hW
  have hneg : -X θ = cd W (fun i => ((-μ i : ℝ) : ℂ)) := by
    rw [hspec, cd_neg]
    congr 1; ext i; push_cast; ring
  obtain ⟨E0, hE0⟩ : ∃ E0, E0 = NormedSpace.exp (-X θ) := ⟨_, rfl⟩
  have hE0W : E0 = cd W (fun i => ((Real.exp (-μ i) : ℝ) : ℂ)) := by
    rw [hE0, hneg, cd_exp hW]
    congr 1; ext i; rw [Complex.ofReal_exp]
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ i, Real.exp (-μ i) := ⟨_, rfl⟩
  have hTc : Matrix.trace E0 = (T : ℂ) := by
    rw [hT, hE0W, cd_trace hW]
    push_cast
    rfl
  have hTpos : 0 < T := by
    rw [hT]
    exact Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨Classical.arbitrary d, Finset.mem_univ _⟩
  have hTne : (T : ℂ) ≠ 0 := by exact_mod_cast hTpos.ne'
  have hgibx : ∀ x, gibbs 1 (X x) =
      (Matrix.trace (NormedSpace.exp (-X x)))⁻¹ • NormedSpace.exp (-X x) := by
    intro x; unfold gibbs; rw [Complex.ofReal_one, one_smul]
  have hgib : gibbs 1 (X θ) = (T : ℂ)⁻¹ • E0 := by
    rw [hgibx θ, ← hE0, hTc]
  have hE0U : E0 = cd U (fun i => (((T * p i) : ℝ) : ℂ)) := by
    have h1 : E0 = (T : ℂ) • gibbs 1 (X θ) := by
      rw [hgib, smul_smul, mul_inv_cancel₀ hTne, one_smul]
    rw [h1, hdiag', cd_smul]
    congr 1; ext i; push_cast; ring
  -- positivity of the populations
  have hPD : E0.PosDef := by
    rw [hE0W]; exact cd_posDef hW _ (fun i => Real.exp_pos _)
  have hp : ∀ i, 0 < p i := by
    intro i
    have hne : U *ᵥ Pi.single i (1 : ℂ) ≠ 0 := by
      intro h0
      have := congrArg (fun v => Uᴴ *ᵥ v) h0
      simp only [Matrix.mulVec_mulVec, conj_mul_unitary hU, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      have h1 := congrFun this i
      simp at h1
    have h := hPD.dotProduct_mulVec_pos hne
    rw [hE0U, cd_quad_col hU] at h
    have : (0 : ℝ) < T * p i := by exact_mod_cast h
    exact pos_of_mul_pos_right this hTpos.le
  have hsum : ∑ i, p i = 1 := by
    have h1 := congrArg Matrix.trace hgib
    rw [hdiag', cd_trace hU, Matrix.trace_smul, hTc, smul_eq_mul, inv_mul_cancel₀ hTne] at h1
    exact_mod_cast h1
  -- the logarithm of the state
  have hA : -X θ = cd U (fun i => ((Real.log (T * p i) : ℝ) : ℂ)) := by
    have h1 : cfc Real.log E0 = -X θ := by
      have := cfc_cd hW (fun i => Real.exp (-μ i)) Real.log
      beta_reduce at this
      rw [hE0W, this, hneg]
      congr 1; ext i; rw [Real.log_exp]
    have h2 : cfc Real.log E0 = cd U (fun i => ((Real.log (T * p i) : ℝ) : ℂ)) := by
      have := cfc_cd hU (fun i => T * p i) Real.log
      beta_reduce at this
      rw [hE0U, this]
    rw [← h1, h2]
  -- the derivative of the curve
  obtain ⟨X', hX'⟩ : ∃ X', X' = matDeriv X θ := ⟨_, rfl⟩
  rw [← hX']
  obtain ⟨N, hN⟩ : ∃ N, N = Uᴴ * X' * U := ⟨_, rfl⟩
  rw [← hN]
  have hX'N : X' = U * N * Uᴴ := by rw [hN]; exact (conj_both hU X').symm
  have hcurve : HasDerivAt X X' θ := by rw [hX']; exact hasDerivAt_curve X θ hdiff
  have hNherm : N.IsHermitian := by
    have h1 : X'.IsHermitian := by rw [hX']; exact matDeriv_isHermitian X θ hX hdiff
    unfold Matrix.IsHermitian at h1 ⊢
    rw [hN, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h1,
      Matrix.mul_assoc]
  have hNdiag : ∀ k, N k k = ((N k k).re : ℂ) := by
    intro k
    have h1 := congrFun (congrFun hNherm k) k
    rw [Matrix.conjTranspose_apply] at h1
    apply Complex.ext
    · simp
    · simp only [Complex.ofReal_im]
      have h2 := congrArg Complex.im h1
      rw [Complex.star_def, Complex.conj_im] at h2
      linarith
  have hFneg : HasDerivAt (fun x => -X x) (-X') θ := hcurve.neg
  have hL0 := ((NormedSpace.exp_analytic (𝕂 := ℂ) (-X θ)).differentiableAt).hasFDerivAt
  have hL := hL0.restrictScalars ℝ
  obtain ⟨Dm, hDm⟩ : ∃ Dm, Dm = fderiv ℂ NormedSpace.exp (-X θ) (-X') := ⟨_, rfl⟩
  have hEd : HasDerivAt (fun x => NormedSpace.exp (-X x)) Dm θ := by
    rw [hDm]; exact hL.comp_hasDerivAt θ hFneg
  set g : d → d → ℝ := fun i j => gdd (Real.log (p i)) (Real.log (p j)) with hg
  have hgdiag : ∀ k, g k k = p k := by
    intro k
    simp only [hg, gdd, if_true]
    exact Real.exp_log (hp k)
  have hDmG : Dm = U * (Matrix.of fun k l => -(((T * g k l) : ℝ) : ℂ) * N k l) * Uᴴ := by
    have hDK := fderiv_exp_DK hU (fun i => Real.log (T * p i)) (-N)
    beta_reduce at hDK
    rw [hDm, hA, hX'N, ← Matrix.neg_mul, ← Matrix.mul_neg, hDK]
    congr 2
    ext k l
    rw [Matrix.of_apply, Matrix.of_apply, Matrix.neg_apply,
      gdd_log_scale T _ _ hTpos (hp k) (hp l)]
    push_cast
    ring
  set nbar : ℝ := ∑ j, p j * (N j j).re with hnbar
  have htrDm : Matrix.trace Dm = -(((T * nbar) : ℝ) : ℂ) := by
    rw [hDmG, Matrix.trace_mul_cycle, conj_mul_unitary hU, Matrix.one_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, hgdiag]
    rw [hnbar]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hNdiag k]
    simp only [Complex.ofReal_re]
    ring
  have hE0' : NormedSpace.exp (-X θ) = cd U (fun i => (((T * p i) : ℝ) : ℂ)) := by
    rw [← hE0U, hE0]
  have hT0 : Matrix.trace (NormedSpace.exp (-X θ)) = (T : ℂ) := by rw [← hE0, hTc]
  -- the derivative of the family
  have hEij : ∀ i j, HasDerivAt (fun x => NormedSpace.exp (-X x) i j) (Dm i j) θ := by
    intro i j
    let ent : Matrix d d ℂ →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
    exact ent.hasFDerivAt.comp_hasDerivAt θ hEd
  have hTr : HasDerivAt (fun x => Matrix.trace (NormedSpace.exp (-X x))) (Matrix.trace Dm) θ := by
    let tr : Matrix d d ℂ →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap (Matrix.traceLinearMap d ℝ ℂ)
    exact tr.hasFDerivAt.comp_hasDerivAt θ hEd
  set M : Matrix d d ℂ := Matrix.of fun k l => -((g k l : ℝ) : ℂ) * N k l +
    (if k = l then ((p k * nbar : ℝ) : ℂ) else 0) with hM
  have hmat : matDeriv (fun x => gibbs 1 (X x)) θ = U * M * Uᴴ := by
    have h1 : matDeriv (fun x => gibbs 1 (X x)) θ =
        (-(Matrix.trace Dm) / (T : ℂ) ^ 2) • NormedSpace.exp (-X θ) + (T : ℂ)⁻¹ • Dm := by
      ext i j
      have hT0' : Matrix.trace (NormedSpace.exp (-X θ)) ≠ 0 := by rw [hT0]; exact hTne
      have hgd := (hTr.fun_inv hT0').fun_mul (hEij i j)
      have hfun : (fun x => gibbs 1 (X x) i j) = fun x =>
          (Matrix.trace (NormedSpace.exp (-X x)))⁻¹ * NormedSpace.exp (-X x) i j := by
        funext x; rw [hgibx x, Matrix.smul_apply, smul_eq_mul]
      unfold matDeriv
      rw [Matrix.of_apply, hfun, hgd.deriv, hT0]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      try ring
    have e1 : ∀ (c : ℂ) (Z : Matrix d d ℂ), c • (U * Z * Uᴴ) = U * (c • Z) * Uᴴ := by
      intro c Z; rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [h1, htrDm, hE0', hDmG]
    unfold cd
    rw [e1, e1, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext k l
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply,
      Matrix.of_apply, hM]
    split_ifs with hkl
    · subst hkl
      field_simp
      push_cast
      ring
    · field_simp
      push_cast
      ring
  unfold qfi
  beta_reduce
  rw [hmat, hdiag', sld_basis hU p hp M]
  -- the final algebra
  have hentry : ∀ k l, 2 * ‖M k l‖ ^ 2 / (p k + p l) =
      Lfun (p k) (p l) * ‖N k l‖ ^ 2 +
        (if k = l then p k * (nbar - (N k k).re) ^ 2 - p k * (N k k).re ^ 2 else 0) := by
    intro k l
    rw [Lfun_eq _ _ (hp k) (hp l)]
    by_cases hkl : k = l
    · subst hkl
      rw [if_pos rfl]
      have hMk : M k k = ((p k * (nbar - (N k k).re) : ℝ) : ℂ) := by
        rw [hM, Matrix.of_apply, if_pos rfl, hgdiag k]
        conv_lhs => rw [hNdiag k]
        push_cast
        ring
      have hgk : gdd (Real.log (p k)) (Real.log (p k)) = p k := hgdiag k
      have hnorm : ‖N k k‖ ^ 2 = (N k k).re ^ 2 := by
        conv_lhs => rw [hNdiag k]
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [hMk, hgk, hnorm, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hpk := hp k
      field_simp
      ring
    · rw [if_neg hkl]
      have hMk : M k l = -((g k l : ℝ) : ℂ) * N k l := by
        rw [hM, Matrix.of_apply, if_neg hkl, add_zero]
      rw [hMk, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
  simp only [hentry, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hfin : ∑ k, (p k * (nbar - (N k k).re) ^ 2 - p k * (N k k).re ^ 2) = -nbar ^ 2 := by
    have e : ∀ k, p k * (nbar - (N k k).re) ^ 2 - p k * (N k k).re ^ 2 =
        nbar ^ 2 * p k - 2 * nbar * (p k * (N k k).re) := by intro k; ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    rw [← hnbar]
    ring
  rw [hfin]
  ring

end DK

/-! ### Qubit tools -/

lemma two_log_le (x : ℝ) (hx : 1 ≤ x) : 2 * Real.log x ≤ x - x⁻¹ := by
  let f : ℝ → ℝ := fun y => y - y⁻¹ - 2 * Real.log y
  have hcont : ContinuousOn f (Set.Ici 1) := by
    apply ContinuousOn.sub
    · apply ContinuousOn.sub continuousOn_id
      exact continuousOn_inv₀.mono (fun y hy => by simp at hy ⊢; linarith)
    · apply ContinuousOn.mul continuousOn_const
      exact Real.continuousOn_log.mono (fun y hy => by simp at hy ⊢; linarith)
  have hderiv : ∀ y ∈ interior (Set.Ici (1 : ℝ)), HasDerivAt f ((1 - y⁻¹) ^ 2) y := by
    intro y hy
    rw [interior_Ici] at hy
    have hy0 : y ≠ 0 := by simp at hy; linarith
    have h1 := ((hasDerivAt_id y).sub (hasDerivAt_inv hy0)).sub
      ((Real.hasDerivAt_log hy0).const_mul 2)
    refine h1.congr_deriv ?_
    field_simp
    ring
  have hmono : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1) hcont
    · intro y hy
      exact (hderiv y hy).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hderiv y hy).deriv]
      positivity
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [f, inv_one, sub_self, Real.log_one, mul_zero] at h
  linarith

lemma log_sq_le (t : ℝ) (ht : 0 < t) : t * Real.log t ^ 2 ≤ (t - 1) ^ 2 := by
  -- reduce to t ≥ 1
  have key : ∀ t : ℝ, 1 ≤ t → t * Real.log t ^ 2 ≤ (t - 1) ^ 2 := by
    intro t ht1
    have hs := two_log_le (Real.sqrt t) (by rw [Real.one_le_sqrt]; exact ht1)
    have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt (by linarith)
    have hspos : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
    have hlog : Real.log t = 2 * Real.log (Real.sqrt t) := by
      conv_lhs => rw [← hst]
      rw [Real.log_pow]; push_cast; ring
    have hl0 : 0 ≤ Real.log t := Real.log_nonneg ht1
    have h1 : Real.log t ≤ (t - 1) / Real.sqrt t := by
      rw [hlog, le_div_iff₀ hspos]
      have : Real.sqrt t - (Real.sqrt t)⁻¹ = (t - 1) / Real.sqrt t := by
        field_simp
        rw [hst]
      rw [this, le_div_iff₀ hspos] at hs
      linarith
    have h2 : Real.log t * Real.sqrt t ≤ t - 1 := by
      rwa [le_div_iff₀ hspos] at h1
    have h3 : (Real.log t * Real.sqrt t) ^ 2 ≤ (t - 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    calc t * Real.log t ^ 2 = (Real.log t * Real.sqrt t) ^ 2 := by rw [mul_pow, hst]; ring
      _ ≤ _ := h3
  by_cases h1 : 1 ≤ t
  · exact key t h1
  · push Not at h1
    have h2 := key t⁻¹ (by rw [le_inv_comm₀ one_pos ht, inv_one]; exact h1.le)
    rw [Real.log_inv, neg_sq] at h2
    have htt : t⁻¹ - 1 = (1 - t) / t := by field_simp
    rw [htt, div_pow] at h2
    have : t⁻¹ * Real.log t ^ 2 * t ^ 2 ≤ (1 - t) ^ 2 := by
      rwa [le_div_iff₀ (by positivity)] at h2
    calc t * Real.log t ^ 2 = t⁻¹ * Real.log t ^ 2 * t ^ 2 := by field_simp
      _ ≤ (1 - t) ^ 2 := this
      _ = (t - 1) ^ 2 := by ring

lemma pq_le_q (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    p * (1 - p) ≤ (if p = 1 / 2 then 1 / 4
      else (2 * p - 1) ^ 2 / (Real.log p - Real.log (1 - p)) ^ 2) := by
  split_ifs with h
  · subst h; norm_num
  · have h1p : 0 < 1 - p := by linarith
    have hne : p ≠ 1 - p := by intro e; apply h; linarith
    have hL : Real.log p - Real.log (1 - p) ≠ 0 := by
      intro e; apply hne; exact Real.log_injOn_pos hp0 h1p (sub_eq_zero.mp e)
    rw [le_div_iff₀ (by positivity)]
    -- with t = p / (1 - p)
    set t := p / (1 - p) with ht
    have htpos : 0 < t := div_pos hp0 h1p
    have hlt : Real.log t = Real.log p - Real.log (1 - p) := Real.log_div hp0.ne' h1p.ne'
    have hkey := log_sq_le t htpos
    rw [hlt] at hkey
    have e1 : t - 1 = (2 * p - 1) / (1 - p) := by rw [ht]; field_simp; ring
    rw [e1, div_pow] at hkey
    rw [ht] at hkey
    have h2 : p / (1 - p) * (Real.log p - Real.log (1 - p)) ^ 2 * (1 - p) ^ 2 ≤ (2 * p - 1) ^ 2 := by
      rwa [le_div_iff₀ (by positivity)] at hkey
    calc p * (1 - p) * (Real.log p - Real.log (1 - p)) ^ 2
        = p / (1 - p) * (Real.log p - Real.log (1 - p)) ^ 2 * (1 - p) ^ 2 := by
          field_simp
      _ ≤ _ := h2

lemma rayleigh_le_lamMax (A : Matrix d d ℂ) (hA : A.IsHermitian) (v : d → ℂ)
    (hv : star v ⬝ᵥ v = 1) : (star v ⬝ᵥ (A *ᵥ v)).re ≤ lamMax A ∧
      lamMin A ≤ (star v ⬝ᵥ (A *ᵥ v)).re := by
  have hspec : A = cd (hA.eigenvectorUnitary : Matrix d d ℂ) (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) := by
    have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hV := hA.eigenvectorUnitary.2
  have hne : (Finset.univ : Finset d).Nonempty := by
    rcases isEmpty_or_nonempty d with h | h
    · exfalso; simp [dotProduct, Finset.univ_eq_empty] at hv
    · exact Finset.univ_nonempty
  obtain ⟨k0, -, hk0⟩ := Finset.exists_min_image Finset.univ hA.eigenvalues hne
  obtain ⟨k1, -, hk1⟩ := Finset.exists_max_image Finset.univ hA.eigenvalues hne
  have hb := rayleigh_bounds _ hV hA.eigenvalues k0 k1 (fun k => hk0 k (Finset.mem_univ _))
    (fun k => hk1 k (Finset.mem_univ _))
  rw [← hspec] at hb
  have hmem : (star v ⬝ᵥ (A *ᵥ v)).re ∈ rayleighSet A := ⟨v, hv, rfl⟩
  unfold lamMax lamMin
  exact ⟨le_csSup hb.2.bddAbove hmem, csInf_le hb.1.bddBelow hmem⟩

lemma herm_diag_real {n : Type} [Fintype n] (N : Matrix n n ℂ) (hN : N.IsHermitian) (k : n) :
    N k k = ((N k k).re : ℂ) := by
  have h1 := congrFun (congrFun hN k) k
  rw [Matrix.conjTranspose_apply] at h1
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    have h2 := congrArg Complex.im h1
    rw [Complex.star_def, Complex.conj_im] at h2
    linarith

lemma qubit_seminorm_ge {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin 2) ℂ)
    (N : Matrix (Fin 2) (Fin 2) ℂ) (hN : N.IsHermitian) :
    ((N 0 0).re - (N 1 1).re) ^ 2 + 4 * ‖N 0 1‖ ^ 2 ≤ specSeminorm (U * N * Uᴴ) ^ 2 := by
  set a := (N 0 0).re with ha
  set b := (N 1 1).re with hb
  set z := N 0 1 with hz
  have hA : (U * N * Uᴴ).IsHermitian := by
    unfold Matrix.IsHermitian at hN ⊢
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hN, Matrix.mul_assoc]
  have hN00 : N 0 0 = (a : ℂ) := herm_diag_real N hN 0
  have hN11 : N 1 1 = (b : ℂ) := herm_diag_real N hN 1
  have hN10 : N 1 0 = (starRingEnd ℂ) z := by
    have h1 := congrFun (congrFun hN 1) 0
    rw [Matrix.conjTranspose_apply] at h1
    rw [← h1, hz, Complex.star_def]
  set r := Real.sqrt ((a - b) ^ 2 + 4 * ‖z‖ ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrsq : r ^ 2 = (a - b) ^ 2 + 4 * ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
  rcases eq_or_lt_of_le hr0 with hr' | hr'
  · rw [← hrsq, ← hr']
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  -- angles
  set c := (a - b) / r with hc
  have hc2 : c ^ 2 ≤ 1 := by
    rw [hc, div_pow, div_le_one (by positivity), hrsq]
    nlinarith [sq_nonneg ‖z‖]
  have hc1 : -1 ≤ c ∧ c ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (c + 1), sq_nonneg (c - 1)]
  set ψ := Real.arccos c with hψ
  have hcos : Real.cos ψ = c := Real.cos_arccos hc1.1 hc1.2
  have hsin : Real.sin ψ = 2 * ‖z‖ / r := by
    rw [hψ, Real.sin_arccos]
    have h1 : 1 - c ^ 2 = (2 * ‖z‖ / r) ^ 2 := by
      rw [hc, div_pow, div_pow]
      field_simp
      rw [hrsq]
      ring
    rw [h1, Real.sqrt_sq (by positivity)]
  set φ := ψ / 2 with hφ
  have hψφ : ψ = 2 * φ := by rw [hφ]; ring
  have hd1 : Real.cos φ ^ 2 - Real.sin φ ^ 2 = c := by
    rw [← hcos, hψφ, Real.cos_two_mul, Real.cos_sq']
    ring
  have hd2 : 2 * Real.sin φ * Real.cos φ = 2 * ‖z‖ / r := by
    rw [← hsin, hψφ, Real.sin_two_mul]
  -- the phase
  set u : ℂ := if z = 0 then 1 else (starRingEnd ℂ) z / (‖z‖ : ℂ) with hu
  have hzu : z * u = (‖z‖ : ℂ) := by
    rw [hu]
    split_ifs with h0
    · rw [h0]; simp
    · have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h0)
      rw [mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq]
      field_simp
      push_cast
      ring
  have huu : (starRingEnd ℂ) u * u = 1 := by
    rw [hu]
    split_ifs with h0
    · simp
    · have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h0)
      rw [map_div₀, Complex.conj_conj, Complex.conj_ofReal]
      rw [div_mul_div_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      field_simp
      push_cast
      ring
  have huz : (starRingEnd ℂ) u * (starRingEnd ℂ) z = (‖z‖ : ℂ) := by
    rw [← map_mul, mul_comm, hzu, Complex.conj_ofReal]
  -- Rayleigh quotients of the test vectors
  have hR : ∀ x y : ℝ, star (![(x : ℂ), (y : ℂ) * u]) ⬝ᵥ (N *ᵥ ![(x : ℂ), (y : ℂ) * u]) =
      ((x ^ 2 * a + y ^ 2 * b + 2 * x * y * ‖z‖ : ℝ) : ℂ) := by
    intro x y
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Complex.star_def, map_mul, Complex.conj_ofReal]
    rw [hN00, hN11, hN10, ← hz]
    push_cast
    linear_combination (x * y : ℂ) * hzu + (x * y : ℂ) * huz + ((y : ℂ) ^ 2 * b) * huu
  have hunit : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
      star (![(x : ℂ), (y : ℂ) * u]) ⬝ᵥ ![(x : ℂ), (y : ℂ) * u] = 1 := by
    intro x y hxy
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Complex.star_def, map_mul, Complex.conj_ofReal]
    have : ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) = 1 := by exact_mod_cast hxy
    linear_combination ((y : ℂ) ^ 2) * huu + this
  have hRU : ∀ w : Fin 2 → ℂ, star (U *ᵥ w) ⬝ᵥ ((U * N * Uᴴ) *ᵥ (U *ᵥ w)) = star w ⬝ᵥ (N *ᵥ w) := by
    intro w
    rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.vecMul_vecMul]
    have : Uᴴ * (U * N * Uᴴ * U) = N := by
      rw [show U * N * Uᴴ * U = U * N * (Uᴴ * U) by simp only [Matrix.mul_assoc],
        conj_mul_unitary hU, Matrix.mul_one, ← Matrix.mul_assoc, conj_mul_unitary hU, Matrix.one_mul]
    rw [this, ← Matrix.dotProduct_mulVec]
  have hunitU : ∀ w : Fin 2 → ℂ, star (U *ᵥ w) ⬝ᵥ (U *ᵥ w) = star w ⬝ᵥ w := by
    intro w
    rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.vecMul_vecMul,
      conj_mul_unitary hU, Matrix.vecMul_one]
  have hsc1 : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := by rw [add_comm]; exact Real.sin_sq_add_cos_sq φ
  have hsc2 : (-Real.sin φ) ^ 2 + Real.cos φ ^ 2 = 1 := by rw [neg_sq]; exact Real.sin_sq_add_cos_sq φ
  have h1 := (rayleigh_le_lamMax _ hA (U *ᵥ ![(Real.cos φ : ℂ), (Real.sin φ : ℂ) * u])
    (by rw [hunitU]; exact hunit _ _ hsc1)).1
  have h2 := (rayleigh_le_lamMax _ hA (U *ᵥ ![((-Real.sin φ : ℝ) : ℂ), (Real.cos φ : ℂ) * u])
    (by rw [hunitU]; exact hunit _ _ hsc2)).2
  rw [hRU, hR, Complex.ofReal_re] at h1 h2
  have hsn : r ≤ specSeminorm (U * N * Uᴴ) := by
    unfold specSeminorm
    have e : r = (Real.cos φ ^ 2 * a + Real.sin φ ^ 2 * b + 2 * Real.cos φ * Real.sin φ * ‖z‖) -
        ((-Real.sin φ) ^ 2 * a + Real.cos φ ^ 2 * b + 2 * (-Real.sin φ) * Real.cos φ * ‖z‖) := by
      have e2 : (Real.cos φ ^ 2 * a + Real.sin φ ^ 2 * b + 2 * Real.cos φ * Real.sin φ * ‖z‖) -
          ((-Real.sin φ) ^ 2 * a + Real.cos φ ^ 2 * b + 2 * (-Real.sin φ) * Real.cos φ * ‖z‖) =
          (Real.cos φ ^ 2 - Real.sin φ ^ 2) * (a - b) + 2 * (2 * Real.sin φ * Real.cos φ) * ‖z‖ := by
        ring
      rw [e2, hd1, hd2, hc]
      field_simp
      rw [hrsq]
      ring
    linarith
  calc (a - b) ^ 2 + 4 * ‖z‖ ^ 2 = r ^ 2 := hrsq.symm
    _ ≤ specSeminorm (U * N * Uᴴ) ^ 2 := pow_le_pow_left₀ hr0 hsn 2

lemma Lfun_symm (x y : ℝ) : Lfun x y = Lfun y x := by
  unfold Lfun
  by_cases h : x = y
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]
    ring

lemma qfi_qubit {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin 2) ℂ) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (X' : Matrix (Fin 2) (Fin 2) ℂ) (hX' : X'.IsHermitian) :
    qfi (expFam (-(cfc Real.log (cd U (fun i => ((![p, 1 - p] i : ℝ) : ℂ))))) X') 0 =
      p * (1 - p) * (((Uᴴ * X' * U) 0 0).re - ((Uᴴ * X' * U) 1 1).re) ^ 2 +
        2 * Lfun p (1 - p) * ‖(Uᴴ * X' * U) 0 1‖ ^ 2 := by
  obtain ⟨pv, hpv⟩ : ∃ pv : Fin 2 → ℝ, pv = ![p, 1 - p] := ⟨_, rfl⟩
  rw [← hpv]
  have hpv0 : pv 0 = p := by rw [hpv]; rfl
  have hpv1 : pv 1 = 1 - p := by rw [hpv]; rfl
  have hpos : ∀ i, 0 < pv i := by
    intro i; fin_cases i
    · show 0 < pv 0; rw [hpv0]; exact hp0
    · show 0 < pv 1; rw [hpv1]; linarith
  have hsum : ∑ i, pv i = 1 := by rw [Fin.sum_univ_two, hpv0, hpv1]; ring
  rw [cfc_cd hU pv Real.log]
  obtain ⟨X0, hX0⟩ : ∃ X0, X0 = -(cd U (fun i => ((Real.log (pv i) : ℝ) : ℂ))) := ⟨_, rfl⟩
  rw [← hX0]
  have hX0cd : X0 = cd U (fun i => ((-Real.log (pv i) : ℝ) : ℂ)) := by
    rw [hX0, cd_neg]; congr 1; ext i; push_cast; ring
  have hX0h : X0.IsHermitian := by rw [hX0cd]; exact cd_isHermitian U _
  let X : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun x => X0 + (x : ℂ) • X'
  have hXfun : expFam X0 X' = fun x => gibbs 1 (X x) := rfl
  have hXh : ∀ x, (X x).IsHermitian := by
    intro x
    show (X0 + (x : ℂ) • X').IsHermitian
    unfold Matrix.IsHermitian at hX0h hX' ⊢
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hX0h, hX', Complex.star_def,
      Complex.conj_ofReal]
  have hent : ∀ i j, HasDerivAt (fun x : ℝ => X x i j) (X' i j) 0 := by
    intro i j
    have h1 := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const (X' i j)).const_add (X0 i j)
    have h2 : (fun x : ℝ => X x i j) = fun x : ℝ => X0 i j + ((id x : ℝ) : ℂ) * X' i j := by
      funext x
      simp [X, Matrix.add_apply, Matrix.smul_apply]
    rw [h2]
    refine h1.congr_deriv ?_
    simp
  have hdiff : ∀ i j, DifferentiableAt ℝ (fun x => X x i j) 0 :=
    fun i j => (hent i j).differentiableAt
  have hmd : matDeriv X 0 = X' := by
    ext i j
    unfold matDeriv
    rw [Matrix.of_apply]
    exact (hent i j).deriv
  have hg0 : gibbs 1 (X 0) = U * diagonal (fun i => (pv i : ℂ)) * Uᴴ := by
    have h0 : X 0 = X0 := by simp [X]
    have hev : ∀ j, Real.exp (-1 * -Real.log (pv j)) = pv j := fun j => by
      rw [show -1 * -Real.log (pv j) = Real.log (pv j) by ring, Real.exp_log (hpos j)]
    have hs : ∑ j, Real.exp (-1 * -Real.log (pv j)) = 1 := by
      simp only [hev]; exact hsum
    rw [h0, hX0cd, gibbs_cd hU 1 (fun i => -Real.log (pv i))]
    rw [hs]
    show cd U _ = cd U (fun i => (pv i : ℂ))
    congr 1
    funext i
    rw [div_one, hev i]
  rw [hXfun, qfi_gibbs_curve X 0 hXh hdiff U hU pv hg0, hmd]
  obtain ⟨N, hN⟩ : ∃ N, N = Uᴴ * X' * U := ⟨_, rfl⟩
  rw [← hN]
  have hNh : N.IsHermitian := by
    unfold Matrix.IsHermitian at hX' ⊢
    rw [hN, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hX',
      Matrix.mul_assoc]
  have hN10 : ‖N 1 0‖ = ‖N 0 1‖ := by
    have h1 := congrFun (congrFun hNh 1) 0
    rw [Matrix.conjTranspose_apply] at h1
    rw [← h1, norm_star]
  have hN00 : ‖N 0 0‖ ^ 2 = (N 0 0).re ^ 2 := by
    conv_lhs => rw [herm_diag_real N hNh 0]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hN11 : ‖N 1 1‖ ^ 2 = (N 1 1).re ^ 2 := by
    conv_lhs => rw [herm_diag_real N hNh 1]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [Fin.sum_univ_two, hpv0, hpv1]
  rw [hN10, hN00, hN11, Lfun_symm (1 - p) p]
  have hLpp : Lfun p p = p := by unfold Lfun; rw [if_pos rfl]
  have hL11 : Lfun (1 - p) (1 - p) = 1 - p := by unfold Lfun; rw [if_pos rfl]
  rw [hLpp, hL11]
  ring

/-! ### Tools for the Bures-angle bound on Gibbs states -/

lemma log_ge_two (t : ℝ) (ht : 1 ≤ t) : 2 * (t - 1) / (t + 1) ≤ Real.log t := by
  let f : ℝ → ℝ := fun y => Real.log y - 2 * (y - 1) / (y + 1)
  have hcont : ContinuousOn f (Set.Ici 1) := by
    apply ContinuousOn.sub
    · exact Real.continuousOn_log.mono (fun y hy => by simp at hy ⊢; linarith)
    · apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro y hy; simp at hy; linarith
  have hderiv : ∀ y ∈ interior (Set.Ici (1 : ℝ)),
      HasDerivAt f ((y - 1) ^ 2 / (y * (y + 1) ^ 2)) y := by
    intro y hy
    rw [interior_Ici] at hy
    have hy0 : y ≠ 0 := by simp at hy; linarith
    have hy1 : y + 1 ≠ 0 := by simp at hy; linarith
    have h1 := (Real.hasDerivAt_log hy0).sub
      ((((hasDerivAt_id y).sub_const 1).const_mul 2).div ((hasDerivAt_id y).add_const 1) hy1)
    refine h1.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hmono : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1) hcont
    · intro y hy
      exact (hderiv y hy).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hderiv y hy).deriv]
      have : 1 < y := by rw [interior_Ici] at hy; exact hy
      positivity
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [f, Real.log_one, sub_self, mul_zero, zero_div] at h
  linarith

/-- The logarithmic mean is at most the arithmetic mean. -/
lemma gdd_log_le (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    gdd (Real.log x) (Real.log y) ≤ (x + y) / 2 := by
  rw [gdd_log x y hx hy]
  split_ifs with h
  · subst h; linarith
  · -- reduce to x > y
    have key : ∀ x y : ℝ, 0 < x → 0 < y → y < x → (x - y) / (Real.log x - Real.log y) ≤ (x + y) / 2 := by
      intro x y hx hy hxy
      have ht : 1 ≤ x / y := by rw [le_div_iff₀ hy]; linarith
      have h1 := log_ge_two (x / y) ht
      rw [Real.log_div hx.ne' hy.ne'] at h1
      have hL : 0 < Real.log x - Real.log y := by
        have := Real.log_lt_log hy hxy; linarith
      rw [div_le_iff₀ hL]
      have e : 2 * (x / y - 1) / (x / y + 1) = 2 * (x - y) / (x + y) := by
        field_simp
      rw [e, div_le_iff₀ (by linarith)] at h1
      nlinarith
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have := key y x hy hx hlt
      rw [show (x - y) / (Real.log x - Real.log y) = (y - x) / (Real.log y - Real.log x) by
        rw [← neg_sub y x, ← neg_sub (Real.log y) (Real.log x), neg_div_neg_eq]]
      linarith
    · exact key x y hx hy hgt

lemma gdd_nonneg (x y : ℝ) : 0 ≤ gdd x y := by
  unfold gdd
  split_ifs with h
  · exact (Real.exp_pos x).le
  · rcases lt_or_gt_of_ne h with hlt | hgt
    · apply div_nonneg_of_nonpos
      · linarith [Real.exp_lt_exp.mpr hlt]
      · linarith
    · apply div_nonneg
      · linarith [Real.exp_lt_exp.mpr hgt]
      · linarith

lemma cd_mulVec_normsq (W : Matrix d d ℂ) (hW : W ∈ unitaryGroup d ℂ) (g : d → ℝ) (v : d → ℂ) :
    (star (cd W (fun i => (g i : ℂ)) *ᵥ v) ⬝ᵥ (cd W (fun i => (g i : ℂ)) *ᵥ v)).re =
      ∑ k, g k ^ 2 * ‖(Wᴴ *ᵥ v) k‖ ^ 2 := by
  have h := rayleigh_cd W (fun i => g i ^ 2) v
  have e : cd W (fun i => ((g i ^ 2 : ℝ) : ℂ)) = cd W (fun i => (g i : ℂ)) * cd W (fun i => (g i : ℂ)) := by
    rw [cd_mul hW]; congr 1; ext i; push_cast; ring
  rw [← h, e, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]
  have hh : (cd W (fun i => (g i : ℂ)))ᴴ = cd W (fun i => (g i : ℂ)) := cd_isHermitian W g
  rw [hh]
  simp only [Matrix.dotProduct_mulVec]

/-- `‖(κ − c)v‖² ≤ r²‖v‖²` when all Rayleigh quotients of `κ` lie in `[c − r, c + r]`. -/
lemma herm_shift_bound {κ : Matrix d d ℂ} (hκ : κ.IsHermitian) (c r : ℝ)
    (hr : ∀ v : d → ℂ, star v ⬝ᵥ v = 1 → |(star v ⬝ᵥ (κ *ᵥ v)).re - c| ≤ r) (v : d → ℂ) :
    (star ((κ - (c : ℂ) • 1) *ᵥ v) ⬝ᵥ ((κ - (c : ℂ) • 1) *ᵥ v)).re ≤ r ^ 2 * (star v ⬝ᵥ v).re := by
  have hspec : κ = cd (hκ.eigenvectorUnitary : Matrix d d ℂ) (fun i => ((hκ.eigenvalues i : ℝ) : ℂ)) := by
    have := hκ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  obtain ⟨W, hWdef⟩ : ∃ W, W = (hκ.eigenvectorUnitary : Matrix d d ℂ) := ⟨_, rfl⟩
  obtain ⟨μ, hμdef⟩ : ∃ μ, μ = hκ.eigenvalues := ⟨_, rfl⟩
  have hW : W ∈ unitaryGroup d ℂ := by rw [hWdef]; exact hκ.eigenvectorUnitary.2
  rw [← hWdef, ← hμdef] at hspec
  have hshift : κ - (c : ℂ) • 1 = cd W (fun i => ((μ i - c : ℝ) : ℂ)) := by
    rw [hspec, ← cd_const hW, cd_sub]
    congr 1; ext i; push_cast; ring
  have hμ : ∀ k, |μ k - c| ≤ r := by
    intro k
    obtain ⟨h1, h2⟩ := col_props W hW k
    have h3 := hr (W *ᵥ Pi.single k 1) h1
    have hval : (star (W *ᵥ Pi.single k 1) ⬝ᵥ (κ *ᵥ (W *ᵥ Pi.single k 1))).re = μ k := by
      rw [hspec, rayleigh_cd, h2]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hval] at h3
    exact h3
  have hnorm : ∑ k, ‖(Wᴴ *ᵥ v) k‖ ^ 2 = (star v ⬝ᵥ v).re := by
    have h := rayleigh_cd W (fun _ => 1) v
    rw [cd_one W hW, Matrix.one_mulVec] at h
    simpa using h.symm
  rw [hshift, cd_mulVec_normsq W hW, ← hnorm]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h2 : (μ k - c) ^ 2 ≤ r ^ 2 := by
    have := abs_le.mp (hμ k)
    nlinarith [abs_nonneg (μ k - c)]
  exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)

lemma unitary_normsq (W : Matrix d d ℂ) (hW : W ∈ unitaryGroup d ℂ) (v : d → ℂ) :
    ∑ k, ‖(Wᴴ *ᵥ v) k‖ ^ 2 = (star v ⬝ᵥ v).re := by
  have h := rayleigh_cd W (fun _ => 1) v
  rw [cd_one W hW, Matrix.one_mulVec] at h
  simpa using h.symm

/-- Variance bound: `Σᵢ pᵢ Σⱼ |Kⱼᵢ|² − (Σᵢ pᵢ Kᵢᵢ)² ≤ ‖κ‖²/4` for `K = U†κU`. -/
lemma var_le {κ U : Matrix d d ℂ} (hκ : κ.IsHermitian) (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    ∑ i, p i * ∑ j, ‖(Uᴴ * κ * U) j i‖ ^ 2 - (∑ i, p i * ((Uᴴ * κ * U) i i).re) ^ 2 ≤
      specSeminorm κ ^ 2 / 4 := by
  set c := (lamMax κ + lamMin κ) / 2 with hc
  set r := specSeminorm κ / 2 with hr'
  have hr : ∀ v : d → ℂ, star v ⬝ᵥ v = 1 → |(star v ⬝ᵥ (κ *ᵥ v)).re - c| ≤ r := by
    intro v hv
    obtain ⟨h1, h2⟩ := rayleigh_le_lamMax κ hκ v hv
    rw [abs_le, hr', hc]
    unfold specSeminorm
    constructor <;> linarith
  set K := Uᴴ * κ * U with hK
  have hcol : ∀ i, ∑ j, ‖K j i‖ ^ 2 - 2 * c * (K i i).re + c ^ 2 ≤ r ^ 2 := by
    intro i
    obtain ⟨hy, hy2⟩ := col_props U hU i
    set y := U *ᵥ Pi.single i 1 with hydef
    have hb := herm_shift_bound hκ c r hr y
    rw [hy, Complex.one_re, mul_one] at hb
    have hKcol : ∀ j, K j i = (Uᴴ *ᵥ (κ *ᵥ y)) j := by
      intro j
      rw [hydef, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hK]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hsq : ∑ j, ‖K j i‖ ^ 2 = (star (κ *ᵥ y) ⬝ᵥ (κ *ᵥ y)).re := by
      simp only [hKcol]
      exact unitary_normsq U hU _
    have hKii : K i i = star y ⬝ᵥ (κ *ᵥ y) := by
      rw [hKcol i, hydef, Matrix.dotProduct_mulVec, Matrix.star_mulVec]
      simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Pi.single_apply, Matrix.conjTranspose_apply]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    have hexp : (star ((κ - (c : ℂ) • 1) *ᵥ y) ⬝ᵥ ((κ - (c : ℂ) • 1) *ᵥ y)).re =
        (star (κ *ᵥ y) ⬝ᵥ (κ *ᵥ y)).re - 2 * c * (star y ⬝ᵥ (κ *ᵥ y)).re + c ^ 2 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, Complex.sub_re]
      have e1 : star (κ *ᵥ y) ⬝ᵥ y = star (star y ⬝ᵥ (κ *ᵥ y)) := by
        rw [Matrix.star_dotProduct]
      rw [e1, hy]
      simp only [Complex.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.sub_re, Complex.conj_re]
      ring
    rw [hexp] at hb
    rw [hsq, hKii]
    linarith
  have hm : (∑ i, p i * (K i i).re) = ∑ i, p i * (K i i).re := rfl
  set m := ∑ i, p i * (K i i).re with hmdef
  have h1 : ∑ i, p i * ∑ j, ‖K j i‖ ^ 2 ≤ ∑ i, p i * (r ^ 2 + 2 * c * (K i i).re - c ^ 2) := by
    refine Finset.sum_le_sum fun i _ => ?_
    apply mul_le_mul_of_nonneg_left _ (hp i)
    linarith [hcol i]
  have h2 : ∑ i, p i * (r ^ 2 + 2 * c * (K i i).re - c ^ 2) = r ^ 2 + 2 * c * m - c ^ 2 := by
    have e : ∀ i, p i * (r ^ 2 + 2 * c * (K i i).re - c ^ 2) =
        (r ^ 2 - c ^ 2) * p i + 2 * c * (p i * (K i i).re) := by intro i; ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, ← hmdef]
    ring
  have h3 : r ^ 2 = specSeminorm κ ^ 2 / 4 := by rw [hr']; ring
  nlinarith [sq_nonneg (m - c)]

section GibbsPath

noncomputable local instance instNRmat6 : NormedRing (Matrix d d ℂ) := Matrix.linftyOpNormedRing
noncomputable local instance instNAmat6 : NormedAlgebra ℂ (Matrix d d ℂ) :=
  Matrix.linftyOpNormedAlgebra

lemma herm_spec {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    ∃ U : Matrix d d ℂ, U ∈ unitaryGroup d ℂ ∧ ∃ E : d → ℝ, H = cd U (fun i => (E i : ℂ)) := by
  refine ⟨hH.eigenvectorUnitary, hH.eigenvectorUnitary.2, hH.eigenvalues, ?_⟩
  have := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at this
  exact this

lemma neg_smul_cd (U : Matrix d d ℂ) (c : ℝ) (E : d → ℝ) :
    -((c : ℂ) • cd U (fun i => (E i : ℂ))) = cd U (fun i => ((-c * E i : ℝ) : ℂ)) := by
  rw [cd_smul, cd_neg]
  congr 1; ext i; push_cast; ring

lemma sqrt_gibbs_formula {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    CFC.sqrt (gibbs β H) =
      (((Real.sqrt (Matrix.trace (NormedSpace.exp (-((β : ℂ) • H)))).re)⁻¹ : ℝ) : ℂ) •
        NormedSpace.exp (-(((β / 2 : ℝ) : ℂ) • H)) := by
  obtain ⟨U, hU, E, rfl⟩ := herm_spec hH
  rw [gibbs_cd hU β E, cd_sqrt hU _ (fun i => div_nonneg (Real.exp_pos _).le
    (Finset.sum_nonneg fun j _ => (Real.exp_pos _).le))]
  rw [neg_smul_cd, neg_smul_cd, cd_exp hU, cd_exp hU, cd_trace hU, cd_smul]
  congr 1
  ext i
  have hZ : (∑ j, Complex.exp (((-β * E j : ℝ) : ℂ))).re = ∑ j, Real.exp (-β * E j) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.ofReal_exp, Complex.ofReal_re]
  rw [hZ, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  congr 1
  rw [Real.sqrt_div' _ (Finset.sum_nonneg fun j _ => (Real.exp_pos _).le)]
  have hs : Real.sqrt (Real.exp (-β * E i)) = Real.exp (-(β / 2) * E i) := by
    have : Real.exp (-β * E i) = Real.exp (-(β / 2) * E i) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [this, Real.sqrt_sq (Real.exp_pos _).le]
  rw [hs]
  ring

lemma hasDerivAt_exp_line (A C : Matrix d d ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => NormedSpace.exp (A + ((r - s : ℝ) : ℂ) • C))
      (fderiv ℂ NormedSpace.exp A C) s := by
  have h0 := hasDerivAt_exp_path A C
  have h1 : HasDerivAt (fun r : ℝ => r - s) 1 s := (hasDerivAt_id s).sub_const s
  have h0' : HasDerivAt (fun θ : ℝ => NormedSpace.exp (A + (θ : ℂ) • C))
      (fderiv ℂ NormedSpace.exp A C) ((fun r : ℝ => r - s) s) := by
    simp only [sub_self]; exact h0
  have := HasDerivAt.scomp (h := fun r : ℝ => r - s) s h0' h1
  rw [one_smul] at this
  exact this

lemma frob_eq_trace (X : Matrix d d ℂ) :
    ∑ i, ∑ j, ‖X i j‖ ^ 2 = (Matrix.trace (Xᴴ * X)).re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

lemma frob_conj {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (M : Matrix d d ℂ) :
    ∑ i, ∑ j, ‖(U * M * Uᴴ) i j‖ ^ 2 = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  rw [frob_eq_trace, frob_eq_trace]
  congr 1
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  have hUU : Uᴴ * U = 1 := conj_mul_unitary hU
  calc Matrix.trace (U * (Mᴴ * Uᴴ) * (U * M * Uᴴ)) = Matrix.trace (U * (Mᴴ * M) * Uᴴ) := by
        congr 1
        calc U * (Mᴴ * Uᴴ) * (U * M * Uᴴ) = U * Mᴴ * (Uᴴ * U) * M * Uᴴ := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Mᴴ * M) := by rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]

lemma gdd_shift (x y c : ℝ) : gdd (x - c) (y - c) = Real.exp (-c) * gdd x y := by
  unfold gdd
  by_cases h : x = y
  · subst h; simp only [if_true]; rw [← Real.exp_add]; ring_nf
  · have h' : x - c ≠ y - c := fun e => h (by linarith)
    rw [if_neg h', if_neg h]
    rw [show x - c - (y - c) = x - y by ring, show x - c = x + -c by ring,
      show y - c = y + -c by ring, Real.exp_add, Real.exp_add]
    ring

lemma sqrt_gibbs_deriv (β : ℝ) (hβ : 0 < β) (H₁ κ : Matrix d d ℂ) (h₁ : H₁.IsHermitian)
    (hκ : κ.IsHermitian) (s : ℝ) :
    ∃ D : Matrix d d ℂ, HasDerivAt (fun r : ℝ => CFC.sqrt (gibbs β (H₁ + (r : ℂ) • κ))) D s ∧
      ∑ i, ∑ j, ‖D i j‖ ^ 2 ≤ (β * specSeminorm κ / 4) ^ 2 := by
  rcases isEmpty_or_nonempty d with hd | hd
  · refine ⟨0, ?_, by simp only [Finset.univ_eq_empty, Finset.sum_empty]; positivity⟩
    have : (fun r : ℝ => CFC.sqrt (gibbs β (H₁ + (r : ℂ) • κ))) = fun _ => 0 := by
      funext r; ext i; exact isEmptyElim i
    rw [this]; exact hasDerivAt_const _ _
  have hHr : ∀ r : ℝ, (H₁ + (r : ℂ) • κ).IsHermitian := by
    intro r
    unfold Matrix.IsHermitian at h₁ hκ ⊢
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, h₁, hκ, Complex.star_def,
      Complex.conj_ofReal]
  obtain ⟨U, hU, Eg, hEg⟩ := herm_spec (hHr s)
  -- the path functions
  set T : ℝ → ℝ := fun r => (Matrix.trace (NormedSpace.exp (-((β : ℂ) • (H₁ + (r : ℂ) • κ))))).re
    with hTdef
  set A := -(((β / 2 : ℝ) : ℂ) • (H₁ + (s : ℂ) • κ)) with hAdef
  set C := -(((β / 2 : ℝ) : ℂ) • κ) with hCdef
  set A' := -((β : ℂ) • (H₁ + (s : ℂ) • κ)) with hA'def
  set C' := -((β : ℂ) • κ) with hC'def
  have hφ : (fun r : ℝ => CFC.sqrt (gibbs β (H₁ + (r : ℂ) • κ))) =
      fun r => (((Real.sqrt (T r))⁻¹ : ℝ) : ℂ) • NormedSpace.exp (A + ((r - s : ℝ) : ℂ) • C) := by
    funext r
    rw [sqrt_gibbs_formula (hHr r) β]
    congr 2
    rw [hAdef, hCdef]
    push_cast
    module
  have hTf : T = fun r => (Matrix.trace (NormedSpace.exp (A' + ((r - s : ℝ) : ℂ) • C'))).re := by
    funext r
    simp only [hTdef, hA'def, hC'def]
    congr 3
    push_cast
    module
  have hE := hasDerivAt_exp_line A C s
  have hT : HasDerivAt T (Matrix.trace (fderiv ℂ NormedSpace.exp A' C')).re s := by
    rw [hTf]
    let trRe : Matrix d d ℂ →L[ℝ] ℝ :=
      Complex.reCLM.comp (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap d ℝ ℂ))
    exact trRe.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_line A' C' s)
  -- eigen-data at `s`
  set Z := ∑ j, Real.exp (-β * Eg j) with hZdef
  have hZpos : 0 < Z :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨Classical.arbitrary d, Finset.mem_univ _⟩
  set K := Uᴴ * κ * U with hKdef
  have hKh : K.IsHermitian := by
    unfold Matrix.IsHermitian at hκ ⊢
    rw [hKdef, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hκ,
      Matrix.mul_assoc]
  have hκU : κ = U * K * Uᴴ := by rw [hKdef]; exact (conj_both hU κ).symm
  have hA : A = cd U (fun i => ((-(β / 2) * Eg i : ℝ) : ℂ)) := by
    rw [hAdef, hEg]; exact neg_smul_cd U (β / 2) Eg
  have hA' : A' = cd U (fun i => ((-β * Eg i : ℝ) : ℂ)) := by
    rw [hA'def, hEg]; exact neg_smul_cd U β Eg
  have hC : C = U * ((-(((β / 2 : ℝ) : ℂ))) • K) * Uᴴ := by
    rw [hCdef, hκU, Matrix.mul_smul, Matrix.smul_mul, neg_smul]
  have hC' : C' = U * ((-((β : ℝ) : ℂ)) • K) * Uᴴ := by
    rw [hC'def, hκU, Matrix.mul_smul, Matrix.smul_mul, neg_smul]
  have hDE : fderiv ℂ NormedSpace.exp A C = U * (Matrix.of fun i j =>
      ((gdd (-(β / 2) * Eg i) (-(β / 2) * Eg j) : ℝ) : ℂ) * ((-(((β / 2 : ℝ) : ℂ))) • K) i j) * Uᴴ := by
    have := fderiv_exp_DK hU (fun i => -(β / 2) * Eg i) ((-(((β / 2 : ℝ) : ℂ))) • K)
    beta_reduce at this
    rw [hA, hC]; exact this
  have hDT : fderiv ℂ NormedSpace.exp A' C' = U * (Matrix.of fun i j =>
      ((gdd (-β * Eg i) (-β * Eg j) : ℝ) : ℂ) * ((-((β : ℝ) : ℂ)) • K) i j) * Uᴴ := by
    have := fderiv_exp_DK hU (fun i => -β * Eg i) ((-((β : ℝ) : ℂ)) • K)
    beta_reduce at this
    rw [hA', hC']; exact this
  have hKdiag : ∀ k, K k k = ((K k k).re : ℂ) := herm_diag_real K hKh
  set m := ∑ i, (Real.exp (-β * Eg i) / Z) * (K i i).re with hmdef
  have hTs : T s = Z := by
    rw [hTf]
    simp only [sub_self, Complex.ofReal_zero, zero_smul, add_zero]
    rw [hA', cd_exp hU, cd_trace hU, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.ofReal_exp, Complex.ofReal_re]
  have hT's : (Matrix.trace (fderiv ℂ NormedSpace.exp A' C')).re = -β * Z * m := by
    rw [hDT, Matrix.trace_mul_cycle, conj_mul_unitary hU, Matrix.one_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.re_sum]
    rw [hmdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hg : gdd (-β * Eg i) (-β * Eg i) = Real.exp (-β * Eg i) := by unfold gdd; simp
    rw [hg, hKdiag i]
    simp only [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp
  -- the scalar factor
  have hsqrtZ : 0 < Real.sqrt Z := Real.sqrt_pos.mpr hZpos
  have hS : HasDerivAt (fun r => (((Real.sqrt (T r))⁻¹ : ℝ) : ℂ))
      (((β * m / (2 * Real.sqrt Z) : ℝ) : ℂ)) s := by
    have h1 := (hT.sqrt (by rw [hTs]; exact hZpos.ne')).inv (by rw [hTs]; exact hsqrtZ.ne')
    have h2 := h1.ofReal_comp
    refine h2.congr_deriv ?_
    rw [hTs, hT's]
    congr 1
    rw [Real.sq_sqrt hZpos.le]
    field_simp
  have hD := hS.smul hE
  rw [hφ]
  refine ⟨_, hD, ?_⟩
  -- the bound
  have hEs : NormedSpace.exp (A + (((s - s : ℝ)) : ℂ) • C) =
      cd U (fun i => ((Real.exp (-(β / 2) * Eg i) : ℝ) : ℂ)) := by
    simp only [sub_self, Complex.ofReal_zero, zero_smul, add_zero]
    rw [hA, cd_exp hU]
    congr 1; ext i; rw [Complex.ofReal_exp]
  set q : d → ℝ := fun i => Real.exp (-(β / 2) * Eg i) / Real.sqrt Z with hqdef
  have hqpos : ∀ i, 0 < q i := fun i => div_pos (Real.exp_pos _) hsqrtZ
  have hqsq : ∀ i, q i ^ 2 = Real.exp (-β * Eg i) / Z := by
    intro i
    rw [hqdef]
    simp only
    rw [div_pow, Real.sq_sqrt hZpos.le, sq, ← Real.exp_add]
    ring_nf
  set h : d → d → ℝ := fun i j => gdd (Real.log (q i)) (Real.log (q j)) with hhdef
  have hlog : ∀ k, Real.log (q k) = -(β / 2) * Eg k - Real.log (Real.sqrt Z) := by
    intro k
    rw [hqdef]
    simp only
    rw [Real.log_div (Real.exp_pos _).ne' hsqrtZ.ne', Real.log_exp]
  have hh : ∀ i j, (Real.sqrt Z)⁻¹ * gdd (-(β / 2) * Eg i) (-(β / 2) * Eg j) = h i j := by
    intro i j
    rw [hhdef]
    simp only
    rw [hlog, hlog, gdd_shift, Real.exp_neg, Real.exp_log hsqrtZ]
  have hhii : ∀ i, h i i = q i := by
    intro i
    rw [hhdef]
    simp only [gdd, if_true]
    exact Real.exp_log (hqpos i)
  set M : Matrix d d ℂ := Matrix.of fun i j => (((β / 2) : ℝ) : ℂ) *
    (-((h i j : ℝ) : ℂ) * K i j + (if i = j then ((m * q i : ℝ) : ℂ) else 0)) with hMdef
  have e1 : ∀ (c : ℂ) (Z' : Matrix d d ℂ), c • (U * Z' * Uᴴ) = U * (c • Z') * Uᴴ := by
    intro c Z'; rw [Matrix.mul_smul, Matrix.smul_mul]
  have hDM : (((Real.sqrt (T s))⁻¹ : ℝ) : ℂ) • fderiv ℂ NormedSpace.exp A C +
      (((β * m / (2 * Real.sqrt Z) : ℝ) : ℂ)) • NormedSpace.exp (A + (((s - s : ℝ)) : ℂ) • C) =
      U * M * Uᴴ := by
    rw [hDE, hEs, hTs]
    unfold cd
    rw [e1, e1, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.diagonal_apply, hMdef]
    have hhij := hh i j
    split_ifs with hij
    · subst hij
      have hq' : q i * Real.sqrt Z = Real.exp (-(β / 2) * Eg i) := by
        rw [hqdef]; simp only; field_simp
      rw [← hq', ← hhij]
      push_cast
      field_simp
    · rw [← hhij]
      push_cast
      field_simp
      ring
  rw [hDM, frob_conj hU M]
  set pp : d → ℝ := fun i => q i ^ 2 with hppdef
  have hpp0 : ∀ i, 0 ≤ pp i := fun i => sq_nonneg _
  have hppsum : ∑ i, pp i = 1 := by
    simp only [hppdef, hqsq]
    rw [← Finset.sum_div, ← hZdef, div_self hZpos.ne']
  have hmpp : m = ∑ i, pp i * (K i i).re := by
    rw [hmdef]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hppdef]; simp only; rw [hqsq]
  have hKsym : ∀ i j, ‖K i j‖ = ‖K j i‖ := by
    intro i j
    have h1 := congrFun (congrFun hKh i) j
    rw [Matrix.conjTranspose_apply] at h1
    rw [← h1, norm_star]
  have hentry : ∀ i j, ‖M i j‖ ^ 2 ≤ (β / 2) ^ 2 * ((pp i + pp j) / 2 * ‖K i j‖ ^ 2 +
      (if i = j then pp i * (m - (K i i).re) ^ 2 - pp i * (K i i).re ^ 2 else 0)) := by
    intro i j
    rw [hMdef, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, if_pos rfl, hhii i]
      have hval : (((β / 2) : ℝ) : ℂ) * (-((q i : ℝ) : ℂ) * K i i + ((m * q i : ℝ) : ℂ)) =
          (((β / 2) * (q i * (m - (K i i).re)) : ℝ) : ℂ) := by
        conv_lhs => rw [hKdiag i]
        push_cast; ring
      have hKn : ‖K i i‖ ^ 2 = (K i i).re ^ 2 := by
        conv_lhs => rw [hKdiag i]
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [hval, Complex.norm_real, Real.norm_eq_abs, sq_abs, hKn, hppdef]
      simp only
      ring_nf
      nlinarith [sq_nonneg (q i)]
    · rw [if_neg hij, if_neg hij, add_zero, add_zero]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      have hb1 : h i j ≤ (q i + q j) / 2 := gdd_log_le _ _ (hqpos i) (hqpos j)
      have hb0 : 0 ≤ h i j := gdd_nonneg _ _
      have hb2 : h i j ^ 2 ≤ (pp i + pp j) / 2 := by
        rw [hppdef]; simp only
        nlinarith [sq_nonneg (q i - q j)]
      rw [mul_pow, mul_pow, sq_abs, sq_abs]
      have := mul_le_mul_of_nonneg_right hb2 (sq_nonneg ‖K i j‖)
      exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
  have hsum1 : ∑ i, ∑ j, ‖M i j‖ ^ 2 ≤ ∑ i, ∑ j, (β / 2) ^ 2 * ((pp i + pp j) / 2 * ‖K i j‖ ^ 2 +
      (if i = j then pp i * (m - (K i i).re) ^ 2 - pp i * (K i i).re ^ 2 else 0)) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
  have hsym : ∑ i, ∑ j, (pp i + pp j) / 2 * ‖K i j‖ ^ 2 = ∑ i, pp i * ∑ j, ‖K j i‖ ^ 2 := by
    have e2 : ∀ i j, (pp i + pp j) / 2 * ‖K i j‖ ^ 2 =
        pp i * ‖K j i‖ ^ 2 / 2 + pp j * ‖K i j‖ ^ 2 / 2 := by
      intro i j; rw [hKsym i j]; ring
    simp only [e2, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => pp j * ‖K i j‖ ^ 2 / 2)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hdiag : ∑ i, (pp i * (m - (K i i).re) ^ 2 - pp i * (K i i).re ^ 2) = -m ^ 2 := by
    have e3 : ∀ i, pp i * (m - (K i i).re) ^ 2 - pp i * (K i i).re ^ 2 =
        m ^ 2 * pp i - 2 * m * (pp i * (K i i).re) := by intro i; ring
    simp only [e3, Finset.sum_sub_distrib, ← Finset.mul_sum, hppsum, ← hmpp]
    ring
  have hvar := var_le hκ hU pp hpp0 hppsum
  rw [← hKdef, ← hmpp] at hvar
  have htot : ∑ i, ∑ j, (β / 2) ^ 2 * ((pp i + pp j) / 2 * ‖K i j‖ ^ 2 +
      (if i = j then pp i * (m - (K i i).re) ^ 2 - pp i * (K i i).re ^ 2 else 0)) =
      (β / 2) ^ 2 * (∑ i, pp i * ∑ j, ‖K j i‖ ^ 2 - m ^ 2) := by
    simp only [← Finset.mul_sum, mul_add, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    rw [← mul_add, ← hsym, hdiag]
    ring
  rw [htot] at hsum1
  calc ∑ i, ∑ j, ‖M i j‖ ^ 2 ≤ (β / 2) ^ 2 * (∑ i, pp i * ∑ j, ‖K j i‖ ^ 2 - m ^ 2) := hsum1
    _ ≤ (β / 2) ^ 2 * (specSeminorm κ ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left hvar (sq_nonneg _)
    _ = (β * specSeminorm κ / 4) ^ 2 := by ring

lemma frob_cs (X Y : Matrix d d ℂ) :
    (Matrix.trace (Xᴴ * Y)).re ≤ Real.sqrt (∑ i, ∑ j, ‖X i j‖ ^ 2) * Real.sqrt (∑ i, ∑ j, ‖Y i j‖ ^ 2) := by
  have h1 : (Matrix.trace (Xᴴ * Y)).re ≤ ∑ i, ∑ j, ‖X i j‖ * ‖Y i j‖ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    calc (star (X i j) * Y i j).re ≤ ‖star (X i j) * Y i j‖ := Complex.re_le_norm _
      _ = ‖X i j‖ * ‖Y i j‖ := by rw [norm_mul, norm_star]
  have h2 : (∑ i, ∑ j, ‖X i j‖ * ‖Y i j‖) ^ 2 ≤
      (∑ i, ∑ j, ‖X i j‖ ^ 2) * (∑ i, ∑ j, ‖Y i j‖ ^ 2) := by
    simp only [← Finset.sum_product']
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : ∑ i, ∑ j, ‖X i j‖ * ‖Y i j‖ ≤
      Real.sqrt (∑ i, ∑ j, ‖X i j‖ ^ 2) * Real.sqrt (∑ i, ∑ j, ‖Y i j‖ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le h2
  linarith

lemma sqrt_gibbs_lip (β : ℝ) (hβ : 0 < β) (H₁ κ : Matrix d d ℂ) (h₁ : H₁.IsHermitian)
    (hκ : κ.IsHermitian) (s t : ℝ) (hst : s ≤ t) :
    ∑ i, ∑ j, ‖(CFC.sqrt (gibbs β (H₁ + (t : ℂ) • κ)) - CFC.sqrt (gibbs β (H₁ + (s : ℂ) • κ))) i j‖ ^ 2
      ≤ (β * specSeminorm κ / 4 * (t - s)) ^ 2 := by
  set φ : ℝ → Matrix d d ℂ := fun r => CFC.sqrt (gibbs β (H₁ + (r : ℂ) • κ)) with hφdef
  set c := β * specSeminorm κ / 4 with hc
  have hder : ∀ r, ∃ D : Matrix d d ℂ, HasDerivAt φ D r ∧ ∑ i, ∑ j, ‖D i j‖ ^ 2 ≤ c ^ 2 :=
    fun r => sqrt_gibbs_deriv β hβ H₁ κ h₁ hκ r
  choose Df hDf hDb using hder
  set Δ := φ t - φ s with hΔ
  set N := ∑ i, ∑ j, ‖Δ i j‖ ^ 2 with hN
  have hN0 : 0 ≤ N := by positivity
  have hc0 : 0 ≤ c := by
    rcases isEmpty_or_nonempty d with hd | hd
    · -- any nonneg works; derive from the derivative bound at an arbitrary point
      have := hDb 0
      by_contra hneg
      push Not at hneg
      have : 0 ≤ c ^ 2 := sq_nonneg c
      -- use seminorm ≥ 0 is not available for empty d; but specSeminorm of empty matrices is 0
      have hs0 : specSeminorm κ = 0 := by
        unfold specSeminorm lamMax lamMin rayleighSet
        have : {r : ℝ | ∃ v : d → ℂ, star v ⬝ᵥ v = 1 ∧ r = (star v ⬝ᵥ (κ *ᵥ v)).re} = ∅ := by
          ext r; simp [dotProduct, Finset.univ_eq_empty]
        rw [this, Real.sSup_empty, Real.sInf_empty, sub_self]
      rw [hc, hs0] at hneg; simp at hneg
    · obtain ⟨v, hv⟩ : ∃ v : d → ℂ, star v ⬝ᵥ v = 1 :=
        ⟨Pi.single (Classical.arbitrary d) 1, by simp [dotProduct, Pi.single_apply]⟩
      have h := rayleigh_le_lamMax κ hκ v hv
      have : 0 ≤ specSeminorm κ := by unfold specSeminorm; linarith [h.1, h.2]
      rw [hc]; positivity
  rcases eq_or_lt_of_le hst with heq | hlt
  · subst heq
    have : Δ = 0 := by rw [hΔ, sub_self]
    rw [hN, this]
    simp
  -- the scalar function
  let ℓ : Matrix d d ℂ →L[ℝ] ℝ := Complex.reCLM.comp
    ((LinearMap.toContinuousLinearMap (Matrix.traceLinearMap d ℝ ℂ)).comp
      (LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℝ Δᴴ)))
  have hℓ : ∀ M, ℓ M = (Matrix.trace (Δᴴ * M)).re := fun M => rfl
  set g : ℝ → ℝ := fun r => ℓ (φ r) with hg
  have hgd : ∀ r, HasDerivAt g (ℓ (Df r)) r := fun r =>
    ℓ.hasFDerivAt.comp_hasDerivAt r (hDf r)
  have hgc : ContinuousOn g (Set.Icc s t) := fun r _ => (hgd r).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope g (fun r => ℓ (Df r)) hlt hgc
    (fun r _ => hgd r)
  have hgdiff : g t - g s = N := by
    simp only [hg, hℓ]
    rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub, ← hΔ, hN, frob_eq_trace]
  have hbound : ℓ (Df ξ) ≤ Real.sqrt N * c := by
    rw [hℓ]
    calc (Matrix.trace (Δᴴ * Df ξ)).re ≤ Real.sqrt N * Real.sqrt (∑ i, ∑ j, ‖Df ξ i j‖ ^ 2) :=
          frob_cs Δ (Df ξ)
      _ ≤ Real.sqrt N * c := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          calc Real.sqrt (∑ i, ∑ j, ‖Df ξ i j‖ ^ 2) ≤ Real.sqrt (c ^ 2) := Real.sqrt_le_sqrt (hDb ξ)
            _ = c := Real.sqrt_sq hc0
  have hts : 0 < t - s := by linarith
  have hkey : N ≤ Real.sqrt N * c * (t - s) := by
    have h1 : g t - g s = ℓ (Df ξ) * (t - s) := by
      rw [hξeq]; field_simp
    calc N = g t - g s := hgdiff.symm
      _ = ℓ (Df ξ) * (t - s) := h1
      _ ≤ Real.sqrt N * c * (t - s) := mul_le_mul_of_nonneg_right hbound hts.le
  have hsq : Real.sqrt N ≤ c * (t - s) := by
    rcases eq_or_lt_of_le (Real.sqrt_nonneg N) with h0 | hpos
    · rw [← h0]; positivity
    · have : Real.sqrt N * Real.sqrt N ≤ Real.sqrt N * (c * (t - s)) := by
        rw [Real.mul_self_sqrt hN0]; linarith
      exact le_of_mul_le_mul_left this hpos
  calc N = Real.sqrt N ^ 2 := (Real.sq_sqrt hN0).symm
    _ ≤ (c * (t - s)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2

end GibbsPath

end ChiAux

namespace PropAux

open Set

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Local existence with a step that depends only on a bound for `A`. -/
lemma local_exist (A : ℝ → Matrix ι ι ℂ) (hA : Continuous A) (M : ℝ) (hM0 : 0 < M)
    (S : Set ℝ) (hM : ∀ t ∈ S, ‖A t‖ ≤ M) (t₀ h : ℝ) (hh : 0 < h) (hhM : 2 * M * h ≤ 1)
    (hsub : Icc (t₀ - h) (t₀ + h) ⊆ S) (x₀ : Matrix ι ι ℂ) :
    ∃ α : ℝ → Matrix ι ι ℂ, α t₀ = x₀ ∧ ∀ t ∈ Icc (t₀ - h) (t₀ + h),
      HasDerivWithinAt α (A t * α t) (Icc (t₀ - h) (t₀ + h)) t := by
  set f : ℝ → Matrix ι ι ℂ → Matrix ι ι ℂ := fun t x => A t * x with hf
  have ht₀ : t₀ ∈ Icc (t₀ - h) (t₀ + h) := ⟨by linarith, by linarith⟩
  have hx0 : 0 ≤ ‖x₀‖ := norm_nonneg _
  let a : NNReal := ⟨‖x₀‖ + 1, by positivity⟩
  let L : NNReal := ⟨M * (2 * ‖x₀‖ + 1), by positivity⟩
  let K : NNReal := ⟨M, hM0.le⟩
  have hPL : IsPicardLindelof f (⟨t₀, ht₀⟩ : Icc (t₀ - h) (t₀ + h)) x₀ a 0 L K := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
      simp only [hf, dist_eq_norm, ← Matrix.mul_sub]
      calc ‖A t * (x - y)‖ ≤ ‖A t‖ * ‖x - y‖ := Matrix.linfty_opNorm_mul _ _
        _ ≤ M * ‖x - y‖ := mul_le_mul_of_nonneg_right (hM t (hsub ht)) (norm_nonneg _)
        _ = (K : ℝ) * ‖x - y‖ := rfl
    · intro x _
      exact (hA.mul continuous_const).continuousOn
    · intro t ht x hx
      have hxb : ‖x‖ ≤ 2 * ‖x₀‖ + 1 := by
        have := mem_closedBall_iff_norm.mp hx
        have h2 : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
          have := norm_add_le (x - x₀) x₀
          rwa [sub_add_cancel] at this
        change ‖x - x₀‖ ≤ ‖x₀‖ + 1 at this
        linarith
      calc ‖f t x‖ = ‖A t * x‖ := rfl
        _ ≤ ‖A t‖ * ‖x‖ := Matrix.linfty_opNorm_mul _ _
        _ ≤ M * (2 * ‖x₀‖ + 1) :=
            mul_le_mul (hM t (hsub ht)) hxb (norm_nonneg _) hM0.le
        _ = (L : ℝ) := rfl
    · show (L : ℝ) * max ((t₀ + h) - t₀) (t₀ - (t₀ - h)) ≤ (a : ℝ) - (0 : NNReal)
      have e1 : (t₀ + h) - t₀ = h := by ring
      have e2 : t₀ - (t₀ - h) = h := by ring
      rw [e1, e2, max_self, NNReal.coe_zero, sub_zero]
      show M * (2 * ‖x₀‖ + 1) * h ≤ ‖x₀‖ + 1
      nlinarith
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, hα0, fun t ht => hα t ht⟩

/-- Gluing two solutions at a common point. -/
lemma glue (A : ℝ → Matrix ι ι ℂ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (α β : ℝ → Matrix ι ι ℂ)
    (hα : ∀ t ∈ Icc a b, HasDerivWithinAt α (A t * α t) (Icc a b) t)
    (hβ : ∀ t ∈ Icc b c, HasDerivWithinAt β (A t * β t) (Icc b c) t) (heq : α b = β b) :
    ∀ t ∈ Icc a c, HasDerivWithinAt (fun s => if s ≤ b then α s else β s)
      (A t * (if t ≤ b then α t else β t)) (Icc a c) t := by
  intro t ht
  set γ := fun s => if s ≤ b then α s else β s with hγ
  have hγα : EqOn γ α (Icc a b) := fun s hs => by simp [hγ, hs.2]
  have hγβ : EqOn γ β (Icc b c) := fun s hs => by
    by_cases h : s ≤ b
    · have : s = b := le_antisymm h hs.1
      subst this; simp [hγ, heq]
    · simp [hγ, h]
  have h1 : HasDerivWithinAt γ (A t * γ t) (Icc a b) t := by
    by_cases htab : t ∈ Icc a b
    · rw [hγα htab]
      exact (hα t htab).congr hγα (hγα htab)
    · have : t ∉ closure (Icc a b) := by rwa [closure_Icc]
      exact HasFDerivWithinAt.of_notMem_closure this
  have h2 : HasDerivWithinAt γ (A t * γ t) (Icc b c) t := by
    by_cases htbc : t ∈ Icc b c
    · rw [hγβ htbc]
      exact (hβ t htbc).congr hγβ (hγβ htbc)
    · have : t ∉ closure (Icc b c) := by rwa [closure_Icc]
      exact HasFDerivWithinAt.of_notMem_closure this
  have := h1.union h2
  rwa [Icc_union_Icc_eq_Icc hab hbc] at this


/-- Solutions on growing symmetric intervals. -/
lemma sym_exist (A : ℝ → Matrix ι ι ℂ) (hA : Continuous A) (M : ℝ) (hM0 : 0 < M) (T : ℝ)
    (hM : ∀ t ∈ Icc (-T) T, ‖A t‖ ≤ M) (h : ℝ) (hh : 0 < h) (hhM : 2 * M * h ≤ 1)
    (x₀ : Matrix ι ι ℂ) :
    ∀ k : ℕ, ((k : ℝ) + 1) * h ≤ T → ∃ α : ℝ → Matrix ι ι ℂ, α 0 = x₀ ∧
      ∀ t ∈ Icc (-(((k : ℝ) + 1) * h)) (((k : ℝ) + 1) * h),
        HasDerivWithinAt α (A t * α t) (Icc (-(((k : ℝ) + 1) * h)) (((k : ℝ) + 1) * h)) t := by
  intro k
  induction k with
  | zero =>
    intro hT
    simp only [Nat.cast_zero, zero_add, one_mul] at hT ⊢
    obtain ⟨α, hα0, hα⟩ := local_exist A hA M hM0 (Icc (-T) T) hM 0 h hh hhM
      (by rw [zero_sub, zero_add]; exact Icc_subset_Icc (by linarith) hT) x₀
    rw [zero_sub, zero_add] at hα
    exact ⟨α, hα0, hα⟩
  | succ k ih =>
    intro hT
    have hk : ((k : ℝ) + 1) * h ≤ T := by
      have : ((k : ℝ) + 1) * h ≤ (((k + 1 : ℕ) : ℝ) + 1) * h := by
        apply mul_le_mul_of_nonneg_right _ hh.le; push_cast; linarith
      linarith
    obtain ⟨α, hα0, hα⟩ := ih hk
    set r := ((k : ℝ) + 1) * h with hr
    have hr0 : 0 < r := by positivity
    have hr' : (((k + 1 : ℕ) : ℝ) + 1) * h = r + h := by rw [hr]; push_cast; ring
    rw [hr'] at hT ⊢
    -- extend to the right
    obtain ⟨β, hβ0, hβ⟩ := local_exist A hA M hM0 (Icc (-T) T) hM r h hh hhM
      (Icc_subset_Icc (by linarith) hT) (α r)
    have hβ' : ∀ t ∈ Icc r (r + h), HasDerivWithinAt β (A t * β t) (Icc r (r + h)) t :=
      fun t ht => (hβ t ⟨by linarith [ht.1], ht.2⟩).mono (Icc_subset_Icc (by linarith) le_rfl)
    have h1 := glue A (show -r ≤ r by linarith) (show r ≤ r + h by linarith) α β hα hβ' hβ0.symm
    set α₁ := fun s => if s ≤ r then α s else β s with hα₁
    -- extend to the left
    obtain ⟨β', hβ'0, hβ'd⟩ := local_exist A hA M hM0 (Icc (-T) T) hM (-r) h hh hhM
      (Icc_subset_Icc (by linarith) (by linarith)) (α₁ (-r))
    have hβ'' : ∀ t ∈ Icc (-r - h) (-r), HasDerivWithinAt β' (A t * β' t) (Icc (-r - h) (-r)) t :=
      fun t ht => (hβ'd t ⟨ht.1, by linarith [ht.2]⟩).mono (Icc_subset_Icc le_rfl (by linarith))
    have h2 := glue A (show -r - h ≤ -r by linarith) (show -r ≤ r + h by linarith) β' α₁ hβ'' h1
      hβ'0
    refine ⟨fun s => if s ≤ -r then β' s else α₁ s, ?_, ?_⟩
    · have : ¬ (0 : ℝ) ≤ -r := by linarith
      simp only [this, if_false, hα₁, show (0 : ℝ) ≤ r from hr0.le, if_true, hα0]
    · rw [show -(r + h) = -r - h by ring]
      exact h2


lemma bound_on (A : ℝ → Matrix ι ι ℂ) (hA : Continuous A) (T : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc (-T) T, ‖A t‖ ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    hA.continuousOn
  exact ⟨max C 0 + 1, by positivity, fun t ht => (hC t ht).trans (by linarith [le_max_left C 0])⟩

/-- A solution on `[-N, N]` for every `N`. -/
lemma interval_exist (A : ℝ → Matrix ι ι ℂ) (hA : Continuous A) (x₀ : Matrix ι ι ℂ) (N : ℕ) :
    ∃ r : ℝ, (N : ℝ) ≤ r ∧ ∃ α : ℝ → Matrix ι ι ℂ, α 0 = x₀ ∧
      ∀ t ∈ Icc (-r) r, HasDerivWithinAt α (A t * α t) (Icc (-r) r) t := by
  obtain ⟨M, hM0, hM⟩ := bound_on A hA ((N : ℝ) + 1)
  set M' := max M 1 with hM'
  have hM'0 : 0 < M' := by positivity
  have hM'b : ∀ t ∈ Icc (-((N : ℝ) + 1)) ((N : ℝ) + 1), ‖A t‖ ≤ M' :=
    fun t ht => (hM t ht).trans (le_max_left _ _)
  set h := 1 / (2 * M') with hh
  have hh0 : 0 < h := by positivity
  have hhM : 2 * M' * h ≤ 1 := by rw [hh]; field_simp; rfl
  have hh2 : h ≤ 1 / 2 := by
    rw [hh, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [le_max_right M 1]
  set k := ⌈(N : ℝ) / h⌉₊ with hk
  have hk1 : (N : ℝ) / h ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < (N : ℝ) / h + 1 := Nat.ceil_lt_add_one (by positivity)
  have hkT : ((k : ℝ) + 1) * h ≤ (N : ℝ) + 1 := by
    have : (k : ℝ) * h < N + h := by
      calc (k : ℝ) * h < ((N : ℝ) / h + 1) * h := mul_lt_mul_of_pos_right hk2 hh0
        _ = N + h := by field_simp
    nlinarith
  have hkN : (N : ℝ) ≤ ((k : ℝ) + 1) * h := by
    have : (N : ℝ) ≤ k * h := by
      rw [div_le_iff₀ hh0] at hk1; linarith
    nlinarith
  obtain ⟨α, hα0, hα⟩ := sym_exist A hA M' hM'0 ((N : ℝ) + 1) hM'b h hh0 hhM x₀ k hkT
  exact ⟨_, hkN, α, hα0, hα⟩

lemma hasDerivAt_of_interior (A : ℝ → Matrix ι ι ℂ) {r t : ℝ} (α : ℝ → Matrix ι ι ℂ)
    (hα : ∀ t ∈ Icc (-r) r, HasDerivWithinAt α (A t * α t) (Icc (-r) r) t) (ht : |t| < r) :
    HasDerivAt α (A t * α t) t := by
  have ht' : t ∈ Ioo (-r) r := ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  exact (hα t (Ioo_subset_Icc_self ht')).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)

/-- Global existence for linear matrix ODEs with continuous coefficients. -/
theorem global_exist (A : ℝ → Matrix ι ι ℂ) (hA : Continuous A) (x₀ : Matrix ι ι ℂ) :
    ∃ U : ℝ → Matrix ι ι ℂ, U 0 = x₀ ∧ ∀ t, HasDerivAt U (A t * U t) t := by
  choose r hr α hα0 hα using interval_exist A hA x₀
  -- uniqueness on `[-m, m]`
  have huniq : ∀ N N' : ℕ, ∀ s : ℝ, |s| ≤ N → |s| ≤ N' → α N s = α N' s := by
    intro N N' s hs hs'
    set m : ℝ := min (N : ℝ) (N' : ℝ) with hm
    have hsm : |s| ≤ m := le_min hs hs'
    by_cases hm0 : m = 0
    · have : s = 0 := by
        rw [hm0] at hsm; exact abs_nonpos_iff.mp hsm
      rw [this, hα0, hα0]
    have hm0' : 0 < m := lt_of_le_of_ne (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Ne.symm hm0)
    obtain ⟨K, hK0, hK⟩ := bound_on A hA m
    have hlip : ∀ t ∈ Ioo (-m) m, LipschitzOnWith (⟨K, hK0.le⟩ : NNReal)
        (fun x : Matrix ι ι ℂ => A t * x) univ := by
      intro t ht
      refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
      simp only [dist_eq_norm, ← Matrix.mul_sub]
      calc ‖A t * (x - y)‖ ≤ ‖A t‖ * ‖x - y‖ := Matrix.linfty_opNorm_mul _ _
        _ ≤ K * ‖x - y‖ := mul_le_mul_of_nonneg_right (hK t (Ioo_subset_Icc_self ht))
            (norm_nonneg _)
    have hmN : m ≤ r N := (min_le_left _ _).trans (hr N)
    have hmN' : m ≤ r N' := (min_le_right _ _).trans (hr N')
    have hcont : ∀ (M : ℕ), m ≤ r M → ContinuousOn (α M) (Icc (-m) m) := by
      intro M hM t ht
      exact ((hα M t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousWithinAt).mono
        (Icc_subset_Icc (by linarith) hM)
    have hder : ∀ (M : ℕ), m ≤ r M → ∀ t ∈ Ioo (-m) m, HasDerivAt (α M) (A t * α M t) t := by
      intro M hM t ht
      exact hasDerivAt_of_interior A (α M) (hα M) (abs_lt.mpr ⟨by linarith [ht.1],
        by linarith [ht.2]⟩)
    have := ODE_solution_unique_of_mem_Icc (v := fun t x => A t * x) (s := fun _ => univ)
      hlip (show (0 : ℝ) ∈ Ioo (-m) m from ⟨by linarith, hm0'⟩) (hcont N hmN) (hder N hmN)
      (fun _ _ => mem_univ _) (hcont N' hmN') (hder N' hmN') (fun _ _ => mem_univ _)
      (by rw [hα0, hα0])
    exact this ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
  refine ⟨fun t => α (⌈|t|⌉₊ + 1) t, ?_, ?_⟩
  · simp only [abs_zero, Nat.ceil_zero, zero_add]
    exact hα0 1
  · intro t
    set N := ⌈|t|⌉₊ + 1 with hN
    have htN : |t| + 1 ≤ N := by
      rw [hN]; push_cast; linarith [Nat.le_ceil |t|]
    have hev : (fun s => α (⌈|s|⌉₊ + 1) s) =ᶠ[nhds t] α N := by
      have : Metric.ball t 1 ∈ nhds t := Metric.ball_mem_nhds t one_pos
      filter_upwards [this] with s hs
      rw [Metric.mem_ball, Real.dist_eq] at hs
      apply huniq
      · push_cast; linarith [Nat.le_ceil |s|]
      · have : |s| ≤ |t| + |s - t| := by
          have := abs_add_le t (s - t)
          rwa [add_sub_cancel] at this
        linarith
    have hd := hasDerivAt_of_interior A (α N) (hα N)
      (show |t| < r N by linarith [hr N])
    have hval : (fun s => α (⌈|s|⌉₊ + 1) s) t = α N t := rfl
    rw [hval]
    exact hd.congr_of_eventuallyEq hev

end PropAux

namespace B8Aux

open PlanckThermal ChiAux

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma exists_propagator (ℏ : ℝ) (G : ℝ → Matrix ι ι ℂ) (hG : Continuous G) :
    ∃ U, IsPropagator ℏ G U := by
  obtain ⟨U, hU0, hU⟩ := PropAux.global_exist (fun t => (-(Complex.I / (ℏ : ℂ))) • G t)
    (hG.const_smul (-(Complex.I / (ℏ : ℂ)))) 1
  refine ⟨U, hU0, fun t i j => ?_⟩
  letI : NormedAddCommGroup (Matrix ι ι ℂ) := Matrix.linftyOpNormedAddCommGroup
  letI : NormedSpace ℝ (Matrix ι ι ℂ) := Matrix.linftyOpNormedSpace
  let E : Matrix ι ι ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Ec : Matrix ι ι ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap E
  have h := Ec.hasFDerivAt.comp_hasDerivAt t (hU t)
  have e : Ec ((-(Complex.I / (ℏ : ℂ))) • G t * U t) =
      -(Complex.I / (ℏ : ℂ)) * (G t * U t) i j := by
    show (((-(Complex.I / (ℏ : ℂ))) • G t) * U t) i j = _
    rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  exact h.congr_deriv e

lemma propagator_spec (ℏ : ℝ) (G : ℝ → Matrix ι ι ℂ) (hG : Continuous G) :
    IsPropagator ℏ G (propagator ℏ G) := by
  have h := exists_propagator ℏ G hG
  unfold propagator
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- Entrywise derivative of a product of matrix curves. -/
lemma hasDerivAt_mul_entry (X Y X' Y' : ℝ → Matrix ι ι ℂ) (t : ℝ)
    (hX : ∀ i j, HasDerivAt (fun s => X s i j) (X' t i j) t)
    (hY : ∀ i j, HasDerivAt (fun s => Y s i j) (Y' t i j) t) (i j : ι) :
    HasDerivAt (fun s => (X s * Y s) i j) ((X' t * Y t + X t * Y' t) i j) t := by
  simp only [Matrix.mul_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hX i k).mul (hY k j)

lemma hasDerivAt_conjTranspose_entry (X X' : ℝ → Matrix ι ι ℂ) (t : ℝ)
    (hX : ∀ i j, HasDerivAt (fun s => X s i j) (X' t i j) t) (i j : ι) :
    HasDerivAt (fun s => (X s)ᴴ i j) ((X' t)ᴴ i j) t := by
  simp only [Matrix.conjTranspose_apply]
  exact (hX j i).star

/-- A propagator of a Hermitian generator is unitary. -/
lemma propagator_unitary (ℏ : ℝ) (G : ℝ → Matrix ι ι ℂ) (hGh : ∀ t, (G t).IsHermitian)
    (U : ℝ → Matrix ι ι ℂ) (hU : IsPropagator ℏ G U) (t : ℝ) : U t ∈ unitaryGroup ι ℂ := by
  obtain ⟨hU0, hUd⟩ := hU
  set A : ℝ → Matrix ι ι ℂ := fun s => (-(Complex.I / (ℏ : ℂ))) • (G s * U s) with hA
  have hd : ∀ s i j, HasDerivAt (fun r => U r i j) (A s i j) s := by
    intro s i j
    simp only [hA, Matrix.smul_apply, smul_eq_mul]
    exact hUd s i j
  have hP : ∀ i j, ∀ s, HasDerivAt (fun r => ((U r)ᴴ * U r) i j)
      (((A s)ᴴ * U s + (U s)ᴴ * A s) i j) s := by
    intro i j s
    exact hasDerivAt_mul_entry (fun r => (U r)ᴴ) U (fun r => (A r)ᴴ) A s
      (hasDerivAt_conjTranspose_entry U A s (hd s)) (hd s) i j
  have hzero : ∀ s, (A s)ᴴ * U s + (U s)ᴴ * A s = 0 := by
    intro s
    have hc : star (-(Complex.I / (ℏ : ℂ))) + -(Complex.I / (ℏ : ℂ)) = 0 := by
      rw [star_neg, star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      ring
    calc (A s)ᴴ * U s + (U s)ᴴ * A s =
        (star (-(Complex.I / (ℏ : ℂ))) + -(Complex.I / (ℏ : ℂ))) • ((U s)ᴴ * G s * U s) := by
          simp only [hA, conjTranspose_smul, conjTranspose_mul, (hGh s).eq, Matrix.smul_mul,
            Matrix.mul_smul, add_smul, Matrix.mul_assoc]
      _ = 0 := by rw [hc, zero_smul]
  have hconst : ∀ i j, ((U t)ᴴ * U t) i j = ((U 0)ᴴ * U 0) i j := by
    intro i j
    have hdiff : Differentiable ℝ (fun r => ((U r)ᴴ * U r) i j) :=
      fun s => (hP i j s).differentiableAt
    have hder : ∀ s, deriv (fun r => ((U r)ᴴ * U r) i j) s = 0 := by
      intro s
      rw [(hP i j s).deriv, hzero s]
      rfl
    exact is_const_of_deriv_eq_zero hdiff hder t 0
  have h1 : (U t)ᴴ * U t = 1 := by
    ext i j
    rw [hconst i j, hU0, conjTranspose_one, Matrix.one_mul]
  exact Matrix.mem_unitaryGroup_iff'.mpr (by rw [Matrix.star_eq_conjTranspose]; exact h1)


/-! ### Arc length on the unit sphere -/

section Arc

variable {κ : Type} [Fintype κ]

/-- squared Euclidean norm -/
noncomputable def nsq (w : κ → ℂ) : ℝ := (star w ⬝ᵥ w).re

lemma nsq_nonneg (w : κ → ℂ) : 0 ≤ nsq w := by
  unfold nsq
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast
  positivity

lemma inner_norm_le (u v : κ → ℂ) : ‖star u ⬝ᵥ v‖ ≤ Real.sqrt (nsq u) * Real.sqrt (nsq v) := by
  have h := A5Bures.cs u v
  rw [← Real.sqrt_mul (nsq_nonneg u)]
  exact Real.le_sqrt_of_sq_le h

/-- Chord bound (scalar mean value argument). -/
lemma lip_bound (z z' : ℝ → κ → ℂ) (hz : ∀ t p, HasDerivAt (fun s => z s p) (z' t p) t)
    (L : ℝ) (hL0 : 0 ≤ L) (hL : ∀ t, nsq (z' t) ≤ L ^ 2) (s t : ℝ) (hst : s ≤ t) :
    nsq (z t - z s) ≤ (L * (t - s)) ^ 2 := by
  set w := z t - z s with hw
  set g : ℝ → ℝ := fun r => (star w ⬝ᵥ z r).re with hg
  have hgd : ∀ r, HasDerivAt g (star w ⬝ᵥ z' r).re r := by
    intro r
    have h1 : HasDerivAt (fun q => star w ⬝ᵥ z q) (star w ⬝ᵥ z' r) r := by
      simp only [dotProduct]
      exact HasDerivAt.fun_sum fun p _ => (hz r p).const_mul _
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt r h1
  have hgdiff : Differentiable ℝ g := fun r => (hgd r).differentiableAt
  have hbound : ∀ r, deriv g r ≤ Real.sqrt (nsq w) * L := by
    intro r
    rw [(hgd r).deriv]
    calc (star w ⬝ᵥ z' r).re ≤ ‖star w ⬝ᵥ z' r‖ := Complex.re_le_norm _
      _ ≤ Real.sqrt (nsq w) * Real.sqrt (nsq (z' r)) := inner_norm_le _ _
      _ ≤ Real.sqrt (nsq w) * L := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          rw [Real.sqrt_le_left hL0]
          exact hL r
  have hmvt := image_sub_le_mul_sub_of_deriv_le hgdiff hbound hst
  have hgw : g t - g s = nsq w := by
    simp only [hg, nsq, hw, ← Complex.sub_re, ← dotProduct_sub]
  rw [hgw] at hmvt
  have hw0 := nsq_nonneg w
  have hsq : Real.sqrt (nsq w) ≤ L * (t - s) := by
    by_cases h0 : nsq w = 0
    · rw [h0, Real.sqrt_zero]; exact mul_nonneg hL0 (by linarith)
    · have hpos : 0 < Real.sqrt (nsq w) := Real.sqrt_pos.mpr (lt_of_le_of_ne hw0 (Ne.symm h0))
      have : Real.sqrt (nsq w) * Real.sqrt (nsq w) ≤ Real.sqrt (nsq w) * (L * (t - s)) := by
        rw [Real.mul_self_sqrt hw0]; linarith
      exact le_of_mul_le_mul_left this hpos
  calc nsq w = Real.sqrt (nsq w) ^ 2 := (Real.sq_sqrt hw0).symm
    _ ≤ (L * (t - s)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2

lemma arcsin_le_div (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Real.arcsin y ≤ y / Real.sqrt (1 - y ^ 2) := by
  rw [← Real.tan_arcsin]
  apply Real.le_tan (Real.arcsin_nonneg.mpr hy0)
  rw [Real.arcsin_lt_pi_div_two]
  exact hy1

/-- Fubini–Study angle of nearby unit vectors. -/
lemma angle_chord (u v : κ → ℂ) (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ2 : δ < 2) (hc : nsq (v - u) ≤ δ ^ 2) :
    Real.arccos ‖star u ⬝ᵥ v‖ ≤ δ / Real.sqrt (1 - δ ^ 2 / 4) := by
  have hre : nsq (v - u) = 2 - 2 * (star u ⬝ᵥ v).re := by
    unfold nsq
    have e1 : star (v - u) ⬝ᵥ (v - u) = star v ⬝ᵥ v + star u ⬝ᵥ u - star u ⬝ᵥ v - star v ⬝ᵥ u := by
      simp only [star_sub, sub_dotProduct, dotProduct_sub]; ring
    have e2 : (star v ⬝ᵥ u).re = (star u ⬝ᵥ v).re := by
      rw [Matrix.star_dotProduct, Complex.star_def, Complex.conj_re]
    rw [e1, Complex.sub_re, Complex.sub_re, Complex.add_re, hu, hv, Complex.one_re, e2]
    ring
  have hlow : 1 - δ ^ 2 / 2 ≤ ‖star u ⬝ᵥ v‖ := by
    have := Complex.re_le_norm (star u ⬝ᵥ v)
    linarith
  have h1 : Real.arccos ‖star u ⬝ᵥ v‖ ≤ Real.arccos (1 - δ ^ 2 / 2) := Real.arccos_le_arccos hlow
  have hy0 : 0 ≤ δ / 2 := by positivity
  have hy1 : δ / 2 < 1 := by linarith
  have h2 : Real.arccos (1 - δ ^ 2 / 2) = 2 * Real.arcsin (δ / 2) := by
    have hcos : Real.cos (2 * Real.arcsin (δ / 2)) = 1 - δ ^ 2 / 2 := by
      rw [Real.cos_two_mul, Real.cos_arcsin, Real.sq_sqrt (by nlinarith)]
      ring
    rw [← hcos, Real.arccos_cos]
    · have := Real.arcsin_nonneg.mpr hy0; linarith
    · have := Real.arcsin_le_pi_div_two (δ / 2); linarith
  have h3 := arcsin_le_div (δ / 2) hy0 hy1
  have e3 : (δ / 2) ^ 2 = δ ^ 2 / 4 := by ring
  rw [e3] at h3
  rw [h2] at h1
  have e4 : 2 * (δ / 2 / Real.sqrt (1 - δ ^ 2 / 4)) = δ / Real.sqrt (1 - δ ^ 2 / 4) := by ring
  linarith

/-- Fubini–Study triangle inequality. -/
lemma fs_tri (x y z : κ → ℂ) (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1)
    (hz : star z ⬝ᵥ z = 1) :
    Real.arccos ‖star x ⬝ᵥ z‖ ≤ Real.arccos ‖star x ⬝ᵥ y‖ + Real.arccos ‖star y ⬝ᵥ z‖ := by
  have key := A5Bures.key_ineq x y z hx hy hz
  have hle : ∀ u v : κ → ℂ, star u ⬝ᵥ u = 1 → star v ⬝ᵥ v = 1 → ‖star u ⬝ᵥ v‖ ≤ 1 := by
    intro u v hu hv
    have := inner_norm_le u v
    simp only [nsq, hu, hv, Complex.one_re, Real.sqrt_one, mul_one] at this
    exact this
  exact A5Bures.arccos_tri _ _ _ (norm_nonneg _) (hle x y hx hy) (norm_nonneg _)
    (hle y z hy hz) key

/-- **Arc-length bound**: a unit-vector curve with speed at most `L` turns by at most `L τ`. -/
lemma arc_bound (z z' : ℝ → κ → ℂ) (hz : ∀ t p, HasDerivAt (fun s => z s p) (z' t p) t)
    (hunit : ∀ t, star (z t) ⬝ᵥ z t = 1) (L : ℝ) (hL0 : 0 ≤ L)
    (hL : ∀ t, nsq (z' t) ≤ L ^ 2) (τ : ℝ) (hτ : 0 ≤ τ) :
    Real.arccos ‖star (z 0) ⬝ᵥ z τ‖ ≤ L * τ := by
  -- subdivision bound for every `N`
  have hsub : ∀ N : ℕ, 0 < N → L * τ / N < 2 →
      Real.arccos ‖star (z 0) ⬝ᵥ z τ‖ ≤ L * τ / Real.sqrt (1 - (L * τ / N) ^ 2 / 4) := by
    intro N hN hsmall
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    set h := τ / N with hh
    have hh0 : 0 ≤ h := by positivity
    have hstep : ∀ k : ℕ, Real.arccos ‖star (z (k * h)) ⬝ᵥ z ((k + 1 : ℕ) * h)‖ ≤
        L * h / Real.sqrt (1 - (L * h) ^ 2 / 4) := by
      intro k
      apply angle_chord _ _ (hunit _) (hunit _) (L * h) (by positivity)
      · rw [hh, ← mul_div_assoc]; exact hsmall
      · have := lip_bound z z' hz L hL0 hL (k * h) ((k + 1 : ℕ) * h)
          (by push_cast; nlinarith)
        have e : ((k + 1 : ℕ) : ℝ) * h - k * h = h := by push_cast; ring
        rw [e] at this
        exact this
    have hind : ∀ m : ℕ, Real.arccos ‖star (z 0) ⬝ᵥ z (m * h)‖ ≤
        m * (L * h / Real.sqrt (1 - (L * h) ^ 2 / 4)) := by
      intro m
      induction m with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, hunit 0, norm_one, Real.arccos_one]
        rfl
      | succ m ih =>
        have htri := fs_tri (z 0) (z (m * h)) (z ((m + 1 : ℕ) * h)) (hunit _) (hunit _) (hunit _)
        have := hstep m
        push_cast at htri this ⊢
        linarith
    have hN2 := hind N
    have e1 : (N : ℝ) * h = τ := by rw [hh]; field_simp
    rw [e1] at hN2
    have e2 : L * h = L * τ / N := by rw [hh]; ring
    rw [e2] at hN2
    have e3 : (N : ℝ) * (L * τ / N / Real.sqrt (1 - (L * τ / N) ^ 2 / 4)) =
        L * τ / Real.sqrt (1 - (L * τ / N) ^ 2 / 4) := by field_simp
    rw [e3] at hN2
    exact hN2
  -- pass to the limit
  have hlim : Filter.Tendsto (fun N : ℕ => L * τ / Real.sqrt (1 - (L * τ / N) ^ 2 / 4))
      Filter.atTop (nhds (L * τ / Real.sqrt (1 - 0 ^ 2 / 4))) := by
    have h0 : Filter.Tendsto (fun N : ℕ => L * τ / (N : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (L * τ)
    have hc : ContinuousAt (fun x : ℝ => L * τ / Real.sqrt (1 - x ^ 2 / 4)) 0 := by
      apply ContinuousAt.div continuousAt_const
      · exact (Real.continuous_sqrt.comp (by fun_prop)).continuousAt
      · norm_num
    exact hc.tendsto.comp h0
  have hev : ∀ᶠ N : ℕ in Filter.atTop, Real.arccos ‖star (z 0) ⬝ᵥ z τ‖ ≤
      L * τ / Real.sqrt (1 - (L * τ / N) ^ 2 / 4) := by
    rw [Filter.eventually_atTop]
    refine ⟨⌈L * τ⌉₊ + 1, fun N hN => hsub N (by omega) ?_⟩
    have hN' : (⌈L * τ⌉₊ : ℝ) + 1 ≤ N := by exact_mod_cast hN
    have hc := Nat.le_ceil (L * τ)
    have hNpos : (0 : ℝ) < N := by linarith [Nat.cast_nonneg (α := ℝ) ⌈L * τ⌉₊]
    rw [div_lt_iff₀ hNpos]
    nlinarith [mul_nonneg hL0 hτ]
  have := ge_of_tendsto hlim hev
  simpa using this

end Arc


/-! ### Operators of the form `1 ⊗ Y` on vectors -/

section KronVec

variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma kron_one_mulVec_apply (Y : Matrix ι ι ℂ) (v : κ × ι → ℂ) (r : κ) (a : ι) :
    (((1 : Matrix κ κ ℂ) ⊗ₖ Y) *ᵥ v) (r, a) = (Y *ᵥ fun b => v (r, b)) a := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single r (fun b _ hb => Finset.sum_eq_zero fun i _ => if_neg (Ne.symm hb))
    (fun h => absurd (Finset.mem_univ r) h)]
  simp

lemma nsq_split (v : κ × ι → ℂ) : nsq v = ∑ r, nsq (fun b => v (r, b)) := by
  simp only [nsq, dotProduct, Fintype.sum_prod_type, Pi.star_apply, Complex.re_sum]

lemma nsq_kron (Y : Matrix ι ι ℂ) (v : κ × ι → ℂ) :
    nsq (((1 : Matrix κ κ ℂ) ⊗ₖ Y) *ᵥ v) = ∑ r, nsq (Y *ᵥ fun b => v (r, b)) := by
  rw [nsq_split]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  funext a
  exact kron_one_mulVec_apply Y v r a

lemma nsq_unitary {Y : Matrix ι ι ℂ} (hY : Y ∈ unitaryGroup ι ℂ) (u : ι → ℂ) :
    nsq (Y *ᵥ u) = nsq u := by
  unfold nsq
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hY, Matrix.one_mulVec]

lemma nsq_kron_le (Y : Matrix ι ι ℂ) (ρ : ℝ) (hY : ∀ u, nsq (Y *ᵥ u) ≤ ρ ^ 2 * nsq u)
    (v : κ × ι → ℂ) : nsq (((1 : Matrix κ κ ℂ) ⊗ₖ Y) *ᵥ v) ≤ ρ ^ 2 * nsq v := by
  rw [nsq_kron, nsq_split v, Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ => hY _

lemma nsq_kron_unitary {Y : Matrix ι ι ℂ} (hY : Y ∈ unitaryGroup ι ℂ) (v : κ × ι → ℂ) :
    nsq (((1 : Matrix κ κ ℂ) ⊗ₖ Y) *ᵥ v) = nsq v := by
  rw [nsq_kron, nsq_split v]
  exact Finset.sum_congr rfl fun r _ => nsq_unitary hY _

lemma nsq_smul (c : ℂ) (v : κ → ℂ) : nsq (c • v) = ‖c‖ ^ 2 * nsq v := by
  unfold nsq
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Complex.star_def, Complex.conj_mul']
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]

end KronVec


/-! ### The speed limit for two evolutions -/

lemma speed_limit (ℏ : ℝ) (hℏ : 0 < ℏ) (G₁ G₂ : ℝ → Matrix ι ι ℂ)
    (hG₁ : ∀ t, (G₁ t).IsHermitian) (hG₂ : ∀ t, (G₂ t).IsHermitian)
    (D : Matrix ι ι ℂ) (hD : ∀ t, G₂ t = G₁ t + D)
    (U₁ U₂ : ℝ → Matrix ι ι ℂ) (hU₁ : IsPropagator ℏ G₁ U₁) (hU₂ : IsPropagator ℏ G₂ U₂)
    (c₀ ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hDb : ∀ u : ι → ℂ, nsq ((D - (c₀ : ℂ) • 1) *ᵥ u) ≤ ρ ^ 2 * nsq u)
    {κ : Type} [Fintype κ] [DecidableEq κ] (Ψ : κ × ι → ℂ) (hΨ : star Ψ ⬝ᵥ Ψ = 1)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    Real.arccos ‖star Ψ ⬝ᵥ (((1 : Matrix κ κ ℂ) ⊗ₖ ((U₁ τ)ᴴ * U₂ τ)) *ᵥ Ψ)‖ ≤ ρ / ℏ * τ := by
  set c : ℂ := -(Complex.I / (ℏ : ℂ)) with hc
  have hcs : star c = -c := by
    rw [hc, star_neg, star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]; ring
  have hcn : ‖c‖ = 1 / ℏ := by
    rw [hc, norm_neg, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hℏ]
  have hu₁ := propagator_unitary ℏ G₁ hG₁ U₁ hU₁
  have hu₂ := propagator_unitary ℏ G₂ hG₂ U₂ hU₂
  have hd₁ : ∀ t i j, HasDerivAt (fun s => U₁ s i j) ((c • (G₁ t * U₁ t)) i j) t := by
    intro t i j; rw [Matrix.smul_apply, smul_eq_mul]; exact hU₁.2 t i j
  have hd₂ : ∀ t i j, HasDerivAt (fun s => U₂ s i j) ((c • (G₂ t * U₂ t)) i j) t := by
    intro t i j; rw [Matrix.smul_apply, smul_eq_mul]; exact hU₂.2 t i j
  set W : ℝ → Matrix ι ι ℂ := fun t => (U₁ t)ᴴ * U₂ t with hW
  have hWd : ∀ t i j, HasDerivAt (fun s => W s i j) ((c • ((U₁ t)ᴴ * D * U₂ t)) i j) t := by
    intro t i j
    have h := hasDerivAt_mul_entry (fun s => (U₁ s)ᴴ) U₂ (fun s => (c • (G₁ s * U₁ s))ᴴ)
      (fun s => c • (G₂ s * U₂ s)) t
      (hasDerivAt_conjTranspose_entry U₁ (fun s => c • (G₁ s * U₁ s)) t (hd₁ t))
      (hd₂ t) i j
    have key : (c • (G₁ t * U₁ t))ᴴ * U₂ t + (U₁ t)ᴴ * (c • (G₂ t * U₂ t)) =
        c • ((U₁ t)ᴴ * D * U₂ t) := by
      rw [conjTranspose_smul, conjTranspose_mul, (hG₁ t).eq, hcs, hD t]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, smul_add, neg_smul]
      simp only [Matrix.mul_assoc]
      abel
    rw [key] at h
    exact h
  -- the phase
  set ω : ℝ := c₀ / ℏ with hω
  set e : ℝ → ℂ := fun t => Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) with he
  have hed : ∀ t, HasDerivAt e (((ω : ℝ) : ℂ) * Complex.I * e t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => (((ω * s : ℝ) : ℂ) * Complex.I)) (((ω : ℝ) : ℂ) * Complex.I) t := by
      have := ((hasDerivAt_id t).const_mul ω).ofReal_comp
      simp only [id, mul_one] at this
      have := this.mul_const Complex.I
      simpa using this
    have := h1.cexp
    simp only [he]
    convert this using 1
    ring
  have hen : ∀ t, ‖e t‖ = 1 := by
    intro t
    simp only [he]
    rw [Complex.norm_exp_ofReal_mul_I]
  have hes : ∀ t, star (e t) * e t = 1 := by
    intro t
    rw [Complex.star_def, Complex.conj_mul', hen t]; norm_num
  set Wt : ℝ → Matrix ι ι ℂ := fun t => e t • W t with hWt
  set B : ℝ → Matrix ι ι ℂ := fun t => (U₁ t)ᴴ * (D - (c₀ : ℂ) • 1) * U₁ t with hB
  have hWtd : ∀ t i j, HasDerivAt (fun s => Wt s i j) ((c • (B t * Wt t)) i j) t := by
    intro t i j
    have h := (hed t).mul (hWd t i j)
    have hfun : (fun s => Wt s i j) = fun s => e s * W s i j := by
      funext s; simp only [hWt, Matrix.smul_apply, smul_eq_mul]
    rw [hfun]
    refine h.congr_deriv ?_
    have hUU : U₁ t * (U₁ t)ᴴ = 1 := unitary_mul_conj (hu₁ t)
    have hBW : B t * Wt t = e t • ((U₁ t)ᴴ * D * U₂ t - (c₀ : ℂ) • W t) := by
      simp only [hB, hWt, hW]
      rw [Matrix.mul_smul]
      congr 1
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.sub_mul, Matrix.smul_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U₁ t) (U₁ t)ᴴ, hUU, Matrix.one_mul]
    rw [hBW]
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hW, hWt]
    rw [hc, hω]
    push_cast
    field_simp
    ring
  -- the vector curve
  set z : ℝ → κ × ι → ℂ := fun t => ((1 : Matrix κ κ ℂ) ⊗ₖ Wt t) *ᵥ Ψ with hz
  set z' : ℝ → κ × ι → ℂ := fun t => c • (((1 : Matrix κ κ ℂ) ⊗ₖ B t) *ᵥ z t) with hz'
  have hzd : ∀ t p, HasDerivAt (fun s => z s p) (z' t p) t := by
    intro t p
    have h : HasDerivAt (fun s => z s p)
        (∑ q, (1 : Matrix κ κ ℂ) p.1 q.1 * (c • (B t * Wt t)) p.2 q.2 * Ψ q) t := by
      simp only [hz, mulVec, dotProduct, kronecker_apply]
      exact HasDerivAt.fun_sum fun q _ => ((hWtd t p.2 q.2).const_mul _).mul_const _
    refine h.congr_deriv ?_
    simp only [hz', hz]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Pi.smul_apply,
      smul_eq_mul]
    simp only [mulVec, dotProduct, kronecker_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.kroneckerMap_apply]
    ring
  have hWtu : ∀ t, Wt t ∈ unitaryGroup ι ℂ := by
    intro t
    rw [Matrix.mem_unitaryGroup_iff']
    simp only [hWt, hW, star_smul, Matrix.star_eq_conjTranspose, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hes t, one_smul]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U₁ t), unitary_mul_conj (hu₁ t), Matrix.one_mul,
      conj_mul_unitary (hu₂ t)]
    rw [mul_comm, hes t, one_smul]
  have hunit : ∀ t, star (z t) ⬝ᵥ z t = 1 := by
    intro t
    simp only [hz]
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, conj_mul_unitary (hWtu t), Matrix.one_kronecker_one, Matrix.one_mulVec, hΨ]
  have hL : ∀ t, nsq (z' t) ≤ (ρ / ℏ) ^ 2 := by
    intro t
    simp only [hz']
    rw [nsq_smul, hcn]
    have hBb : ∀ u : ι → ℂ, nsq (B t *ᵥ u) ≤ ρ ^ 2 * nsq u := by
      intro u
      simp only [hB]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have h1 : (U₁ t)ᴴ ∈ unitaryGroup ι ℂ := by
        have := Unitary.star_mem (hu₁ t)
        rwa [Matrix.star_eq_conjTranspose] at this
      rw [nsq_unitary h1]
      exact (hDb _).trans (by rw [nsq_unitary (hu₁ t)])
    have h2 := nsq_kron_le (κ := κ) (B t) ρ hBb (z t)
    have h3 : nsq (z t) = 1 := by
      unfold nsq; rw [hunit t, Complex.one_re]
    rw [h3, mul_one] at h2
    calc (1 / ℏ) ^ 2 * nsq (((1 : Matrix κ κ ℂ) ⊗ₖ B t) *ᵥ z t) ≤ (1 / ℏ) ^ 2 * ρ ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (ρ / ℏ) ^ 2 := by ring
  have harc := arc_bound z z' hzd hunit (ρ / ℏ) (by positivity) hL τ hτ
  have hz0 : z 0 = Ψ := by
    simp only [hz, hWt, hW, hU₁.1, hU₂.1, he]
    simp
  have hzτ : ‖star (z 0) ⬝ᵥ z τ‖ =
      ‖star Ψ ⬝ᵥ (((1 : Matrix κ κ ℂ) ⊗ₖ ((U₁ τ)ᴴ * U₂ τ)) *ᵥ Ψ)‖ := by
    rw [hz0]
    simp only [hz, hWt, hW]
    rw [Matrix.kronecker_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, norm_mul,
      hen τ, one_mul]
  rw [← hzτ]
  exact harc


/-! ### Purifications -/

section Purif

lemma isPur_sys {r : Type} [Fintype r] [DecidableEq r] (ψ : r × ι → ℂ) (ρ : Matrix ι ι ℂ)
    (h : WildeQIT.Gentle.IsPurification ψ ρ) (U : Matrix ι ι ℂ) :
    WildeQIT.Gentle.IsPurification (((1 : Matrix r r ℂ) ⊗ₖ U) *ᵥ ψ) (U * ρ * Uᴴ) := by
  rw [A5Bures.isPurification_iff] at h ⊢
  have hr : A5Bures.resh (((1 : Matrix r r ℂ) ⊗ₖ U) *ᵥ ψ) = U * A5Bures.resh ψ := by
    ext i j
    simp only [A5Bures.resh]
    rw [kron_one_mulVec_apply]
    simp [mulVec, dotProduct, Matrix.mul_apply, A5Bures.resh]
  rw [hr, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (A5Bures.resh ψ), h,
    Matrix.mul_assoc]

/-- Reshape a purification of a bipartite state into one of its first marginal. -/
def reshPtr {r a b : Type} (ψ : r × (a × b) → ℂ) : (r × b) × a → ℂ :=
  fun p => ψ (p.1.1, (p.2, p.1.2))

lemma isPur_ptr {r a b : Type} [Fintype r] [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b]
    (ψ : r × (a × b) → ℂ) (σ : Matrix (a × b) (a × b) ℂ)
    (h : WildeQIT.Gentle.IsPurification ψ σ) :
    WildeQIT.Gentle.IsPurification (reshPtr ψ) (WildeQIT.partialTraceRight σ) := by
  rw [A5Bures.isPurification_iff] at h ⊢
  rw [← h]
  ext i j
  simp only [A5Bures.resh, reshPtr, Matrix.mul_apply, Matrix.conjTranspose_apply,
    WildeQIT.partialTraceRight, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

lemma inner_ptr {r a b : Type} [Fintype r] [Fintype a] [Fintype b]
    (ψ φ : r × (a × b) → ℂ) : star (reshPtr ψ) ⬝ᵥ reshPtr φ = star ψ ⬝ᵥ φ := by
  simp only [dotProduct, reshPtr, Pi.star_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]

end Purif

/-- Shift bound for `(Δ − c) ⊗ 1`. -/
lemma kron_right_bound {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (X : Matrix a a ℂ) (ρ : ℝ) (hX : ∀ u : a → ℂ, nsq (X *ᵥ u) ≤ ρ ^ 2 * nsq u)
    (v : a × b → ℂ) : nsq ((X ⊗ₖ (1 : Matrix b b ℂ)) *ᵥ v) ≤ ρ ^ 2 * nsq v := by
  have hsplit : ∀ w : a × b → ℂ, nsq w = ∑ m, nsq (fun i => w (i, m)) := by
    intro w
    simp only [nsq, dotProduct, Fintype.sum_prod_type, Pi.star_apply, Complex.re_sum]
    rw [Finset.sum_comm]
  have happ : ∀ m, (fun i => ((X ⊗ₖ (1 : Matrix b b ℂ)) *ᵥ v) (i, m)) =
      X *ᵥ fun i => v (i, m) := by
    intro m
    funext i
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Finset.sum_ite_eq]
  rw [hsplit, hsplit v, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [happ m]
  exact hX _

end B8Aux

open PlanckThermal ChiAux B8Aux in
theorem B8Aux.eqB8 {d : Type} [Fintype d] [DecidableEq d] (ℏ : ℝ) (hℏ : 0 < ℏ) (Mc : Machine d)
    (H₁ H₂ : Matrix d d ℂ) (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (τ : ℝ) (hτ : 0 ≤ τ) :
    buresAngle (Mc.outSM ℏ H₁ τ) (Mc.outSM ℏ H₂ τ) ^ 2 ≤
        τ ^ 2 * specSeminorm (H₁ - H₂) ^ 2 / (4 * ℏ ^ 2) ∧
    buresAngle (Mc.outS ℏ H₁ τ) (Mc.outS ℏ H₂ τ) ≤ τ * specSeminorm (H₁ - H₂) / (2 * ℏ) := by
  set G₁ := Mc.totalHam H₁ with hG₁
  set G₂ := Mc.totalHam H₂ with hG₂
  have hcont : ∀ H : Matrix d d ℂ, Continuous (Mc.totalHam H) := fun H =>
    continuous_const.add Mc.K_cont
  have hherm : ∀ H : Matrix d d ℂ, H.IsHermitian → ∀ t, (Mc.totalHam H t).IsHermitian := by
    intro H hH t
    unfold Machine.totalHam
    refine Matrix.IsHermitian.add ?_ (Mc.K_herm t)
    rw [Matrix.IsHermitian, conjTranspose_kronecker, hH.eq, conjTranspose_one]
  set Δ := H₂ - H₁ with hΔ
  have hΔh : Δ.IsHermitian := h₂.sub h₁
  set D : Matrix (d × Mc.M) (d × Mc.M) ℂ := Δ ⊗ₖ (1 : Matrix Mc.M Mc.M ℂ) with hDdef
  have hD : ∀ t, G₂ t = G₁ t + D := by
    intro t
    have e2 : H₂ = H₁ + Δ := by rw [hΔ]; abel
    simp only [hG₁, hG₂, Machine.totalHam, hDdef]
    rw [e2, Matrix.add_kronecker]
    abel
  set U₁ := propagator ℏ G₁ with hU₁def
  set U₂ := propagator ℏ G₂ with hU₂def
  have hU₁ : IsPropagator ℏ G₁ U₁ := propagator_spec ℏ G₁ (hcont H₁)
  have hU₂ : IsPropagator ℏ G₂ U₂ := propagator_spec ℏ G₂ (hcont H₂)
  set c₀ := (lamMax Δ + lamMin Δ) / 2 with hc₀
  set ρ := specSeminorm Δ / 2 with hρ
  have hρ0 : 0 ≤ ρ := by
    rcases isEmpty_or_nonempty d with hd | hd
    · have h0 : specSeminorm Δ = 0 := by
        unfold specSeminorm lamMax lamMin rayleighSet
        have : {r : ℝ | ∃ v : d → ℂ, star v ⬝ᵥ v = 1 ∧ r = (star v ⬝ᵥ (Δ *ᵥ v)).re} = ∅ := by
          ext r; simp [dotProduct]
        rw [this, Real.sSup_empty, Real.sInf_empty, sub_self]
      rw [hρ, h0]; norm_num
    · obtain ⟨i⟩ := hd
      have hv : star (Pi.single i (1 : ℂ) : d → ℂ) ⬝ᵥ (Pi.single i (1 : ℂ) : d → ℂ) = 1 := by
        simp [dotProduct, Pi.single_apply]
      obtain ⟨h1, h2⟩ := rayleigh_le_lamMax Δ hΔh _ hv
      rw [hρ]; unfold specSeminorm; linarith
  have hDb : ∀ u : (d × Mc.M) → ℂ, nsq ((D - (c₀ : ℂ) • 1) *ᵥ u) ≤ ρ ^ 2 * nsq u := by
    have hX : ∀ u : d → ℂ, nsq ((Δ - (c₀ : ℂ) • 1) *ᵥ u) ≤ ρ ^ 2 * nsq u := by
      intro u
      have hr : ∀ v : d → ℂ, star v ⬝ᵥ v = 1 → |(star v ⬝ᵥ (Δ *ᵥ v)).re - c₀| ≤ ρ := by
        intro v hv
        obtain ⟨h1, h2⟩ := rayleigh_le_lamMax Δ hΔh v hv
        rw [abs_le, hρ, hc₀]
        unfold specSeminorm
        constructor <;> linarith
      exact herm_shift_bound hΔh c₀ ρ hr u
    have e : D - (c₀ : ℂ) • 1 = (Δ - (c₀ : ℂ) • 1) ⊗ₖ (1 : Matrix Mc.M Mc.M ℂ) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, Matrix.add_kronecker, ← neg_smul, ← neg_smul,
        Matrix.smul_kronecker, Matrix.one_kronecker_one]
    intro u
    rw [e]
    exact kron_right_bound _ ρ hX u
  have hu₁ := propagator_unitary ℏ G₁ (hherm H₁ h₁) U₁ hU₁
  have hu₂ := propagator_unitary ℏ G₂ (hherm H₂ h₂) U₂ hU₂
  have hρ0d : WildeQIT.IsDensityOperator Mc.ρ0 := Mc.ρ0_density
  set Ψ := A5Bures.pur Mc.ρ0 with hΨdef
  have hΨ : WildeQIT.Gentle.IsPurification Ψ Mc.ρ0 := A5Bures.pur_isPurification Mc.ρ0 hρ0d.1
  have hΨn : star Ψ ⬝ᵥ Ψ = 1 := A5Bures.dens_norm Ψ Mc.ρ0 hρ0d hΨ
  have hsl := speed_limit ℏ hℏ G₁ G₂ (hherm H₁ h₁) (hherm H₂ h₂) D hD U₁ U₂ hU₁ hU₂ c₀ ρ hρ0
    hDb Ψ hΨn τ hτ
  set x₁ := ((1 : Matrix (d × Mc.M) (d × Mc.M) ℂ) ⊗ₖ U₁ τ) *ᵥ Ψ with hx₁def
  set x₂ := ((1 : Matrix (d × Mc.M) (d × Mc.M) ℂ) ⊗ₖ U₂ τ) *ᵥ Ψ with hx₂def
  have hx₁ : WildeQIT.Gentle.IsPurification x₁ (Mc.outSM ℏ H₁ τ) := isPur_sys Ψ Mc.ρ0 hΨ (U₁ τ)
  have hx₂ : WildeQIT.Gentle.IsPurification x₂ (Mc.outSM ℏ H₂ τ) := isPur_sys Ψ Mc.ρ0 hΨ (U₂ τ)
  have hinner : star x₁ ⬝ᵥ x₂ =
      star Ψ ⬝ᵥ (((1 : Matrix (d × Mc.M) (d × Mc.M) ℂ) ⊗ₖ ((U₁ τ)ᴴ * U₂ τ)) *ᵥ Ψ) := by
    rw [hx₁def, hx₂def, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
  have hdens : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (y : β × α → ℂ) (σ : Matrix α α ℂ), WildeQIT.Gentle.IsPurification y σ →
      star y ⬝ᵥ y = 1 → WildeQIT.IsDensityOperator σ := by
    intro α β _ _ _ _ y σ hy hyn
    refine ⟨?_, ?_⟩
    · have := (A5Bures.isPurification_iff y σ).mp hy
      rw [← this]
      exact Matrix.posSemidef_self_mul_conjTranspose _
    · rw [← A5Bures.pur_norm y σ hy, hyn]
  have hn₁ : star x₁ ⬝ᵥ x₁ = 1 := by
    rw [hx₁def, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, conj_mul_unitary (hu₁ τ), Matrix.one_kronecker_one, Matrix.one_mulVec, hΨn]
  have hn₂ : star x₂ ⬝ᵥ x₂ = 1 := by
    rw [hx₂def, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, conj_mul_unitary (hu₂ τ), Matrix.one_kronecker_one, Matrix.one_mulVec, hΨn]
  have hd₁ := hdens x₁ _ hx₁ hn₁
  have hd₂ := hdens x₂ _ hx₂ hn₂
  have hbound : buresAngle (Mc.outSM ℏ H₁ τ) (Mc.outSM ℏ H₂ τ) ≤ ρ / ℏ * τ := by
    rw [A5Bures.buresAngle_eq]
    calc Real.arccos (WildeQIT.traceNorm (CFC.sqrt (Mc.outSM ℏ H₁ τ) * CFC.sqrt (Mc.outSM ℏ H₂ τ)))
        ≤ Real.arccos ‖star x₁ ⬝ᵥ x₂‖ :=
          Real.arccos_le_arccos (A5Bures.rf_ge _ _ hd₁ hd₂ x₁ x₂ hx₁ hx₂)
      _ ≤ ρ / ℏ * τ := by rw [hinner]; exact hsl
  -- the system outputs
  have hy₁ := isPur_ptr x₁ _ hx₁
  have hy₂ := isPur_ptr x₂ _ hx₂
  have hyn₁ : star (reshPtr x₁) ⬝ᵥ reshPtr x₁ = 1 := by rw [inner_ptr]; exact hn₁
  have hyn₂ : star (reshPtr x₂) ⬝ᵥ reshPtr x₂ = 1 := by rw [inner_ptr]; exact hn₂
  have hds₁ := hdens (reshPtr x₁) _ hy₁ hyn₁
  have hds₂ := hdens (reshPtr x₂) _ hy₂ hyn₂
  have hbound2 : buresAngle (Mc.outS ℏ H₁ τ) (Mc.outS ℏ H₂ τ) ≤ ρ / ℏ * τ := by
    rw [A5Bures.buresAngle_eq]
    calc Real.arccos (WildeQIT.traceNorm (CFC.sqrt (Mc.outS ℏ H₁ τ) * CFC.sqrt (Mc.outS ℏ H₂ τ)))
        ≤ Real.arccos ‖star (reshPtr x₁) ⬝ᵥ reshPtr x₂‖ :=
          Real.arccos_le_arccos (A5Bures.rf_ge _ _ hds₁ hds₂ _ _ hy₁ hy₂)
      _ = Real.arccos ‖star x₁ ⬝ᵥ x₂‖ := by rw [inner_ptr]
      _ ≤ ρ / ℏ * τ := by rw [hinner]; exact hsl
  -- the seminorm is symmetric
  have hsym : specSeminorm (H₁ - H₂) = specSeminorm Δ := by
    have e : H₁ - H₂ = (((-1 : ℝ)) : ℂ) • Δ := by
      rw [hΔ]; push_cast; rw [neg_one_smul, neg_sub]
    rw [e, (PlanckThermal.seminorm_props (d := d)).1 Δ hΔh (-1), abs_neg, abs_one, one_mul]
  rw [hsym]
  have hfinal : ρ / ℏ * τ = τ * specSeminorm Δ / (2 * ℏ) := by
    rw [hρ]; field_simp
  rw [hfinal] at hbound hbound2
  refine ⟨?_, hbound2⟩
  have h0 : 0 ≤ buresAngle (Mc.outSM ℏ H₁ τ) (Mc.outSM ℏ H₂ τ) := by
    rw [A5Bures.buresAngle_eq]; exact Real.arccos_nonneg _
  calc buresAngle (Mc.outSM ℏ H₁ τ) (Mc.outSM ℏ H₂ τ) ^ 2
      ≤ (τ * specSeminorm Δ / (2 * ℏ)) ^ 2 := pow_le_pow_left₀ h0 hbound 2
    _ = τ ^ 2 * specSeminorm Δ ^ 2 / (4 * ℏ ^ 2) := by ring

namespace B8Aux

open PlanckThermal ChiAux

variable {d : Type} [Fintype d] [DecidableEq d]

lemma herm_spec' {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    ∃ U : Matrix d d ℂ, U ∈ unitaryGroup d ℂ ∧ ∃ E : d → ℝ, H = cd U (fun i => (E i : ℂ)) := by
  refine ⟨hH.eigenvectorUnitary, hH.eigenvectorUnitary.2, hH.eigenvalues, ?_⟩
  have := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at this
  exact this

lemma gibbs_density [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    WildeQIT.IsDensityOperator (gibbs β H) := by
  obtain ⟨U, hU, E, rfl⟩ := herm_spec' hH
  rw [gibbs_cd hU β E]
  have hZ : 0 < ∑ j, Real.exp (-β * E j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  constructor
  · exact (cd_posDef hU _ (fun i => div_pos (Real.exp_pos _) hZ)).posSemidef
  · rw [cd_trace hU, ← Complex.ofReal_sum, ← Finset.sum_div, div_self hZ.ne', Complex.ofReal_one]


lemma nonempty_of_machine (Mc : Machine d) : Nonempty d := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := Mc.ρ0_density.2
  simp [Matrix.trace] at this

lemma dens_of_pur {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (y : β × α → ℂ) (σ : Matrix α α ℂ) (hy : WildeQIT.Gentle.IsPurification y σ)
    (hyn : star y ⬝ᵥ y = 1) : WildeQIT.IsDensityOperator σ := by
  refine ⟨?_, ?_⟩
  · have := (A5Bures.isPurification_iff y σ).mp hy
    rw [← this]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  · rw [← A5Bures.pur_norm y σ hy, hyn]

lemma hcont_tot (Mc : Machine d) (H : Matrix d d ℂ) : Continuous (Mc.totalHam H) :=
  continuous_const.add Mc.K_cont

lemma herm_tot (Mc : Machine d) (H : Matrix d d ℂ) (hH : H.IsHermitian) (t : ℝ) :
    (Mc.totalHam H t).IsHermitian := by
  unfold Machine.totalHam
  refine Matrix.IsHermitian.add ?_ (Mc.K_herm t)
  rw [Matrix.IsHermitian, conjTranspose_kronecker, hH.eq, conjTranspose_one]

lemma outS_density (ℏ : ℝ) (Mc : Machine d) (H : Matrix d d ℂ) (hH : H.IsHermitian) (t : ℝ) :
    WildeQIT.IsDensityOperator (Mc.outS ℏ H t) := by
  have hU := propagator_spec ℏ (Mc.totalHam H) (hcont_tot Mc H)
  have hu := propagator_unitary ℏ _ (herm_tot Mc H hH) _ hU t
  have hρ0d : WildeQIT.IsDensityOperator Mc.ρ0 := Mc.ρ0_density
  have hΨ := A5Bures.pur_isPurification Mc.ρ0 hρ0d.1
  have hΨn := A5Bures.dens_norm _ Mc.ρ0 hρ0d hΨ
  set U := propagator ℏ (Mc.totalHam H) t
  set x := ((1 : Matrix (d × Mc.M) (d × Mc.M) ℂ) ⊗ₖ U) *ᵥ A5Bures.pur Mc.ρ0 with hx
  have hxp : WildeQIT.Gentle.IsPurification x (Mc.outSM ℏ H t) := isPur_sys _ Mc.ρ0 hΨ U
  have hxn : star x ⬝ᵥ x = 1 := by
    rw [hx, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, conj_mul_unitary hu, Matrix.one_kronecker_one, Matrix.one_mulVec, hΨn]
  exact dens_of_pur (reshPtr x) _ (isPur_ptr x _ hxp) (by rw [inner_ptr]; exact hxn)

lemma outS_cont (ℏ : ℝ) (Mc : Machine d) (H : Matrix d d ℂ) :
    Continuous (fun t => Mc.outS ℏ H t) := by
  have hU := propagator_spec ℏ (Mc.totalHam H) (hcont_tot Mc H)
  have hUc : Continuous (propagator ℏ (Mc.totalHam H)) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact continuous_iff_continuousAt.mpr fun t => (hU.2 t i j).continuousAt
  have hSM : Continuous (fun t => Mc.outSM ℏ H t) := by
    unfold Machine.outSM
    exact (hUc.matrix_mul continuous_const).matrix_mul hUc.matrix_conjTranspose
  unfold Machine.outS WildeQIT.partialTraceRight
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Matrix.of_apply]
  exact continuous_finset_sum _ fun k _ =>
    (continuous_apply (j, k)).comp ((continuous_apply (i, k)).comp hSM)

end B8Aux

namespace C10Aux

open ChiAux

variable {d : Type} [Fintype d] [DecidableEq d]

lemma herm_spec {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    ∃ U : Matrix d d ℂ, U ∈ unitaryGroup d ℂ ∧ ∃ E : d → ℝ, H = cd U (fun i => (E i : ℂ)) := by
  refine ⟨hH.eigenvectorUnitary, hH.eigenvectorUnitary.2, hH.eigenvalues, ?_⟩
  have := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at this
  exact this

/-- The spectrum of a positive semidefinite matrix lies in `[0, Re Tr A]`. -/
lemma psd_spectrum {A : Matrix d d ℂ} (hA : A.PosSemidef) :
    spectrum ℝ A ⊆ Set.Icc 0 (Matrix.trace A).re := by
  obtain ⟨W, hW, lam, hspec, hnn⟩ : ∃ W : Matrix d d ℂ, W ∈ unitaryGroup d ℂ ∧ ∃ lam : d → ℝ,
      A = cd W (fun i => ((lam i : ℝ) : ℂ)) ∧ ∀ i, 0 ≤ lam i := by
    refine ⟨hA.1.eigenvectorUnitary, hA.1.eigenvectorUnitary.2, hA.1.eigenvalues, ?_,
      hA.eigenvalues_nonneg⟩
    have := hA.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  intro x hx
  rw [hspec] at hx ⊢
  obtain ⟨i, rfl⟩ := spectrum_cd hW _ hx
  constructor
  · exact hnn i
  · rw [cd_trace hW, Complex.re_sum]
    simp only [Complex.ofReal_re]
    exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)

lemma density_spectrum {ρ : Matrix d d ℂ} (hρ : IsDensity ρ) :
    IsSelfAdjoint ρ ∧ spectrum ℝ ρ ⊆ Set.Icc 0 1 := by
  refine ⟨hρ.1.1, ?_⟩
  have := psd_spectrum hρ.1
  rw [hρ.2, Complex.one_re] at this
  exact this

/-- `Re Tr(ρσ) ≤ 1` for density matrices. -/
lemma trace_mul_le_one {ρ σ : Matrix d d ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    (Matrix.trace (ρ * σ)).re ≤ 1 := by
  obtain ⟨U, hU, p, hp⟩ := herm_spec hρ.1.1
  have hUU : Uᴴ * U = 1 := conj_mul_unitary hU
  set τ := Uᴴ * σ * U with hτ
  have hτpsd : τ.PosSemidef := by
    rw [hτ]
    have := hσ.1.conjTranspose_mul_mul_same U
    simpa using this
  have hτtr : Matrix.trace τ = 1 := by
    rw [hτ, Matrix.trace_mul_cycle, unitary_mul_conj hU, Matrix.one_mul, hσ.2]
  have hpnn : ∀ i, 0 ≤ p i := by
    intro i
    have h1 := hρ.1.dotProduct_mulVec_nonneg (U *ᵥ Pi.single i 1)
    rw [hp, cd_quad_col hU] at h1
    exact_mod_cast (Complex.nonneg_iff.mp h1).1
  have hpsum : ∑ i, p i = 1 := by
    have := hρ.2
    rw [hp, cd_trace hU] at this
    exact_mod_cast this
  have hdiag : ∀ i, 0 ≤ (τ i i).re ∧ (τ i i).re ≤ 1 := by
    intro i
    have h0 : ∀ j, 0 ≤ (τ j j).re := fun j => (Complex.nonneg_iff.mp (hτpsd.diag_nonneg)).1
    refine ⟨h0 i, ?_⟩
    have hs : ∑ j, (τ j j).re = 1 := by
      have := congrArg Complex.re hτtr
      rw [Matrix.trace, Complex.re_sum] at this
      simpa using this
    rw [← hs]
    exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
  have htr : Matrix.trace (ρ * σ) = ∑ i, (p i : ℂ) * τ i i := by
    rw [hp]
    unfold cd
    calc Matrix.trace (U * diagonal (fun i => (p i : ℂ)) * Uᴴ * σ)
        = Matrix.trace (diagonal (fun i => (p i : ℂ)) * (Uᴴ * σ * U)) := by
          rw [show U * diagonal (fun i => (p i : ℂ)) * Uᴴ * σ =
            U * (diagonal (fun i => (p i : ℂ)) * (Uᴴ * σ)) by simp only [Matrix.mul_assoc],
            Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = _ := by
          rw [← hτ]
          simp [Matrix.trace, Matrix.diagonal_mul]
  rw [htr, Complex.re_sum]
  calc ∑ i, ((p i : ℂ) * τ i i).re = ∑ i, p i * (τ i i).re := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.re_ofReal_mul]
    _ ≤ ∑ i, p i * 1 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hdiag i).2 (hpnn i)
    _ = 1 := by simp [hpsum]


section Cont

open scoped Matrix.Norms.L2Operator

lemma sqrt_eq_cfc {a : Matrix d d ℂ} (ha : 0 ≤ a) : CFC.sqrt a = cfc Real.sqrt a := by
  rw [CFC.sqrt_eq_real_sqrt a ha, cfcₙ_eq_cfc]

lemma contOn_sqrt : ContinuousOn (fun ρ : Matrix d d ℂ => CFC.sqrt ρ) {ρ | IsDensity ρ} := by
  have h := continuousOn_cfc (Matrix d d ℂ) (isCompact_Icc (a := (0 : ℝ)) (b := 1)) Real.sqrt
  refine (h.mono ?_).congr ?_
  · intro ρ hρ; exact density_spectrum hρ
  · intro ρ hρ; exact sqrt_eq_cfc (Matrix.nonneg_iff_posSemidef.mpr hρ.1)

lemma contOn_traceNorm (R : ℝ) : ContinuousOn (fun M : Matrix d d ℂ => WildeQIT.traceNorm M)
    {M | spectrum ℝ (Mᴴ * M) ⊆ Set.Icc 0 R} := by
  have h := continuousOn_cfc (Matrix d d ℂ) (isCompact_Icc (a := (0 : ℝ)) (b := R)) Real.sqrt
  have hg : ContinuousOn (fun M : Matrix d d ℂ => cfc Real.sqrt (Mᴴ * M))
      {M | spectrum ℝ (Mᴴ * M) ⊆ Set.Icc 0 R} := by
    refine h.comp (by fun_prop) ?_
    intro M hM
    exact ⟨Matrix.isHermitian_conjTranspose_mul_self M, hM⟩
  have heq : Set.EqOn (fun M : Matrix d d ℂ => WildeQIT.traceNorm M)
      (fun M => (Matrix.trace (cfc Real.sqrt (Mᴴ * M))).re)
      {M | spectrum ℝ (Mᴴ * M) ⊆ Set.Icc 0 R} := by
    intro M _
    simp only
    unfold WildeQIT.traceNorm
    rw [sqrt_eq_cfc (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self M))]
  refine ContinuousOn.congr ?_ heq
  exact Complex.continuous_re.comp_continuousOn
    ((continuous_id.matrix_trace).comp_continuousOn hg)

end Cont

lemma rf_spectrum {ρ σ : Matrix d d ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    spectrum ℝ ((CFC.sqrt ρ * CFC.sqrt σ)ᴴ * (CFC.sqrt ρ * CFC.sqrt σ)) ⊆ Set.Icc 0 1 := by
  have hpsd := Matrix.posSemidef_conjTranspose_mul_self (CFC.sqrt ρ * CFC.sqrt σ)
  refine (psd_spectrum hpsd).trans ?_
  apply Set.Icc_subset_Icc le_rfl
  have hsρ : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ := A5Bures.sqrt_conjTranspose ρ
  have hsσ : (CFC.sqrt σ)ᴴ = CFC.sqrt σ := A5Bures.sqrt_conjTranspose σ
  have hρρ : CFC.sqrt ρ * CFC.sqrt ρ = ρ :=
    CFC.sqrt_mul_sqrt_self ρ (Matrix.nonneg_iff_posSemidef.mpr hρ.1)
  have hσσ : CFC.sqrt σ * CFC.sqrt σ = σ :=
    CFC.sqrt_mul_sqrt_self σ (Matrix.nonneg_iff_posSemidef.mpr hσ.1)
  have htr : Matrix.trace ((CFC.sqrt ρ * CFC.sqrt σ)ᴴ * (CFC.sqrt ρ * CFC.sqrt σ)) =
      Matrix.trace (ρ * σ) := by
    rw [conjTranspose_mul, hsρ, hsσ]
    calc Matrix.trace (CFC.sqrt σ * CFC.sqrt ρ * (CFC.sqrt ρ * CFC.sqrt σ))
        = Matrix.trace (CFC.sqrt σ * (ρ * CFC.sqrt σ)) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt ρ) (CFC.sqrt ρ) (CFC.sqrt σ), hρρ]
      _ = Matrix.trace (ρ * CFC.sqrt σ * CFC.sqrt σ) := by
          rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = Matrix.trace (ρ * σ) := by rw [Matrix.mul_assoc, hσσ]
  rw [htr]
  exact trace_mul_le_one hρ hσ

lemma contOn_rf : ContinuousOn
    (fun p : Matrix d d ℂ × Matrix d d ℂ => WildeQIT.traceNorm (CFC.sqrt p.1 * CFC.sqrt p.2))
    ({ρ | IsDensity ρ} ×ˢ {ρ | IsDensity ρ}) := by
  have h1 : ContinuousOn (fun p : Matrix d d ℂ × Matrix d d ℂ => CFC.sqrt p.1 * CFC.sqrt p.2)
      ({ρ | IsDensity ρ} ×ˢ {ρ | IsDensity ρ}) :=
    (contOn_sqrt.comp continuousOn_fst (fun p hp => hp.1)).mul
      (contOn_sqrt.comp continuousOn_snd (fun p hp => hp.2))
  refine (contOn_traceNorm 1).comp h1 ?_
  intro p hp
  exact rf_spectrum hp.1 hp.2


section Main

open scoped Matrix.Norms.L2Operator
open MeasureTheory

lemma density_iff (ρ : Matrix d d ℂ) : IsDensity ρ ↔ 0 ≤ ρ ∧ Matrix.trace ρ = 1 := by
  unfold IsDensity
  rw [Matrix.nonneg_iff_posSemidef]

lemma density_closed : IsClosed {ρ : Matrix d d ℂ | IsDensity ρ} := by
  have : {ρ : Matrix d d ℂ | IsDensity ρ} = {ρ | 0 ≤ ρ} ∩ {ρ | Matrix.trace ρ = 1} := by
    ext ρ; simp [density_iff]
  rw [this]
  exact CStarAlgebra.isClosed_nonneg.inter (isClosed_eq (continuous_id.matrix_trace) continuous_const)

lemma real_mix_density (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (x y : Matrix d d ℂ) (hx : IsDensity x) (hy : IsDensity y) : IsDensity (a • x + b • y) := by
  have := A5Bures.mix_density a b ha hb hab x y hx hy
  rw [← Complex.coe_smul, ← Complex.coe_smul]
  exact this

lemma main_C10 (τ : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : μ (Set.Icc 0 τ)ᶜ = 0) (ρ₁ ρ₂ : ℝ → Matrix d d ℂ)
    (hc₁ : ContinuousOn ρ₁ (Set.Icc 0 τ)) (hc₂ : ContinuousOn ρ₂ (Set.Icc 0 τ))
    (hd₁ : ∀ t ∈ Set.Icc 0 τ, IsDensity (ρ₁ t)) (hd₂ : ∀ t ∈ Set.Icc 0 τ, IsDensity (ρ₂ t)) :
    ∃ t ∈ Set.Icc 0 τ, WildeQIT.traceNorm (CFC.sqrt (ρ₁ t) * CFC.sqrt (ρ₂ t)) ≤
      WildeQIT.traceNorm (CFC.sqrt (matIntegral μ ρ₁) * CFC.sqrt (matIntegral μ ρ₂)) := by
  set D := {ρ : Matrix d d ℂ | IsDensity ρ} with hDdef
  set rf : Matrix d d ℂ × Matrix d d ℂ → ℝ :=
    fun p => WildeQIT.traceNorm (CFC.sqrt p.1 * CFC.sqrt p.2) with hrf
  have hrfc : ContinuousOn rf (D ×ˢ D) := contOn_rf
  -- the interval is nonempty
  have hne : (Set.Icc (0 : ℝ) τ).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, Set.compl_empty, measure_univ] at hμ
    exact one_ne_zero hμ
  -- the path and its minimum
  set F : ℝ → Matrix d d ℂ × Matrix d d ℂ := fun t => (ρ₁ t, ρ₂ t) with hF
  have hFc : ContinuousOn F (Set.Icc 0 τ) := hc₁.prodMk hc₂
  have hFD : Set.MapsTo F (Set.Icc 0 τ) (D ×ˢ D) := fun t ht => ⟨hd₁ t ht, hd₂ t ht⟩
  have hfc : ContinuousOn (rf ∘ F) (Set.Icc 0 τ) := hrfc.comp hFc hFD
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hfc
  set m := rf (F t₀) with hm
  refine ⟨t₀, ht₀, ?_⟩
  -- the superlevel set
  set S := {p : Matrix d d ℂ × Matrix d d ℂ | p ∈ D ×ˢ D ∧ m ≤ rf p} with hS
  have hSconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    obtain ⟨⟨hx1, hx2⟩, hxm⟩ := hx
    obtain ⟨⟨hy1, hy2⟩, hym⟩ := hy
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact real_mix_density a b ha hb hab _ _ hx1 hy1
    · exact real_mix_density a b ha hb hab _ _ hx2 hy2
    · have hcc := A5Bures.rf_concave a b ha hb hab x.1 y.1 x.2 y.2 hx1 hy1 hx2 hy2
      have e : rf (a • x + b • y) = WildeQIT.traceNorm (CFC.sqrt ((a : ℂ) • x.1 + (b : ℂ) • y.1) *
          CFC.sqrt ((a : ℂ) • x.2 + (b : ℂ) • y.2)) := by
        simp only [hrf, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          ← Complex.coe_smul]
      rw [e]
      calc m = a * m + b * m := by rw [← add_mul, hab, one_mul]
        _ ≤ a * rf x + b * rf y := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left hxm ha
            · exact mul_le_mul_of_nonneg_left hym hb
        _ ≤ _ := hcc
  have hSclosed : IsClosed S := by
    have := hrfc.preimage_isClosed_of_isClosed (density_closed.prod density_closed)
      (isClosed_Ici (a := m))
    exact this
  -- the path stays in `S` almost everywhere
  have hae : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) τ := by
    rw [ae_iff]
    exact hμ
  have hFS : ∀ᵐ t ∂μ, F t ∈ S := by
    filter_upwards [hae] with t ht
    exact ⟨hFD ht, hmin ht⟩
  -- integrability
  have hrestr : μ.restrict (Set.Icc 0 τ) = μ := Measure.restrict_eq_self_of_ae_mem hae
  have hFmeas : AEStronglyMeasurable F μ := by
    rw [← hrestr]
    exact hFc.aestronglyMeasurable measurableSet_Icc
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hFc
  have hFint : Integrable F μ := by
    refine Integrable.of_bound hFmeas C ?_
    filter_upwards [hae] with t ht
    exact hC t ht
  have hmem := hSconv.integral_mem hSclosed hFS hFint
  -- identify the integral
  have h1int : Integrable ρ₁ μ := hFint.fst
  have h2int : Integrable ρ₂ μ := hFint.snd
  have hmat : ∀ (ρ : ℝ → Matrix d d ℂ), Integrable ρ μ → ∫ t, ρ t ∂μ = matIntegral μ ρ := by
    intro ρ hρ
    ext i j
    unfold matIntegral
    rw [Matrix.of_apply]
    let L : Matrix d d ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
    exact (L.integral_comp_comm hρ).symm
  have hint : ∫ t, F t ∂μ = (matIntegral μ ρ₁, matIntegral μ ρ₂) := by
    rw [hF, integral_pair h1int h2int, hmat ρ₁ h1int, hmat ρ₂ h2int]
  rw [hint] at hmem
  exact hmem.2

end Main


section Avg

open scoped Matrix.Norms.L2Operator
open MeasureTheory

lemma avg_density (τ : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Icc 0 τ)ᶜ = 0)
    (ρ : ℝ → Matrix d d ℂ) (hc : ContinuousOn ρ (Set.Icc 0 τ))
    (hd : ∀ t ∈ Set.Icc 0 τ, IsDensity (ρ t)) : IsDensity (matIntegral μ ρ) := by
  set D := {σ : Matrix d d ℂ | IsDensity σ} with hDdef
  have hconv : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    exact real_mix_density a b ha hb hab x y hx hy
  have hae : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) τ := by
    rw [ae_iff]
    exact hμ
  have hmem : ∀ᵐ t ∂μ, ρ t ∈ D := by
    filter_upwards [hae] with t ht
    exact hd t ht
  have hrestr : μ.restrict (Set.Icc 0 τ) = μ := Measure.restrict_eq_self_of_ae_mem hae
  have hmeas : AEStronglyMeasurable ρ μ := by
    rw [← hrestr]
    exact hc.aestronglyMeasurable measurableSet_Icc
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hint : Integrable ρ μ := by
    refine Integrable.of_bound hmeas C ?_
    filter_upwards [hae] with t ht
    exact hC t ht
  have hin := hconv.integral_mem density_closed hmem hint
  have hmat : ∫ t, ρ t ∂μ = matIntegral μ ρ := by
    ext i j
    unfold matIntegral
    rw [Matrix.of_apply]
    let L : Matrix d d ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
    exact (L.integral_comp_comm hint).symm
  rw [hmat] at hin
  exact hin

end Avg

end C10Aux

open PlanckThermal MeasureTheory in
theorem C10Aux.eqC10 {d : Type} [Fintype d] [DecidableEq d] (τ : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : μ (Set.Icc 0 τ)ᶜ = 0) (ρ₁ ρ₂ : ℝ → Matrix d d ℂ)
    (hc₁ : ContinuousOn ρ₁ (Set.Icc 0 τ)) (hc₂ : ContinuousOn ρ₂ (Set.Icc 0 τ))
    (hd₁ : ∀ t ∈ Set.Icc 0 τ, IsDensity (ρ₁ t)) (hd₂ : ∀ t ∈ Set.Icc 0 τ, IsDensity (ρ₂ t)) :
    ∃ t ∈ Set.Icc 0 τ,
      buresAngle (matIntegral μ ρ₁) (matIntegral μ ρ₂) ^ 2 ≤ buresAngle (ρ₁ t) (ρ₂ t) ^ 2 := by
  obtain ⟨t₀, ht₀, hle⟩ := C10Aux.main_C10 τ μ hμ ρ₁ ρ₂ hc₁ hc₂ hd₁ hd₂
  refine ⟨t₀, ht₀, ?_⟩
  rw [A5Bures.buresAngle_eq, A5Bures.buresAngle_eq]
  have h := Real.arccos_le_arccos hle
  exact pow_le_pow_left₀ (Real.arccos_nonneg _) h 2

open PlanckThermal ChiAux B8Aux MeasureTheory in
theorem solution {d : Type} [Fintype d] [DecidableEq d] (ℏ β : ℝ) (hℏ : 0 < ℏ) (hβ : 0 < β)
    (Mc : Machine d) (τ : ℝ) (hτ : 0 ≤ τ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc 0 τ)ᶜ = 0) (ε : ℝ) (ℋ : Set (Matrix d d ℂ))
    (hℋ : ∀ H ∈ ℋ, H.IsHermitian) (hth : ThermalizesOn ℏ β ε Mc μ ℋ) :
    ((β * ℏ : ℝ) : EReal) * chi β ℋ ε ≤ (τ : EReal) := by
  haveI := nonempty_of_machine Mc
  have hpos : 0 < β * ℏ := mul_pos hβ hℏ
  have hterm : ∀ H₁ ∈ ℋ, ∀ H₂ ∈ ℋ, specSeminorm (H₁ - H₂) ≠ 0 →
      (2 * buresAngle (gibbs β H₁) (gibbs β H₂) - 4 * ε) / (β * specSeminorm (H₁ - H₂)) ≤
        τ / (β * ℏ) := by
    intro H₁ hH₁ H₂ hH₂ hs
    have h₁ := hℋ H₁ hH₁
    have h₂ := hℋ H₂ hH₂
    have hω₁ := gibbs_density h₁ β
    have hω₂ := gibbs_density h₂ β
    have hc₁ := (outS_cont ℏ Mc H₁).continuousOn (s := Set.Icc 0 τ)
    have hc₂ := (outS_cont ℏ Mc H₂).continuousOn (s := Set.Icc 0 τ)
    have hd₁ : ∀ t ∈ Set.Icc 0 τ, IsDensity (Mc.outS ℏ H₁ t) := fun t _ =>
      outS_density ℏ Mc H₁ h₁ t
    have hd₂ : ∀ t ∈ Set.Icc 0 τ, IsDensity (Mc.outS ℏ H₂ t) := fun t _ =>
      outS_density ℏ Mc H₂ h₂ t
    have ha₁ : WildeQIT.IsDensityOperator (Mc.avgOut ℏ μ H₁) :=
      C10Aux.avg_density τ μ hμ _ hc₁ hd₁
    have ha₂ : WildeQIT.IsDensityOperator (Mc.avgOut ℏ μ H₂) :=
      C10Aux.avg_density τ μ hμ _ hc₂ hd₂
    obtain ⟨t, ht, hC10⟩ := C10Aux.eqC10 τ μ hμ _ _ hc₁ hc₂ hd₁ hd₂
    have hB := (eqB8 ℏ hℏ Mc H₁ H₂ h₁ h₂ t ht.1).2
    have hs0 : 0 ≤ specSeminorm (H₁ - H₂) := by
      obtain ⟨i⟩ := ‹Nonempty d›
      have hv : star (Pi.single i (1 : ℂ) : d → ℂ) ⬝ᵥ (Pi.single i (1 : ℂ) : d → ℂ) = 1 := by
        simp [dotProduct, Pi.single_apply]
      obtain ⟨k1, k2⟩ := rayleigh_le_lamMax (H₁ - H₂) (h₁.sub h₂) _ hv
      unfold specSeminorm; linarith
    have hspos : 0 < specSeminorm (H₁ - H₂) := lt_of_le_of_ne hs0 (Ne.symm hs)
    have hBτ : buresAngle (Mc.outS ℏ H₁ t) (Mc.outS ℏ H₂ t) ≤
        τ * specSeminorm (H₁ - H₂) / (2 * ℏ) := by
      refine hB.trans ?_
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right ht.2 hs0
    have hnn : ∀ ρ σ : Matrix d d ℂ, 0 ≤ buresAngle ρ σ := fun ρ σ => by
      rw [A5Bures.buresAngle_eq]; exact Real.arccos_nonneg _
    have havg : buresAngle (Mc.avgOut ℏ μ H₁) (Mc.avgOut ℏ μ H₂) ≤
        τ * specSeminorm (H₁ - H₂) / (2 * ℏ) := by
      have h2 : buresAngle (Mc.avgOut ℏ μ H₁) (Mc.avgOut ℏ μ H₂) ^ 2 ≤
          (τ * specSeminorm (H₁ - H₂) / (2 * ℏ)) ^ 2 :=
        hC10.trans (pow_le_pow_left₀ (hnn _ _) hBτ 2)
      exact (pow_le_pow_iff_left₀ (hnn _ _) (by positivity) two_ne_zero).mp h2
    have e1 := hth H₁ hH₁
    have e2 := hth H₂ hH₂
    have t1 := A5Bures.buresAngle_triangle (gibbs β H₁) (Mc.avgOut ℏ μ H₁) (gibbs β H₂) hω₁ ha₁ hω₂
    have t2 := A5Bures.buresAngle_triangle (Mc.avgOut ℏ μ H₁) (Mc.avgOut ℏ μ H₂) (gibbs β H₂)
      ha₁ ha₂ hω₂
    have s1 := A5Bures.buresAngle_symm (gibbs β H₁) (Mc.avgOut ℏ μ H₁) hω₁ ha₁
    have key : 2 * buresAngle (gibbs β H₁) (gibbs β H₂) - 4 * ε ≤
        τ * specSeminorm (H₁ - H₂) / ℏ := by
      have : τ * specSeminorm (H₁ - H₂) / ℏ = 2 * (τ * specSeminorm (H₁ - H₂) / (2 * ℏ)) := by
        field_simp
      rw [this]
      linarith
    rw [div_le_div_iff₀ (mul_pos hβ hspos) hpos]
    have : τ * specSeminorm (H₁ - H₂) / ℏ * (β * ℏ) = τ * (β * specSeminorm (H₁ - H₂)) := by
      field_simp
    nlinarith [mul_le_mul_of_nonneg_right key hpos.le]
  have hsup : chi β ℋ ε ≤ ((τ / (β * ℏ) : ℝ) : EReal) := by
    unfold chi
    refine iSup₂_le fun H₁ hH₁ => iSup₂_le fun H₂ hH₂ => iSup_le fun hs => ?_
    exact EReal.coe_le_coe_iff.mpr (hterm H₁ hH₁ H₂ hH₂ hs)
  have key : ∀ X : EReal, X ≤ ((τ / (β * ℏ) : ℝ) : EReal) →
      ((β * ℏ : ℝ) : EReal) * X ≤ (τ : EReal) := by
    intro X hX
    induction X using EReal.rec with
    | bot => rw [EReal.coe_mul_bot_of_pos hpos]; exact bot_le
    | top => exact absurd hX (not_le.mpr (EReal.coe_lt_top _))
    | coe x =>
      have hx : x ≤ τ / (β * ℏ) := EReal.coe_le_coe_iff.mp hX
      rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
      have := mul_le_mul_of_nonneg_left hx hpos.le
      rwa [mul_div_cancel₀ _ hpos.ne'] at this
  exact key _ hsup
