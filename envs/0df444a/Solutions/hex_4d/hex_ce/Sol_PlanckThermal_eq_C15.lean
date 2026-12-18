-- Prove2me | solution 1 for PlanckThermal.eq_C15
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:10:42.380273+00:00
-- url     : https://prove2.me/submissions/7ab1b2f8-1f72-4ebd-b23b-c9933753482c

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic
import Theorems.hex_67.hex_7c.Thm_WildeQIT_Gentle_theorem_9_2_1
import Theorems.hex_51.hex_34.Thm_PlanckThermal_seminorm_props
import Definitions.hex_35.hex_67.Def_PlanckThermal_Machine

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace C15Bures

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


lemma arccos_sqrt_half : Real.arccos (Real.sqrt 2 / 2) = Real.pi / 4 := by
  rw [← Real.cos_pi_div_four, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

lemma angle_le_of_rf (ρ σ : Matrix a a ℂ) (h : Real.sqrt 2 / 2 ≤ traceNorm (CFC.sqrt ρ * CFC.sqrt σ)) :
    PlanckThermal.buresAngle ρ σ ≤ Real.pi / 4 := by
  rw [buresAngle_eq, ← arccos_sqrt_half]
  exact Real.arccos_le_arccos h

lemma midpoint (ω₁ ω₂ : Matrix a a ℂ) (h₁ : IsDensityOperator ω₁) (h₂ : IsDensityOperator ω₂) :
    ∃ ωb : Matrix a a ℂ, IsDensityOperator ωb ∧ PlanckThermal.buresAngle ω₁ ωb ≤ Real.pi / 4 ∧
      PlanckThermal.buresAngle ω₂ ωb ≤ Real.pi / 4 := by
  have p₁ := pur_isPurification ω₁ h₁.1
  obtain ⟨φ₂, hφ₂, he⟩ := rf_attained ω₁ ω₂ h₁ h₂ (pur ω₁) (pur ω₂) p₁
    (pur_isPurification ω₂ h₂.1)
  obtain ⟨f, hfdef⟩ : ∃ f, f = traceNorm (CFC.sqrt ω₁ * CFC.sqrt ω₂) := ⟨_, rfl⟩
  rw [← hfdef] at he
  have hf0 : 0 ≤ f := by rw [hfdef]; exact traceNorm_nonneg' _
  have n₁ := dens_norm _ _ h₁ p₁
  have n₂ := dens_norm _ _ h₂ hφ₂
  have he' : star φ₂ ⬝ᵥ pur ω₁ = (f : ℂ) := by
    rw [show star φ₂ ⬝ᵥ pur ω₁ = star (star (pur ω₁) ⬝ᵥ φ₂) by
      rw [Matrix.star_dotProduct], he]
    simp
  have hpos : 0 < 2 + 2 * f := by linarith
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (Real.sqrt (2 + 2 * f))⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hcdef]; positivity
  have hcc : c * c * (2 + 2 * f) = 1 := by
    rw [hcdef, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  let χ : a × a → ℂ := (c : ℂ) • (pur ω₁ + φ₂)
  let ωb : Matrix a a ℂ := resh χ * (resh χ)ᴴ
  have hpur : IsPurification χ ωb := (isPurification_iff χ ωb).mpr rfl
  have hstarc : star (c : ℂ) = (c : ℂ) := by simp
  have hχn : star χ ⬝ᵥ χ = 1 := by
    simp only [χ, star_smul, smul_dotProduct, dotProduct_smul, star_add, add_dotProduct,
      dotProduct_add, n₁, n₂, he, he', hstarc, smul_eq_mul]
    have : ((c * c * (2 + 2 * f) : ℝ) : ℂ) = 1 := by rw [hcc]; simp
    push_cast at this
    linear_combination this
  have hdens : IsDensityOperator ωb :=
    ⟨Matrix.posSemidef_self_mul_conjTranspose _, by rw [← pur_norm χ ωb hpur, hχn]⟩
  have hov1 : star (pur ω₁) ⬝ᵥ χ = ((c * (1 + f) : ℝ) : ℂ) := by
    simp only [χ, dotProduct_smul, dotProduct_add, n₁, he, smul_eq_mul]
    push_cast
    ring
  have hov2 : star φ₂ ⬝ᵥ χ = ((c * (1 + f) : ℝ) : ℂ) := by
    simp only [χ, dotProduct_smul, dotProduct_add, n₂, he', smul_eq_mul]
    push_cast
    ring
  have hval : Real.sqrt 2 / 2 ≤ c * (1 + f) := by
    have h2 : (Real.sqrt 2 / 2) ^ 2 ≤ (c * (1 + f)) ^ 2 := by
      have e1 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have e2 : (c * (1 + f)) ^ 2 = (1 + f) / 2 := by
        have : c * c = 1 / (2 + 2 * f) := by
          field_simp
          linarith [hcc]
        field_simp
        nlinarith [this]
      rw [e1, e2]
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h2
  refine ⟨ωb, hdens, ?_, ?_⟩
  · apply angle_le_of_rf
    have hg := rf_ge ω₁ ωb h₁ hdens (pur ω₁) χ p₁ hpur
    rw [hov1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hg
    linarith
  · apply angle_le_of_rf
    have hg := rf_ge ω₂ ωb h₂ hdens φ₂ χ hφ₂ hpur
    rw [hov2, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hg
    linarith

lemma trace_sqrt_ge_one (ρ : Matrix a a ℂ) (hρ : IsDensityOperator ρ) :
    1 ≤ (Matrix.trace (CFC.sqrt ρ)).re := by
  have hsP : (CFC.sqrt ρ).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hsH := hsP.isHermitian
  have hss : CFC.sqrt ρ * CFC.sqrt ρ = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.1.nonneg
  have hU : (hsH.eigenvectorUnitary : Matrix a a ℂ) ∈ unitaryGroup a ℂ :=
    (hsH.eigenvectorUnitary).2
  have hnn : ∀ i, 0 ≤ hsH.eigenvalues i := fun i => hsP.eigenvalues_nonneg i
  have hspec0 : CFC.sqrt ρ = (hsH.eigenvectorUnitary : Matrix a a ℂ) *
      diagonal (fun i => ((hsH.eigenvalues i : ℝ) : ℂ)) *
        (hsH.eigenvectorUnitary : Matrix a a ℂ)ᴴ := by
    have := hsH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  obtain ⟨U, hUdef⟩ : ∃ U : Matrix a a ℂ, U = (hsH.eigenvectorUnitary : Matrix a a ℂ) :=
    ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : a → ℝ, lam = hsH.eigenvalues := ⟨_, rfl⟩
  rw [← hUdef, ← hlam] at hspec0
  rw [← hUdef] at hU
  have hnn' : ∀ i, 0 ≤ lam i := by rw [hlam]; exact hnn
  have hUU : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hU
    simpa [Matrix.star_eq_conjTranspose] using this
  have htr1 : Matrix.trace (CFC.sqrt ρ) = ∑ i, ((lam i : ℝ) : ℂ) := by
    rw [hspec0, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, trace_diagonal]
  have htr2 : Matrix.trace (CFC.sqrt ρ * CFC.sqrt ρ) = ∑ i, ((lam i * lam i : ℝ) : ℂ) := by
    rw [hspec0]
    have : U * diagonal (fun i => ((lam i : ℝ) : ℂ)) * Uᴴ *
        (U * diagonal (fun i => ((lam i : ℝ) : ℂ)) * Uᴴ) =
        U * diagonal (fun i => ((lam i * lam i : ℝ) : ℂ)) * Uᴴ := by
      calc U * diagonal (fun i => ((lam i : ℝ) : ℂ)) * Uᴴ *
            (U * diagonal (fun i => ((lam i : ℝ) : ℂ)) * Uᴴ)
          = U * diagonal (fun i => ((lam i : ℝ) : ℂ)) * (Uᴴ * U) *
              diagonal (fun i => ((lam i : ℝ) : ℂ)) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [hUU, Matrix.mul_one, Matrix.mul_assoc U (diagonal _), diagonal_mul_diagonal]
            congr 3
            ext i
            push_cast
            ring
    rw [this, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, trace_diagonal]
  rw [hss, hρ.2] at htr2
  have hsum2 : ∑ i, lam i * lam i = 1 := by
    have := congrArg Complex.re htr2
    rw [Complex.re_sum] at this
    simpa using this.symm
  rw [htr1, Complex.re_sum]
  simp only [Complex.ofReal_re]
  have hS : 0 ≤ ∑ i, lam i := Finset.sum_nonneg fun i _ => hnn' i
  have hle : ∑ i, lam i * lam i ≤ (∑ i, lam i) * (∑ i, lam i) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hnn' j) (Finset.mem_univ i))
        (hnn' i)
  nlinarith

lemma sqrt_scalar (c : ℝ) (hc : 0 ≤ c) :
    CFC.sqrt (((c * c : ℝ) : ℂ) • (1 : Matrix a a ℂ)) = ((c : ℝ) : ℂ) • (1 : Matrix a a ℂ) := by
  apply CFC.sqrt_unique
  · rw [smul_mul_smul, Matrix.one_mul]
    push_cast
    rfl
  · rw [Matrix.nonneg_iff_posSemidef]
    exact Matrix.PosSemidef.one.smul (by exact_mod_cast hc)

lemma traceNorm_smul_sqrt (c : ℝ) (hc : 0 ≤ c) (ρ : Matrix a a ℂ) (hρ : IsDensityOperator ρ) :
    traceNorm (((c : ℝ) : ℂ) • CFC.sqrt ρ) = c * (Matrix.trace (CFC.sqrt ρ)).re := by
  have hsP : (CFC.sqrt ρ).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hcs : ((((c : ℝ) : ℂ) • CFC.sqrt ρ)).PosSemidef := hsP.smul (by exact_mod_cast hc)
  unfold WildeQIT.traceNorm
  rw [hcs.isHermitian.eq, CFC.sqrt_mul_self _ hcs.nonneg, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul]

end C15Bures

open PlanckThermal in
theorem solution :
    (∀ (d : Type) [Fintype d] [DecidableEq d] (β : ℝ), 0 < β → ∀ (ℋ : Set (Matrix d d ℂ)),
        (∀ H ∈ ℋ, H.IsHermitian) → ∀ ε : ℝ, Real.pi / 4 ≤ ε → chi β ℋ ε ≤ 0) ∧
    (∀ (d : Type) [Fintype d] [DecidableEq d] (ω₁ ω₂ : Matrix d d ℂ), IsDensity ω₁ →
        IsDensity ω₂ → ∃ ωbar : Matrix d d ℂ, IsDensity ωbar ∧
          buresAngle ω₁ ωbar ≤ Real.pi / 4 ∧ buresAngle ω₂ ωbar ≤ Real.pi / 4) ∧
    (∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, IsDensity ρ →
        buresAngle ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ρ ≤ Real.pi / 4) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d _ _ β hβ ℋ hℋ ε hε
    have hzero : specSeminorm (0 : Matrix d d ℂ) = 0 := by
      have hsub : rayleighSet (0 : Matrix d d ℂ) ⊆ {0} := by
        rintro r ⟨v, hv, rfl⟩
        simp
      unfold specSeminorm lamMax lamMin
      rcases Set.subset_singleton_iff_eq.mp hsub with h | h
      · rw [h, Real.sSup_empty, Real.sInf_empty]; simp
      · rw [h, csSup_singleton, csInf_singleton]; simp
    have hnonneg : ∀ A : Matrix d d ℂ, A.IsHermitian → 0 ≤ specSeminorm A := by
      intro A hA
      obtain ⟨h1, h2, -, -⟩ := PlanckThermal.seminorm_props (d := d)
      have hneg : specSeminorm (-A) = specSeminorm A := by
        have := h1 A hA (-1)
        rw [show (((-1 : ℝ) : ℂ) • A) = -A by simp] at this
        rw [this]
        simp
      have := h2 A (-A) hA hA.neg
      rw [add_neg_cancel, hzero, hneg] at this
      linarith
    unfold chi
    refine iSup₂_le fun H₁ hH₁ => iSup₂_le fun H₂ hH₂ => iSup_le fun hne => ?_
    have hs : 0 < specSeminorm (H₁ - H₂) :=
      lt_of_le_of_ne (hnonneg _ ((hℋ H₁ hH₁).sub (hℋ H₂ hH₂))) (Ne.symm hne)
    have hD : buresAngle (gibbs β H₁) (gibbs β H₂) ≤ Real.pi / 2 :=
      Real.arccos_le_pi_div_two.mpr (Real.sqrt_nonneg _)
    have hle : (2 * buresAngle (gibbs β H₁) (gibbs β H₂) - 4 * ε) /
        (β * specSeminorm (H₁ - H₂)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    exact_mod_cast hle
  · intro d _ _ ω₁ ω₂ h₁ h₂
    obtain ⟨ωb, hωb, ha, hb⟩ := C15Bures.midpoint ω₁ ω₂ ⟨h₁.1, h₁.2⟩ ⟨h₂.1, h₂.2⟩
    exact ⟨ωb, ⟨hωb.1, hωb.2⟩, ha, hb⟩
  · intro ρ hρ
    have dρ : WildeQIT.IsDensityOperator ρ := ⟨hρ.1, hρ.2⟩
    apply C15Bures.angle_le_of_rf
    have hc0 : (0 : ℝ) ≤ Real.sqrt (1 / 2) := Real.sqrt_nonneg _
    have hhalf : ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        ((Real.sqrt (1 / 2) * Real.sqrt (1 / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [Real.mul_self_sqrt (by norm_num)]
      push_cast
      rfl
    rw [hhalf, C15Bures.sqrt_scalar _ hc0, smul_mul_assoc, Matrix.one_mul,
      C15Bures.traceNorm_smul_sqrt _ hc0 ρ dρ]
    have h1 := C15Bures.trace_sqrt_ge_one ρ dρ
    have h2 : Real.sqrt 2 / 2 = Real.sqrt (1 / 2) := by
      rw [show (1 / 2 : ℝ) = 2 / 4 by norm_num, Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2]
    nlinarith
