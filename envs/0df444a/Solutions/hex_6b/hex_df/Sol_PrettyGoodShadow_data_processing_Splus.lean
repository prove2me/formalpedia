-- Prove2me | solution 1 for PrettyGoodShadow.data_processing_Splus
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:09:33.672769+00:00
-- url     : https://prove2.me/submissions/0987ac72-4d29-4bb5-98b2-03b49fb5affd

import Mathlib
import Definitions.hex_53.hex_cf.Def_PrettyGoodShadow_Delta
import Definitions.hex_df.hex_a0.Def_PrettyGoodShadow_measureLast
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_ff.hex_41.Def_QAlgorithms_Papers_Independent_Intakethird100_P51
import Theorems.hex_34.hex_f6.Thm_QAlgorithms_Papers_Independent_Support50_P17_relativeEntropy_sum_le
import Theorems.hex_4f.hex_e6.Thm_QAlgorithms_Papers_Independent_Intakethird100_P51_inequalityEquivalences

set_option autoImplicit false

open Matrix
open scoped ComplexOrder MatrixOrder

open QAlgorithms.Papers.Independent.Dependency50.P21 (relativeEntropy IsSupported)
open PrettyGoodShadow
open DimFreeShadow (ensembleState)
open ShadowTomography.UpperBound (tensorPow)
open scoped Kronecker

namespace JCP

section Scale
variable {m : Type} [Fintype m] [DecidableEq m]

theorem trace_cfc (H : Matrix m m ℂ) (hH : H.IsHermitian) (g : ℝ → ℝ) :
    (cfc g H).trace = ∑ i, ((g (hH.eigenvalues i) : ℝ) : ℂ) := by
  rw [hH.cfc_eq]; unfold IsHermitian.cfc; rw [Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, trace_diagonal]
  rfl

theorem sum_eig_re (σ : Matrix m m ℂ) (hσ : σ.IsHermitian) :
    ∑ i, hσ.eigenvalues i = σ.trace.re := by
  have h1 := hσ.trace_eq_sum_eigenvalues
  have := congrArg Complex.re h1
  simpa [Complex.re_sum] using this.symm

/-- `Tr(A log(cY)) = log c · Tr A + Tr(A log Y)` when `supp A ⊆ supp Y`. -/
theorem log_scale_trace' (σ X : Matrix m m ℂ) (hσ : σ.PosSemidef) (hX : X.PosSemidef)
    (hs : IsSupported σ X) (c : ℝ) (hc : 0 < c) :
    (σ * cfc Real.log ((c : ℂ) • X)).trace.re = Real.log c * σ.trace.re + (σ * cfc Real.log X).trace.re := by
  classical
  have hXh := hX.isHermitian
  have hsa : IsSelfAdjoint X := hXh
  have hfin : (spectrum ℝ X).Finite := Matrix.finite_real_spectrum
  have hsc : ((c : ℂ) • X) = c • X := (RCLike.real_smul_eq_coe_smul (K := ℂ) c X).symm
  have e1 : cfc Real.log ((c : ℂ) • X) = cfc (fun x : ℝ => Real.log (c * x)) X := by
    rw [hsc]
    exact (cfc_comp_smul c Real.log X ((hfin.image _).continuousOn _) hsa).symm
  rw [e1]
  set V : Matrix m m ℂ := (hXh.eigenvectorUnitary : Matrix m m ℂ) with hV
  set μ := hXh.eigenvalues with hμ
  have hcf : ∀ g : ℝ → ℝ, cfc g X = V * diagonal (fun i => ((g (μ i) : ℝ) : ℂ)) * star V := by
    intro g
    rw [hXh.cfc_eq]; unfold IsHermitian.cfc; rw [Unitary.conjStarAlgAut_apply]; rfl
  have hVV : star V * V = 1 := Unitary.coe_star_mul_self _
  have hVV' : V * star V = 1 := Unitary.coe_mul_star_self _
  have htr : ∀ g : ℝ → ℝ, (σ * cfc g X).trace = ∑ i, (star V * σ * V) i i * ((g (μ i) : ℝ) : ℂ) := by
    intro g
    rw [hcf g, show σ * (V * diagonal (fun i => ((g (μ i) : ℝ) : ℂ)) * star V) =
        (σ * V * diagonal (fun i => ((g (μ i) : ℝ) : ℂ))) * star V by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  have hzero : ∀ i, μ i = 0 → (star V * σ * V) i i = 0 := by
    intro i hi
    set v : m → ℂ := fun a => V a i with hv
    have hXv : X *ᵥ v = 0 := by
      have hXV : X * V = V * diagonal (fun j => ((μ j : ℝ) : ℂ)) := by
        have := hcf id
        rw [cfc_id ℝ X] at this
        rw [this, Matrix.mul_assoc, Matrix.mul_assoc, hVV, Matrix.mul_one]
        rfl
      funext a
      have := congrFun (congrFun hXV a) i
      simp only [Matrix.mul_diagonal] at this
      show ∑ b, X a b * V b i = 0
      rw [← Matrix.mul_apply, this, hi]; simp
    have hσv : σ *ᵥ v = 0 := by
      have hk : v ∈ LinearMap.ker X.mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hXv
      have := hs hk
      rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro a _
    have : (σ * V) a i = 0 := by
      have := congrFun hσv a
      rw [Matrix.mul_apply]; exact this
    rw [this, mul_zero]
  have hsum : ∑ i, (star V * σ * V) i i = σ.trace := by
    show (star V * σ * V).trace = σ.trace
    rw [Matrix.trace_mul_cycle, hVV', Matrix.one_mul]
  rw [htr, htr]
  have hterm : ∀ i, (star V * σ * V) i i * ((Real.log (c * μ i) : ℝ) : ℂ) =
      (Real.log c : ℂ) * (star V * σ * V) i i + (star V * σ * V) i i * ((Real.log (μ i) : ℝ) : ℂ) := by
    intro i
    rcases eq_or_ne (μ i) 0 with h | h
    · rw [hzero i h]; simp
    · rw [Real.log_mul hc.ne' h]; push_cast; ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Complex.add_re, Complex.re_ofReal_mul]

theorem supported_smul (A B : Matrix m m ℂ) (hs : IsSupported A B) (a b : ℝ) (hb : b ≠ 0) :
    IsSupported ((a : ℂ) • A) ((b : ℂ) • B) := by
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  rw [Matrix.smul_mulVec] at hv ⊢
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  have h1 : B *ᵥ v = 0 := (smul_eq_zero.mp hv).resolve_left hb'
  have h2 : v ∈ LinearMap.ker B.mulVecLin := by rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact h1
  have := hs h2
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
  rw [this, smul_zero]

/-- Homogeneity: `D(wX ‖ wY) = w D(X ‖ Y)`. -/
theorem relEnt_smul (X Y : Matrix m m ℂ) (hX : X.PosSemidef) (hY : Y.PosSemidef) (hs : IsSupported X Y)
    (w : ℝ) (hw : 0 ≤ w) :
    relativeEntropy ((w : ℂ) • X) ((w : ℂ) • Y) = ((w * (relativeEntropy X Y).toReal : ℝ) : EReal) := by
  classical
  rcases eq_or_lt_of_le hw with h0 | hpos
  · subst h0
    unfold relativeEntropy
    have hs0 : IsSupported (((0 : ℝ) : ℂ) • X) (((0 : ℝ) : ℂ) • Y) := by
      intro v _; simp [LinearMap.mem_ker]
    rw [if_pos hs0]
    simp only [Complex.ofReal_zero, zero_smul, zero_mul, sub_zero]
    rw [cfc_apply_zero]
    simp
  · unfold relativeEntropy
    rw [if_pos (supported_smul X Y hs w w hpos.ne'), if_pos hs, EReal.toReal_coe]
    congr 1
    have hXh := hX.isHermitian
    have hsa : IsSelfAdjoint X := hXh
    have hfin : (spectrum ℝ X).Finite := Matrix.finite_real_spectrum
    have hsc : ((w : ℂ) • X) = w • X := (RCLike.real_smul_eq_coe_smul (K := ℂ) w X).symm
    have e1 : cfc (fun x : ℝ => x * Real.log x) ((w : ℂ) • X) =
        cfc (fun x : ℝ => w * Real.log w * x + w * (x * Real.log x)) X := by
      rw [hsc, ← cfc_comp_smul w (fun x : ℝ => x * Real.log x) X ((hfin.image _).continuousOn _) hsa]
      congr 1
      funext t
      simp only [smul_eq_mul]
      rcases eq_or_ne t 0 with ht | ht
      · subst ht; simp
      · rw [Real.log_mul hpos.ne' ht]; ring
    rw [Matrix.trace_sub, Complex.sub_re, Matrix.trace_sub, Complex.sub_re, e1, trace_cfc X hXh,
      trace_cfc X hXh, Complex.re_sum, Complex.re_sum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul, log_scale_trace' X Y hX hY hs w hpos]
    simp only [Complex.ofReal_re]
    rw [show ∑ i, (w * Real.log w * hXh.eigenvalues i + w * (hXh.eigenvalues i * Real.log (hXh.eigenvalues i))) =
        w * Real.log w * ∑ i, hXh.eigenvalues i + w * ∑ i, hXh.eigenvalues i * Real.log (hXh.eigenvalues i) by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum], sum_eig_re X hXh]
    ring

end Scale

end JCP

namespace JCP

theorem ereal_sum_coe {L : Type} (s : Finset L) (c : L → ℝ) :
    ∑ x ∈ s, ((c x : ℝ) : EReal) = ((∑ x ∈ s, c x : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]

theorem relEnt_eq_coe {m : Type} [Fintype m] [DecidableEq m] (X Y : Matrix m m ℂ) (hs : IsSupported X Y) :
    relativeEntropy X Y = (((relativeEntropy X Y).toReal : ℝ) : EReal) := by
  unfold relativeEntropy
  rw [if_pos hs, EReal.toReal_coe]

theorem jc : QAlgorithms.Papers.Independent.Intakethird100.P51.JC := by
  intro n k w hw X Y hXY
  classical
  have hX : ∀ j, (X j).PosSemidef := fun j => (hXY j).1
  have hY : ∀ j, (Y j).PosSemidef := fun j => (hXY j).2.1
  have hs : ∀ j, IsSupported (X j) (Y j) := fun j => (hXY j).2.2
  have hw0 : ∀ j, 0 ≤ w j := hw.1
  -- support of the averages
  have hsupp : IsSupported (QAlgorithms.Papers.Independent.Information100.P27.average w X)
      (QAlgorithms.Papers.Independent.Information100.P27.average w Y) := by
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    unfold QAlgorithms.Papers.Independent.Information100.P27.average at hv ⊢
    have hq : ∀ j, 0 ≤ star v ⬝ᵥ (Y j *ᵥ v) := fun j =>
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hY j)).2 v
    have hsum : ∑ j, (w j : ℂ) * (star v ⬝ᵥ (Y j *ᵥ v)) = 0 := by
      have : star v ⬝ᵥ ((∑ j, (w j : ℂ) • Y j) *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
      rw [Matrix.sum_mulVec, dotProduct_sum] at this
      rw [← this]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hterm : ∀ j, (w j : ℂ) * (star v ⬝ᵥ (Y j *ᵥ v)) = 0 := by
      have hnn : ∀ j ∈ Finset.univ, 0 ≤ (w j : ℂ) * (star v ⬝ᵥ (Y j *ᵥ v)) := fun j _ =>
        mul_nonneg (Complex.zero_le_real.mpr (hw0 j)) (hq j)
      intro j
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum j (Finset.mem_univ j)
    rw [Matrix.sum_mulVec]
    apply Finset.sum_eq_zero
    intro j _
    rcases eq_or_lt_of_le (hw0 j) with h0 | hpos
    · rw [← h0]; simp
    · have hw' : (w j : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      have h1 : star v ⬝ᵥ (Y j *ᵥ v) = 0 := (mul_eq_zero.mp (hterm j)).resolve_left hw'
      have h2 : Y j *ᵥ v = 0 := ((hY j).dotProduct_mulVec_zero_iff v).mp h1
      have h3 : v ∈ LinearMap.ker (Y j).mulVecLin := by rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact h2
      have h4 := hs j h3
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h4
      rw [Matrix.smul_mulVec, h4, smul_zero]
  refine ⟨hsupp, ?_⟩
  -- joint subadditivity
  have hA : ∀ j ∈ (Finset.univ : Finset (Fin (k + 1))), ((w j : ℂ) • X j).PosSemidef := fun j _ =>
    (hX j).smul (Complex.zero_le_real.mpr (hw0 j))
  have hB : ∀ j ∈ (Finset.univ : Finset (Fin (k + 1))), ((w j : ℂ) • Y j).PosSemidef := fun j _ =>
    (hY j).smul (Complex.zero_le_real.mpr (hw0 j))
  have hAB : ∀ j ∈ (Finset.univ : Finset (Fin (k + 1))), IsSupported ((w j : ℂ) • X j) ((w j : ℂ) • Y j) := by
    intro j _
    rcases eq_or_lt_of_le (hw0 j) with h0 | hpos
    · rw [← h0]; intro v _; simp [LinearMap.mem_ker]
    · exact supported_smul (X j) (Y j) (hs j) (w j) (w j) hpos.ne'
  have h17 := QAlgorithms.Papers.Independent.Support50.P17.relativeEntropy_sum_le Finset.univ
    (fun j => (w j : ℂ) • X j) (fun j => (w j : ℂ) • Y j) hA hB hAB
  have hR : ∑ j ∈ (Finset.univ : Finset (Fin (k + 1))), relativeEntropy ((w j : ℂ) • X j) ((w j : ℂ) • Y j) =
      ((∑ j, w j * (relativeEntropy (X j) (Y j)).toReal : ℝ) : EReal) := by
    rw [← ereal_sum_coe]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact relEnt_smul (X j) (Y j) (hX j) (hY j) (hs j) (w j) (hw0 j)
  rw [hR] at h17
  have hL : relativeEntropy (QAlgorithms.Papers.Independent.Information100.P27.average w X)
      (QAlgorithms.Papers.Independent.Information100.P27.average w Y) =
      (((relativeEntropy (QAlgorithms.Papers.Independent.Information100.P27.average w X)
        (QAlgorithms.Papers.Independent.Information100.P27.average w Y)).toReal : ℝ) : EReal) :=
    relEnt_eq_coe _ _ hsupp
  have h17' : relativeEntropy (QAlgorithms.Papers.Independent.Information100.P27.average w X)
      (QAlgorithms.Papers.Independent.Information100.P27.average w Y) ≤
      ((∑ j, w j * (relativeEntropy (X j) (Y j)).toReal : ℝ) : EReal) := h17
  rw [hL, EReal.coe_le_coe_iff] at h17'
  exact h17'

theorem mono : QAlgorithms.Papers.Independent.Intakethird100.P51.MONO := by
  obtain ⟨_, h2, h3, h4⟩ := QAlgorithms.Papers.Independent.Intakethird100.P51.inequalityEquivalences
  exact h4 (h2.mpr (h3.mpr jc))

end JCP

namespace JCP

section Reindex
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Reindexing as a star-algebra equivalence. -/
def reindexSAE (e : α ≃ β) : Matrix α α ℂ ≃⋆ₐ[ℂ] Matrix β β ℂ :=
  { (Matrix.reindexAlgEquiv ℂ ℂ e).toRingEquiv with
    map_star' := fun M => by
      ext i j
      simp [Matrix.star_apply, Matrix.reindexAlgEquiv_apply]
    map_smul' := fun r M => by
      ext i j
      simp [Matrix.reindexAlgEquiv_apply] }

theorem reindexSAE_apply (e : α ≃ β) (M : Matrix α α ℂ) : reindexSAE e M = Matrix.reindex e e M := rfl

theorem cfc_reindex (e : α ≃ β) (X : Matrix α α ℂ) (hX : X.IsHermitian) (f : ℝ → ℝ) :
    cfc f (Matrix.reindex e e X) = Matrix.reindex e e (cfc f X) := by
  have hφ : ⇑(reindexSAE e) = fun M => Matrix.reindex e e M := rfl
  have hsa : IsSelfAdjoint X := hX
  have hsa' : IsSelfAdjoint (Matrix.reindex e e X) := by
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex, hX.eq]
  have hcont : Continuous ⇑(reindexSAE e) := by
    rw [hφ]
    refine continuous_pi fun i => continuous_pi fun j => ?_
    show Continuous fun a : Matrix α α ℂ => a (e.symm i) (e.symm j)
    exact (continuous_apply (e.symm j)).comp (continuous_apply (e.symm i))
  have := StarAlgHomClass.map_cfc (reindexSAE e) f X (Matrix.finite_real_spectrum.continuousOn f) hcont hsa
    (by rw [hφ]; exact hsa')
  rw [hφ] at this
  exact this.symm

theorem supported_reindex_of (e : α ≃ β) (X Y : Matrix α α ℂ) (h : IsSupported X Y) :
    IsSupported (Matrix.reindex e e X) (Matrix.reindex e e Y) := by
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  have key : ∀ M : Matrix α α ℂ, (Matrix.reindex e e M) *ᵥ v = (M *ᵥ (v ∘ e)) ∘ e.symm := by
    intro M
    rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm]
  rw [key] at hv
  have h1 : Y *ᵥ (v ∘ e) = 0 := by
    funext a
    have := congrFun hv (e a)
    simpa using this
  have h2 : (v ∘ e) ∈ LinearMap.ker Y.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact h1
  have h3 := h h2
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h3
  rw [key, h3]; rfl

theorem supported_reindex (e : α ≃ β) (X Y : Matrix α α ℂ) :
    IsSupported (Matrix.reindex e e X) (Matrix.reindex e e Y) ↔ IsSupported X Y := by
  constructor
  · intro h
    have := supported_reindex_of e.symm _ _ h
    simpa [Matrix.reindex_apply, Matrix.submatrix_submatrix] using this
  · exact supported_reindex_of e X Y

theorem trace_reindex' (e : α ≃ β) (M : Matrix α α ℂ) : (Matrix.reindex e e M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ (fun b => rfl)

theorem relEnt_reindex (e : α ≃ β) (X Y : Matrix α α ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    relativeEntropy (Matrix.reindex e e X) (Matrix.reindex e e Y) = relativeEntropy X Y := by
  unfold relativeEntropy
  by_cases hs : IsSupported X Y
  · rw [if_pos ((supported_reindex e X Y).mpr hs), if_pos hs, cfc_reindex e X hX, cfc_reindex e Y hY]
    congr 2
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      Matrix.trace_sub, Matrix.trace_sub, ← Matrix.reindex_apply, trace_reindex', ← Matrix.reindex_apply,
      trace_reindex']
  · rw [if_neg (fun h => hs ((supported_reindex e X Y).mp h)), if_neg hs]

end Reindex

end JCP

namespace JCP

theorem kraus_psd {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] {m : ℕ} (E : Fin m → Matrix β α ℂ)
    (X : Matrix α α ℂ) (hX : X.PosSemidef) : (QAlgorithms.krausApply E X).PosSemidef := by
  unfold QAlgorithms.krausApply
  classical
  have : ∀ s : Finset (Fin m), (∑ j ∈ s, E j * X * (E j)ᴴ).PosSemidef := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using Matrix.PosSemidef.zero
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact (hX.mul_mul_conjTranspose_same (E j)).add ih
  exact this Finset.univ

theorem mono_general {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Nonempty α]
    [Nonempty β] (Φ : QAlgorithms.Superop α β) (hΦ : QAlgorithms.IsChannel Φ) (X Y : Matrix α α ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (hs : IsSupported X Y) :
    IsSupported (Φ X) (Φ Y) ∧ (relativeEntropy (Φ X) (Φ Y)).toReal ≤ (relativeEntropy X Y).toReal := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card α = N + 1 :=
    ⟨Fintype.card α - 1, by have := Fintype.card_pos (α := α); omega⟩
  obtain ⟨M, hM⟩ : ∃ M, Fintype.card β = M + 1 :=
    ⟨Fintype.card β - 1, by have := Fintype.card_pos (α := β); omega⟩
  let eα : α ≃ Fin (N + 1) := Fintype.equivFinOfCardEq hN
  let eβ : β ≃ Fin (M + 1) := Fintype.equivFinOfCardEq hM
  obtain ⟨m, E, hE, hΦE⟩ := hΦ
  let Φ' : QAlgorithms.Superop (Fin (N + 1)) (Fin (M + 1)) :=
    fun Z => Matrix.reindex eβ eβ (Φ (Matrix.reindex eα.symm eα.symm Z))
  have hΦ' : QAlgorithms.IsChannel Φ' := by
    refine ⟨m, fun j => Matrix.reindex eβ eα (E j), ?_, fun Z => ?_⟩
    · unfold QAlgorithms.IsKrausFamily at hE ⊢
      have : ∀ j, (Matrix.reindex eβ eα (E j))ᴴ * Matrix.reindex eβ eα (E j) =
          Matrix.reindex eα eα ((E j)ᴴ * E j) := by
        intro j
        rw [Matrix.conjTranspose_reindex, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
          Matrix.submatrix_mul_equiv]
      simp_rw [this]
      have h2 : ∑ x, Matrix.reindex eα eα ((E x)ᴴ * E x) = Matrix.reindex eα eα (∑ x, (E x)ᴴ * E x) := by
        ext i j; simp [Matrix.sum_apply]
      rw [h2, hE]
      ext i j
      simp [Matrix.one_apply]
    · show Matrix.reindex eβ eβ (Φ (Matrix.reindex eα.symm eα.symm Z)) = _
      rw [hΦE]
      unfold QAlgorithms.krausApply
      rw [← Matrix.reindexLinearEquiv_apply ℂ ℂ eβ eβ, map_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Matrix.reindexLinearEquiv_apply]
      ext i k
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Equiv.symm_symm]
      refine Fintype.sum_equiv eα _ _ (fun a => ?_)
      simp only [Equiv.symm_apply_apply]
      congr 1
      exact Fintype.sum_equiv eα _ _ (fun b => by simp)
  have hX' : (Matrix.reindex eα eα X).PosSemidef := hX.submatrix _
  have hY' : (Matrix.reindex eα eα Y).PosSemidef := hY.submatrix _
  have hs' : IsSupported (Matrix.reindex eα eα X) (Matrix.reindex eα eα Y) := supported_reindex_of eα X Y hs
  have hm := JCP.mono N M Φ' hΦ' (Matrix.reindex eα eα X) (Matrix.reindex eα eα Y) hX' hY' hs'
  have hback : ∀ Z : Matrix α α ℂ, Φ' (Matrix.reindex eα eα Z) = Matrix.reindex eβ eβ (Φ Z) := by
    intro Z
    show Matrix.reindex eβ eβ (Φ (Matrix.reindex eα.symm eα.symm (Matrix.reindex eα eα Z))) = _
    congr 2
    ext i j; simp
  rw [hback, hback] at hm
  have hΦX : (Φ X).IsHermitian := by rw [hΦE]; exact (kraus_psd E X hX).isHermitian
  have hΦY : (Φ Y).IsHermitian := by rw [hΦE]; exact (kraus_psd E Y hY).isHermitian
  obtain ⟨h1, h2⟩ := hm
  refine ⟨(supported_reindex eβ _ _).mp h1, ?_⟩
  rw [relEnt_reindex eβ _ _ hΦX hΦY, relEnt_reindex eα _ _ hX.isHermitian hY.isHermitian] at h2
  exact h2

end JCP

namespace DPS
open JCP

section Tensor
variable {d : Type} [Fintype d] [DecidableEq d] {T : ℕ}

variable {d : Type} [Fintype d] [DecidableEq d] {T : ℕ}

def tprod (A : Fin T → Matrix d d ℂ) : Matrix (Fin T → d) (Fin T → d) ℂ :=
  fun x y => ∏ i, A i (x i) (y i)

theorem tprod_mul (A B : Fin T → Matrix d d ℂ) :
    tprod A * tprod B = tprod (fun i => A i * B i) := by
  ext x z
  simp only [tprod, mul_apply]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : d) => A i (x i) b * B i b (z i))]

theorem tprod_conjTranspose (A : Fin T → Matrix d d ℂ) :
    (tprod A)ᴴ = tprod (fun i => (A i)ᴴ) := by
  ext x y
  simp [tprod, conjTranspose_apply, star_prod]

theorem tprod_posSemidef (A : Fin T → Matrix d d ℂ) (hA : ∀ i, (A i).PosSemidef) :
    (tprod A).PosSemidef := by
  have hB : ∀ i, ∃ B : Matrix d d ℂ, A i = Bᴴ * B := fun i => by
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA i).nonneg
    exact ⟨B, hB⟩
  choose B hB using hB
  have : tprod A = (tprod B)ᴴ * tprod B := by
    rw [tprod_conjTranspose, tprod_mul]
    congr 1
    funext i
    exact hB i
  rw [this]
  exact posSemidef_conjTranspose_mul_self _

theorem trace_tprod (A : Fin T → Matrix d d ℂ) : (tprod A).trace = ∏ i, (A i).trace := by
  simp only [Matrix.trace, diag_apply, tprod]
  exact (Fintype.prod_sum (fun i (a : d) => A i a a)).symm

theorem tensorPow_eq_tprod (ρ : Matrix d d ℂ) : tensorPow ρ T = tprod (fun _ => ρ) := rfl

end Tensor

section Meas
variable {d : Type} [Fintype d] [DecidableEq d] (A : Matrix d d ℂ) (s k : ℕ)

/-- The two outcome effects. -/
noncomputable def Fe (β : Fin 2) : Matrix d d ℂ := if β = 1 then A else 1 - A

/-- The product effect `E_b`. -/
noncomputable def Eb (b : Fin k → Fin 2) : Matrix (Fin k → d) (Fin k → d) ℂ := tprod (fun j => Fe A (b j))

/-- Its square root. -/
noncomputable def Qb (b : Fin k → Fin 2) : Matrix (Fin k → d) (Fin k → d) ℂ := CFC.sqrt (Eb A k b)

/-- Kraus operators of `measureLast`, indexed by an outcome string and a basis vector. -/
noncomputable def Kr (be : (Fin k → Fin 2) × (Fin k → d)) :
    Matrix ((Fin s → d) × (Fin k → Fin 2)) (Fin (s + k) → d) ℂ :=
  fun u z => if u.2 = be.1 ∧ (fun i => z (Fin.castAdd k i)) = u.1 then
    Qb A k be.1 be.2 (fun j => z (Fin.natAdd s j)) else 0

variable {A}

theorem Eb_psd (hA : QAlgorithms.IsEffect A) (b : Fin k → Fin 2) : (Eb A k b).PosSemidef := by
  unfold Eb
  apply tprod_posSemidef
  intro j
  unfold Fe
  split_ifs
  · exact hA.1
  · exact hA.2

theorem Qb_sq (hA : QAlgorithms.IsEffect A) (b : Fin k → Fin 2) : Qb A k b * Qb A k b = Eb A k b := by
  unfold Qb
  exact CFC.sqrt_mul_sqrt_self (Eb A k b) (Eb_psd k hA b).nonneg

theorem Qb_herm (b : Fin k → Fin 2) : (Qb A k b)ᴴ = Qb A k b := by
  unfold Qb
  have : IsSelfAdjoint (CFC.sqrt (Eb A k b)) := (CFC.sqrt_nonneg _).isSelfAdjoint
  exact this

theorem sum_Eb (b' : Unit) : ∑ b : Fin k → Fin 2, Eb A k b = 1 := by
  ext c c'
  rw [Matrix.sum_apply]
  unfold Eb tprod
  rw [← Fintype.prod_sum (fun (j : Fin k) (β : Fin 2) => Fe A β (c j) (c' j))]
  have : ∀ j, ∑ β : Fin 2, Fe A β (c j) (c' j) = (1 : Matrix d d ℂ) (c j) (c' j) := by
    intro j
    rw [Fin.sum_univ_two]
    unfold Fe
    simp only [show (0 : Fin 2) ≠ 1 from by decide, if_false, if_true]
    rw [← Matrix.add_apply, sub_add_cancel]
  simp_rw [this]
  rw [Matrix.one_apply]
  split_ifs with h
  · subst h; simp [Matrix.one_apply]
  · obtain ⟨j, hj⟩ : ∃ j, c j ≠ c' j := by
      by_contra hcon; push_neg at hcon; exact h (funext hcon)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Matrix.one_apply, hj])

end Meas

end DPS

namespace DPS
open JCP

section Meas2
variable {d : Type} [Fintype d] [DecidableEq d] {A : Matrix d d ℂ} (s k : ℕ)

theorem sum_split (f : (Fin (s + k) → d) → ℂ) :
    ∑ z, f z = ∑ a : Fin s → d, ∑ c : Fin k → d, f (Fin.append a c) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv s k) (fun w => f (Fin.append w.1 w.2)) f (fun w => rfl)).symm

theorem kr_apply (be : (Fin k → Fin 2) × (Fin k → d)) (u : (Fin s → d) × (Fin k → Fin 2))
    (a : Fin s → d) (c : Fin k → d) :
    Kr A s k be u (Fin.append a c) = if u.2 = be.1 ∧ a = u.1 then Qb A k be.1 be.2 c else 0 := by
  unfold Kr
  have h1 : (fun i => Fin.append a c (Fin.castAdd k i)) = a := funext (fun i => Fin.append_left a c i)
  have h2 : (fun j => Fin.append a c (Fin.natAdd s j)) = c := funext (fun j => Fin.append_right a c j)
  rw [h1, h2]

theorem kraus_term (X : Matrix (Fin (s + k) → d) (Fin (s + k) → d) ℂ)
    (be : (Fin k → Fin 2) × (Fin k → d)) (u v : (Fin s → d) × (Fin k → Fin 2)) :
    (Kr A s k be * X * (Kr A s k be)ᴴ) u v =
      if u.2 = be.1 ∧ v.2 = be.1 then
        ∑ c, ∑ c', Qb A k be.1 be.2 c * X (Fin.append u.1 c) (Fin.append v.1 c') *
          star (Qb A k be.1 be.2 c') else 0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [sum_split]
  simp_rw [sum_split s k (fun z => Kr A s k be u z * X z _), kr_apply]
  -- collapse the sums over the first blocks
  have e1 : ∀ (a' : Fin s → d) (c' : Fin k → d),
      (∑ a : Fin s → d, ∑ c : Fin k → d, (if u.2 = be.1 ∧ a = u.1 then Qb A k be.1 be.2 c else 0) *
        X (Fin.append a c) (Fin.append a' c')) =
      if u.2 = be.1 then ∑ c, Qb A k be.1 be.2 c * X (Fin.append u.1 c) (Fin.append a' c') else 0 := by
    intro a' c'
    rw [Finset.sum_eq_single u.1]
    · by_cases h : u.2 = be.1
      · simp [h]
      · simp [h]
    · intro a _ ha
      apply Finset.sum_eq_zero
      intro c _
      simp [ha]
    · simp
  simp_rw [e1]
  rw [Finset.sum_eq_single v.1]
  · by_cases hu : u.2 = be.1
    · by_cases hv : v.2 = be.1
      · simp only [hu, hv, and_self, if_true]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [Finset.sum_mul]
      · simp [hu, hv]
    · simp [hu]
  · intro a' _ ha'
    apply Finset.sum_eq_zero
    intro c' _
    have : ¬ (v.2 = be.1 ∧ a' = v.1) := fun h => ha' h.2
    simp [this]
  · simp

end Meas2

end DPS

namespace DPS
open JCP

section Meas3
variable {d : Type} [Fintype d] [DecidableEq d] {A : Matrix d d ℂ} (s k : ℕ)

theorem QQ_apply (hA : QAlgorithms.IsEffect A) (b : Fin k → Fin 2) (c c' : Fin k → d) :
    ∑ e, star (Qb A k b e c) * Qb A k b e c' = Eb A k b c c' := by
  have h1 : ((Qb A k b)ᴴ * Qb A k b) c c' = ∑ e, star (Qb A k b e c) * Qb A k b e c' := by
    rw [Matrix.mul_apply]; rfl
  rw [← h1, Qb_herm, Qb_sq k hA]

theorem kraus_formula (hA : QAlgorithms.IsEffect A) (X : Matrix (Fin (s + k) → d) (Fin (s + k) → d) ℂ) :
    measureLast A s k X = ∑ be, Kr A s k be * X * (Kr A s k be)ᴴ := by
  ext u v
  rw [Matrix.sum_apply]
  simp_rw [kraus_term]
  rw [Fintype.sum_prod_type]
  unfold measureLast
  by_cases huv : u.2 = v.2
  · rw [if_pos huv, Finset.sum_eq_single u.2]
    · simp only [← huv, and_self, if_true]
      have hR : ∑ e : Fin k → d, ∑ c, ∑ c', Qb A k u.2 e c * X (Fin.append u.1 c) (Fin.append v.1 c') *
          star (Qb A k u.2 e c') =
          ∑ c, ∑ c', Eb A k u.2 c' c * X (Fin.append u.1 c) (Fin.append v.1 c') := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun c' _ => ?_)
        rw [← QQ_apply k hA, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        ring
      rw [hR, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun c' _ => ?_))
      unfold Eb tprod Fe
      rfl
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro e _
      rw [if_neg]
      intro h; exact hb h.1.symm
    · simp
  · rw [if_neg huv]
    symm
    apply Finset.sum_eq_zero
    intro b _
    apply Finset.sum_eq_zero
    intro e _
    rw [if_neg]
    intro h; exact huv (h.1.trans h.2.symm)

end Meas3

end DPS

namespace DPS
open JCP

section Meas4
variable {d : Type} [Fintype d] [DecidableEq d] {A : Matrix d d ℂ} (s k : ℕ)

theorem append_eq_iff (a a' : Fin s → d) (c c' : Fin k → d) :
    Fin.append a c = Fin.append a' c' ↔ a = a' ∧ c = c' := by
  have := (Fin.appendEquiv s k).injective.eq_iff (a := (a, c)) (b := (a', c'))
  simp only [Prod.mk.injEq] at this
  exact this

theorem kraus_complete (hA : QAlgorithms.IsEffect A) :
    ∑ be, (Kr A s k be)ᴴ * Kr A s k be = 1 := by
  ext z z'
  obtain ⟨⟨a, c⟩, rfl⟩ := (Fin.appendEquiv s k).surjective z
  obtain ⟨⟨a', c'⟩, rfl⟩ := (Fin.appendEquiv s k).surjective z'
  show (∑ be, (Kr A s k be)ᴴ * Kr A s k be) (Fin.append a c) (Fin.append a' c') =
    (1 : Matrix (Fin (s + k) → d) (Fin (s + k) → d) ℂ) (Fin.append a c) (Fin.append a' c')
  rw [Matrix.sum_apply]
  have hterm : ∀ be : (Fin k → Fin 2) × (Fin k → d),
      ((Kr A s k be)ᴴ * Kr A s k be) (Fin.append a c) (Fin.append a' c') =
        if a = a' then star (Qb A k be.1 be.2 c) * Qb A k be.1 be.2 c' else 0 := by
    intro be
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, kr_apply]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single be.1]
      · by_cases haa : a = a'
        · subst haa; simp
        · simp [haa, Ne.symm haa]
      · intro b _ hb
        simp [hb]
      · simp
    · intro u1 _ hu1
      apply Finset.sum_eq_zero
      intro u2 _
      simp [Ne.symm hu1]
    · simp
  simp_rw [hterm]
  rw [Fintype.sum_prod_type, Matrix.one_apply]
  by_cases haa : a = a'
  · subst haa
    simp only [if_true]
    have : ∑ b : Fin k → Fin 2, ∑ e : Fin k → d, star (Qb A k b e c) * Qb A k b e c' =
        (1 : Matrix (Fin k → d) (Fin k → d) ℂ) c c' := by
      simp_rw [QQ_apply k hA]
      rw [← Matrix.sum_apply, sum_Eb k ()]
    rw [this, Matrix.one_apply]
    by_cases hcc : c = c'
    · subst hcc; simp
    · rw [if_neg hcc, if_neg (fun h => hcc ((append_eq_iff s k a a c c').mp h).2)]
  · simp only [haa, if_false, Finset.sum_const_zero]
    rw [if_neg (fun h => haa ((append_eq_iff s k a a' c c').mp h).1)]

theorem measureLast_isChannel (hA : QAlgorithms.IsEffect A) : QAlgorithms.IsChannel (measureLast A s k) := by
  classical
  let eK := Fintype.equivFin ((Fin k → Fin 2) × (Fin k → d))
  refine ⟨Fintype.card ((Fin k → Fin 2) × (Fin k → d)), fun j => Kr A s k (eK.symm j), ?_, fun X => ?_⟩
  · unfold QAlgorithms.IsKrausFamily
    rw [Equiv.sum_comp eK.symm (fun be => (Kr A s k be)ᴴ * Kr A s k be)]
    exact kraus_complete s k hA
  · rw [kraus_formula s k hA]
    unfold QAlgorithms.krausApply
    exact (Equiv.sum_comp eK.symm (fun be => Kr A s k be * X * (Kr A s k be)ᴴ)).symm

end Meas4

end DPS

namespace DPS
open JCP

section Meas5
variable {d : Type} [Fintype d] [DecidableEq d] {A : Matrix d d ℂ} (s k : ℕ)

theorem tensorPow_append (ρ : Matrix d d ℂ) (a a' : Fin s → d) (c c' : Fin k → d) :
    tensorPow ρ (s + k) (Fin.append a c) (Fin.append a' c') = tensorPow ρ s a a' * tensorPow ρ k c c' := by
  simp only [tensorPow]
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem pair_prod_sum (g : Fin k → d → d → ℂ) :
    ∑ c : Fin k → d, ∑ c' : Fin k → d, ∏ j, g j (c j) (c' j) = ∏ j, ∑ a, ∑ a', g j a a' := by
  have h1 : ∀ c : Fin k → d, ∑ c' : Fin k → d, ∏ j, g j (c j) (c' j) = ∏ j, ∑ a', g j (c j) a' :=
    fun c => (Fintype.prod_sum (fun j a' => g j (c j) a')).symm
  simp_rw [h1]
  exact (Fintype.prod_sum (fun j a => ∑ a', g j a a')).symm

theorem trace_F (hA : QAlgorithms.IsEffect A) (ρ : Matrix d d ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (β : Fin 2) :
    ∑ a, ∑ a', Fe A β a a' * ρ a' a =
      bern (obs A ρ) β β := by
  have hAρ : (A * ρ).trace = ((obs A ρ : ℝ) : ℂ) := by
    have hnn : 0 ≤ (A * ρ).trace := by
      obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.1.nonneg
      have hB' : ρ = Bᴴ * B := hB
      rw [hB', ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      exact (hA.1.mul_mul_conjTranspose_same B).trace_nonneg
    have h := Complex.nonneg_iff.mp hnn
    apply Complex.ext
    · simp [obs]
    · simp only [Complex.ofReal_im]; exact h.2.symm
  have htr : ∀ M : Matrix d d ℂ, ∑ a, ∑ a', M a a' * ρ a' a = (M * ρ).trace := by
    intro M
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [htr]
  unfold Fe bern
  fin_cases β
  · simp only [Fin.zero_eta, show (0 : Fin 2) ≠ 1 from by decide, if_false, Matrix.diagonal_apply_eq,
      Matrix.cons_val_zero]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hρ.2, hAρ]
    push_cast; ring
  · simp only [Fin.mk_one, if_true, Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hAρ]

theorem measureLast_ens (hA : QAlgorithms.IsEffect A) {L : Type} [Fintype L] (ρ : L → Matrix d d ℂ)
    (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (p : L → ℝ) :
    measureLast A s k (ensembleState p ρ (s + k)) = Splus p ρ A s k := by
  ext u v
  unfold measureLast Splus ensembleState
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply]
  by_cases huv : u.2 = v.2
  · rw [if_pos huv]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensorPow_append]
    set G : L → Fin k → d → d → ℂ := fun x j a a' => Fe A (u.2 j) a a' * ρ x a' a with hG
    have e1 : ∀ (c c' : Fin k → d), (∏ j, (if u.2 j = 1 then A else 1 - A) (c j) (c' j)) *
        ∑ x, (p x : ℂ) * (tensorPow (ρ x) s u.1 v.1 * tensorPow (ρ x) k c' c) =
        ∑ x, (p x : ℂ) * tensorPow (ρ x) s u.1 v.1 * ∏ j, G x j (c j) (c' j) := by
      intro c c'
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp only [hG, tensorPow, Fe, Finset.prod_mul_distrib]
      ring
    simp_rw [e1]
    rw [show (∑ c : Fin k → d, ∑ c' : Fin k → d, ∑ x, (p x : ℂ) * tensorPow (ρ x) s u.1 v.1 *
        ∏ j, G x j (c j) (c' j)) = ∑ c : Fin k → d, ∑ x, ∑ c' : Fin k → d, (p x : ℂ) *
        tensorPow (ρ x) s u.1 v.1 * ∏ j, G x j (c j) (c' j) from
      Finset.sum_congr rfl (fun c _ => Finset.sum_comm)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have e2 : ∑ c : Fin k → d, ∑ c' : Fin k → d, (p x : ℂ) * tensorPow (ρ x) s u.1 v.1 *
        ∏ j, G x j (c j) (c' j) = (p x : ℂ) * tensorPow (ρ x) s u.1 v.1 *
        ∏ j, ∑ a, ∑ a', G x j a a' := by
      rw [← pair_prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [Finset.mul_sum]
    rw [e2]
    have e3 : ∀ j, ∑ a, ∑ a', G x j a a' = bern (obs A (ρ x)) (u.2 j) (v.2 j) := by
      intro j
      rw [← huv]
      exact trace_F hA (ρ x) (hρ x) (u.2 j)
    simp_rw [e3]
    simp only [tensorPow]
    ring
  · rw [if_neg huv]
    symm
    apply Finset.sum_eq_zero
    intro x _
    obtain ⟨j, hj⟩ : ∃ j, u.2 j ≠ v.2 j := by
      by_contra hcon; push_neg at hcon; exact huv (funext hcon)
    have : tensorPow (bern (obs A (ρ x))) k u.2 v.2 = 0 := by
      simp only [tensorPow]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [bern, Matrix.diagonal_apply, hj])
    rw [this]
    ring

end Meas5

end DPS

open JCP DPS in
theorem solution {L d : Type} [Fintype L] [Fintype d] [DecidableEq d]
    (ρ : L → Matrix d d ℂ) (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (A : Matrix d d ℂ)
    (hA : QAlgorithms.IsEffect A) (q p : L → ℝ) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    measureLast A s k (ensembleState p ρ (s + k)) = Splus p ρ A s k ∧
    measureLast A s k (ensembleState q ρ (s + k)) = Splus q ρ A s k ∧
    relativeEntropy (Splus q ρ A s k) (Splus p ρ A s k) ≤
      relativeEntropy (ensembleState q ρ (s + k)) (ensembleState p ρ (s + k)) := by
  classical
  have h1 := measureLast_ens s k hA ρ hρ p
  have h2 := measureLast_ens s k hA ρ hρ q
  refine ⟨h1, h2, ?_⟩
  have hLne : Nonempty L := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hq1
    exact zero_ne_one hq1
  obtain ⟨x0⟩ := hLne
  have hdne : Nonempty d := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    have := (hρ x0).2
    rw [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty] at this
    exact zero_ne_one this
  have hR : ∀ y, (tensorPow (ρ y) (s + k)).PosSemidef := fun y => tprod_posSemidef _ (fun _ => (hρ y).1)
  have hpsd : ∀ w : L → ℝ, (∀ x, 0 ≤ w x) → (ensembleState w ρ (s + k)).PosSemidef := by
    intro w hw
    unfold ensembleState
    have : ∀ t : Finset L, (∑ y ∈ t, (w y : ℂ) • tensorPow (ρ y) (s + k)).PosSemidef := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using Matrix.PosSemidef.zero
      | insert j t hj ih =>
        rw [Finset.sum_insert hj]
        exact ((hR j).smul (Complex.zero_le_real.mpr (hw j))).add ih
    exact this Finset.univ
  by_cases hsupp : IsSupported (ensembleState q ρ (s + k)) (ensembleState p ρ (s + k))
  · obtain ⟨hs', hle⟩ := mono_general (measureLast A s k) (measureLast_isChannel s k hA)
      (ensembleState q ρ (s + k)) (ensembleState p ρ (s + k)) (hpsd q hq0) (hpsd p hp0) hsupp
    rw [h1, h2] at hs' hle
    rw [relEnt_eq_coe _ _ hs', relEnt_eq_coe _ _ hsupp]
    exact EReal.coe_le_coe_iff.mpr hle
  · have : relativeEntropy (ensembleState q ρ (s + k)) (ensembleState p ρ (s + k)) = ⊤ := by
      unfold relativeEntropy; rw [if_neg hsupp]
    rw [this]
    exact le_top
