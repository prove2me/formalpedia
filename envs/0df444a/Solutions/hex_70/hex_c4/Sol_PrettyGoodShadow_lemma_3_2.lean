-- Prove2me | solution 1 for PrettyGoodShadow.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:45:14.74545+00:00
-- url     : https://prove2.me/submissions/e32601b6-2211-45d8-8f5a-fdc4df809d4a

import Mathlib
import Definitions.hex_ff.hex_41.Def_QAlgorithms_Papers_Independent_Intakethird100_P51
import Theorems.hex_34.hex_f6.Thm_QAlgorithms_Papers_Independent_Support50_P17_relativeEntropy_sum_le
import Theorems.hex_4f.hex_e6.Thm_QAlgorithms_Papers_Independent_Intakethird100_P51_inequalityEquivalences
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_17.hex_18.Def_PrettyGoodShadow_divS
import Theorems.hex_a6.hex_72.Thm_PrettyGoodShadow_eq_11_derivative_log
import Theorems.hex_a9.hex_d9.Thm_PrettyGoodShadow_definition_3_1_validity

set_option autoImplicit false

open Matrix
open scoped ComplexOrder MatrixOrder

open QAlgorithms.Papers.Independent.Dependency50.P21 (relativeEntropy IsSupported)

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

namespace L32
open JCP PrettyGoodShadow

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem eq_zero_of_mulVec (M : Matrix ι ι ℂ) (h : ∀ v, M *ᵥ v = 0) : M = 0 := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this

theorem suppProj_herm (S : Matrix ι ι ℂ) : (suppProj S).IsHermitian := by
  unfold suppProj
  exact cfc_predicate _ S

theorem P_mul_S (S : Matrix ι ι ℂ) (hS : S.IsHermitian) : suppProj S * S = S := by
  have hsa : IsSelfAdjoint S := hS
  have hfin : (spectrum ℝ S).Finite := Matrix.finite_real_spectrum
  calc suppProj S * S = cfc (fun u : ℝ => if u = 0 then 0 else 1) S * cfc (fun x : ℝ => x) S := by
        rw [cfc_id' ℝ S]; rfl
    _ = cfc (fun x : ℝ => (if x = 0 then 0 else 1) * x) S :=
        (cfc_mul (fun u : ℝ => if u = 0 then 0 else 1) (fun x : ℝ => x) S (hfin.continuousOn _)
          (hfin.continuousOn _)).symm
    _ = cfc (fun x : ℝ => x) S := cfc_congr (fun x _ => by split_ifs with h <;> simp [h])
    _ = S := cfc_id' ℝ S

theorem S_mul_P (S : Matrix ι ι ℂ) (hS : S.IsHermitian) : S * suppProj S = S := by
  have h := congrArg Matrix.conjTranspose (P_mul_S S hS)
  rwa [Matrix.conjTranspose_mul, hS.eq, (suppProj_herm S).eq] at h

theorem mul_P_of_supported (S Y : Matrix ι ι ℂ) (hS : S.IsHermitian) (hYS : IsSupported Y S) :
    Y * suppProj S = Y := by
  have h0 : Y * (1 - suppProj S) = 0 := by
    apply eq_zero_of_mulVec
    intro v
    have hk : (1 - suppProj S) *ᵥ v ∈ LinearMap.ker S.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one,
        S_mul_P S hS, sub_self, Matrix.zero_mulVec]
    have := hYS hk
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] at this
    exact this
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h0
  exact h0.symm

theorem P_mul_of_supported (S Y : Matrix ι ι ℂ) (hS : S.IsHermitian) (hY : Y.IsHermitian)
    (hYS : IsSupported Y S) : suppProj S * Y = Y := by
  have h := congrArg Matrix.conjTranspose (mul_P_of_supported S Y hS hYS)
  rwa [Matrix.conjTranspose_mul, hY.eq, (suppProj_herm S).eq] at h

theorem supported_trans (A B C : Matrix ι ι ℂ) (h1 : IsSupported A B) (h2 : IsSupported B C) :
    IsSupported A C := fun v hv => h1 (h2 hv)

end L32

namespace L32
open JCP PrettyGoodShadow

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem supported_of_le (A B : Matrix ι ι ℂ) (hA : A.PosSemidef) (c : ℝ) (hc : 0 < c)
    (hle : (B - (c : ℂ) • A).PosSemidef) : IsSupported A B := by
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hle).2 v
  rw [Matrix.sub_mulVec, dotProduct_sub, hv, dotProduct_zero, zero_sub, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul] at h1
  have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 v
  have h3 : star v ⬝ᵥ (A *ᵥ v) = 0 := by
    set qv := star v ⬝ᵥ (A *ᵥ v) with hqv
    have hq := Complex.nonneg_iff.mp h2
    have h1' : (c : ℂ) * qv ≤ 0 := by
      exact neg_nonneg.mp h1
    have h4 := (Complex.le_def.mp h1').1
    rw [Complex.re_ofReal_mul, Complex.zero_re] at h4
    have h5 : qv.re ≤ 0 := by
      by_contra hcon; push_neg at hcon; nlinarith
    apply Complex.ext
    · simp only [Complex.zero_re]; linarith [hq.1]
    · simp only [Complex.zero_im]; exact hq.2.symm
  exact (hA.dotProduct_mulVec_zero_iff v).mp h3


theorem supp_smul_same (X Y : Matrix ι ι ℂ) (h : IsSupported X Y) (w : ℝ) :
    IsSupported ((w : ℂ) • X) ((w : ℂ) • Y) := by
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  by_cases hw : w = 0
  · rw [hw]; simp
  · rw [Matrix.smul_mulVec] at hv ⊢
    have hv' : Y *ᵥ v = 0 := by
      rcases smul_eq_zero.mp hv with h1 | h1
      · exact absurd (by exact_mod_cast h1) hw
      · exact h1
    have := h (show v ∈ LinearMap.ker Y.mulVecLin by rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hv')
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
    rw [this, smul_zero]

theorem trace_mul_eq (σ M : Matrix ι ι ℂ) : (σ * M).trace = ∑ a, ∑ b, σ a b * M b a := by
  simp [Matrix.trace, Matrix.mul_apply]

theorem deriv_f (σ S H : Matrix ι ι ℂ) (hS : S.PosSemidef) (hH : H.IsHermitian)
    (hP : suppProj S * H * suppProj S = H) :
    HasDerivAt (fun u : ℝ => (σ * cfc Real.log (S + u • H)).trace.re) ((σ * divS S H).trace.re) 0 := by
  have hF : HasDerivAt (fun u : ℝ => (σ * cfc Real.log (S + u • H)).trace) ((σ * divS S H).trace) 0 := by
    simp only [trace_mul_eq]
    apply HasDerivAt.fun_sum; intro a _
    apply HasDerivAt.fun_sum; intro b _
    exact (PrettyGoodShadow.eq_11_derivative_log S H hS hH hP b a).const_mul (σ a b)
  have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hF
  simpa [Function.comp_def] using this

theorem convex_g (σ S Y : Matrix ι ι ℂ) (hσ : σ.PosSemidef) (hS : S.PosSemidef) (hY : Y.PosSemidef)
    (hsupp0 : IsSupported σ S) (hsupp1 : IsSupported σ Y) :
    ConvexOn ℝ (Set.Icc 0 1)
      (fun u : ℝ => (relativeEntropy σ (((1 - u : ℝ) : ℂ) • S + ((u : ℝ) : ℂ) • Y)).toReal) := by
  have hMpsd : ∀ u ∈ Set.Icc (0 : ℝ) 1, (((1 - u : ℝ) : ℂ) • S + ((u : ℝ) : ℂ) • Y).PosSemidef := by
    intro u hu
    exact (hS.smul (Complex.zero_le_real.mpr (by linarith [hu.2]))).add (hY.smul (Complex.zero_le_real.mpr hu.1))
  have hMsupp : ∀ u ∈ Set.Icc (0 : ℝ) 1, IsSupported σ (((1 - u : ℝ) : ℂ) • S + ((u : ℝ) : ℂ) • Y) := by
    intro u hu
    by_cases h1 : u = 1
    · subst h1; simpa using hsupp1
    · have hpos : 0 < 1 - u := by have := hu.2; have : u < 1 := lt_of_le_of_ne this h1; linarith
      apply supported_trans _ S _ hsupp0
      apply supported_of_le S _ hS (1 - u) hpos
      simp only [add_sub_cancel_left]
      exact hY.smul (Complex.zero_le_real.mpr hu.1)
  refine ⟨convex_Icc 0 1, fun u1 hu1 u2 hu2 a b ha hb hab => ?_⟩
  have hu : a • u1 + b • u2 ∈ Set.Icc (0 : ℝ) 1 := convex_Icc 0 1 hu1 hu2 ha hb hab
  simp only [smul_eq_mul] at hu ⊢
  set M1 := ((1 - u1 : ℝ) : ℂ) • S + ((u1 : ℝ) : ℂ) • Y
  set M2 := ((1 - u2 : ℝ) : ℂ) • S + ((u2 : ℝ) : ℂ) • Y
  have hM : ((1 - (a * u1 + b * u2) : ℝ) : ℂ) • S + ((a * u1 + b * u2 : ℝ) : ℂ) • Y =
      (a : ℂ) • M1 + (b : ℂ) • M2 := by
    simp only [M1, M2, smul_add, smul_smul]
    have hb' : (b : ℂ) = 1 - a := by
      have : b = 1 - a := by linarith
      rw [this]; push_cast; ring
    rw [show ((1 - (a * u1 + b * u2) : ℝ) : ℂ) = (a : ℂ) * ((1 - u1 : ℝ) : ℂ) + (b : ℂ) * ((1 - u2 : ℝ) : ℂ) by
      push_cast; rw [hb']; ring]
    rw [show ((a * u1 + b * u2 : ℝ) : ℂ) = (a : ℂ) * (u1 : ℂ) + (b : ℂ) * (u2 : ℂ) by push_cast; ring]
    rw [add_smul, add_smul]
    abel
  have hσ' : σ = (a : ℂ) • σ + (b : ℂ) • σ := by
    rw [← add_smul, show (a : ℂ) + (b : ℂ) = 1 by rw [← Complex.ofReal_add, hab]; simp, one_smul]
  have hP17 := QAlgorithms.Papers.Independent.Support50.P17.relativeEntropy_sum_le (Finset.univ : Finset (Fin 2))
    ![(a : ℂ) • σ, (b : ℂ) • σ] ![(a : ℂ) • M1, (b : ℂ) • M2]
    (fun i _ => by fin_cases i
                   · exact hσ.smul (Complex.zero_le_real.mpr ha)
                   · exact hσ.smul (Complex.zero_le_real.mpr hb))
    (fun i _ => by fin_cases i
                   · exact (hMpsd u1 hu1).smul (Complex.zero_le_real.mpr ha)
                   · exact (hMpsd u2 hu2).smul (Complex.zero_le_real.mpr hb))
    (fun i _ => by fin_cases i
                   · exact supp_smul_same _ _ (hMsupp u1 hu1) a
                   · exact supp_smul_same _ _ (hMsupp u2 hu2) b)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hP17
  rw [← hσ', ← hM, relEnt_smul σ M1 hσ (hMpsd u1 hu1) (hMsupp u1 hu1) a ha,
    relEnt_smul σ M2 hσ (hMpsd u2 hu2) (hMsupp u2 hu2) b hb] at hP17
  rw [relEnt_eq_coe _ _ (hMsupp _ hu)] at hP17
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hP17
  exact hP17

end L32

namespace L32
open JCP PrettyGoodShadow

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem tangent (σ X S : Matrix ι ι ℂ) (hσ : σ.PosSemidef) (hX : X.PosSemidef) (hS : S.PosSemidef)
    (hσX : IsSupported σ X) (hXS : IsSupported X S) (c : ℝ) (hc : 0 < c) :
    (σ * cfc Real.log ((c : ℂ) • X)).trace.re ≤
      (σ * cfc Real.log S).trace.re + (σ * divS S ((c : ℂ) • X - S)).trace.re := by
  set Y := (c : ℂ) • X with hYdef
  have hY : Y.PosSemidef := hX.smul (Complex.zero_le_real.mpr hc.le)
  have hσY : IsSupported σ Y := by
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hYdef, Matrix.smul_mulVec] at hv
    have hXv : X *ᵥ v = 0 := by
      rcases smul_eq_zero.mp hv with h | h
      · exact absurd (by exact_mod_cast h) hc.ne'
      · exact h
    exact hσX (by rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hXv)
  have hYS : IsSupported Y S := by
    intro v hv
    have := hXS hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this ⊢
    rw [hYdef, Matrix.smul_mulVec, this, smul_zero]
  have hσS : IsSupported σ S := supported_trans _ _ _ hσX hXS
  set H := Y - S with hHdef
  have hH : H.IsHermitian := hY.isHermitian.sub hS.isHermitian
  have hP : suppProj S * H * suppProj S = H := by
    rw [hHdef, Matrix.mul_sub, Matrix.sub_mul, P_mul_of_supported S Y hS.isHermitian hY.isHermitian hYS,
      mul_P_of_supported S Y hS.isHermitian hYS, P_mul_S S hS.isHermitian, S_mul_P S hS.isHermitian]
  set K := (cfc (fun x : ℝ => x * Real.log x) σ).trace.re
  set f : ℝ → ℝ := fun u => (σ * cfc Real.log (S + u • H)).trace.re with hfdef
  have hderiv := deriv_f σ S H hS hH hP
  have hg_deriv : HasDerivAt (fun u => K - f u) (-(σ * divS S H).trace.re) 0 := hderiv.const_sub K
  have hMeq : ∀ u : ℝ, S + u • H = ((1 - u : ℝ) : ℂ) • S + ((u : ℝ) : ℂ) • Y := by
    intro u
    rw [hHdef, show u • (Y - S) = ((u : ℝ) : ℂ) • (Y - S) from (RCLike.real_smul_eq_coe_smul (K := ℂ) u _),
      smul_sub]
    push_cast
    rw [sub_smul, one_smul]
    abel
  have hEq : Set.EqOn (fun u : ℝ => (relativeEntropy σ (((1 - u : ℝ) : ℂ) • S + ((u : ℝ) : ℂ) • Y)).toReal)
      (fun u => K - f u) (Set.Icc 0 1) := by
    intro u hu
    have hsu : IsSupported σ (((1 - u : ℝ) : ℂ) • S + ((u : ℝ) : ℂ) • Y) := by
      by_cases h1 : u = 1
      · subst h1; simpa using hσY
      · have hpos : 0 < 1 - u := by have := hu.2; have : u < 1 := lt_of_le_of_ne this h1; linarith
        apply supported_trans _ S _ hσS
        apply supported_of_le S _ hS (1 - u) hpos
        simp only [add_sub_cancel_left]
        exact hY.smul (Complex.zero_le_real.mpr hu.1)
    simp only [hfdef]
    rw [hMeq u]
    unfold relativeEntropy
    rw [if_pos hsu, EReal.toReal_coe, Matrix.trace_sub, Complex.sub_re]
  have hconv : ConvexOn ℝ (Set.Icc 0 1) (fun u => K - f u) :=
    (convex_g σ S Y hσ hS hY hσS hσY).congr hEq
  have hle := hconv.le_slope_of_hasDerivAt (x := 0) (y := 1) (by simp) (by simp) zero_lt_one hg_deriv
  rw [slope_def_field] at hle
  simp only [sub_zero, div_one] at hle
  have hf1 : f 1 = (σ * cfc Real.log Y).trace.re := by
    simp only [hfdef, one_smul, hHdef, add_sub_cancel]
  have hf0 : f 0 = (σ * cfc Real.log S).trace.re := by
    simp only [hfdef, zero_smul, add_zero]
  rw [hf1, hf0] at hle
  linarith

end L32

open JCP L32 in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (σ X S : Matrix ι ι ℂ)
    (hσ : WildeQIT.IsDensityOperator σ) (hX : X.PosSemidef) (hS : S.PosSemidef)
    (hσX : IsSupported σ X) (hXS : IsSupported X S) :
    (σ * (cfc Real.log X - cfc Real.log S)).trace.re ≤ Real.log (σ * PrettyGoodShadow.divS S X).trace.re := by
  set a := (σ * PrettyGoodShadow.divS S X).trace.re with hadef
  set L := (σ * (cfc Real.log X - cfc Real.log S)).trace.re with hLdef
  have hσS : IsSupported σ S := supported_trans _ _ _ hσX hXS
  have hσP : σ * PrettyGoodShadow.suppProj S = σ := mul_P_of_supported S σ hS.isHermitian hσS
  have hval := (PrettyGoodShadow.definition_3_1_validity).1 S hS
  have hlin : ∀ c : ℝ, PrettyGoodShadow.divS S ((c : ℂ) • X - S) =
      (c : ℂ) • PrettyGoodShadow.divS S X - PrettyGoodShadow.divS S S := by
    intro c
    ext i j
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    show (∫ t in Set.Ioi (0 : ℝ), (PrettyGoodShadow.shiftInv S t * ((c : ℂ) • X - S) *
        PrettyGoodShadow.shiftInv S t) i j) =
      (c : ℂ) * (∫ t in Set.Ioi (0 : ℝ), (PrettyGoodShadow.shiftInv S t * X * PrettyGoodShadow.shiftInv S t) i j) -
        ∫ t in Set.Ioi (0 : ℝ), (PrettyGoodShadow.shiftInv S t * S * PrettyGoodShadow.shiftInv S t) i j
    have e : ∀ t : ℝ, (PrettyGoodShadow.shiftInv S t * ((c : ℂ) • X - S) * PrettyGoodShadow.shiftInv S t) i j =
        (c : ℂ) * (PrettyGoodShadow.shiftInv S t * X * PrettyGoodShadow.shiftInv S t) i j -
          (PrettyGoodShadow.shiftInv S t * S * PrettyGoodShadow.shiftInv S t) i j := by
      intro t
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul]
    simp_rw [e]
    rw [MeasureTheory.integral_sub ((hval.1 X i j).const_mul _) (hval.1 S i j), MeasureTheory.integral_const_mul]
  have hkey : ∀ c : ℝ, 0 < c → Real.log c + L ≤ c * a - 1 := by
    intro c hc
    have ht := tangent σ X S hσ.1 hX hS hσX hXS c hc
    rw [hlin c, hval.2.2, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, hσP, hσ.2, Complex.one_re,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at ht
    have hls := log_scale_trace' σ X hσ.1 hX hσX c hc
    rw [hσ.2, Complex.one_re, mul_one] at hls
    rw [hls] at ht
    have hL : L = (σ * cfc Real.log X).trace.re - (σ * cfc Real.log S).trace.re := by
      rw [hLdef, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    rw [hL]
    linarith
  by_cases ha : 0 < a
  · have := hkey a⁻¹ (inv_pos.mpr ha)
    rw [Real.log_inv, inv_mul_cancel₀ ha.ne'] at this
    linarith
  · exfalso
    push_neg at ha
    have := hkey (Real.exp (1 - L)) (Real.exp_pos _)
    rw [Real.log_exp] at this
    have : Real.exp (1 - L) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ha
    linarith
