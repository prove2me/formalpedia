-- Prove2me | solution 1 for PathRecording.lemma_3_8
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:36:14.808254+00:00
-- url     : https://prove2.me/submissions/bfaf30e6-8d71-496d-a2be-b9d2aa3e76d9

import Mathlib
import Definitions.hex_fe.hex_d0.Def_PathRecording_UnitaryRep
import Definitions.hex_e6.hex_41.Def_SymTensorNet_IrrepCatalogue

set_option autoImplicit false

open PathRecording

open MeasureTheory

namespace P2M_b1bb5a44

open Matrix

section Schur

variable {G : Type*} [Group G]

/-- Schur's lemma, part 1: an intertwiner between inequivalent irreducibles vanishes. -/
lemma schur_zero {n m : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (σ : G →* Matrix.unitaryGroup (Fin m) ℂ)
    (hρ : SymTensorNet.IsIrrep ρ) (hσ : SymTensorNet.IsIrrep σ)
    (hne : ¬ SymTensorNet.RepEquiv σ ρ)
    (T : Matrix (Fin m) (Fin n) ℂ)
    (hT : ∀ g, (σ g : Matrix (Fin m) (Fin m) ℂ) * T = T * (ρ g : Matrix (Fin n) (Fin n) ℂ)) :
    T = 0 := by
  have hK := hρ.2 (LinearMap.ker (Matrix.toLin' T)) (by
    intro g v hv
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, ← hT g, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero])
  have hR := hσ.2 (LinearMap.range (Matrix.toLin' T)) (by
    intro g v hv
    obtain ⟨w, rfl⟩ := hv
    refine ⟨(ρ g : Matrix (Fin n) (Fin n) ℂ) *ᵥ w, ?_⟩
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← hT g,
      ← Matrix.mulVec_mulVec])
  rcases hK with hK | hK
  · rcases hR with hR | hR
    · apply Matrix.toLin'.injective
      rw [LinearMap.range_eq_bot] at hR
      rw [hR, map_zero]
    · exfalso
      have hinj : Function.Injective (Matrix.toLin' T) := LinearMap.ker_eq_bot.mp hK
      have hsurj : Function.Surjective (Matrix.toLin' T) := LinearMap.range_eq_top.mp hR
      let e := LinearEquiv.ofBijective (Matrix.toLin' T) ⟨hinj, hsurj⟩
      let S : Matrix (Fin n) (Fin m) ℂ :=
        LinearMap.toMatrix' (e.symm : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ))
      apply hne
      refine ⟨T, S, ?_, ?_, hT⟩
      · apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_one]
        simp only [S, Matrix.toLin'_toMatrix']
        refine LinearMap.ext fun v => ?_
        have : Matrix.toLin' T (e.symm v) = e (e.symm v) := rfl
        rw [LinearMap.comp_apply, LinearEquiv.coe_coe, this, LinearEquiv.apply_symm_apply,
          LinearMap.id_apply]
      · apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_one]
        simp only [S, Matrix.toLin'_toMatrix']
        refine LinearMap.ext fun v => ?_
        have : Matrix.toLin' T v = e v := rfl
        rw [LinearMap.comp_apply, LinearEquiv.coe_coe, this, LinearEquiv.symm_apply_apply,
          LinearMap.id_apply]
  · apply Matrix.toLin'.injective
    rw [LinearMap.ker_eq_top] at hK
    rw [hK, map_zero]

/-- Schur's lemma, part 2: a self-intertwiner of an irreducible is a scalar. -/
lemma schur_scalar {n : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (hρ : SymTensorNet.IsIrrep ρ) (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : ∀ g, (ρ g : Matrix (Fin n) (Fin n) ℂ) * T = T * (ρ g : Matrix (Fin n) (Fin n) ℂ)) :
    ∃ c : ℂ, T = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hρ.1⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' T)
  refine ⟨c, ?_⟩
  have hE := hρ.2 (Module.End.eigenspace (Matrix.toLin' T) c) (by
    intro g v hv
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, ← hT g, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul])
  rcases hE with hE | hE
  · exact absurd hE (Module.End.hasEigenvalue_iff.mp hc)
  · apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    have hv : v ∈ Module.End.eigenspace (Matrix.toLin' T) c := hE ▸ Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff] at hv
    rw [hv, map_smul, Matrix.toLin'_one]
    rfl

end Schur

section Integral

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
lemma mat_mul {n : ℕ} (π : UnitaryRep G n) (g h : G) : π.mat (g * h) = π.mat g * π.mat h := by
  simp [UnitaryRep.mat, map_mul]

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
lemma mat_inv {n : ℕ} (π : UnitaryRep G n) (g : G) : π.mat g⁻¹ = (π.mat g)ᴴ := by
  simp only [UnitaryRep.mat, map_inv]
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
lemma mat_unitary {n : ℕ} (π : UnitaryRep G n) (g : G) : (π.mat g)ᴴ * π.mat g = 1 := by
  have := Matrix.UnitaryGroup.star_mul_self (π.toHom g)
  rwa [Matrix.star_eq_conjTranspose] at this

omit [IsTopologicalGroup G] [μ.IsHaarMeasure] [IsProbabilityMeasure μ] in
lemma integrable_of_cont [IsFiniteMeasure μ] (f : G → ℂ) (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- The averaged matrix `T = ∫ π₂(g) E_{X'X} π₁(g)† dg`, entrywise. -/
noncomputable def Tmat {n m : ℕ} (π₁ : UnitaryRep G n) (π₂ : UnitaryRep G m) (X : Fin n)
    (X' : Fin m) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun Y' Y => ∫ g, star (π₁.mat g Y X) * π₂.mat g Y' X' ∂μ

omit [IsProbabilityMeasure μ] in
lemma Tmat_intertwines {n m : ℕ} (π₁ : UnitaryRep G n) (π₂ : UnitaryRep G m) (X : Fin n)
    (X' : Fin m) (h : G) :
    π₂.mat h * Tmat μ π₁ π₂ X X' = Tmat μ π₁ π₂ X X' * π₁.mat h := by
  ext Y' Y
  simp only [Tmat, Matrix.mul_apply, Matrix.of_apply]
  have hL : ∑ c, π₂.mat h Y' c * ∫ g, star (π₁.mat g Y X) * π₂.mat g c X' ∂μ =
      ∫ g, star (π₁.mat g Y X) * π₂.mat (h * g) Y' X' ∂μ := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum]
    · congr 1
      ext g
      rw [mat_mul, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    · intro c _
      exact integrable_of_cont μ _ (continuous_const.mul
        ((π₁.continuous_mat_apply Y X).star.mul (π₂.continuous_mat_apply c X')))
  have hR : ∑ c, (∫ g, star (π₁.mat g c X) * π₂.mat g Y' X' ∂μ) * π₁.mat h c Y =
      ∫ g, star (π₁.mat (h⁻¹ * g) Y X) * π₂.mat g Y' X' ∂μ := by
    simp_rw [← integral_mul_const]
    rw [← integral_finsetSum]
    · congr 1
      ext g
      rw [mat_mul, mat_inv, Matrix.mul_apply, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [Matrix.conjTranspose_apply, star_mul', star_star]
      ring
    · intro c _
      exact integrable_of_cont μ _
        (((π₁.continuous_mat_apply c X).star.mul (π₂.continuous_mat_apply Y' X')).mul
          continuous_const)
  have hinv := integral_mul_left_eq_self (μ := μ)
    (fun g => star (π₁.mat g Y X) * π₂.mat (h * g) Y' X') h⁻¹
  simp only [mul_inv_cancel_left] at hinv
  rw [hL, hR, hinv]

lemma Tmat_trace {n : ℕ} (π₁ : UnitaryRep G n) (X X' : Fin n) :
    ∑ Y, Tmat μ π₁ π₁ X X' Y Y = if X = X' then 1 else 0 := by
  simp only [Tmat, Matrix.of_apply]
  rw [← integral_finsetSum]
  · have hpt : ∀ g, ∑ Y, star (π₁.mat g Y X) * π₁.mat g Y X' = if X = X' then 1 else 0 := by
      intro g
      have := congrFun (congrFun (mat_unitary π₁ g) X) X'
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      simpa [Matrix.conjTranspose_apply] using this
    simp_rw [hpt]
    simp
  · intro Y _
    exact integrable_of_cont μ _
      ((π₁.continuous_mat_apply Y X).star.mul (π₁.continuous_mat_apply Y X'))

lemma diag_case {n : ℕ} (π₁ : UnitaryRep G n) (hirr : SymTensorNet.IsIrrep π₁.toHom)
    (X Y X' Y' : Fin n) :
    ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * ((Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        ∫ g, star (π₁.mat g Y X) * π₁.mat g Y' X' ∂μ =
      if X = X' ∧ Y = Y' then 1 else 0 := by
  obtain ⟨c, hc⟩ := schur_scalar π₁.toHom hirr (Tmat μ π₁ π₁ X X')
    (fun g => Tmat_intertwines μ π₁ π₁ X X' g)
  have htr := Tmat_trace μ π₁ X X'
  rw [hc] at htr
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htr
  have hint : ∫ g, star (π₁.mat g Y X) * π₁.mat g Y' X' ∂μ = Tmat μ π₁ π₁ X X' Y' Y := rfl
  have hsq : ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * ((Real.sqrt (n : ℝ) : ℝ) : ℂ) = (n : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  rw [hint, hc, hsq, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ← mul_assoc, htr]
  by_cases hX : X = X' <;> by_cases hY : Y = Y' <;> simp [hX, hY, eq_comm]

lemma offdiag_case {n m : ℕ} (π₁ : UnitaryRep G n) (π₂ : UnitaryRep G m)
    (hirr₁ : SymTensorNet.IsIrrep π₁.toHom) (hirr₂ : SymTensorNet.IsIrrep π₂.toHom)
    (hne : ¬ SymTensorNet.RepEquiv π₂.toHom π₁.toHom)
    (X Y : Fin n) (X' Y' : Fin m) :
    ∫ g, star (π₁.mat g Y X) * π₂.mat g Y' X' ∂μ = 0 := by
  have h0 := schur_zero π₁.toHom π₂.toHom hirr₁ hirr₂ hne (Tmat μ π₁ π₂ X X')
    (fun g => Tmat_intertwines μ π₁ π₂ X X' g)
  have hint : ∫ g, star (π₁.mat g Y X) * π₂.mat g Y' X' ∂μ = Tmat μ π₁ π₂ X X' Y' Y := rfl
  rw [hint, h0]
  rfl

end Integral

end P2M_b1bb5a44

theorem solution {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {ι : Type*} [DecidableEq ι] (d : ι → ℕ) (π : (l : ι) → UnitaryRep G (d l))
    (hirr : ∀ l, SymTensorNet.IsIrrep (π l).toHom)
    (hineq : ∀ l l', l ≠ l' → ¬ SymTensorNet.RepEquiv (π l).toHom (π l').toHom)
    (l l' : ι) (X Y : Fin (d l)) (X' Y' : Fin (d l')) :
    ((Real.sqrt (d l : ℝ) : ℝ) : ℂ) * ((Real.sqrt (d l' : ℝ) : ℝ) : ℂ) *
        ∫ g, star ((π l).mat g Y X) * (π l').mat g Y' X' ∂μ =
      if l = l' ∧ (X : ℕ) = X' ∧ (Y : ℕ) = Y' then 1 else 0 := by
  by_cases hll : l = l'
  · subst hll
    rw [P2M_b1bb5a44.diag_case μ (π l) (hirr l) X Y X' Y']
    simp only [Fin.val_inj, true_and]
  · rw [P2M_b1bb5a44.offdiag_case μ (π l) (π l') (hirr l) (hirr l') (hineq l' l (Ne.symm hll)),
      mul_zero]
    simp [hll]
