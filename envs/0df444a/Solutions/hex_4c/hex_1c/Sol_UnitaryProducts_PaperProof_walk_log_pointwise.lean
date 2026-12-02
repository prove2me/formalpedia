-- Prove2me | solution 1 for UnitaryProducts.PaperProof.walk_log_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:11:33.650723+00:00
-- url     : https://prove2.me/submissions/ef94cffb-fef1-4a49-8735-6014e7328739

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_1b.hex_98.Def_UnitaryProducts_PaperProof_SpectralProofSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
public import Theorems.hex_b5.hex_7d.Thm_UnitaryProducts_PaperProof_finite_spectral_expansion
public import Theorems.hex_f1.hex_b4.Thm_UnitaryProducts_PaperProof_finiteSpectralProjector_properties
public import Theorems.hex_d7.hex_bd.Thm_UnitaryProducts_PaperProof_unitary_spectral_decomposition
public import Theorems.hex_df.hex_f0.Thm_UnitaryProducts_Paper_HasLipschitzDerivative_continuousOn
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]
namespace UnitaryProducts.PaperProof
theorem _root_.solution (a w : ℝ)
    (U : 𝕄) (hu : star U * U = 1)
    (harc : ∀ z ∈ spectrum ℂ U,
      ∃ θ ∈ Icc a (a + w), z = Complex.exp (-I * (θ : ℂ))) :
    ∃ H : 𝕄, ∃ hH : H.IsHermitian,
      (∀ i, hH.eigenvalues i ∈ Icc a (a + w)) ∧ evol H 1 = U := by
  classical
  letI : IsStarNormal U :=
    ⟨by change star U * U = U * star U; rw [hu, mul_eq_one_comm.mp hu]⟩
  let θ : ℂ → ℝ := fun z ↦ if hz : z ∈ spectrum ℂ U then (harc z hz).choose else a
  have hθ (z : ℂ) (hz : z ∈ spectrum ℂ U) :
      θ z ∈ Icc a (a + w) ∧ z = Complex.exp (-I * (θ z : ℂ)) := by
    simpa only [θ, dif_pos hz] using (harc z hz).choose_spec
  let f : ℂ → ℂ := fun z ↦ (θ z : ℂ)
  let H := ∑ z ∈ (Matrix.finite_spectrum U).toFinset,
    f z • finiteSpectralProjector U z
  have hHcfc : H = cfc f U := (finite_spectral_expansion U f).symm
  have hc := (Matrix.finite_spectrum U).continuousOn f
  have hH : H.IsHermitian := by
    change star H = H
    simp only [H, star_sum, star_smul]
    apply Finset.sum_congr rfl
    intro z _
    rw [show star (finiteSpectralProjector U z) = finiteSpectralProjector U z from
      (finiteSpectralProjector_properties U z).1]
    simp only [f, Complex.star_def, Complex.conj_ofReal]
  refine ⟨H, hH, ?_, ?_⟩
  · intro i
    have hspec : (hH.eigenvalues i : ℂ) ∈ spectrum ℂ H :=
      (spectrum.algebraMap_mem_iff ℂ).mpr (hH.eigenvalues_mem_spectrum_real i)
    have hmap : spectrum ℂ H = f '' spectrum ℂ U := by
      rw [hHcfc, cfc_map_spectrum f U (inferInstance : IsStarNormal U) hc]
    rw [hmap] at hspec
    obtain ⟨z, hz, heq⟩ := hspec
    have he : θ z = hH.eigenvalues i := Complex.ofReal_injective heq
    rw [← he]
    exact (hθ z hz).1
  · rw [hHcfc, evol, one_smul, ← cfc_smul (-I) f U hc,
      ← CFC.complex_exp_eq_normedSpace_exp, ← cfc_comp (R := ℂ) Complex.exp (fun z : ℂ ↦ -I • f z) U
        (inferInstance : IsStarNormal U) Complex.continuous_exp.continuousOn (hc.const_smul (-I))]
    calc
      _ = ∑ z ∈ (Matrix.finite_spectrum U).toFinset,
          Complex.exp (-I * f z) • finiteSpectralProjector U z :=
        finite_spectral_expansion U (fun z ↦ Complex.exp (-I * f z))
      _ = ∑ z ∈ (Matrix.finite_spectrum U).toFinset,
          z • finiteSpectralProjector U z := by
        apply Finset.sum_congr rfl
        intro z hz
        rw [← (hθ z ((Matrix.finite_spectrum U).mem_toFinset.mp hz)).2]
      _ = U := (unitary_spectral_decomposition U hu).symm
end UnitaryProducts.PaperProof
