-- Prove2me | solution 1 for UnitaryProducts.PaperProof.unitCenteredNorm_attained
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:14:00.213338+00:00
-- url     : https://prove2.me/submissions/80b903be-b9a5-43af-966c-d18e699b6657

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_0d.hex_82.Def_UnitaryProducts_PaperProof_WalkCutFormula
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Theorems.hex_ef.hex_37.Thm_UnitaryProducts_PaperProof_unitSupNorm_shift_lipschitz
public import Theorems.hex_67.hex_d8.Thm_UnitaryProducts_PaperProof_unitSupNorm_shift_lower
public import Theorems.hex_08.hex_96.Thm_UnitaryProducts_PaperProof_exists_norm_eq_unitSupNorm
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
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {D : ℝ → 𝕄}
    (hD : ContinuousOn D (Icc (0 : ℝ) 1)) :
    (∃ b : ℝ, unitSupNorm (fun s ↦ D s - b • (1 : 𝕄)) = unitCenteredNorm D) ∧
      0 ≤ unitCenteredNorm D ∧ unitCenteredNorm D ≤ unitSupNorm D := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hz (X : Matrix (Fin 0) (Fin 0) ℂ) : X = 0 := Subsingleton.elim _ _
    simp [unitCenteredNorm, unitSupNorm, hz]
  letI : NeZero d := ⟨hd.ne'⟩
  let f : ℝ → ℝ := fun b ↦ unitSupNorm (fun s ↦ D s - b • (1 : 𝕄))
  have hf : Continuous f := (unitSupNorm_shift_lipschitz hD).continuous
  have hmax (b : ℝ) := exists_norm_eq_unitSupNorm
    (hD.sub (continuousOn_const (c := b • (1 : 𝕄))))
  have hnonneg (b : ℝ) : 0 ≤ f b := by
    obtain ⟨s, hs, he⟩ := hmax b
    exact (norm_nonneg _).trans_eq he
  have hf0 : f 0 = unitSupNorm D := by simp [f]
  let R := 2 * f 0 + 1
  have hR : 0 < R := by dsimp [R]; linarith [hnonneg 0]
  obtain ⟨b, hb, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (-R) R).Nonempty from ⟨0, by constructor <;> linarith⟩) hf.continuousOn
  have hglobal (c : ℝ) : f b ≤ f c := by
    by_cases hc : c ∈ Icc (-R) R
    · exact hmin hc
    have hRabs : R ≤ |c| := le_of_not_ge (fun h ↦ hc (abs_le.mp h))
    have hlower := unitSupNorm_shift_lower hD c
    rw [← hf0] at hlower
    have hb0 : f b ≤ f 0 := hmin (by constructor <;> linarith)
    dsimp [R] at hRabs
    linarith
  have he : f b = unitCenteredNorm D := by
    have hleast : IsLeast (Set.range f) (f b) :=
      ⟨⟨b, rfl⟩, by rintro _ ⟨c, rfl⟩; exact hglobal c⟩
    exact hleast.csInf_eq.symm
  exact ⟨⟨b, he⟩, he ▸ hnonneg b, he ▸ (hglobal 0).trans_eq hf0⟩
end UnitaryProducts.PaperProof
