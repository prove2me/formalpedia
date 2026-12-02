-- Prove2me | solution 1 for UnitaryProducts.PaperProof.unitLip_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:35:39.842853+00:00
-- url     : https://prove2.me/submissions/70edf130-17ba-48cc-9ef0-f248f8d0bea7

module
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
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
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] (F : ℝ → E)
    {M : ℝ} (hl : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖F t - F s‖ ≤ M * |t - s|) :
    0 ≤ unitLip F ∧ unitLip F ≤ M ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖F t - F s‖ ≤ unitLip F * |t - s| := by
  let S := {r : ℝ | ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
    s ≠ t ∧ r = ‖F t - F s‖ / |t - s|}
  have hne : S.Nonempty :=
    ⟨_, 0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, by norm_num, rfl⟩
  have hb : ∀ r ∈ S, r ≤ M := by
    rintro _ ⟨s, hs, t, ht, hst, rfl⟩
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hst.symm))).mpr (hl s hs t ht)
  have hB : BddAbove S := ⟨M, hb⟩
  refine ⟨?_, csSup_le hne hb, ?_⟩
  · apply Real.sSup_nonneg
    rintro _ ⟨s, hs, t, ht, hst, rfl⟩
    exact div_nonneg (norm_nonneg _) (abs_nonneg _)
  · intro s hs t ht
    by_cases he : s = t
    · subst t; simp
    · exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm he)))).mp
        (le_csSup hB ⟨s, hs, t, ht, he, rfl⟩)
end UnitaryProducts.PaperProof
