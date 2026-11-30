-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_exists_measurable_lift_735aa3158600
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:26:24.13913+00:00
-- url     : https://prove2.me/submissions/3b7e07ca-d6a9-458a-a2da-c1edc13957d9

import Mathlib
import Definitions.hex_fb.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockMeasure
import Definitions.hex_5f.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockPointNorm
import Definitions.hex_0e.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockOldPartSurj
import Definitions.hex_13.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPrimeZariskiDense
import Definitions.hex_7b.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockMeasure
import Theorems.hex_0a.hex_33.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_continuousOn_lift_c0d3c021993a
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
open scoped ENNReal
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockMeasure
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P J : Ideal (MRing ι)} {e : ℕ}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockMeasure
theorem _root_.solution (R : AnRes P J e) [MeasurableSpace R.X] [BorelSpace R.X] :
    ∃ φ : R.X → (Σ k, ι k) → ℂ, Measurable φ ∧ ∀ x, ∃ x₀, x ∈ R.U x₀ ∧ φ x = R.lift x₀ x := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x₀ : R.X => R.U x₀) R.isOpen_U
    fun x _ => Set.mem_iUnion.2 ⟨x, R.mem_U x⟩
  have key : ∀ l : List R.X, ∃ φ : R.X → (Σ k, ι k) → ℂ, Measurable φ ∧
      ∀ x, (∃ x₀ ∈ l, x ∈ R.U x₀) → ∃ x₀, x ∈ R.U x₀ ∧ φ x = R.lift x₀ x := by
    intro l
    induction l with
    | nil => exact ⟨fun _ => 0, measurable_const, fun x ⟨_, h, _⟩ => absurd h List.not_mem_nil⟩
    | cons x₀ l ih =>
      obtain ⟨φ, hφm, hφ⟩ := ih
      refine ⟨(R.U x₀).piecewise ((R.U x₀).piecewise (R.lift x₀) fun _ => 0) φ, ?_, ?_⟩
      · exact Measurable.piecewise (R.isOpen_U x₀).measurableSet
          ((continuousOn_lift R x₀).measurable_piecewise continuousOn_const (R.isOpen_U x₀).measurableSet) hφm
      · intro x hx
        by_cases hxU : x ∈ R.U x₀
        · exact ⟨x₀, hxU, by simp [Set.piecewise, hxU]⟩
        · obtain ⟨x₁, hx₁, hxx⟩ := hx
          rcases List.mem_cons.1 hx₁ with rfl | h
          · exact absurd hxx hxU
          · obtain ⟨x₂, hx₂, he⟩ := hφ x ⟨x₁, h, hxx⟩
            exact ⟨x₂, hx₂, by simp [Set.piecewise, hxU, he]⟩
  obtain ⟨φ, hφm, hφ⟩ := key t.toList
  refine ⟨φ, hφm, fun x => hφ x ?_⟩
  obtain ⟨x₀, hx₀t, hx₀U⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  exact ⟨x₀, Finset.mem_toList.2 hx₀t, hx₀U⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockMeasure
