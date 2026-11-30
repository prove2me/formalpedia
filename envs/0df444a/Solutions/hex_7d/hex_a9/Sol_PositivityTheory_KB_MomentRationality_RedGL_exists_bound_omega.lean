-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.RedGL.exists_bound_omega
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:31:37.776675+00:00
-- url     : https://prove2.me/submissions/d7c1d36d-307e-4ba8-9080-9251c2d6ab20

import Definitions.hex_83.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_InstLCSL
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_0d.hex_82.Def_GroundTheory_AutomorphicForms_ReductionLocalVolume
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_f7.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_ExistsFinsetCosets

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open NumberField NumberField.InfinitePlace Matrix UpperTheory.V.KT UpperTheory.V.KL GroundTheory.Automorphic
open scoped NumberField.AdeleRing
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.RedGL
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.MomentRationality.RedGL
theorem _root_.solution {ω : Set (AdelicGLn.AdelicGL L N)} (hω : IsCompact ω) :
    ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ b ∈ ω, ∀ (w : InfinitePlace L) (i j : Fin N),
      ‖((Reduction.infAt w b : GL (Fin N) w.Completion) : Matrix (Fin N) (Fin N) w.Completion) i j‖ ≤ M0 ∧
        ‖((Reduction.infAt w b⁻¹ : GL (Fin N) w.Completion) : Matrix (Fin N) (Fin N) w.Completion) i j‖ ≤ M0 := by
  classical
  let e : InfinitePlace L → Fin N → Fin N → AdelicGLn.AdelicGL L N → ℝ := fun w i j b =>
    ‖((Reduction.infAt w b : GL (Fin N) w.Completion) : Matrix (Fin N) (Fin N) w.Completion) i j‖
  have hc : ∀ w i j, Continuous (e w i j) := by
    intro w i j
    have h1 : Continuous (Reduction.infAt (K := L) (n := N) w) := by
      unfold Reduction.infAt
      exact (continuous_apply w).comp
        (continuous_fst.comp (AdelicGLn.restrictedProductEquiv L N).continuous)
    have h2 : Continuous fun b : AdelicGLn.AdelicGL L N =>
        ((Reduction.infAt w b : GL (Fin N) w.Completion) : Matrix (Fin N) (Fin N) w.Completion) :=
      (Units.continuous_val (M := Matrix (Fin N) (Fin N) w.Completion)).comp h1
    exact continuous_norm.comp ((continuous_apply j).comp ((continuous_apply i).comp h2))
  let F : AdelicGLn.AdelicGL L N → ℝ := fun b => ∑ w, ∑ i, ∑ j, (e w i j b + e w i j b⁻¹)
  have hF : Continuous F := by
    refine continuous_finset_sum _ fun w _ => continuous_finset_sum _ fun i _ =>
      continuous_finset_sum _ fun j _ => ?_
    exact (hc w i j).add ((hc w i j).comp continuous_inv)
  obtain ⟨M, hM⟩ := (hω.image hF).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun b hb w i j => ?_⟩
  have hFb : F b ≤ max M 0 := (hM ⟨b, hb, rfl⟩).trans (le_max_left _ _)
  have hnn : ∀ w i j, 0 ≤ e w i j b + e w i j b⁻¹ := fun w i j =>
    add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hterm : e w i j b + e w i j b⁻¹ ≤ F b := by
    calc e w i j b + e w i j b⁻¹ ≤ ∑ j', (e w i j' b + e w i j' b⁻¹) :=
          Finset.single_le_sum (f := fun j' => e w i j' b + e w i j' b⁻¹)
            (fun j' _ => hnn w i j') (Finset.mem_univ j)
      _ ≤ ∑ i', ∑ j', (e w i' j' b + e w i' j' b⁻¹) :=
          Finset.single_le_sum (f := fun i' => ∑ j', (e w i' j' b + e w i' j' b⁻¹))
            (fun i' _ => Finset.sum_nonneg fun j' _ => hnn w i' j') (Finset.mem_univ i)
      _ ≤ F b :=
          Finset.single_le_sum (f := fun w' => ∑ i', ∑ j', (e w' i' j' b + e w' i' j' b⁻¹))
            (fun w' _ => Finset.sum_nonneg fun i' _ => Finset.sum_nonneg fun j' _ => hnn w' i' j')
            (Finset.mem_univ w)
  refine ⟨?_, ?_⟩
  · exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hterm.trans hFb)
  · exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hterm.trans hFb)
end PositivityTheory.KB.MomentRationality.RedGL
