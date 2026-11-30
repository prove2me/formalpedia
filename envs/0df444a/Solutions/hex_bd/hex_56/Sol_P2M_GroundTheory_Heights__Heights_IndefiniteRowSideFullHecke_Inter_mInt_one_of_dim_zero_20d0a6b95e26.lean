-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_mInt_one_of_dim_zero_20d0a6b95e26
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:40:26.927368+00:00
-- url     : https://prove2.me/submissions/f1c09f40-934f-41af-8738-80a73b73d9cb

import Mathlib
import Definitions.hex_fb.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StZIntPoint
import Definitions.hex_56.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_CompsDim
import Definitions.hex_9e.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_FourierIntegralBound
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_e5.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PZIntPoint
import Theorems.hex_19.hex_32.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_full_8d5f762e8d7e
import Theorems.hex_d3.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRegular_full_ac03394930d4
import Theorems.hex_a9.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivCycleSupport_full_b68354a103bc
import Theorems.hex_58.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPrincipalDegree_full_6e6f900afb9f
import Theorems.hex_ae.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyShift_full_3e83791d07cb
import Theorems.hex_88.hex_59.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyUnique_full_1ae94674fa8c
import Theorems.hex_5c.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ExistsForm_full_b71e103d3043
import Theorems.hex_56.hex_00.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_GradedFinite_full_2dd95aaf6200
import Theorems.hex_3c.hex_72.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbAddBlock_full_86bdbec1ad71
import Theorems.hex_8c.hex_04.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbDegreeBound_full_0f663b3745c8
import Theorems.hex_36.hex_75.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbEventuallyPoly_full_5a5c38a32bde
import Theorems.hex_3a.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_full_0f2f0f58e172
import Theorems.hex_6f.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbIrrelevantZero_full_5ed47ff014e6
import Theorems.hex_d0.hex_29.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumAdd_full_4432b4029401
import Theorems.hex_17.hex_08.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBaseChange_full_6df51af375e0
import Theorems.hex_b1.hex_40.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBase_full_445a4fc5d4ad
import Theorems.hex_17.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumSymm_full_f0ce13bb1efa
import Theorems.hex_4e.hex_58.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumUnique_full_8f84846f6911
import Theorems.hex_e5.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumZeroSlot_full_6a25c94c4fbb
import Theorems.hex_c3.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MixedDiffConst_full_d8fe33f0d33f
import Theorems.hex_1e.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MultEqualsCoeff_full_9a265befc0bd
import Theorems.hex_be.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PolyOfDiffs_full_8a29ddac6ae8
import Theorems.hex_f2.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PrimeFiltration_full_ddb66bf62e3b
import Theorems.hex_a0.hex_04.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProductWithProjectiveSpace_full_43857f204b40
import Theorems.hex_bd.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaContracted_full_172c369c81be
import Theorems.hex_15.hex_89.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RelevantPrimeDimGe_full_0a5670f550c6
import Theorems.hex_83.hex_15.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameHilbFn_full_6877e7527e38
import Theorems.hex_12.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameIntNum_full_0c9654587864
import Theorems.hex_0b.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiHomog_full_d903e62f16ff
import Theorems.hex_6e.hex_47.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiProjPrime_full_96f7f7138ed3
import Theorems.hex_65.hex_84.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SplitRelDeg_full_2a21a1de630e
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_84.hex_0f.Thm_ReciprocityTheory_AnForm_mdisc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open MvPolynomial MeasureTheory
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiHomog IsMultiHomogIdeal IsMultiProjPrime blockWeight)
open GroundTheory.Heights₂.Heights.FieldNumbers (IntNumBase.full homFracDegZero)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot ChartPartition mInt integralWith locDens)
variable {X : Type*} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
theorem _root_.solution (A : FinHolAtlas 0 X) (x₀ : X) (hX : ∀ x, x = x₀)
    (Φ : Fin 0 → LocPot X) : mInt A Φ (fun _ => 1) = 1 := by
  classical
  obtain ⟨j₀, hj₀⟩ := A.cover x₀
  have hpart : Nonempty (ChartPartition A) := by
    refine ⟨⟨fun j _ => if j = j₀ then 1 else 0, fun j k => contDiffOn_const, fun j x => ?_,
      fun j => ?_, fun x => by simp⟩⟩
    · split_ifs <;> norm_num
    · by_cases hj : j = j₀
      · subst hj
        intro x _
        rw [hX x]
        exact hj₀
      · have h0 : (fun _ : X => if j = j₀ then (1 : ℝ) else 0) = 0 := by
          funext x
          simp [hj]
        rw [h0, tsupport_zero]
        exact Set.empty_subset _
  have hdens : ∀ j y, locDens A Φ j y = 1 := by
    intro j y
    simp [locDens, ReciprocityTheory.AnForm.maDens, ReciprocityTheory.AnForm.mdisc_zero]
  have hvol : (volume : Measure (Fin 0 → ℂ)).real Set.univ = 1 := by
    simp [Measure.real, volume_pi]
  rw [ReciprocityTheory.AnForm.M.mInt, dif_pos hpart]
  set Q := hpart.some
  have hterm : ∀ j, ∫ y in (A.chart j).target, Q.χ j ((A.chart j).symm y) * 1 * locDens A Φ j y =
      Q.χ j x₀ := by
    intro j
    by_cases hT : (default : Fin 0 → ℂ) ∈ (A.chart j).target
    · have hU : (A.chart j).target = Set.univ :=
        Set.eq_univ_of_forall fun y => Subsingleton.elim default y ▸ hT
      rw [hU, Measure.restrict_univ, integral_unique, hvol, one_smul, hdens, mul_one, mul_one]
      exact congrArg (Q.χ j) (hX _)
    · have hE : (A.chart j).target = ∅ :=
        Set.eq_empty_of_forall_notMem fun y hy => hT (Subsingleton.elim y default ▸ hy)
      have hx : x₀ ∉ (A.chart j).source := fun h => by
        have := (A.chart j).map_source h
        rw [hE] at this
        exact this
      rw [hE, Measure.restrict_empty, integral_zero_measure,
        image_eq_zero_of_notMem_tsupport fun h => hx (Q.tsupport_subset j h)]
  show ∑ j, ∫ y in (A.chart j).target, Q.χ j ((A.chart j).symm y) * 1 * locDens A Φ j y = 1
  simp only [hterm]
  exact Q.sum_eq_one x₀
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
