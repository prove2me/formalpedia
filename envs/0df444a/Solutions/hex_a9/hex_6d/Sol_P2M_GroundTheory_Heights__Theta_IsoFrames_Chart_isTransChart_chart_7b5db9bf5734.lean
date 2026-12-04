-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_isTransChart_chart_7b5db9bf5734
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:04:36.610165+00:00
-- url     : https://prove2.me/submissions/301e2598-4627-4aae-93fb-ec200e54a1a7

import Mathlib
import Definitions.hex_7b.hex_3f.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_Imports
import Definitions.hex_a7.hex_35.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_ContinuousOnChartProjM
import Definitions.hex_66.hex_f3.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_FramePairAddRight
import Definitions.hex_2e.hex_0f.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_InstSecondCountableTopologyFrameSp
import Definitions.hex_b4.hex_e1.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_ContinuousFramePairLeft
import Theorems.hex_e6.hex_d3.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_continuous_toM_d8e298bc7bc1
import Theorems.hex_56.hex_3f.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_continuous_ofM_161100ec2af7
import Theorems.hex_ba.hex_6e.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_continuous_framePair_left_992bad96f433
import Theorems.hex_85.hex_9a.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_chartShift_of_mem_e343200d5615
import Theorems.hex_71.hex_5d.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_toM_chartAct_54ec7a2b7ac6
import Theorems.hex_97.hex_80.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_mem_chartSet_chartAct_5cbac26c19cd
import Theorems.hex_1f.hex_6a.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_continuousAt_mulM_4a22b44c69c9
import Theorems.hex_67.hex_a1.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_isOpen_chartSet_c34f42df4418
import Theorems.hex_35.hex_8e.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_shiftT_add_3174c3dcefe1
import Theorems.hex_15.hex_24.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_shiftT_zero_f33dbbdbb9cc
import Theorems.hex_fa.hex_00.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_shiftT_add_iso_94e59b4d5676
import Theorems.hex_34.hex_89.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_chartShift_add_iso_0de9667c7f4b
import Theorems.hex_04.hex_7d.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_measurable_chartShift_9e9bbb2e1510
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add
import Theorems.hex_b7.hex_c5.Thm_P2M_GroundTheory_Heights__Theta_FibreMeasure_measurePreserving_shear_194aa7f5f67c
import Theorems.hex_05.hex_24.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_continuousAt_matrix_inv_A_5df8fd836ce8
import Theorems.hex_c7.hex_a0.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_continuous_hermSpMat_efbca42759df
import Theorems.hex_87.hex_dc.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_det_cT_b60c1a4a099a
import Theorems.hex_e8.hex_e7.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_gram_add_shiftT_2dd97b034f47


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.IsoFrames
open GroundTheory.Heights₂.Theta.IsoFrames.Chart
open MeasureTheory Topology Filter Set Matrix TensorProduct GroundTheory.Automorphic FibreMeasure
noncomputable section
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [CommRing R] [Algebra K R] [TopologicalSpace R] [IsTopologicalRing R]
  [LocallyCompactSpace R] [T2Space R] [SecondCountableTopology R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} {H : Matrix ι ι E}
attribute [local instance] scTop finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
local infixl:70 " ⬝ " => @HMul.hMul _ _ _ instHMulOfFintypeOfMulOfAddCommMonoid
variable {Z : Matrix ι (Fin p) (R ⊗[K] E)}
variable (hRu : IsOpen {r : R | IsUnit r}) (hRi : ∀ r : R, IsUnit r → ContinuousAt Ring.inverse r)
include hRu hRi
namespace GroundTheory.Heights₂.Theta.IsoFrames.Chart
theorem _root_.solution [CharZero K] (hH : IsHermitianFor (conjHom K E) H)
    (hZ : gram K E R H Z = 0) (dX : Measure (FrameSp K E R ι p)) [dX.IsAddHaarMeasure] :
    IsTransChart dX (gramH R p hH) (chartSet R p H Z) (chartAct H Z) := by
  have hΩ : IsOpen (chartSet R p H Z) := isOpen_chartSet hRu
  refine ⟨hΩ, ?_, fun S X hX ↦ (mem_chartSet_chartAct hZ S X).2 hX, ?_, ?_, ?_, ?_⟩
  ·
    intro q hq
    refine ContinuousAt.continuousWithinAt ?_
    have hu : IsUnit (cT K E R (framePair K E R H Z (toM q.2))).det := by
      rw [det_cT]
      exact hq.2.map _
    have hc : Continuous (fun q : HermSp K E R p × FrameSp K E R ι p ↦
        cT K E R (framePair K E R H Z (toM q.2))) :=
      (((continuous_framePair_left Z).comp continuous_snd).matrix_map
        (continuous_conjBase R)).matrix_transpose
    have hinv : ContinuousAt (fun q : HermSp K E R p × FrameSp K E R ι p ↦
        (cT K E R (framePair K E R H Z (toM q.2)))⁻¹) q :=
      ContinuousAt.comp (g := Inv.inv) (continuousAt_matrix_inv_A hRu hRi _ hu) hc.continuousAt
    have hS : Continuous (fun q : HermSp K E R p × FrameSp K E R ι p ↦ (2 : K)⁻¹ • q.1.mat) :=
      (continuous_hermSpMat.comp continuous_fst).const_smul ((2 : K)⁻¹)
    have hf : ContinuousAt (fun q : HermSp K E R p × FrameSp K E R ι p ↦
        ofM (toM q.2 + Z ⬝ ((cT K E R (framePair K E R H Z (toM q.2)))⁻¹ ⬝
            ((2 : K)⁻¹ • q.1.mat))) : HermSp K E R p × FrameSp K E R ι p → FrameSp K E R ι p) q :=
      continuous_ofM.continuousAt.comp ((continuous_toM.comp continuous_snd).continuousAt.add
        (continuousAt_mulM continuousAt_const (continuousAt_mulM hinv hS.continuousAt)))
    refine hf.congr ?_
    filter_upwards [(isOpen_univ.prod hΩ).mem_nhds hq] with q' hq'
    show _ = ofM (toM q'.2 + Z ⬝ toM (chartShift H Z q'.1 q'.2))
    rw [chartShift_of_mem hq'.2]
    rfl
  ·
    intro X hX
    show ofM (toM X + Z ⬝ toM (chartShift H Z 0 X)) = X
    rw [chartShift_of_mem hX]
    show ofM (toM X + Z ⬝ shiftT (H := H) Z (toM X) 0) = X
    rw [shiftT_zero, Matrix.mul_zero, add_zero]
    rfl
  ·
    intro S T X hX
    have hX' := (mem_chartSet_chartAct hZ T X).2 hX
    show ofM (toM (chartAct H Z T X) + Z ⬝ toM (chartShift H Z S (chartAct H Z T X))) =
      ofM (toM X + Z ⬝ toM (chartShift H Z (S + T) X))
    rw [chartShift_of_mem hX', chartShift_of_mem hX, toM_chartAct, chartShift_of_mem hX,
      shiftT_add_iso hZ]
    show ofM (toM X + Z ⬝ shiftT (H := H) Z (toM X) T.mat + Z ⬝ shiftT (H := H) Z (toM X) S.mat) =
      ofM (toM X + Z ⬝ shiftT (H := H) Z (toM X) (S.mat + T.mat))
    rw [shiftT_add, Matrix.mul_add]
    congr 1
    abel
  ·
    intro S X hX
    apply Subtype.ext
    show gram K E R H (toM X + Z ⬝ toM (chartShift H Z S X)) = gram K E R H (toM X) + S.mat
    rw [chartShift_of_mem hX]
    exact gram_add_shiftT hH hZ hX S.2
  ·
    intro S
    obtain ⟨B, hBc, hB0⟩ := exists_compact_mem_nhds (0 : FrameSp K E R (Fin p) p)
    let ν : Measure (FrameSp K E R (Fin p) p) := Measure.addHaar
    let ζ : FrameSp K E R (Fin p) p →+ FrameSp K E R ι p :=
      { toFun := fun d ↦ ofM (Z ⬝ toM d)
        map_zero' := Matrix.mul_zero Z
        map_add' := fun d d' ↦ Matrix.mul_add Z _ _ }
    have hζ : Continuous ζ :=
      continuous_ofM.comp (continuous_const.matrix_mul continuous_toM)
    have hsh := measurePreserving_shear dX ν hBc.measurableSet
      (Measure.measure_pos_of_mem_nhds ν hB0).ne' hBc.measure_lt_top.ne ζ hζ.measurable
      (chartShift H Z S) (measurable_chartShift hRu hRi S) (fun X d ↦ chartShift_add_iso hZ S X d)
    have hpre : (fun X ↦ X + ζ (chartShift H Z S X)) ⁻¹' chartSet R p H Z = chartSet R p H Z := by
      ext X
      exact mem_chartSet_chartAct hZ S X
    have := hsh.restrict_preimage (isOpen_chartSet (H := H) (Z := Z) hRu).measurableSet
    rw [hpre] at this
    exact this
end GroundTheory.Heights₂.Theta.IsoFrames.Chart
