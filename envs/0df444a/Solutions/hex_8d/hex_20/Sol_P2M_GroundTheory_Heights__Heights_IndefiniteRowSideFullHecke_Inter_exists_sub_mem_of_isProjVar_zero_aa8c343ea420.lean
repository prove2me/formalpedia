-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_exists_sub_mem_of_isProjVar_zero_aa8c343ea420
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:33:07.077366+00:00
-- url     : https://prove2.me/submissions/0216ae4c-b6c1-4a30-91a2-6ebb4aa3e1cf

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
import Theorems.hex_9e.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_relDim_of_isProjVar_30bf23b3b295


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open MvPolynomial MeasureTheory
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiHomog IsMultiHomogIdeal IsMultiProjPrime blockWeight)
open GroundTheory.Heights₂.Heights.FieldNumbers (IntNumBase.full homFracDegZero)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot ChartPartition mInt integralWith locDens)
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
theorem _root_.solution {P : Ideal (MRing ι ℂ)} (hP : IsProjVar P 0) (k : K)
    {i : ι k} (hi : (X ⟨k, i⟩ : MRing ι ℂ) ∉ P) (i' : ι k) :
    ∃ c : ℂ, (X ⟨k, i'⟩ - C c * X ⟨k, i⟩ : MRing ι ℂ) ∈ P := by
  have := hP.1.isPrime
  have hrel : GroundTheory.Heights₂.Heights.FieldNumbers.relDim P = 0 := by
    rw [relDim_of_isProjVar hP]
    rfl
  obtain ⟨hfd, -⟩ := IntNumBase.full ℂ K ι P hP.1 hrel
  have hbot : homFracDegZero P = ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic _
  set Q := MRing ι ℂ ⧸ P
  set F := FractionRing Q
  have hinj : Function.Injective (algebraMap Q F) := IsFractionRing.injective Q F
  set a : F := algebraMap Q F (Ideal.Quotient.mk P (X ⟨k, i'⟩))
  set b : F := algebraMap Q F (Ideal.Quotient.mk P (X ⟨k, i⟩))
  have hb : b ≠ 0 := by
    intro h0
    rw [← map_zero (algebraMap Q F)] at h0
    exact hi (Ideal.Quotient.eq_zero_iff_mem.mp (hinj h0))
  have hmem : a / b ∈ homFracDegZero P :=
    IntermediateField.subset_adjoin _ _ ⟨blockWeight ι ⟨k, i⟩, X ⟨k, i'⟩, X ⟨k, i⟩,
      isWeightedHomogeneous_X ℂ (blockWeight ι) ⟨k, i'⟩,
      isWeightedHomogeneous_X ℂ (blockWeight ι) ⟨k, i⟩, hi, rfl⟩
  rw [hbot] at hmem
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
  refine ⟨c, Ideal.Quotient.eq_zero_iff_mem.mp (hinj ?_)⟩
  have hC : algebraMap Q F (Ideal.Quotient.mk P (C c)) = algebraMap ℂ F c := by
    rw [IsScalarTower.algebraMap_apply ℂ Q F]
    rfl
  rw [map_zero, map_sub, map_sub, map_mul, map_mul, hC, hc]
  show a - a / b * b = 0
  rw [div_mul_cancel₀ a hb, sub_self]
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
