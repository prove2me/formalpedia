-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeMultiplicative_hyps_inhabited_074ab87ca4e0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:04:00.087588+00:00
-- url     : https://prove2.me/submissions/be9ee0b4-a402-4918-81ab-5f287fe07c2c

import Mathlib
import Definitions.hex_b6.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithRes
import Definitions.hex_65.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Objects
import Definitions.hex_ca.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsExamples
import Definitions.hex_db.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_PenHost
import Definitions.hex_a3.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_TargetSt
import Definitions.hex_f9.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AmpleSt
import Definitions.hex_a3.hex_6e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ProjDefs
import Definitions.hex_29.hex_02.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqZeroOfSecTraceMulEqZero
import Definitions.hex_62.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ExistsNatMulMemConeRingIntFin
import Definitions.hex_32.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_HSClosing
import Definitions.hex_46.hex_37.Def_ReciprocityTheory_GeometryOfNumbers_AsymptoticSequences_DefectSt
import Definitions.hex_28.hex_05.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_PenHSRes
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_00.hex_b8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMDefs
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Theorems.hex_9d.hex_44.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isSmallH_coord_cf309642648b
import Theorems.hex_37.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_coord_mem_chartLat_6852cb6ab808
import Theorems.hex_59.hex_76.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_generatesOn_coords_50c56330d638
import Theorems.hex_db.hex_49.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_genDeg_fsLine1_9b5b036d3a3b
import Theorems.hex_93.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isNefBigDatum_fs_b594d163e6a8
import Theorems.hex_00.hex_06.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_ptBoundOn_id_aee12ab0887c
import Theorems.hex_5d.hex_38.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_existsUnique_liesOver_rat_1847eba0a00b
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_27.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_birational_y_fdd488b9eb35
import Theorems.hex_92.hex_be.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isArithVar_y__5050707623b3
import Theorems.hex_f4.hex_92.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isConjInvariantH_fs_e9afde28417e
import Theorems.hex_80.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isSemipositiveRel_fs_514db98cb097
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics MeasureTheory
  Topology
noncomputable section
set_option linter.unusedSectionVars false
attribute [instance] HSMBlockDatum.meas HSMBlockDatum.borel
open ProjLine
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace ArithmeticVolumeMultiplicative
theorem _root_.solution :
    IsArithVar (mCoordIdeal (ι := GlobalTheory (Fin 2)) y) (1 + 1) ∧ Birational (ι := GlobalTheory (Fin 2)) y ∧
      IsNefBigDatum (ι := GlobalTheory (Fin 2)) ⊥ y 1 fsLine1 ∧ IsSemipositiveRel ⊥ (mCoordIdeal (ι := GlobalTheory (Fin 2)) y) fsLine1 ∧
      IsConjInvariantH fsLine1 ∧ 0 < genDeg (mCoordIdeal (ι := GlobalTheory (Fin 2)) y) 1 fsLine1.a ∧
      (∀ z ∈ mcPts (mCoordIdeal (ι := GlobalTheory (Fin 2)) y), ∃! sg : ℚ →+* ℂ, LiesOver (ι := GlobalTheory (Fin 2)) y sg z) ∧
      (∀ _sg : ℚ →+* ℂ, (0 : ℝ) < 1) ∧
      (∃ (q : ℕ) (w : Fin q → FnField), (∀ j, w j ∈ chartLat (ι := GlobalTheory (Fin 2)) y fsLine1.a 1) ∧
        KH.GeneratesOn (ι := GlobalTheory (Fin 2)) y fsLine1.a w ∧
        ∀ j, IsBoundedHOver (F := ℚ) (mCoordIdeal (ι := GlobalTheory (Fin 2)) y) y fsLine1 1 (fun _ => 1) (w j)) ∧
      ∑ _sg : ℚ →+* ℂ, Real.log 1 ≤ ∑ _sg : ℚ →+* ℂ, (0 : ℝ) ∧
      (∀ n, 1 ∣ n → Set.InjOn (AddMonoidHom.id FnField) (chartLat (ι := GlobalTheory (Fin 2)) y fsLine1.a n) ∧
        Set.MapsTo (AddMonoidHom.id FnField) (chartLat (ι := GlobalTheory (Fin 2)) y fsLine1.a n)
          (chartLat (ι := GlobalTheory (Fin 2)) y fsLine1.a n) ∧
        ∀ (θ : ℚ) (f : FnField), AddMonoidHom.id FnField (algebraMap ℚ FnField θ * f) =
          algebraMap ℚ FnField θ * AddMonoidHom.id FnField f) ∧
      ∀ η : ℝ, 0 < η → ∃ (n₀ : ℕ) (O : Set (Ix (Fin 2) → ℂ)), IsOpen O ∧
        mcPts (mCoordIdeal (ι := GlobalTheory (Fin 2)) y) ⊆ closure (O ∩ mcPts (mCoordIdeal (ι := GlobalTheory (Fin 2)) y)) ∧
        ∀ n, n₀ ≤ n → 1 ∣ n → ∀ f ∈ chartLat (ι := GlobalTheory (Fin 2)) y fsLine1.a n, ∀ sg : ℚ →+* ℂ,
          PtBoundOn (ι := GlobalTheory (Fin 2)) y fsLine1 fsLine1 n
            (O ∩ mcPts (mCoordIdeal (ι := GlobalTheory (Fin 2)) y) ∩ {z | LiesOver (ι := GlobalTheory (Fin 2)) y sg z})
            (Real.exp (n * (0 + η))) f (AddMonoidHom.id FnField f) := by
  refine ⟨isArithVar_y', birational_y, isNefBigDatum_fs, isSemipositiveRel_fs _ _, isConjInvariantH_fs _,
    by rw [genDeg_fsLine1]; exact one_pos, fun z _ => existsUnique_liesOver_rat z, fun _ => one_pos,
    ⟨2, fun j => y ⟨(), j⟩, coord_mem_chartLat, generatesOn_coords, fun j _ dg dh g h z a b c d e _ => by
      rw [one_mul]
      exact isSmallH_coord j dg dh g h z a b c d e⟩, by simp,
    fun n _ => ⟨fun a _ b _ h => h, fun a ha => ha, fun _ _ => rfl⟩,
    fun η hη => ⟨0, Set.univ, isOpen_univ, ?_, ?_⟩⟩
  · rw [Set.univ_inter]
    exact subset_closure
  · intro n _ _ f _ _
    exact ptBoundOn_id n _ (Real.one_le_exp (by positivity)) f
end ArithmeticVolumeMultiplicative
end GroundTheory.Heights₂.Heights.HilbertSamuel
