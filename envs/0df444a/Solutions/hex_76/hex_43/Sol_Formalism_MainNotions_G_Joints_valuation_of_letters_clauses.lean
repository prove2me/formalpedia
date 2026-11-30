-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.valuation_of_letters_clauses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:45:00.290135+00:00
-- url     : https://prove2.me/submissions/1de0d7d4-022e-4c62-9072-46cdb10c34f3

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_25.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ConclusionA2
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Theorems.hex_f2.hex_e0.Thm_Formalism_MainNotions_G_Joints_valS_one
import Theorems.hex_7d.hex_96.Thm_Formalism_MainNotions_G_Joints_divDer_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_54.hex_a4.Thm_Formalism_MainNotions_G_Joints_HomD_sum
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
open Formalism.MainNotions.G MvPolynomial
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hL : Formalism.MainNotions.CovariantDegrees.DerivativeValuationBound D) (K : Type) [Field K] (ι : Type) [Fintype ι]
    (LL : Letters ι) (r : ℕ) [NeZero r] (S : Set ι) :
    (∀ (i : ι) (a : Fin r),
      (LL.vec i = true → Formalism.MainNotions.PlaneGramData.geZ (valS LL S (X (i, a) : MvPolynomial (ι × Fin r) K)) 0) ∧
      (LL.vec i = false → Formalism.MainNotions.PlaneGramData.geZ (valS LL S (X (i, a) : MvPolynomial (ι × Fin r) K)) (-1))) ∧
    (∀ (i : ι) (be : Fin r → ℕ) (F : MvPolynomial (ι × Fin r) K),
      (LL.vec i = true →
        valS LL S F ≤ valS LL S (divDer (Formalism.MainNotions.PlaneGramData.atLetter i be) F) + (((∑ a, be a : ℕ) : ℤ) : WithTop ℤ)) ∧
      (LL.vec i = false → valS LL S F ≤ valS LL S (divDer (Formalism.MainNotions.PlaneGramData.atLetter i be) F))) := by
  classical
  refine ⟨fun i a => ?_, fun i be F => ?_⟩
  · have h := (hL K ι LL r S 1 (Finsupp.single (i, a) 1) 0).2.2.1
    rw [valS_one, divDer_zero, mul_one, ← MvPolynomial.X] at h
    have hv0 : Formalism.MainNotions.CovariantDegrees.vecDeg LL S (0 : ι × Fin r →₀ ℕ) = 0 := by simp [Formalism.MainNotions.CovariantDegrees.vecDeg]
    have hc : Formalism.MainNotions.CovariantDegrees.covDeg LL S (Finsupp.single (i, a) 1) =
        if i ∈ S ∧ LL.vec i = false then 1 else 0 := by
      simp [Formalism.MainNotions.CovariantDegrees.covDeg]
    rw [hv0, hc] at h
    refine ⟨fun hvec k hk => ?_, fun _ k hk => ?_⟩
    · rw [hk] at h
      have : ¬ (i ∈ S ∧ LL.vec i = false) := fun h' => by simp [hvec] at h'
      rw [if_neg this] at h
      simp at h
      exact_mod_cast h
    · rw [hk] at h
      split_ifs at h
      · have : (0 : WithTop ℤ) ≤ ((k + 1 : ℤ) : WithTop ℤ) := by simpa using h
        have : (0 : ℤ) ≤ k + 1 := by exact_mod_cast this
        have : (-1 : ℤ) ≤ k := by linarith
        exact_mod_cast this
      · have : (0 : ℤ) ≤ k := by simpa using h
        have : (-1 : ℤ) ≤ k := by linarith
        exact_mod_cast this
  · have h := (hL K ι LL r S F 0 (Formalism.MainNotions.PlaneGramData.atLetter i be)).2.2.1
    rw [← MvPolynomial.C_apply, MvPolynomial.C_1, one_mul] at h
    have hc0 : Formalism.MainNotions.CovariantDegrees.covDeg LL S (0 : ι × Fin r →₀ ℕ) = 0 := by simp [Formalism.MainNotions.CovariantDegrees.covDeg]
    rw [hc0, zero_add] at h
    have hsupp : ∀ v ∈ (Formalism.MainNotions.PlaneGramData.atLetter i be).support, v.1 = i := by
      intro v hv
      unfold Formalism.MainNotions.PlaneGramData.atLetter at hv
      obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hv)
      have := Finsupp.support_single_subset ha
      simp at this
      rw [this]
    refine ⟨fun _ => le_trans h ?_, fun hvec => ?_⟩
    · gcongr
      have hle : Formalism.MainNotions.CovariantDegrees.vecDeg LL S (Formalism.MainNotions.PlaneGramData.atLetter i be) ≤
          (Formalism.MainNotions.PlaneGramData.atLetter i be).sum (fun _ k => k) := by
        unfold Formalism.MainNotions.CovariantDegrees.vecDeg Finsupp.sum
        exact Finset.sum_le_sum fun v _ => by split_ifs <;> simp
      have hs : (Formalism.MainNotions.PlaneGramData.atLetter i be).sum (fun _ k => k) = ∑ a, be a := by
        unfold Formalism.MainNotions.PlaneGramData.atLetter
        rw [← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
        refine Finset.sum_congr rfl fun a _ => ?_
        exact Finsupp.sum_single_index rfl
      exact_mod_cast hle.trans hs.le
    · have hz : Formalism.MainNotions.CovariantDegrees.vecDeg LL S (Formalism.MainNotions.PlaneGramData.atLetter i be) = 0 := by
        unfold Formalism.MainNotions.CovariantDegrees.vecDeg
        refine Finset.sum_eq_zero fun v hv => ?_
        rw [hsupp v hv, hvec]; simp
      rw [hz] at h
      simpa using h
end Formalism.MainNotions.G.Joints
