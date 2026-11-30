-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.finrank_segLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:11:37.200991+00:00
-- url     : https://prove2.me/submissions/fdb4248a-7c98-47de-8342-1c0d7d54b9af

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus
import Theorems.hex_6c.hex_37.Thm_Formalism_MainNotions_ColumnSystems_Pf_smul_mem_bbSpec
import Theorems.hex_16.hex_87.Thm_Formalism_MainNotions_ColumnSystems_Pf_finrank_pi_supp
import Theorems.hex_83.hex_92.Thm_Formalism_MainNotions_ColumnSystems_Pf_finrank_lattice
import Theorems.hex_32.hex_11.Thm_Formalism_MainNotions_ColumnSystems_Pf_spanSSZ_finite
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {s : ℕ}
open Classical
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (p r : ℕ) [NeZero r] (S : SegData s) (aTop : Fin s → ℕ) (aPlus : ℕ) (m : ℝ)
    (hfin : {b : SegBlock s r | Kept p r S aTop b}.Finite) :
    Module.finrank O (segLat O p r S aTop aPlus m) = segRank O p r S aTop aPlus m := by
  set F : Finset (SegBlock s r) := hfin.toFinset with hF
  have hmemF : ∀ b, b ∈ F ↔ Kept p r S aTop b := fun b => by rw [hF, Set.Finite.mem_toFinset]; rfl
  let M : SegBlock s r → Submodule (KK O) (MvPolynomial (BVar (2 * s + 1) r S.t) (KK O)) :=
    fun b => if Kept p r S aTop b then Vb O p r S aTop aPlus m b else ⊥
  have hM1 : ∀ b, Kept p r S aTop b → M b = Vb O p r S aTop aPlus m b := fun b hb => if_pos hb
  have hM0 : ∀ b, ¬ Kept p r S aTop b → M b = ⊥ := fun b hb => if_neg hb
  have h1 : Module.finrank O (segLat O p r S aTop aPlus m) =
      Module.finrank (KK O) (Submodule.pi Set.univ M) := by
    apply finrank_lattice
    · intro x hx b _
      have hxb := hx b trivial
      show x b ∈ M b
      by_cases hb : Kept p r S aTop b
      · rw [hM1 b hb]
        simp only [if_pos hb] at hxb
        exact hxb.1
      · rw [hM0 b hb]
        simp only [if_neg hb] at hxb
        exact hxb
    · intro v hv
      obtain ⟨sd, hsd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors O)
        (F.biUnion fun b => (v b).support.image fun μ => (v b).coeff μ)
      refine ⟨sd, nonZeroDivisors.coe_ne_zero sd, ?_⟩
      intro b _
      have hvb : v b ∈ M b := hv b trivial
      show ((sd : O) • v) b ∈ (if Kept p r S aTop b then blockLat O p r S aTop aPlus m b else ⊥ : Submodule O _)
      by_cases hb : Kept p r S aTop b
      · rw [hM1 b hb] at hvb
        rw [if_pos hb]
        refine ⟨?_, ?_⟩
        · exact ((Vb O p r S aTop aPlus m b).restrictScalars O).smul_mem (sd : O) hvb
        · refine smul_mem_bbSpec p _ (v b) (sd : O) fun μ hμ => hsd _ ?_
          rw [Finset.mem_biUnion]
          exact ⟨b, (hmemF b).2 hb, Finset.mem_image_of_mem _ hμ⟩
      · rw [hM0 b hb, Submodule.mem_bot] at hvb
        rw [if_neg hb, Submodule.mem_bot]
        show (sd : O) • v b = 0
        rw [hvb, smul_zero]
  rw [h1, finrank_pi_supp M F (fun b hb => hM0 b (fun h => hb ((hmemF b).2 h)))
    (fun b hb => by
      rw [hM1 b ((hmemF b).1 hb)]
      exact spanSSZ_finite (O := O) (r := r) (blockData p S aTop aPlus m b))]
  unfold segRank
  rw [finsum_eq_sum_of_support_subset (s := F)]
  · refine Finset.sum_congr rfl fun b hb => ?_
    rw [hM1 b ((hmemF b).1 hb), if_pos ((hmemF b).1 hb)]
    rfl
  · intro b hb
    rw [Function.mem_support] at hb
    rw [Finset.mem_coe, hmemF]
    by_contra h
    exact hb (if_neg h)
end Formalism.MainNotions.ColumnSystems.Pf
