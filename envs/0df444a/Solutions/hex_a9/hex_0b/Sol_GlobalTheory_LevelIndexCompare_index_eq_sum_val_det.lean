-- Prove2me | solution 1 for GlobalTheory.LevelIndexCompare.index_eq_sum_val_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:19:59.319591+00:00
-- url     : https://prove2.me/submissions/c9148d6a-72df-4ffa-8137-ff33e8e1fdbe

import Mathlib
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b8.hex_95.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IndexAtLevel
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_30.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IndexAtLevelIffOuterClausesAnd
import Theorems.hex_8d.hex_a9.Thm_GlobalTheory_LevelIndexCompare_det_eq_algebraMap_det
import Theorems.hex_1b.hex_ee.Thm_GlobalTheory_LevelIndexCompare_val_of_addVal
import Theorems.hex_f3.hex_4a.Thm_GlobalTheory_LevelIndexCompare_Sram_fg
import Theorems.hex_d5.hex_c1.Thm_GlobalTheory_LevelIndexCompare_incl_injective
import Theorems.hex_8d.hex_c6.Thm_GlobalTheory_LevelIndexCompare_span_incl
import Theorems.hex_f6.hex_60.Thm_GlobalTheory_LevelIndexCompare_mem_Nlam_iff
import Theorems.hex_d0.hex_34.Thm_Formalism_BasicNotions_D7_intW_dvr
import Theorems.hex_1b.hex_29.Thm_Formalism_BasicNotions_D7_intW_frac
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_38.hex_8f.Thm_GlobalTheory_length_quotient_range_eq_addVal_det
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
open GlobalTheory GlobalTheory.LevelIndexCompare
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke.IndexAtLevelRanks
variable (D : D7) (u : D.what₂.Word)
namespace GlobalTheory.LevelIndexCompare
theorem _root_.solution (w : D.what₂.places.Pl) (g : (D.mem u).A.vT → Module.End D.what₂.LL (D.fm u).ramSub)
    (hg : ∀ v ∈ LT.VVT D u w, IsScaledU D u w v (g v)) (hle : LT.Nlam D u w ≤ LT.Sram D u w)
    (l : ℕ) (hl : lengthN_vw D u w = (l : ℕ∞)) :
    ∃ n : (D.mem u).A.vT → ℤ,
      (∀ v ∈ LT.VVT D u w, D.what₂.places.val w (LinearMap.det (g v)) = ((n v : ℤ) : WithTop ℤ)) ∧
      (l : ℤ) = (D.R.m : ℤ) * ∑ v ∈ LT.VVT D u w, n v := by
  classical
  haveI := D.intW_dvr w
  haveI := D.intW_frac w
  set G : Module.End D.what₂.LL (D.fm u).ramSub := ((LT.VVT D u w).toList.map g).prod ^ D.R.m with hG
  have hmem : ∀ x : LT.Sram D u w, (G (incl D u w x) : LT.Vl D u 0) ∈ LT.Sram D u w :=
    fun x => hle ((mem_Nlam_iff D u w g hg _).2 ⟨x, rfl⟩)
  let G₀ : LT.Sram D u w →ₗ[LT.Ow D w] LT.Sram D u w :=
    LinearMap.codRestrict _ (((D.fm u).ramSub.subtype.restrictScalars (LT.Ow D w)) ∘ₗ
      (G.restrictScalars (LT.Ow D w)) ∘ₗ incl D u w) hmem
  have hr : (LT.Nlam D u w).comap (LT.Sram D u w).subtype = LinearMap.range G₀ := by
    ext y
    rw [Submodule.mem_comap, mem_Nlam_iff D u w g hg]
    exact ⟨fun ⟨x, hx⟩ => ⟨x, Subtype.ext hx.symm⟩, fun ⟨x, hx⟩ => ⟨x, (congrArg Subtype.val hx).symm⟩⟩
  haveI : Module.Finite (LT.Ow D w) (LT.Sram D u w) := Module.Finite.iff_fg.2 (Sram_fg D u w)
  haveI : Module.IsTorsionFree (LT.Ow D w) (LT.Vl D u 0) := .of_smul_eq_zero fun r x h => by
    rw [Subring.smul_def, smul_eq_zero] at h
    exact h.imp Subtype.ext id
  haveI : Module.Free (LT.Ow D w) (LT.Sram D u w) := inferInstance
  have hdet := det_eq_algebraMap_det (incl D u w) (incl_injective D u w) (span_incl D u w) G G₀ (fun x => rfl)
  have hlen : IsDiscreteValuationRing.addVal (LT.Ow D w) (LinearMap.det G₀) = (l : ℕ∞) := by
    rw [← GlobalTheory.length_quotient_range_eq_addVal_det, ← hr]; exact hl
  have hval : D.what₂.places.val w (LinearMap.det G) = (((l : ℕ) : ℤ) : WithTop ℤ) := by
    rw [hdet]; exact val_of_addVal D w _ l hlen
  have hprod : LinearMap.det G = (∏ v ∈ LT.VVT D u w, LinearMap.det (g v)) ^ D.R.m := by
    rw [hG, map_pow, map_list_prod, List.map_map, Finset.prod_map_toList]
    rfl
  have hG0 : LinearMap.det G ≠ 0 := by
    intro h0
    rw [h0, AddValuation.map_zero] at hval
    exact WithTop.top_ne_coe hval
  have hm : D.R.m ≠ 0 := by have := D.R.two_le_m; omega
  have hne : ∀ v ∈ LT.VVT D u w, LinearMap.det (g v) ≠ 0 := by
    rw [hprod] at hG0
    exact Finset.prod_ne_zero_iff.1 (ne_zero_pow hm hG0)
  refine ⟨fun v => vAdd (D.plEq w) (LinearMap.det (g v)), fun v hv => D.val_eq w _ (hne v hv), ?_⟩
  have hsum : ∀ s : Finset (D.mem u).A.vT, (∀ v ∈ s, LinearMap.det (g v) ≠ 0) →
      D.what₂.places.val w (∏ v ∈ s, LinearMap.det (g v)) =
        ((∑ v ∈ s, vAdd (D.plEq w) (LinearMap.det (g v)) : ℤ) : WithTop ℤ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro h
      rw [Finset.prod_insert ha, Finset.sum_insert ha, AddValuation.map_mul,
        ih (fun v hv => h v (Finset.mem_insert_of_mem hv)), D.val_eq w _ (h a (Finset.mem_insert_self _ _)),
        WithTop.coe_add]
  rw [hprod, AddValuation.map_pow, hsum _ hne, ← WithTop.coe_nsmul] at hval
  have := WithTop.coe_injective hval
  rw [← this, nsmul_eq_mul]
end GlobalTheory.LevelIndexCompare
