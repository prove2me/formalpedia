-- Prove2me | solution 1 for GlobalTheory.Mem.DivInhab.exists_divStage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:39:59.068291+00:00
-- url     : https://prove2.me/submissions/3f7cdd27-b0a6-462d-96ff-d6cdd4a8a05d

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_4d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordMapBasisFun
import Definitions.hex_22.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeEmbeddingMemUnitGroup
import Theorems.hex_74.hex_1f.Thm_GlobalTheory_Mem_DivInhab_exists_frames_restrict
import Theorems.hex_cc.hex_21.Thm_GlobalTheory_Mem_DivInhab_subHLat_map
import Theorems.hex_4a.hex_54.Thm_GlobalTheory_Mem_DivInhab_subHLat_good
import Theorems.hex_a3.hex_bb.Thm_GlobalTheory_Mem_DivInhab_stdHLat_good
import Theorems.hex_8f.hex_18.Thm_GlobalTheory_Mem_DivInhab_ramEmb_basis
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open Formalism.BasicNotions NumberField Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DivInhab
namespace GlobalTheory.Mem.DivInhab
theorem _root_.solution : ∀ (B : GlobalTheory.Mem.Base) (C : GlobalTheory.Mem.Cols B) (W : GlobalTheory.Mem.RowsRest B C),
    ∃ X : GlobalTheory.Mem.DivStage B C W, X.div.AllGood ∧
      ∀ u, (X.div.Nu u).L.map ((X.nuIn u).restrictScalars (𝓞 B.LL)) = (C.fm u).ramL := by
  intro B C W
  have hfin : ∀ u, Module.Finite B.LL (C.fm u).ramSub := fun u =>
    have := Module.Finite.of_basis ((C.fm u).lat 0).b
    inferInstance
  let c := fun u => Module.finBasis B.LL (C.fm u).ramSub
  choose Y hY1 hY2 using fun u => exists_frames_restrict ((C.fm u).lat 0).b ((C.fm u).lat 0).X
    ((C.fm u).lat_good 0).1 (C.fm u).ramSub (c u)
  let RR : HLat B.LL :=
    ProvRowSide.stdHLat B.LL W.Drows (Submodule.span (𝓞 B.LL) (Set.range (Pi.basisFun B.LL (Fin W.Drows))))
  let Nu : B.Word → HLat B.LL := fun u => subHLat ((C.fm u).lat 0) (C.fm u).ramSub (c u) (Y u)
  let D : DivData B.LL B.Word :=
    { RR := RR, Nu := Nu, Bk := fun _ => 0, h := fun _ => 0, HH := sFrame Nu (fun _ => 0) + RR.muMax
      HH_ge := le_rfl, etaF := 0, Dall := W.Dall, delP := W.delp, delP_le_one := W.delp_le_one }
  have hb : (fun i : Fin W.Drows => ProvRowSide.coordMap B.embLL W.onb (Pi.basisFun B.LL (Fin W.Drows) i)) =
      W.onb.toBasis := by
    funext i; rw [ProvRowSide.coordMap_basisFun]; simp
  refine ⟨{ div := D
            div_good := ⟨ProvRowSide.stdHLat_frames _ _ _, hY1⟩
            jEE := ProvRowSide.coordMap B.embLL W.onb
            jEE_basis := ⟨?_, ?_⟩
            jN := fun u => (W.eMu u).symm.toLinearMap.comp (ramEmb (C.fm u))
            jN_basis := fun u => ⟨?_, ?_⟩
            Dall_eq := rfl
            delP_eq := rfl
            nuIn := fun u => (C.fm u).ramSub.subtype
            nuIn_inj := fun u => (C.fm u).ramSub.injective_subtype
            nuIn_range := fun u => (C.fm u).ramSub.range_subtype
            nuIn_jN := fun u x => congrArg Subtype.val ((W.eMu u).apply_symm_apply (ramEmb (C.fm u) x))
            nuIn_norm := hY2
            jEE_norm := fun x => ProvRowSide.normAt_one B.embLL W.onb x },
    ⟨stdHLat_good _, fun u => subHLat_good _ ((C.fm u).lat_good 0) _ _ _ (hY1 u)⟩,
    fun u => subHLat_map _ _ _ _⟩
  · show LinearIndependent ℂ
      (fun i : Fin W.Drows => ProvRowSide.coordMap B.embLL W.onb (Pi.basisFun B.LL (Fin W.Drows) i))
    rw [hb]; exact W.onb.toBasis.linearIndependent
  · show Submodule.span ℂ (Set.range
      (fun i : Fin W.Drows => ProvRowSide.coordMap B.embLL W.onb (Pi.basisFun B.LL (Fin W.Drows) i))) = ⊤
    rw [hb]; exact W.onb.toBasis.span_eq
  · exact (ramEmb_basis (C.fm u) (c u)).1.map' (W.eMu u).symm.toLinearMap (W.eMu u).symm.ker
  · show Submodule.span ℂ (Set.range ((W.eMu u).symm.toLinearMap ∘ fun i => ramEmb (C.fm u) (c u i))) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, (ramEmb_basis (C.fm u) (c u)).2, Submodule.map_top,
      LinearEquiv.range]
end GlobalTheory.Mem.DivInhab
