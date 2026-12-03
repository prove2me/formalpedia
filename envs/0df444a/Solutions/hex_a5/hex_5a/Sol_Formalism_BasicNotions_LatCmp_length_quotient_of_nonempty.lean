-- Prove2me | solution 1 for Formalism.BasicNotions.LatCmp.length_quotient_of_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T06:51:12.230981+00:00
-- url     : https://prove2.me/submissions/9e85f3cb-4b5c-4985-ae19-235ac8dccda6

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Theorems.hex_e4.hex_fa.Thm_Formalism_BasicNotions_FBC_toO_injective
import Theorems.hex_bb.hex_cf.Thm_Formalism_BasicNotions_FBC_flat_ext
import Theorems.hex_fc.hex_04.Thm_Formalism_BasicNotions_LatCmp_embW_val
import Theorems.hex_87.hex_2d.Thm_Formalism_BasicNotions_LatCmp_cmpN_smul
import Theorems.hex_1e.hex_cf.Thm_Formalism_BasicNotions_LatCmp_cmpN_li
import Theorems.hex_6b.hex_b5.Thm_Formalism_BasicNotions_LatCmp_M_inf_Vram
import Theorems.hex_7d.hex_90.Thm_Formalism_BasicNotions_LatCmp_NP_eq_span
import Theorems.hex_2d.hex_25.Thm_Formalism_BasicNotions_FBC_length_congr
import Theorems.hex_de.hex_a7.Thm_P2M_Formalism_BasicNotions_D7_val_resChar__8b455eea9ebd
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
open Module NumberField
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.LatCmp
open Formalism.MainNotions.G IsDedekindDomain IsDiscreteValuationRing
variable {D : D7} (c : LatCmp D)
namespace Formalism.BasicNotions.LatCmp
theorem _root_.solution {L : SizeData₂ D} (X : Inst D L) (Y : LatInst D) (K : Consts) (hNu : DV.NuDef D L)
    (hv : c.VramDef Y) (hs : c.NuServedDef X Y K) (hd : c.NPDesc X Y K) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
    [IsFractionRing (D.gat u w hg).O (D.gat u w hg).Kf]
    (hVV : VV X K (aL L) (bL L) (D.what₂.places.resChar w) ≠ ∅)
    (hfin : Module.length (D.gat u w hg).O (↥((D.gat u w hg).M ⊓ Y.Vram u w hg) ⧸
      (NP X Y K u w hg).comap ((D.gat u w hg).M ⊓ Y.Vram u w hg).subtype) ≠ ⊤) :
    ∃ l : ℕ, Module.length (D.gat u w hg).O (↥((D.gat u w hg).M ⊓ Y.Vram u w hg) ⧸
          (NP X Y K u w hg).comap ((D.gat u w hg).M ⊓ Y.Vram u w hg).subtype) = l ∧
      (l : ℝ) = (L.lenMN u w : ℝ) * vUnit (D.gat u w hg) := by
  have key := (FBC.flat_ext (D.plEq w) (c.embW u w hg) (c.embW_val u w hg) (c.cmpN u w hg) (c.cmpN_smul u w hg)
    (D.div.Nu u).b (c.cmpN_li u w hg)).1 (L.NuLat u ⊓ DV.MramL D u) (DV.MramL D u) inf_le_right
    ((D.what₂.places.resChar w : ℕ) : 𝓞 D.what₂.LL) (D.what₂.places.ramIdx w) (D.val_resChar' w)
  rw [← FBC.length_congr (c.M_inf_Vram Y hv u w hg) (c.NP_eq_span X Y K hNu hs hd u w hg hVV), map_natCast] at key
  have hcomap : (L.NuLat u ⊓ DV.MramL D u).comap (DV.MramL D u).subtype = (L.NuLat u).comap (DV.MramL D u).subtype := by
    rw [Submodule.comap_inf, Submodule.comap_subtype_self, inf_top_eq]
  rw [hcomap] at key
  have key' : _ = DV.lenLoc (D.plEq w) (L.NuLat u) (DV.MramL D u) * _ := key
  obtain ⟨l, hl⟩ := ENat.ne_top_iff_exists.1 hfin
  have hp0 : ((D.what₂.places.resChar w : ℕ) : (D.gat u w hg).O) ≠ 0 := by
    intro h0
    have h1 : FBC.toO (D.plEq w) (c.embW u w hg) (c.embW_val u w hg) ((D.what₂.places.resChar w : ℕ) : 𝓞 D.what₂.LL) = 0 := by
      rw [map_natCast, h0]
    have h2 := FBC.toO_injective (D.plEq w) (c.embW u w hg) (c.embW_val u w hg) (h1.trans (map_zero _).symm)
    exact (D.what₂.places.resChar_prime w).ne_zero (by exact_mod_cast h2)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (fun h => hp0 (addVal_eq_top_iff.1 h))
  have hU : vUnit (D.gat u w hg) = (n : ℝ) := by
    unfold vUnit
    rw [← hn]
    simp
  have hram : 0 < D.what₂.places.ramIdx w := D.what₂.places.ramIdx_pos w
  refine ⟨l, hl.symm, ?_⟩
  rw [← hl, ← hn] at key'
  rw [hU]
  by_cases hn0 : n = 0
  · subst hn0
    have : (l : ℕ∞) * (D.what₂.places.ramIdx w : ℕ∞) = 0 := by rw [key']; simp
    have h2 : l * D.what₂.places.ramIdx w = 0 := by exact_mod_cast this
    have h3 : l = 0 := (Nat.mul_eq_zero.1 h2).resolve_right hram.ne'
    simp [h3]
  · have hlt : DV.lenLoc (D.plEq w) (L.NuLat u) (DV.MramL D u) ≠ ⊤ := by
      intro h
      rw [h, ENat.top_mul (by exact_mod_cast hn0)] at key'
      exact ENat.natCast_ne_top _ (by exact_mod_cast key')
    obtain ⟨l', hl'⟩ := ENat.ne_top_iff_exists.1 hlt
    have h1 := hNu.2.2 u w l' hl'.symm
    rw [← hl'] at key'
    have h2 : l * D.what₂.places.ramIdx w = l' * n := by exact_mod_cast key'
    have h3 : (l : ℝ) * (D.what₂.places.ramIdx w : ℝ) = (l' : ℝ) * (n : ℝ) := by exact_mod_cast h2
    rw [h1] at h3
    have hr : (0 : ℝ) < (D.what₂.places.ramIdx w : ℝ) := by exact_mod_cast hram
    have h4 : ((l : ℝ) - (L.lenMN u w : ℝ) * (n : ℝ)) * (D.what₂.places.ramIdx w : ℝ) = 0 := by
      rw [sub_mul, h3]; ring
    rcases mul_eq_zero.1 h4 with h5 | h5
    · linarith
    · exact absurd h5 hr.ne'
end Formalism.BasicNotions.LatCmp
