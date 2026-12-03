-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.Lit.NPDesc_ofU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:05:52.730519+00:00
-- url     : https://prove2.me/submissions/2c1ca9c7-aaa2-4ea0-9f3a-b6ef2da25637

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_01.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_IndexOffRange
import Definitions.hex_b1.hex_ce.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_FinalP
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_FirstTermSizeBound
import Definitions.hex_08.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_JointsLit
import Theorems.hex_59.hex_32.Thm_Formalism_MainNotions_G_Joints_Lit_span_inf_span
import Theorems.hex_f8.hex_c7.Thm_Formalism_MainNotions_G_Joints_Lit_span_image_spanA
import Theorems.hex_a2.hex_b1.Thm_Formalism_MainNotions_G_Joints_Lit_yProdL_apply
import Theorems.hex_09.hex_c3.Thm_Formalism_MainNotions_G_Joints_Lit_foldr_smul
import Theorems.hex_65.hex_77.Thm_Formalism_MainNotions_G_Joints_Lit_yProdL_ratU
import Theorems.hex_bb.hex_cf.Thm_Formalism_BasicNotions_FBC_flat_ext
import Theorems.hex_fc.hex_04.Thm_Formalism_BasicNotions_LatCmp_embW_val
import Theorems.hex_de.hex_6e.Thm_Formalism_BasicNotions_LatCmp_frac_of_ties
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_5d.hex_b5.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_prod
import Theorems.hex_cc.hex_2b.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_val_mul
import Theorems.hex_79.hex_49.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_val_one
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Finset Formalism.MainNotions.G
open Formalism.BasicNotions Formalism.MainNotions.G IsDedekindDomain NumberField Formalism.MainNotions.G.LatticeSystems
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.Lit
variable {D : D7}
set_option maxHeartbeats 1000000
open Classical
namespace Formalism.MainNotions.G.Joints.Lit
theorem _root_.solution (c : LatCmp D) {L : SizeData₂ D} (hT : GatTies D) (X : Inst D L) (Y : LatInst D) (K : Consts)
    (hv : c.VramDef Y) (hy : YvRatU c) : c.NPDesc X Y K := by
  intro u w hg _
  haveI := LatCmp.frac_of_ties hT u w hg
  choose yL ε hyL using hy u w hg
  have hpow : ∀ (k : ℕ) (x : ((D.fm u).lat 0).V),
      c.cmp u w hg (((D.what₂.places.resChar w : D.what₂.LL) ^ k) • x) =
        (((D.what₂.places.resChar w : (D.gat u w hg).O) ^ k)) • c.cmp u w hg x := by
    intro k x
    rw [c.cmp_smul, ← algebraMap_smul (D.gat u w hg).Kf ((D.what₂.places.resChar w : (D.gat u w hg).O) ^ k)]
    congr 1
    simp
  let yLP : Finset (HH D) → ((D.fm u).lat 0).V → ((D.fm u).lat 0).V := fun VV' =>
    (VV'.toList.map (fun t0 => (⇑(yL (Y.vOf u w hg t0)))^[D.R.m])).foldr (fun f g => f ∘ g) id
  have hyLsmul : ∀ VV' (a : D.what₂.LL) x, yLP VV' (a • x) = a • yLP VV' x := fun VV' a x =>
    foldr_smul (fun t0 => yL (Y.vOf u w hg t0)) D.R.m VV'.toList a x
  have hyP : ∀ VV' F, yProd Y u w hg VV' F = yProdL (D.gat u w hg) (VV'.toList.map (Y.vOf u w hg)) D.R.m F := by
    intro VV' F
    rw [yProdL_apply, List.map_map]
    rfl
  let E : Finset (HH D) → (D.gat u w hg).Oˣ := fun VV' =>
    ((VV'.toList.map (Y.vOf u w hg)).map (fun v => ε v ^ D.R.m)).prod
  have hrat : ∀ VV' x, yProd Y u w hg VV' (c.cmp u w hg x) = ((E VV' : (D.gat u w hg).Oˣ) : (D.gat u w hg).O) •
      c.cmp u w hg (yLP VV' x) := by
    intro VV' x
    rw [hyP, yProdL_ratU (D.gat u w hg) (c.cmp u w hg) (fun v => ⇑(yL v)) ε hyL D.R.m]
    simp only [E, yLP, List.map_map, Function.comp_def]
  have hM : (D.gat u w hg).M =
      Submodule.span (D.gat u w hg).O (c.cmp u w hg '' (((D.fm u).lat 0).L : Set ((D.fm u).lat 0).V)) :=
    (c.cmp_M u w hg).symm
  let s : Finset (HH D) → ℕ := fun VV' =>
    ∑ t0 ∈ VV X K (aL L) (bL L) (D.what₂.places.resChar w) \ VV', ⌈Sv X K (aL L) (bL L) (D.what₂.places.resChar w) t0⌉.toNat
  let τ : ℕ := ⌈tauP X K (aL L) (bL L) (D.what₂.places.resChar w)⌉.toNat
  let T1 : Set ((D.fm u).lat 0).V := {z | ∃ VV' ⊆ VV X K (aL L) (bL L) (D.what₂.places.resChar w),
    ∃ x ∈ ((D.fm u).lat 0).L, z = yLP VV' (((D.what₂.places.resChar w : D.what₂.LL) ^ s VV') • x)}
  let T2 : Set ((D.fm u).lat 0).V := {z | ∃ x ∈ ((D.fm u).lat 0).L, z = ((D.what₂.places.resChar w : D.what₂.LL) ^ τ) • x}
  have hS1 : Submodule.span (D.gat u w hg).O {F' | ∃ VV' ⊆ VV X K (aL L) (bL L) (D.what₂.places.resChar w),
      ∃ F ∈ (D.gat u w hg).M,
      F' = yProd Y u w hg VV' (((D.what₂.places.resChar w : (D.gat u w hg).O) ^ s VV') • F)} =
      Submodule.span (D.gat u w hg).O (c.cmp u w hg '' T1) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨VV', hVV', F, hF, rfl⟩
      let Q : Module.End (D.gat u w hg).O (D.gat u w hg).Fn :=
        ((D.what₂.places.resChar w : (D.gat u w hg).O) ^ s VV') •
          yProdL (D.gat u w hg) (VV'.toList.map (Y.vOf u w hg)) D.R.m
      have hQ : yProd Y u w hg VV' (((D.what₂.places.resChar w : (D.gat u w hg).O) ^ s VV') • F) = Q F := by
        rw [hyP, map_smul]; rfl
      rw [SetLike.mem_coe, hQ]
      rw [hM] at hF
      have := Submodule.mem_map_of_mem (f := Q) hF
      rw [Submodule.map_span] at this
      refine (Submodule.span_le.2 ?_) this
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hQx : Q (c.cmp u w hg x) = ((E VV' : (D.gat u w hg).Oˣ) : (D.gat u w hg).O) •
          c.cmp u w hg (yLP VV' (((D.what₂.places.resChar w : D.what₂.LL) ^ s VV') • x)) := by
        show ((D.what₂.places.resChar w : (D.gat u w hg).O) ^ s VV') •
          yProdL (D.gat u w hg) (VV'.toList.map (Y.vOf u w hg)) D.R.m (c.cmp u w hg x) = _
        rw [← hyP, hrat, hyLsmul, hpow, smul_comm]
      rw [SetLike.mem_coe, hQx]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨VV', hVV', x, hx, rfl⟩, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨z, ⟨VV', hVV', x, hx, rfl⟩, rfl⟩
      have hx' : c.cmp u w hg x ∈ (D.gat u w hg).M := by rw [hM]; exact Submodule.subset_span ⟨x, hx, rfl⟩
      have hmem : yProd Y u w hg VV' (((D.what₂.places.resChar w : (D.gat u w hg).O) ^ s VV') • c.cmp u w hg x) ∈
          Submodule.span (D.gat u w hg).O {F' | ∃ VV' ⊆ VV X K (aL L) (bL L) (D.what₂.places.resChar w),
            ∃ F ∈ (D.gat u w hg).M,
            F' = yProd Y u w hg VV' (((D.what₂.places.resChar w : (D.gat u w hg).O) ^ s VV') • F)} :=
        Submodule.subset_span ⟨VV', hVV', c.cmp u w hg x, hx', rfl⟩
      have he : yProd Y u w hg VV' (((D.what₂.places.resChar w : (D.gat u w hg).O) ^ s VV') • c.cmp u w hg x) =
          ((E VV' : (D.gat u w hg).Oˣ) : (D.gat u w hg).O) •
            c.cmp u w hg (yLP VV' (((D.what₂.places.resChar w : D.what₂.LL) ^ s VV') • x)) := by
        rw [hyP, map_smul, ← hyP, hrat, hyLsmul, hpow, smul_comm]
      rw [he] at hmem
      have := Submodule.smul_mem _ (((E VV')⁻¹ : (D.gat u w hg).Oˣ) : (D.gat u w hg).O) hmem
      rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at this
  have hS2 : (D.gat u w hg).M.map (((D.what₂.places.resChar w : (D.gat u w hg).O) ^ τ) • LinearMap.id) =
      Submodule.span (D.gat u w hg).O (c.cmp u w hg '' T2) := by
    rw [hM, Submodule.map_span]
    congr 1
    ext F
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, by rw [hpow]; rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, by rw [hpow]; rfl⟩
  have hVr : Y.Vram u w hg = (Submodule.span (D.gat u w hg).Kf
      (c.cmp u w hg '' ((D.fm u).ramSub : Set ((D.fm u).lat 0).V))).restrictScalars (D.gat u w hg).O :=
    SetLike.coe_injective (hv u w hg)
  have hflat := FBC.flat_ext (D.plEq w) (c.embW u w hg) (c.embW_val u w hg) (c.cmp u w hg) (c.cmp_smul u w hg)
    ((D.fm u).lat 0).b (c.cmp_li u w hg)
  have hinf := span_inf_span (D.plEq w) (c.embW u w hg) (c.embW_val u w hg) (c.cmp u w hg) (c.cmp_smul u w hg)
    ((D.fm u).lat 0).b (c.cmp_li u w hg) (Submodule.span (𝓞 D.what₂.LL) T1) (Submodule.span (𝓞 D.what₂.LL) T2)
  have hNP : NP X Y K u w hg = Submodule.span (D.gat u w hg).O (c.cmp u w hg ''
      (((Submodule.span (𝓞 D.what₂.LL) T1 ⊓ Submodule.span (𝓞 D.what₂.LL) T2) ⊓
        (D.fm u).ramSub.restrictScalars (𝓞 D.what₂.LL) : Submodule (𝓞 D.what₂.LL) ((D.fm u).lat 0).V) :
          Set ((D.fm u).lat 0).V)) := by
    show Submodule.span (D.gat u w hg).O _ ⊓ _ ⊓ _ = _
    rw [hS1, hS2, hVr, ← span_image_spanA c u w hg T1, ← span_image_spanA c u w hg T2, hinf]
    exact hflat.2 _ _
  calc NP X Y K u w hg = _ := hNP
    _ ≤ _ := by
      apply Submodule.span_mono
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨y, ⟨hy.2, ?_⟩, rfl⟩
      rw [hNP]
      exact Submodule.subset_span ⟨y, hy, rfl⟩
end Formalism.MainNotions.G.Joints.Lit
