-- Prove2me | solution 1 for GlobalTheory.ChainPts.Forget.exists_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T11:08:30.404485+00:00
-- url     : https://prove2.me/submissions/443da96d-6a34-4d99-a8f8-8b9743ebec17

import Mathlib
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_af.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainPtsWStOfEqChainSt
import Theorems.hex_bb.hex_d5.Thm_GlobalTheory_ChainPts_Forget_kills_of_pow
import Theorems.hex_5c.hex_a9.Thm_GlobalTheory_ChainPts_Forget_kills_of_iso
import Theorems.hex_5e.hex_a5.Thm_GlobalTheory_ChainPts_Forget_isFrob_of_iso
import Theorems.hex_23.hex_ff.Thm_GlobalTheory_ChainPts_Forget_isExt_of_isExtA
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_91.hex_c3.Thm_GlobalTheory_ArcQ_ThMul_refl
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_4e.Thm_GlobalTheory_ChainPts_isFrob_frobA
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_9b.hex_a3.Thm_GlobalTheory_CubeLift_Cub_step
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_ff.hex_90.Thm_GlobalTheory_FrobFilt_kills_of_iso
import Theorems.hex_fe.hex_78.Thm_GlobalTheory_GenericFreeness_QuotientsFreeAway_step
import Theorems.hex_dd.hex_74.Thm_GlobalTheory_GradedPieces_Diag_refl
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7a.hex_d4.Thm_GlobalTheory_HermLB_Isometric_refl
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_40.hex_de.Thm_GlobalTheory_LocFreeQuot_smulHom_eq_zero
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_ea.hex_24.Thm_GlobalTheory_PolSpread_Spreads_step
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_ad.hex_0d.Thm_GlobalTheory_SS_Slope_step
import Theorems.hex_e5.hex_21.Thm_GlobalTheory_SameForm_refl
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_c2.hex_6b.Thm_GlobalTheory_ShFam_Pad_Guard_SameFlags_refl
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_65.hex_09.Thm_GlobalTheory_SimLift_step
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_57.hex_7a.Thm_GlobalTheory_ThetaDictCompare_SameVal_refl
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_7d.hex_23.Thm_GlobalTheory_Vert_VertDiv_IsIsom_refl
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl
import Theorems.hex_82.hex_ed.Thm_P2M_GlobalTheory_ChainPts_Examples__isExt_of_isExtA_8327c56c3ad4
import Theorems.hex_68.hex_49.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_step
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero
import Theorems.hex_bb.hex_cd.Thm_UnitOfRootLog_Bridge_CrisLoc_UnitOfRootLemmas_step


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.ChainPts
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.Forget
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ} [Fact p.Prime] [CharZero O]
  [CharP (ResidueField O) p] {B : Vert.Model O} {Λ : Type} [CommRing Λ]
namespace GlobalTheory.ChainPts.Forget
theorem _root_.solution (Q : EqChain p B Λ 1) (hn : GlobalTheory.IsNormalScheme B.X) :
    ∃ Ch : Chain p B (id : Unit → Unit) 1, (∀ τ, Ch.lw τ = Q.lw.toPres) ∧ ∀ τ, Ch.oo τ = Q.oo.toPres := by
  have h01 : 0 < 1 := Nat.one_pos

  have hgγ : ∃ w : Γ(B.X, ⊤), Q.g ^ p = w * Q.γ 0 ^ p := by
    obtain ⟨u, hu⟩ := Q.g_root
    obtain ⟨v, hv⟩ := Q.γ_root 0 h01
    rw [zero_add, pow_one] at hv
    exact ⟨↑u * ↑v⁻¹, by rw [hu, hv, mul_assoc, Units.inv_mul_cancel_left]⟩
  obtain ⟨w, hw⟩ := hgγ
  have hkill : Kills Q.g (Q.l 0).mod.V :=
    kills_of_pow (X := B.X) (Fact.out : p.Prime).ne_zero hw (LocFreeQuot.smulHom_eq_zero (Q.l_free 0 h01))
  refine ⟨{
      π := Q.π
      g := Q.g
      π_root := Q.π_root
      g_root := Q.g_root
      lw := fun _ => Q.lw.toPres
      wl := fun _ => Q.wl.hom
      lw_wl := fun _ => congrArg Action.Hom.hom Q.lw_wl
      oo := fun _ => Q.oo.toPres
      q := fun n _ => (Q.q n).toPres
      l := fun n i _ => match i with
        | 0 => (Q.l n).toPres
        | _ + 1 => pPres Q.lw
      c3 := fun _ => isExt_of_isExtA Q.c3 (Examples₂.cokV _) (Examples₂.cokV _) (Examples₂.cokV _)
      step := fun n hn' _ => isExt_of_isExtA (Q.step n hn') (Examples₂.cokV _) (Examples₂.cokV _) (Examples₂.cokV _)
      l_frob := ?_
      l_last := fun n _ _ => ⟨Iso.refl _⟩
      q_frob := ?_ }, fun _ => rfl, fun _ => rfl⟩
  · intro n hn' i hi τ
    obtain rfl : n = 0 := by omega
    obtain rfl : i = 0 := by omega
    refine ⟨kills_of_iso hkill (Examples₂.cokV _), ?_⟩
    obtain ⟨e⟩ := Q.l_last 0 h01
    exact isFrob_of_iso (isFrob_frobA p Q.hp (Q.l 0).mod) (Examples₂.cokV _) ((Action.forget _ Λ).mapIso e ≪≫ Examples₂.cokV _)
  · intro n hn' τ
    refine ⟨kills_of_iso (Q.q_kill n hn') (Examples₂.cokV _), ?_⟩
    obtain ⟨e⟩ := Q.q_frob n hn'
    exact isFrob_of_iso (isFrob_frobA p Q.hp (Q.q (n + 1)).mod) (Examples₂.cokV _)
      ((Action.forget _ Λ).mapIso e.symm ≪≫ Examples₂.cokV _)
end GlobalTheory.ChainPts.Forget
