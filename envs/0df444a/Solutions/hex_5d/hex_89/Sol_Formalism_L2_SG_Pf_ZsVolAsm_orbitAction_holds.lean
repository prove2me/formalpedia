-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ZsVolAsm.orbitAction_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:47:10.954467+00:00
-- url     : https://prove2.me/submissions/b7457e49-fbcd-4990-86d1-f460b7f56fce

import Definitions.hex_80.hex_11.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ZsVolAsm
import Definitions.hex_d4.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_OrbitStabilizerIndexHolds
import Theorems.hex_18.hex_04.Thm_Formalism_FourierDecayAlt_P_A6x8_Near_mul
import Theorems.hex_10.hex_1d.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_mul
import Theorems.hex_df.hex_a2.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mul
import Theorems.hex_28.hex_b6.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_mul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_c8.hex_9c.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_mul
import Theorems.hex_c5.hex_9e.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul
import Theorems.hex_44.hex_c5.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_42.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx5_Rep_mul
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_35.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_mul
import Theorems.hex_3b.hex_f0.Thm_Formalism_FourierDecayAlt_P_Qx7_LD_mul
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_f3.hex_f9.Thm_Formalism_FourierDecayAlt_P_Ux11_Norming_eq
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_92.hex_79.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_mul
import Theorems.hex_9d.hex_cf.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_eq
import Theorems.hex_79.hex_64.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_c7.hex_b2.Thm_Formalism_L2_SG_NormCut_PsiNatEquivPf_IsUTm_mul
import Theorems.hex_42.hex_81.Thm_Formalism_L2_SG_Pf_LatDictZ_Z0_SGA_InJ_mul
import Theorems.hex_3a.hex_e4.Thm_Formalism_L2_SG_Pf_LocalDenominators_hO
import Theorems.hex_7a.hex_e0.Thm_Formalism_L2_SG_Pf_NormUnitsOrthogonality_NU_mul
import Theorems.hex_61.hex_b2.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_lo_det
import Theorems.hex_59.hex_84.Thm_Formalism_L2_SG_Pf_TupActB_moveCZ_holds
import Theorems.hex_77.hex_59.Thm_Formalism_L2_SG_Pf_TupActB_ontoCZ_holds
import Theorems.hex_3b.hex_70.Thm_Formalism_L2_SG_Pf_TupOrb_n0rel_symm
import Theorems.hex_fb.hex_36.Thm_Formalism_L2_SG_Pf_TupOrb_n0rel_trans
import Theorems.hex_06.hex_ed.Thm_Formalism_L2_SG_Pf_ZsVolAsm_fibreIndex_holds
import Theorems.hex_50.hex_32.Thm_Formalism_L2_SG_Pf_ZsVolGrp_mem_CZ
import Theorems.hex_1b.hex_14.Thm_Formalism_L2_SG_Pf_ZsVolShape_mem_stZSet_iff
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_45.hex_b8.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_SUk_mul
import Theorems.hex_95.hex_e6.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_mul
import Theorems.hex_d8.hex_29.Thm_Formalism_MainNotions_KappaEndpoints_NgmInt_mul
import Theorems.hex_46.hex_75.Thm_Formalism_MainNotions_KappaEndpoints_NgmLP_mul
import Theorems.hex_f5.hex_26.Thm_Formalism_MainNotions_KappaEndpoints_NgmLow_mul
import Theorems.hex_2a.hex_72.Thm_Formalism_MainNotions_KappaEndpoints_NgmUP_mul__2a7299
import Theorems.hex_a3.hex_fd.Thm_Formalism_MainNotions_KappaEndpoints_NgmUp_mul
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_0f.hex_73.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_mul
import Theorems.hex_ad.hex_3a.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_eq
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_2c.hex_e7.Thm_P2M_Formalism_L2_SG_Pf_TupOrb_n0rel_refl__9f4a738bfb77
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59
import Theorems.hex_d4.hex_d4.Thm_P2M_Formalism_MainNotions_BridgeLemma__frPos_mul_46e16208f155
import Theorems.hex_52.hex_6d.Thm_PI_GGConvScalarW_IsUTm_mul
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_c0.hex_14.Thm_PI_TCS_Tr_eq
import Theorems.hex_49.hex_36.Thm_PI_TCS_UT_mul
import Theorems.hex_5f.hex_5d.Thm_PI_TermsAtPtFiniteW_CellW_lo_det
import Theorems.hex_d9.hex_93.Thm_PI_TermsAtPtFiniteW_IntE_mul
import Theorems.hex_f0.hex_d6.Thm_PI_UnitaryGroupMassFormula_CntFormula_hEZ
import Theorems.hex_e8.hex_f5.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_mul
import Theorems.hex_6e.hex_fd.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_mul
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ZsVolAsm
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
  Formalism.L2.SG.Pf.ZsVolAct Formalism.L2.SG.Pf.ZsVolCut Matrix
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
  (δ : ∀ p : PlF D, (D.s.atP p).Fp) (u u' : D.what₂.Word)
  (F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)) (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V))
namespace Formalism.L2.SG.Pf.ZsVolAsm
theorem _root_.solution : Formalism.L2.SG.Pf.ZsVolOrb.OrbActE M δ u u' F0 what₂ := by
  intro γ w F' L U hH
  have hL : IsLoUni L := hH.2.2.2.2.2.2.2.1
  have hLd : IsUnit L.det := by rw [Formalism.L2.SG.Pf.StabilizerIndexVolumes.lo_det hL]; exact isUnit_one
  set C := CZ M δ u u' (ZhatL (lf D F0) F') L with hC
  set S := (PairVal.stabAut D u u' F0 what₂ γ F' L).subgroupOf C with hS

  have hdat : ∀ g : C, ∃ (a' : GLR D) (b : MatR D) (ν m : (VS D).V ≃ₗ[D.host.E] (VS D).V)
      (F₂ : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)),
      ((g : GLR D) : MatR D) = L⁻¹ * (a' : MatR D) * L ∧ LiftData u u' F0 what₂ γ F' a' b ν m F₂ := by
    intro g
    have hg := (Formalism.L2.SG.Pf.ZsVolGrp.mem_CZ M δ u u' _ L hLd g).1 g.2
    obtain ⟨a', ha, hlo, b, hb, hZ, hsh⟩ := (Formalism.L2.SG.Pf.ZsVolShape.mem_stZSet_iff M δ u u' hH.1 _ L g).1 hg
    obtain ⟨ν, m, F₂, hd⟩ := Formalism.L2.SG.Pf.TupActB.moveCZ_holds M δ u u' F0 what₂ γ w F' L U hH a' b hlo hb hZ hsh
    exact ⟨a', b, ν, m, F₂, ha, hd⟩
  choose A Bm Nu Mu F2 hAL hD using hdat
  set Z := ZhatL (lf D F0) F' with hZdef
  let cls : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E) → Set (LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) :=
    fun F => {F'' | F'' ∈ CntLocal.EZ (D := D) ((Tu D u' : ℕ) : D.host.E) F0 γ.lam Z ∧ CntLocal.NilradicalFlagMoved F0 γ.lam F F''}
  have hmem : ∀ g : C, cls (F2 g) ∈ PairVal.orbT D u u' F0 what₂ γ Z := fun g =>
    ⟨F2 g, (hD g).2.2.2.2.2.2.2.2.1, (hD g).2.2.2.2.2.2.2.2.2.1, rfl⟩
  let ψ : C → PairVal.orbT D u u' F0 what₂ γ Z := fun g => ⟨cls (F2 g), hmem g⟩
  have hcls : ∀ F₁ F₂ : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E),
      F₂ ∈ CntLocal.EZ (D := D) ((Tu D u' : ℕ) : D.host.E) F0 γ.lam Z →
      (cls F₁ = cls F₂ ↔ CntLocal.NilradicalFlagMoved F0 γ.lam F₁ F₂) := by
    intro F₁ F₂ h₂
    constructor
    · intro h
      have : F₂ ∈ cls F₂ := ⟨h₂, Formalism.L2.SG.Pf.TupOrb.n0rel_refl' γ.lam F₂⟩
      rw [← h] at this
      exact this.2
    · intro h
      ext F''
      constructor
      · rintro ⟨hE, h1⟩
        exact ⟨hE, Formalism.L2.SG.Pf.TupOrb.n0rel_trans (Formalism.L2.SG.Pf.TupOrb.n0rel_symm h) h1⟩
      · rintro ⟨hE, h2⟩
        exact ⟨hE, Formalism.L2.SG.Pf.TupOrb.n0rel_trans h h2⟩
  have hψ : ∀ g₁ g₂ : C, ψ g₁ = ψ g₂ ↔ g₁⁻¹ * g₂ ∈ S := by
    intro g₁ g₂
    rw [Subtype.ext_iff, hS, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
    show cls (F2 g₁) = cls (F2 g₂) ↔ _
    rw [hcls _ _ (hD g₂).2.2.2.2.2.2.2.2.1]
    exact fibreIndex_holds M δ u u' F0 what₂ γ w F' L U hH (A g₁) (Bm g₁) (Nu g₁) (Mu g₁) (F2 g₁) (A g₂) (Bm g₂)
      (Nu g₂) (Mu g₂) (F2 g₂) g₁ g₂ (hAL g₁) (hAL g₂) (hD g₁) (hD g₂)
  let φ : C ⧸ S → PairVal.orbT D u u' F0 what₂ γ Z :=
    Quotient.lift ψ (fun a b h => (hψ a b).2 (QuotientGroup.leftRel_apply.1 h))
  have hinj : Function.Injective φ := by
    intro q₁ q₂
    induction q₁ using QuotientGroup.induction_on with
    | H a =>
    induction q₂ using QuotientGroup.induction_on with
    | H b =>
    intro h
    exact QuotientGroup.eq.2 ((hψ a b).1 h)
  have hsurj : Function.Surjective φ := by
    rintro ⟨O, hO⟩
    obtain ⟨F'', hEZ, hRep, rfl⟩ := hO
    obtain ⟨a', b, ν, m, hd⟩ := Formalism.L2.SG.Pf.TupActB.ontoCZ_holds M δ u u' F0 what₂ γ w F' L U hH F'' hEZ hRep
    have ha'd : IsUnit (a' : MatR D).det := by rw [Formalism.L2.SG.Pf.StabilizerIndexVolumes.lo_det hd.1]; exact isUnit_one
    have hdet : IsUnit (L⁻¹ * (a' : MatR D) * L).det := by
      rw [Matrix.det_mul, Matrix.det_mul]
      exact ((Matrix.isUnit_nonsing_inv_det L hLd).mul ha'd).mul hLd
    let y : GLR D := Matrix.nonsingInvUnit (L⁻¹ * (a' : MatR D) * L) hdet
    have hy : ((y : GLR D) : MatR D) = L⁻¹ * (a' : MatR D) * L := rfl
    have hyC : y ∈ C := (Formalism.L2.SG.Pf.ZsVolGrp.mem_CZ M δ u u' _ L hLd y).2
      ((Formalism.L2.SG.Pf.ZsVolShape.mem_stZSet_iff M δ u u' hH.1 _ L y).2 ⟨a', hy, hd.1, b, hd.2.1, hd.2.2.1, hd.2.2.2.1⟩)
    refine ⟨((⟨y, hyC⟩ : C) : C ⧸ S), ?_⟩
    show ψ ⟨y, hyC⟩ = _
    apply Subtype.ext
    show cls (F2 ⟨y, hyC⟩) = cls F''
    rw [hcls _ _ hEZ]
    refine (fibreIndex_holds M δ u u' F0 what₂ γ w F' L U hH (A ⟨y, hyC⟩) (Bm ⟨y, hyC⟩) (Nu ⟨y, hyC⟩) (Mu ⟨y, hyC⟩)
      (F2 ⟨y, hyC⟩) a' b ν m F'' y y (hAL ⟨y, hyC⟩) hy (hD ⟨y, hyC⟩) hd).2 ?_
    rw [inv_mul_cancel]
    exact Subgroup.one_mem _
  refine ⟨C ⧸ S, inferInstance, ((1 : C) : C ⧸ S), MulAction.stabilizer_quotient S, ⟨?_⟩⟩
  exact (Equiv.setCongr (MulAction.orbit_eq_univ C ((1 : C) : C ⧸ S))).trans
    ((Equiv.Set.univ _).trans (Equiv.ofBijective φ ⟨hinj, hsurj⟩))
end Formalism.L2.SG.Pf.ZsVolAsm
