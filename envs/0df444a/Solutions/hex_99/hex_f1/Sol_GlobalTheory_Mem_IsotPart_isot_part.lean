-- Prove2me | solution 1 for GlobalTheory.Mem.IsotPart.isot_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T08:14:26.782483+00:00
-- url     : https://prove2.me/submissions/aabc0c75-f96f-4d51-bb11-d9364854756a

import Mathlib
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_8c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreClausesOfWeakCharacterisation
import Definitions.hex_ff.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurConstantsExistOnChainOfCuspRapidDecay
import Definitions.hex_66.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowTypePartLeEigensystemPartStatement
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePartLeEigensystemPartPrincipalLevelStatement
import Definitions.hex_d4.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ClosureImageSpan
import Definitions.hex_96.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftMatrixComputesLiftRational
import Definitions.hex_7f.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InstCMHostS
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLabelThetaLiftSpaceIffDual
import Definitions.hex_f7.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelOperatorsAtPrimeOffLevelDatum
import Definitions.hex_68.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesProperties
import Definitions.hex_37.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeScalarOnSphericalVectorsStatement
import Definitions.hex_ea.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowTypeHasSphericalHeckeEigensystem
import Definitions.hex_43.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonzeroLiftPartTypeGivesNonzeroTypeVectorStatement
import Definitions.hex_3c.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BasisRowRowsMemEigensystemTypePart
import Theorems.hex_7c.hex_bd.Thm_GlobalTheory_Mem_IsotPart_exists_carried_agree
import Theorems.hex_aa.hex_c1.Thm_GlobalTheory_Mem_IsotPart_eec_le_of_agree
import Theorems.hex_eb.hex_e4.Thm_GlobalTheory_Mem_IsotPart_exists_isEigOf_of_vec
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_42.hex_6f.Thm_GlobalTheory_CoreOfWeak_core_of_weak
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Hk3_schurAll_of_cuspRapidDecay
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_61.hex_89.Thm_GlobalTheory_Mem_LiftTheta_liftWeight_complexPoint_eq_twist
import Theorems.hex_f0.hex_3b.Thm_GlobalTheory_Mem_R3_MjCoord_eW_inj
import Theorems.hex_f7.hex_e9.Thm_GlobalTheory_Mem_R3_MjCoord_eW_jW_eq
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a7.hex_e7.Thm_GlobalTheory_SerSys_LabParam_char
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_80.hex_46.Thm_GlobalTheory_T_nonzero_liftPart_type_gives_nonzero_typeVector
import Theorems.hex_33.hex_4b.Thm_GlobalTheory_T_rowTypePart_le_eigensystemPart
import Theorems.hex_9d.hex_27.Thm_GlobalTheory_T_typePart_le_eigensystemPart_principalLevel
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.IsotPart
namespace GlobalTheory.Mem.IsotPart
theorem _root_.solution : (GlobalTheory.Published.DiscreteSeriesCover ∧ GlobalTheory.Published.HarishChandraModules ∧ GlobalTheory.Published.CasselmanWallach ∧ GlobalTheory.Published.HarishChandraFinite ∧ GlobalTheory.Published.CuspRapidDecay) → ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 I0 T : Type) (A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3) (cG : G0 R.Pg D.R.r ≃* G0g D.nd) (X0 : BaseLevelRowSide D) (Y : Read (A3 := A3) R.toRealDat F.lv2 X0) (Z : ReadL R F X0 Y), Pins R F cG → Holds R F → ∀ (hL : Lam3 Z), (∀ σ (i : Fin D.R.m), D.what₂.isot ((i : ℕ) + 1) (D.what₂.ft σ) ≠ ⊥) → ∀ σ, (principalLevelFrame.isotE R.θ Y.PY (R.MY 0) (levS _ (R.βY 0) (R.dat0 (R.levR F.lv2 true))) (levChi _ (R.βY 0) (R.dat0 (R.levR F.lv2 true))) R.e0 (principalLevelFrame.rowRepR R.θ (Y.eFT (D.what₂.ft σ)))).comap R.HE.e ≤ R.EEp3 (Classical.choose hL (D.what₂.ft σ)) := by
  intro hPr D G _ _ Pl0 I0 T A3 Ks _ _ _ R F cG X0 Y Z hP hH hL hiso σ
  obtain ⟨hCore, hSF, hEE, hWc⟩ := GlobalTheory.CoreOfWeak.core_of_weak R F hP.char hH.aux.ex
  have hSch := GlobalTheory.Hk3.schurAll_of_cuspRapidDecay hPr.2.2.2.2 R.toRealDat
  have hPY : GlobalTheory.StdFrame.StdPsi Y.hF Y.PY := Y.stdPsi.1
  have hPW : ∀ i, GlobalTheory.StdFrame.StdPsi Y.hF (Y.PW i) := fun i => Y.stdPsi.2 i
  set i0 : Fin D.R.m := ⟨0, Y.hm⟩ with hi0
  set p := Classical.choose hL (D.what₂.ft σ) with hp
  set π := principalLevelFrame.rowRepR R.θ (Y.eFT (D.what₂.ft σ)) with hπ

  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hiso σ i0)
  have hyW := (Y.tied.lift.isot i0 (D.what₂.ft σ) y).1 hy
  rw [Y.prtWE] at hyW
  obtain ⟨U, hU, hUeq⟩ := hyW
  have hUe : U = (R.HW i0 (sg0 D A3.A)).e (Y.mj.eW i0 y) := by
    apply (PiTensorProduct.lift : Mult.MMap (R.MW i0 (sg0 D A3.A)) ≃ₗ[ℂ] _).injective
    exact hUeq.trans (Y.mjRead i0 y)
  have hey0 : Y.mj.eW i0 y ≠ 0 := fun h => hy0 (GlobalTheory.Mem.R3.MjCoord.eW_inj Y i0 (h.trans (map_zero _).symm))
  have hU0 : U ≠ 0 := by
    rw [hUe]
    intro h
    exact hey0 ((hCore.models.HW i0 (sg0 D A3.A)).1 (h.trans (map_zero _).symm))
  have hne : principalLevelFrame.isotL R.θ (Y.PW i0) (R.MW i0 (sg0 D A3.A)) (levS _ (R.βW i0) (R.datWp i0 (R.toRealDat.levL F.lv2 false (sg0 D A3.A)))) (levChi _ (R.βW i0) (R.datWp i0 (R.toRealDat.levL F.lv2 false (sg0 D A3.A)))) (R.toRealDat.eWf i0 (sg0 D A3.A)) π ≠ ⊥ := by
    intro h
    have h' : U ∈ (⊥ : Submodule ℂ (Mult.MMap (R.MW i0 (sg0 D A3.A)))) := h ▸ hU
    exact hU0 ((Submodule.mem_bot ℂ).1 h')
  obtain ⟨c, hc⟩ := exists_isEigOf_of_vec D G Pl0 I0 T A3 Ks R F cG X0 Y hP hH π i0
    (GlobalTheory.T.nonzero_liftPart_type_gives_nonzero_typeVector hPr D G Pl0 I0 T A3 Ks R F cG X0 Y hP hH π i0 hne)

  obtain ⟨w, hw, hwU⟩ := GlobalTheory.T.typePart_le_eigensystemPart_principalLevel R.toRealDat F.lv2 hH.ok.ok2 hCore R.SF hSF Y.hF Y.PY Y.PW hPY hPW π i0 c hc i0 U hU
  have hwe : w = Y.mj.eW i0 y := (hCore.models.HW i0 (sg0 D A3.A)).1 (hwU.trans hUe)
  have hwc : Y.mj.eW i0 y ∈ R.Wc' i0 c := by rw [hWc, ← hwe]; exact hw

  have hy' : y ∈ Submodule.span ℂ ((Z.jW i0) '' ((s0Of R F).Wp i0 p : Set (Fin ((s0Of R F).dW i0) → D.what₂.LL))) := by
    rw [← ((Classical.choose_spec hL).1 i0 p).2]
    exact (le_iSup (fun σ' : {σ' : D.what₂.FT // Classical.choose hL σ' = p} => D.what₂.isot ((i0 : ℕ) + 1) σ'.1)
      ⟨D.what₂.ft σ, rfl⟩) hy
  have hwp : Y.mj.eW i0 y ∈ R.Wp3 i0 p := by
    have hm : Y.mj.eW i0 y ∈ (Submodule.span ℂ ((Z.jW i0) '' ((s0Of R F).Wp i0 p : Set (Fin ((s0Of R F).dW i0) → D.what₂.LL)))).map (Y.mj.eW i0) :=
      ⟨y, hy', rfl⟩
    rw [Submodule.map_span] at hm
    refine Submodule.span_le.2 ?_ hm
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, GlobalTheory.Mem.R3.MjCoord.eW_jW_eq Z i0 z]
    have h3 : (R.toCx3 F).w0C false i0 (cpt A3.A.v0.embedding z) ∈ (R.toCx3 F).Wp i0 p := hz
    have h2 : (R.toCx3 F).w0C false i0 (cpt A3.A.v0.embedding z) =
        Tw.mk (twAt D.what₂.embLL A3.A.v0) (GlobalTheory.Mem.LiftTheta.goodForm R.toRealDat F.lv2 false i0 z) :=
      GlobalTheory.Mem.LiftTheta.liftWeight_complexPoint_eq_twist R.toRealDat F.lv2 false i0 z
    rw [h2] at h3
    exact h3
  obtain ⟨c', hcar, hag⟩ := exists_carried_agree D G Pl0 I0 T A3 Ks R F cG hP hH i0 p c _ hey0 hwc hwp
  have hle := eec_le_of_agree D G Pl0 I0 T A3 Ks R F cG hP hH i0 c c' hag

  intro x hx
  rw [Submodule.mem_comap] at hx
  obtain ⟨x', hx', hxe⟩ := GlobalTheory.T.rowTypePart_le_eigensystemPart R.toRealDat F.lv2 (s := 1) hCore hSch R.SF hSF Y.hF Y.PY Y.PW hPY hPW π i0 c hc true
    (R.HE.e x) hx
  have hxx : x' = x := hCore.models.HE.1 hxe
  subst hxx
  rw [← hEE] at hx'
  exact (le_iSup₂ (f := fun c (_ : R.Carries p c) => R.EEc c) c' hcar) (hle hx')
end GlobalTheory.Mem.IsotPart
