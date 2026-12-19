-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.twPack_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T08:19:50.457631+00:00
-- url     : https://prove2.me/submissions/8efa7a29-685d-4e65-bd17-5f9e4837456b

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_75.hex_a0.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSym
import Definitions.hex_b5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartsTupleTrivQ
import Definitions.hex_e1.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartLastStepTwistBasePointStatement
import Definitions.hex_ed.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianChartComplexRationalIntegralFormsStatement
import Definitions.hex_4d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondOperatorsOnChartsStatement
import Definitions.hex_fe.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryOfIsON
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InclMulInvMul
import Definitions.hex_70.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyClassMapAboveLastStepStatement
import Definitions.hex_fb.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistPlacesPrimeToLevelAndTypePrimesStatement
import Definitions.hex_c1.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotTwistPlaceReferenceTupleStatement
import Definitions.hex_96.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassEquivReferenceTupleEqSelfStatement
import Definitions.hex_1e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroFormsIdentificationReferenceTupleEqSelfStatement
import Definitions.hex_86.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecoStabTrivial
import Definitions.hex_86.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepQOfReindex
import Definitions.hex_66.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPenultimateLevelCouplingCosetsStatement
import Definitions.hex_fd.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelJCharacterEqMemberOffPlacesStatement
import Definitions.hex_fb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnChoiceTwistedChainsFormsClassesStatement
import Theorems.hex_30.hex_fb.Thm_GlobalTheory_Mem_Col2_TC_twStep_out
import Theorems.hex_14.hex_ce.Thm_GlobalTheory_Mem_Col2_TC_reads_lb_eq
import Theorems.hex_c6.hex_fc.Thm_GlobalTheory_Mem_Col2_TC_twStep_mid
import Theorems.hex_3c.hex_c3.Thm_GlobalTheory_Mem_Col2_TC_twStep_top
import Theorems.hex_ef.hex_db.Thm_Formalism_ELL_FormalGroupPointsSubgroup_sub_le
import Theorems.hex_49.hex_fd.Thm_Formalism_ELL_FormalGroupPointsTorsion_sub_le
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_4f.hex_98.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_chiJ_eq
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_35.hex_21.Thm_Formalism_MainNotions_Lnk_Mod_reads
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_ce.hex_e1.Thm_GlobalTheory_Core_Rk_TrueD_elim
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_d0.hex_51.Thm_GlobalTheory_Mem_Col2_AdT_CongE_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_5a.hex_fc.Thm_GlobalTheory_T_exists_levelJ_character_eq_member_off_places
import Theorems.hex_c2.hex_3d.Thm_GlobalTheory_T_exists_penultimateLevel_couplingCosets
import Theorems.hex_dc.hex_1c.Thm_GlobalTheory_T_nonempty_classMap_above_lastStep
import Theorems.hex_4d.hex_9d.Thm_GlobalTheory_T_not_twistPlace_referenceTuple
import Theorems.hex_a5.hex_fb.Thm_GlobalTheory_UltrametricLineBounds_sub_le
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE
import Theorems.hex_d8.hex_04.Thm_PI_UnitaryGroupMassFormula_UsCost_offK
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
open scoped TensorProduct
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws) (Z : Later B (I.cols l))
variable {I l Z}
set_option maxHeartbeats 8000000
namespace GlobalTheory.Mem.Col2.TC
private theorem p2m_twBefore_cl_nonempty (hOk : I.Ok) (u : B.Word) (a : I.ι) : Nonempty (I.stp u a (B.R.m - 1)).Cl := by
  classical
  have hm2 := B.R.two_le_m
  have hmj : B.R.m - 1 + 1 = B.R.m := by omega
  have hL := hOk.idx_ok a
  obtain ⟨b0x, -⟩ := hL.last_uniq
  let b0 : Idx I.sel (I.tup a) (I.idx a) (B.R.m - 1) := ⟨some (cast (by rw [show B.R.m - 1 = B.R.m - 2 + 1 by omega]) b0x), by simp; omega⟩
  let q0 : (I.stp u a (B.R.m - 1)).D b0 := ⟨(DecoF.base _ _ _ _ _, {z | z - 0 ∈ locLat (rowSG (B.primes X) I.sel (I.tup a)) (DecoF.base B.fields.E (B.R.N (B.R.m - 1)) ((B.primes X).vT u) (B.primes X).vGs (QE I.sel (I.tup a : Chr B.fields.F B.fields.E B.fields.K))).deco.1.N
      (fun P => if P.1 ∈ (B.primes X).vGs then 0 else ((I.cst a).M : ℤ))}), by
    show _ ∈ (ysAt B.R I.sel (I.tup a) (I.cst a) (B.R.m - 1)).ys _
    rw [ysAt_ys_of_eq _ _ _ hmj]
    exact ⟨0, zero_mem _, rfl⟩⟩
  exact ⟨(I.stp u a (B.R.m - 1)).cl b0 q0⟩
theorem _root_.solution (hok : I.Ok) (pins : TC.Pins B X) {H : Formalism.L2.Herm.HermColsCh (I.rec7 l Z)}
    {F : ∀ u, FormsTiedSym (I.rec7 l Z) u (H.Ch u) (H.chOf u)}
    {Q : Finset (HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F))} (u : B.Word) (a : I.ι)
    (hQ : ∀ v, v ∈ Q ↔ I.UnderQ a v) (hF : ∀ u, I.StdF l Z u (F u)) (hJ : ∀ u j v h, (F u).glevJ.fr j v h = 1) (hC : CarH H F) :
    Nonempty (TwPack (I := I) (l := l) (Z := Z) H F Q u a) := by
  have ex : ∀ i, Nonempty (TwStep I l Z H F Q u a i) := fun i => by
    by_cases h0 : i = 0
    · subst h0
      exact twStep_out u a 0 (by omega) (fun c => H.chOf u 0 ((I.eCls0 l u a).symm c))
    · by_cases h2 : i + 1 ≤ B.R.m
      · exact twStep_mid hok pins u a i (by omega) h2 hQ hF hC
      · by_cases h3 : i = B.R.m
        · subst h3
          exact (twStep_top hok pins u a hQ hF hC).elim fun S _ => ⟨S⟩
        · obtain ⟨f⟩ := GlobalTheory.T.nonempty_classMap_above_lastStep I hok u a i (by omega)
          exact twStep_out u a i (by omega) (fun c => H.chOf u i (f c))
  obtain ⟨Sm, hSm⟩ := twStep_top (F := F) (Q := Q) hok pins u a hQ hF hC
  let St : ∀ i, TwStep I l Z H F Q u a i := Function.update (fun i => (ex i).some) B.R.m Sm
  have hSt : St B.R.m = Sm := Function.update_self _ _ _
  have h1 : 1 ≤ B.R.m - 1 := by have := B.R.two_le_m; omega
  have h2 := succ_pred_m B.R
  have hfin : ∀ β, GlobalTheory.Mem.Col2.AdT.ChiFin I l Z ((St (B.R.m - 1)).K h1 (Nat.sub_le _ _) β).lev := fun β => by
    by_cases ha : a = I.mu0
    · refine ⟨1, one_pos, fun κ hκ => ?_⟩
      rw [pow_one]
      refine ((St (B.R.m - 1)).K h1 (Nat.sub_le _ _) β).lev.chi_triv κ fun v hv => ?_
      rcases hv with hv | hv
      · exact hκ v hv
      · exact absurd (ha ▸ (hQ v).1 hv) (GlobalTheory.T.not_twistPlace_referenceTuple I hok v)
    · obtain ⟨n, hn, h⟩ := (St (B.R.m - 1)).chiFin ha h1 (Nat.sub_le _ _) β
      exact ⟨n, hn, fun κ _ => h κ⟩
  obtain ⟨J⟩ := GlobalTheory.T.exists_penultimateLevel_couplingCosets I hok pins l Z H.Ch H.chOf F u a Q h1 (St (B.R.m - 1)).Ch (St (B.R.m - 1)).fin (St (B.R.m - 1)).chOf
    (fun β => (St (B.R.m - 1)).K h1 (Nat.sub_le _ _) β) (St (B.R.m - 1)).gOf hQ hF hJ ((St (B.R.m - 1)).readsQ h1 (Nat.sub_le _ _) h2) hfin
    (fun β v hv => (St (B.R.m - 1)).offK h1 h2 β v hv) (fun β κ κ' e hv => (St (B.R.m - 1)).chiC h1 h2 β κ κ' e hv)
  have hLb : (F u).levJ.Lb = reL (rankN (I.rec7 l Z) (B.R.m - 1) (Nat.sub_le _ _)) J.levJ.Lb := by
    obtain ⟨c⟩ := p2m_twBefore_cl_nonempty hok u a
    rw [← J.lb ((St (B.R.m - 1)).chOf c), ← (F u).levJ_Lb h1 ((St (B.R.m - 1)).gOf ((St (B.R.m - 1)).chOf c))]
    exact (reads_lb_eq ((St (B.R.m - 1)).reads h1 (Nat.sub_le _ _)) ((hF u).mid (B.R.m - 1) h1 h2) _ _).symm
  have hoffx := GlobalTheory.T.exists_levelJ_character_eq_member_off_places I hok pins l Z H.Ch H.chOf F u a Q h1 (St (B.R.m - 1)).Ch (St (B.R.m - 1)).fin (St (B.R.m - 1)).chOf
    (fun β => (St (B.R.m - 1)).K h1 (Nat.sub_le _ _) β) (St (B.R.m - 1)).gOf hQ hF hJ ((St (B.R.m - 1)).reads h1 (Nat.sub_le _ _))
    (fun β v hv => (St (B.R.m - 1)).offK h1 h2 β v hv) (fun β κ κ' e hv => (St (B.R.m - 1)).chiC h1 h2 β κ κ' e hv) J
  have fin : (∃ χ : J.levJ.U →* ℂˣ, (∀ β (κ : J.levJ.U) (κ' : ((St (B.R.m - 1)).K h1 (Nat.sub_le _ _) β).lev.U),
      κ'.1 = reGL (rankN (I.rec7 l Z) (B.R.m - 1) (Nat.sub_le _ _)) _ κ.1 → ((St (B.R.m - 1)).K h1 (Nat.sub_le _ _) β).lev.chi κ' = χ κ) ∧
      ∀ (κ : J.levJ.U) (κ' : (F u).levJ.U), κ'.1 = reGL (rankN (I.rec7 l Z) (B.R.m - 1) (Nat.sub_le _ _)) _ κ.1 →
        (∀ v ∈ Q, bc (prV (E := (I.rec7 l Z).host.E) v) κ.1 = 1) → χ κ = (F u).levJ.chi κ') := by
    first | exact hoffx hLb | exact hoffx
  obtain ⟨χ, hχ, hχ'⟩ := fin
  exact ⟨⟨St, hSt ▸ hSm, { J with chiJ := χ, chiJ_eq := hχ }, hχ'⟩⟩
end GlobalTheory.Mem.Col2.TC
