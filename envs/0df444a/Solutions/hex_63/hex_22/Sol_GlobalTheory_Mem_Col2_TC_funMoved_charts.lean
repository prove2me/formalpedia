-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.funMoved_charts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:54:21.022477+00:00
-- url     : https://prove2.me/submissions/8481d0ac-23b6-4782-8324-f48b55fd6908

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_96.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondElementIntegralSupportLastRow
import Definitions.hex_68.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPointOfLastCoordinateDilationOnePrime
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InclMulInvMul
import Definitions.hex_7a.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeFunctionalsEqMovedLevelFunctionals
import Theorems.hex_ee.hex_47.Thm_GlobalTheory_Mem_Col2_FunMv_hasRes_last
import Theorems.hex_ad.hex_c8.Thm_P2M_GlobalTheory_Mem_Col2_FunMv_exists_fun__3f3d0b461117
import Theorems.hex_e3.hex_d4.Thm_Formalism_ELL_FormalGroupPointsParam_sm
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_0e.hex_9f.Thm_Formalism_L2_Col_CharT_WeilTied_unique
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_98.hex_53.Thm_Formalism_L2_Col_Primes_Ok_piT_notMem_sq
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_7a.hex_1a.Thm_Formalism_L2_Col_conj_piT_notMem
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_8b.hex_a7.Thm_Formalism_L2_Th1_F_EndoZ_T_unique
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_5c.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_rep
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_35.hex_6b.Thm_GlobalTheory_CharVal_MaxV_unique
import Theorems.hex_d1.hex_f7.Thm_GlobalTheory_GO_PlTie_WtEq_unique
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_7d.hex_fb.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TensorNormSquareBounds_IsTensorMap_unique
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_ad.hex_fe.Thm_GlobalTheory_LastSteps_Good_comp
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_d0.hex_51.Thm_GlobalTheory_Mem_Col2_AdT_CongE_symm
import Theorems.hex_8f.hex_90.Thm_GlobalTheory_Mem_Col2_HasRes_unique
import Theorems.hex_54.hex_92.Thm_GlobalTheory_Mem_Col2_TC_StdP_unique
import Theorems.hex_1a.hex_0e.Thm_GlobalTheory_Mem_Col2_TC_spaces_in_coordinates
import Theorems.hex_ef.hex_fa.Thm_GlobalTheory_Mem_Col2_under_eq_iff
import Theorems.hex_55.hex_3c.Thm_GlobalTheory_Mem_FieldsLaws_fields_ok
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_Mem_Pre_T_prime
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_e5.hex_36.Thm_GlobalTheory_QNormal_IntHom_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e5.hex_52.Thm_GlobalTheory_ThetaConj_CjF_unique
import Theorems.hex_cb.hex_70.Thm_GlobalTheory_TwU_mem_seamP
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 4000000
namespace GlobalTheory.Mem.Col2.TC
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)) (u : B.Word) (a : I.ι) (i : ℕ) (hi : i ≤ B.R.m) (bad : Set (HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F))) (Ch : Type) (chOf : (I.stp u a i).Cl → Ch) (K : Charts I l Z u a i hi bad chOf) (k : Ch → GA B (B.R.N i)), ReadsAt I l Z K k → ∀ β : Ch, FunKilled (K β).lev (X.piT u) → ∀ (P : (B.primes X).vT u) (v : HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F)) (h : ((B.T u : ℕ) : 𝓞 (I.rec7 l Z).host.F) ∈ v.asIdeal), Formalism.L2.Col.IsOver v (GlobalTheory.TwU.seamP (sm I l Z) P.1) → ∃ ι : (K β).lev.fM v h →+ 𝓞 B.fields.E ⧸ P.1.asIdeal, ∀ c, chOf c = β → GlobalTheory.TwU.FunMoved (sm I l Z) (K β).lev P v h ι ((K (chOf c)).y ⟨c, rfl⟩).1 ((I.stp u a i).rep c).1.1.deco.1 := by
  intro B X I hI hPins l Z u a i hi bad Ch chOf K k hR β hkill P v h hov
  classical
  have hX := GlobalTheory.Mem.FieldsLaws.fields_ok B
  have hPr := l.pr
  have hgr := ((GlobalTheory.Mem.Col2.TC.spaces_in_coordinates I hI hPins l Z).2.2.2 i hi).1
  have hsP : GlobalTheory.TwU.seamP (sm I l Z) P.1 = P.1 := by
    ext x
    exact TwU.mem_seamP (sm I l Z) P.1 x
  rw [hsP] at hov
  have hPv : P.1.under (𝓞 B.host.F) = v := by
    unfold IsOver at hov
    exact HeightOneSpectrum.ext hov.symm
  have hw : ∀ w : HeightOneSpectrum (𝓞 B.host.E), w.under (𝓞 B.host.F) = v → w = P.1 ∨ w = conjPrime₂ P.1 := fun w hw' =>
    (under_eq_iff B.host P.1 w).1 (hw'.trans hPv.symm)
  have hcard : Nat.card (𝓞 B.host.E ⧸ P.1.asIdeal) = B.T u := by
    have e := hPr.vT_norm u P.1 P.2
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at e
    exact e
  have hN : 0 < B.R.N i := B.R.N_pos i
  let r : Fin (B.R.N i) := ⟨B.R.N i - 1, by omega⟩
  have hr : r.1 + 1 = B.R.N i := by show B.R.N i - 1 + 1 = _; omega
  obtain ⟨ι₀, hι₀, hres⟩ := GlobalTheory.Mem.Col2.FunMv.exists_fun' B.sp.cm hgr (K β).lev (X.piT u) P.1 v (fun x => hR.lb β x) h hPv hw
    (hPr.piT_notMem_sq hX u P.2) (conj_piT_notMem hPr u P) (hkill v h) (hPr.T_prime u) hcard r hr
  refine ⟨(AddMonoidHom.mulLeft (Ideal.Quotient.mk P.1.asIdeal (B.fields.conjO (X.piT u)))).comp ι₀, fun c hc => ?_⟩
  subst hc
  intro w hw' z hz
  choose cj hcj using hres z
  have hf := (hR.pt c).f P w hw' r hr
  have hsum := GlobalTheory.Mem.Col2.FunMv.hasRes_last (((K (chOf c)).y ⟨c, rfl⟩).1 : GA B (B.R.N i)) (k (chOf c)) v P.1 hPv w r _ cj (fun j => hR.k_T (chOf c) P r j hr)
    (fun j => by have := hcj j; rw [hz] at this; exact this)
  refine (hf.unique hsum).trans ?_
  show _ = Ideal.Quotient.mk P.1.asIdeal (B.fields.conjO (X.piT u)) * ι₀ ((K (chOf c)).lev.fT v h z)
  exact congrArg _ (hι₀ z (cj r) (hcj r)).symm
end GlobalTheory.Mem.Col2.TC
