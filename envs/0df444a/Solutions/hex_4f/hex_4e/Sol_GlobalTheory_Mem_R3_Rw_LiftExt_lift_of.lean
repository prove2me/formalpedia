-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Rw.LiftExt.lift_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T23:53:27.271883+00:00
-- url     : https://prove2.me/submissions/16b4f694-980c-41a7-a92e-e9fedf9c4cbd

import Mathlib
import Definitions.hex_c3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqCjOneSmul
import Definitions.hex_cf.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaLiftAtReferenceTupleOverEnlargedBase
import Theorems.hex_5a.hex_34.Thm_GlobalTheory_Mem_R3_Rw_LiftExt_mult_heq
import Theorems.hex_dc.hex_d6.Thm_GlobalTheory_Mem_R3_Rw_LiftExt_thetaLift_of
import Theorems.hex_7e.hex_1a.Thm_GlobalTheory_Mem_R3_Rw_LiftExt_postLift_of
import Theorems.hex_71.hex_ee.Thm_GlobalTheory_Mem_R3_Rw_LiftExt_wc_heq
import Theorems.hex_c3.hex_24.Thm_GlobalTheory_Mem_R3_Rw_LiftExt_vc_heq
import Theorems.hex_6e.hex_c1.Thm_GlobalTheory_Mem_R3_Rw_LiftExt_lev_heq
import Theorems.hex_41.hex_fc.Thm_GlobalTheory_Mem_R3_Rw_LiftExt_gaL_heq
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_ThFr_IsSamePt_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d
import Theorems.hex_0a.hex_b8.Thm_P2M_GlobalTheory_SW_Nbr_Int__symm_b5c59deb8a7e
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr
open GlobalTheory.Mem.KeepRef GlobalTheory.Mem.R3.Rw.WeilExt
open Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Rw.LiftExt
variable {B B' : Base} {C : Cols B} {C' : Cols B'} {a : Late B C} {a' : Late B' C'}
variable {G G' : Type} [iG : Group G] [Fintype G] [iG' : Group G'] [Fintype G'] {Pl0 T0 Pl0' T0' : Type}
  {A : FamIn a.D.what₂.LL G Pl0 T0 a.D.R.m} {A' : FamIn a'.D.what₂.LL G' Pl0' T0' a'.D.R.m}
  {Ks Ks' : Type} [Field Ks] [NumberField Ks] [Algebra Ks a.D.what₂.LL] [Field Ks'] [NumberField Ks'] [Algebra Ks' a'.D.what₂.LL]
  {R : RealDat a.D A Ks} {R' : RealDat a'.D A' Ks'}
namespace GlobalTheory.Mem.R3.Rw.LiftExt
theorem _root_.solution (hP : B'.toPre = B.toPre) {i : Fin a.D.R.m} {i' : Fin a'.D.R.m} (h : (i : ℕ) = i') {t : T0} {t' : T0'}
    (hG : G' = G) (hi : HEq iG' iG) (hψ : HEq R'.ψ R.ψ) (hθ : HEq R'.θ R.θ) (hβ : HEq R'.βW R.βW) (hPg : HEq R'.Pg R.Pg)
    (he : HEq R'.eG R.eG) (c1 : HEq (R'.cV i').W (R.cV i).W) (c2 : HEq (R'.cV i').ρ (R.cV i).ρ) (c3 : HEq (R'.cV i').nW (R.cV i).nW)
    (c4 : HEq (R'.cV i').iW (R.cV i).iW) (hio : HEq (R'.ioP i') (R.ioP i)) (hBV : HEq (R'.BV i') (R.BV i))
    (hM : DSTie (R'.MW i' a'.D.what₂.embLL) (R.MW i a.D.what₂.embLL)) (hHW : HEq (R'.HW i' a'.D.what₂.embLL) (R.HW i a.D.what₂.embLL))
    (hω : HEq (R'.ωP i' t') (R.ωP i t)) (hv : HEq (R'.vP i' t') (R.vP i t)) (hHV : HEq (R'.HV i' t') (R.HV i t))
    (hF : HEq (R'.thF i' t') (R.thF i t)) (hg : HEq (R'.thG i' t') (R.thG i t)) (hν : HEq (R'.νV i' t') (R.νV i t))
    (hfd : HEq (R'.fdV i' t') (R.fdV i t))
    (hc : ∀ g' g, HEq g' g → a'.D.what₂.embLL ((idemOf A'.X).coeff g') = a.D.what₂.embLL ((idemOf A.X).coeff g))
    (h0 : R.PThF i t (R.thF i t) ∧ R.PThG i t (R.thG i t)) : R'.PThF i' t' (R'.thF i' t') ∧ R'.PThG i' t' (R'.thG i' t') := by
  have s : a.D.what₂.embLL = sg0 a.D A := (sgAt_mk _ R.hv0).symm
  have s' : a'.D.what₂.embLL = sg0 a'.D A' := (sgAt_mk _ R'.hv0).symm
  have hM0 : DSTie (R'.MW i' (sg0 a'.D A')) (R.MW i (sg0 a.D A)) := s ▸ s' ▸ hM
  have hHW0 : HEq (R'.HW i' (sg0 a'.D A')) (R.HW i (sg0 a.D A)) := s ▸ s' ▸ hHW
  have hc0 : ∀ g' g, HEq g' g → RealDat.eC (A := A') (sg0 a'.D A') g' = RealDat.eC (A := A) (sg0 a.D A) g := s ▸ s' ▸ hc
  have hW := wc_heq hP h
  have hV := vc_heq hP h
  have hl := lev_heq hP h hβ hPg
  have f0 : ThetaLift (R.MW i (sg0 a.D A)) (Mult R.θ _ (levS _ (R.βW i) (datW i R.Pg)) (levChi _ (R.βW i) (datW i R.Pg))) R.θ R.ψ (R.cV i)
      (R.BV i) (R.ioP i) (R.HV i t) (R.νV i t) (R.fdV i t) (R.ωP i t) (R.vP i t) (R.thF i t) := (by with_unfolding_all exact (h0.1 :))
  have g0 : PostLift (R.MW i (sg0 a.D A)) (R.cV i) (R.HV i t) (R.HW i (sg0 a.D A))
      (gaL _ (R.βW i) (datW i R.Pg) R.eG (RealDat.eC (A := A) (sg0 a.D A))) (R.thF i t) (R.thG i t) := (by with_unfolding_all exact (h0.2 :))
  have f1 := thetaLift_of hP hV hW hM0 (mult_heq hP hW hM0 hθ hl.1 hl.2) hθ hψ c1 c2 c3 c4 hBV hio hHV hν hfd hω hv hF f0
  have g1 := postLift_of hP hV hW hM0 c1 c2 c3 c4 hHV hHW0 (gaL_heq hP h hβ hPg hG hi he hc0) hF hg g0
  exact (by with_unfolding_all exact ((And.intro f1 g1) :))
end GlobalTheory.Mem.R3.Rw.LiftExt
