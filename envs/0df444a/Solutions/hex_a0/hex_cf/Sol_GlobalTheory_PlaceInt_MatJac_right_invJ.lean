-- Prove2me | solution 1 for GlobalTheory.PlaceInt.MatJac.right_invJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:44:09.032352+00:00
-- url     : https://prove2.me/submissions/15bb7091-ba55-403a-8ff0-c4dc29d6c167

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupLawCompMulNZero
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GermPointsNoConstantTermFirstZero
import Definitions.hex_70.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DetJacobianFormalModuleMatrixEqConstMulUnit
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a7.hex_fb.Thm_GlobalTheory_DerivEndo_cc_pt
import Theorems.hex_81.hex_bd.Thm_GlobalTheory_DerivEndo_ev_ev
import Theorems.hex_ac.hex_4d.Thm_GlobalTheory_DerivEndo_ev_mul
import Theorems.hex_e6.hex_ba.Thm_GlobalTheory_DerivEndo_ev_sum
import Theorems.hex_33.hex_4d.Thm_GlobalTheory_DerivEndo_noConst_two
import Theorems.hex_38.hex_7b.Thm_GlobalTheory_DerivEndo_pderiv_ev
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_eb.hex_50.Thm_GlobalTheory_FormalMulN_add_assoc_pt
import Theorems.hex_c6.hex_5f.Thm_GlobalTheory_FormalMulN_add_zero_pt
import Theorems.hex_1e.hex_15.Thm_GlobalTheory_FormalMulN_const_add
import Theorems.hex_fb.hex_a1.Thm_GlobalTheory_FormalMulN_const_three
import Theorems.hex_93.hex_fa.Thm_GlobalTheory_FormalMulN_ev_add_pts
import Theorems.hex_75.hex_50.Thm_GlobalTheory_FormalMulN_ev_pt_fun
import Theorems.hex_7b.hex_43.Thm_GlobalTheory_GaugeAdjoint_ev_ev
import Theorems.hex_c2.hex_cf.Thm_GlobalTheory_GaugeAdjoint_pderiv_ev
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_96.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Germ_ev_mul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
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


section
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB IsLocalRing
namespace GlobalTheory.PlaceInt.MatJac
open GlobalTheory.GaugeAdjoint
section General
variable {R : Type} [CommRing R] {d n : ℕ} (G : FGLaw R d)
private theorem pderiv_pt_eq_ite {k : ℕ} (j j' : Fin k) (l c : Fin d) :
    pderiv R (j', c) (pt R d j l) = if (j, l) = (j', c) then 1 else 0 := by
  show pderiv R (j', c) (X (j, l)) = _
  split_ifs with h
  · rw [h, pderiv_X_self]
  · exact pderiv_X_of_ne h
private theorem formalGroup_add_apply_eq_ev {k : ℕ} (x y : Pt R k d) (a : Fin d) :
    G.add x y a = ev ![x, y] (G.F a) := rfl
private theorem ev_ev_pair_eq_ev_pair_ev {k m : ℕ} (b : Fin m → Pt R k d) (hb : ∀ j i, constantCoeff (b j i) = 0)
    (x y : Pt R m d) (hx : ∀ i, constantCoeff (x i) = 0) (hy : ∀ i, constantCoeff (y i) = 0)
    (g : PS R 2 d) :
    ev b (ev ![x, y] g) = ev ![fun i => ev b (x i), fun i => ev b (y i)] g := by
  rw [GlobalTheory.DerivEndo.ev_ev hb (GlobalTheory.DerivEndo.noConst_two hx hy)]
  congr 1
  funext j i
  fin_cases j <;> rfl
end General
section Local
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [IsAdicComplete (maximalIdeal V) V] [CharZero V] {d : ℕ}
end Local
end GlobalTheory.PlaceInt.MatJac
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB IsLocalRing
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.MatJac
open GlobalTheory.GaugeAdjoint
variable {R : Type} [CommRing R] {d n : ℕ} (G : FGLaw R d)
namespace GlobalTheory.PlaceInt.MatJac
theorem _root_.solution {z w : Pt R n d} (hz : ∀ i, constantCoeff (z i) = 0)
    (hw : ∀ i, constantCoeff (w i) = 0) (a i : Fin d) :
    ∑ c, ev ![z, w] (pderiv R ((1 : Fin 2), c) (G.F a)) * invJ G w c i = invJ G (G.add z w) a i := by
  have hz0 : ∀ i, constantCoeff ((0 : Pt R n d) i) = 0 := fun i => by simp
  have c0 := GlobalTheory.DerivEndo.cc_pt (R := R) (n := 3) (d := d) 0
  have c1 := GlobalTheory.DerivEndo.cc_pt (R := R) (n := 3) (d := d) 1
  have c2 := GlobalTheory.DerivEndo.cc_pt (R := R) (n := 3) (d := d) 2
  have c01 := GlobalTheory.FormalMulN.const_add G c0 c1
  have c12 := GlobalTheory.FormalMulN.const_add G c1 c2
  have e3 : ∀ j i, constantCoeff ((![z, w, 0] : Fin 3 → Pt R n d) j i) = 0 :=
    GlobalTheory.FormalMulN.const_three hz hw hz0
  have hL0 : ∀ l, pderiv R ((2 : Fin 3), i) (G.add (pt R d 0) (pt R d 1) l) = 0 := by
    intro l
    rw [formalGroup_add_apply_eq_ev, GlobalTheory.DerivEndo.pderiv_ev (GlobalTheory.DerivEndo.noConst_two c0 c1)]
    simp [pderiv_pt_eq_ite, Fin.sum_univ_two]
  have hR : ∀ l, pderiv R ((2 : Fin 3), i) (G.add (pt R d 1) (pt R d 2) l) =
      ev ![pt R (n := 3) d 1, pt R d 2] (pderiv R ((1 : Fin 2), i) (G.F l)) := by
    intro l
    rw [formalGroup_add_apply_eq_ev, GlobalTheory.DerivEndo.pderiv_ev (GlobalTheory.DerivEndo.noConst_two c1 c2)]
    simp [pderiv_pt_eq_ite, Fin.sum_univ_two]
  have hA := congrArg (fun P : Pt R 3 d => pderiv R ((2 : Fin 3), i) (P a))
    (GlobalTheory.FormalMulN.add_assoc_pt G c0 c1 c2)
  rw [formalGroup_add_apply_eq_ev G (G.add _ _) _ a, formalGroup_add_apply_eq_ev G (pt R d 0) _ a,
    GlobalTheory.DerivEndo.pderiv_ev (GlobalTheory.DerivEndo.noConst_two c01 c2),
    GlobalTheory.DerivEndo.pderiv_ev (GlobalTheory.DerivEndo.noConst_two c0 c12)] at hA
  simp [Fin.sum_univ_two, hL0, hR, pderiv_pt_eq_ite] at hA
  have f0 : (fun i => ev ![z, w, 0] (pt R (n := 3) d 0 i)) = z := GlobalTheory.FormalMulN.ev_pt_fun e3 0
  have f1 : (fun i => ev ![z, w, 0] (pt R (n := 3) d 1 i)) = w := GlobalTheory.FormalMulN.ev_pt_fun e3 1
  have f2 : (fun i => ev ![z, w, 0] (pt R (n := 3) d 2 i)) = 0 := GlobalTheory.FormalMulN.ev_pt_fun e3 2
  have fa0 : (fun i => ev ![z, w, 0] (G.add (pt R (n := 3) d 0) (pt R d 1) i)) = G.add z w := by
    rw [GlobalTheory.FormalMulN.ev_add_pts G c0 c1 e3, f0, f1]
  have fa1 : (fun i => ev ![z, w, 0] (G.add (pt R (n := 3) d 1) (pt R d 2) i)) = w := by
    rw [GlobalTheory.FormalMulN.ev_add_pts G c1 c2 e3, f1, f2, GlobalTheory.FormalMulN.add_zero_pt G hw]
  have hB := congrArg (ev ![z, w, 0]) hA
  rw [ev_ev_pair_eq_ev_pair_ev _ e3 _ _ c01 c2, fa0, f2, GlobalTheory.DerivEndo.ev_sum e3] at hB
  simp only [GlobalTheory.DerivEndo.ev_mul e3, ev_ev_pair_eq_ev_pair_ev _ e3 _ _ c0 c12, ev_ev_pair_eq_ev_pair_ev _ e3 _ _ c1 c2,
    f0, f1, f2, fa1] at hB
  exact hB.symm
end GlobalTheory.PlaceInt.MatJac
