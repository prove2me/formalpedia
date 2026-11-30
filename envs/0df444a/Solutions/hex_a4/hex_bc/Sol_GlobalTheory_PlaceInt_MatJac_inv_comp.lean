-- Prove2me | solution 1 for GlobalTheory.PlaceInt.MatJac.inv_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:26:12.229766+00:00
-- url     : https://prove2.me/submissions/af5ce5d5-94d9-46e7-93d0-73e4f47c5586

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupLawCompMulNZero
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GermPointsNoConstantTermFirstZero
import Definitions.hex_70.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DetJacobianFormalModuleMatrixEqConstMulUnit
import Theorems.hex_09.hex_fa.Thm_GlobalTheory_PlaceInt_MatJac_invD_ev
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_aa.hex_a1.Thm_GlobalTheory_DerivEndo_cc_ev
import Theorems.hex_a7.hex_fb.Thm_GlobalTheory_DerivEndo_cc_pt
import Theorems.hex_b7.hex_78.Thm_GlobalTheory_DerivEndo_ev_C
import Theorems.hex_81.hex_bd.Thm_GlobalTheory_DerivEndo_ev_ev
import Theorems.hex_ac.hex_4d.Thm_GlobalTheory_DerivEndo_ev_mul
import Theorems.hex_e6.hex_ba.Thm_GlobalTheory_DerivEndo_ev_sum
import Theorems.hex_5a.hex_45.Thm_GlobalTheory_DerivEndo_jac_endo
import Theorems.hex_69.hex_ac.Thm_GlobalTheory_DerivEndo_noConst_one
import Theorems.hex_33.hex_4d.Thm_GlobalTheory_DerivEndo_noConst_two
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_75.hex_50.Thm_GlobalTheory_FormalMulN_ev_pt_fun
import Theorems.hex_1c.hex_23.Thm_GlobalTheory_FormalMulN_ev_zero_fun
import Theorems.hex_7b.hex_43.Thm_GlobalTheory_GaugeAdjoint_ev_ev
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_ee.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Germ_ev_C
import Theorems.hex_96.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Germ_ev_mul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
private theorem ev_ev_pair_eq_ev_pair_ev {k m : ℕ} (b : Fin m → Pt R k d) (hb : ∀ j i, constantCoeff (b j i) = 0)
    (x y : Pt R m d) (hx : ∀ i, constantCoeff (x i) = 0) (hy : ∀ i, constantCoeff (y i) = 0)
    (g : PS R 2 d) :
    ev b (ev ![x, y] g) = ev ![fun i => ev b (x i), fun i => ev b (y i)] g := by
  rw [GlobalTheory.DerivEndo.ev_ev hb (GlobalTheory.DerivEndo.noConst_two hx hy)]
  congr 1
  funext j i
  fin_cases j <;> rfl
private theorem comp1_apply_eq_ev_single {k : ℕ} (φ : Pt R 1 d) (z : Pt R k d) (a : Fin d) :
    comp1 φ z a = ev ![z] (φ a) := rfl
private theorem ev_single_ev_restrict_first_axis {k : ℕ} (z : Pt R k d) (hz : ∀ i, constantCoeff (z i) = 0) (g : PS R 2 d) :
    ev ![z] (ev (n := 1) ![pt R d 0, 0] g) = ev ![z, 0] g := by
  have h1 := GlobalTheory.DerivEndo.noConst_one hz
  rw [ev_ev_pair_eq_ev_pair_ev ![z] h1 (pt R d 0) 0 (GlobalTheory.DerivEndo.cc_pt 0) (fun i => by simp),
    GlobalTheory.FormalMulN.ev_pt_fun h1 0, GlobalTheory.FormalMulN.ev_zero_fun h1]
  rfl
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
theorem _root_.solution (φ : Pt R 1 d) (hφ : ∀ i, constantCoeff (φ i) = 0)
    (hom : comp1 φ (G.add (pt R (n := 2) d 0) (pt R (n := 2) d 1)) =
      G.add (comp1 φ (pt R (n := 2) d 0)) (comp1 φ (pt R (n := 2) d 1)))
    {z : Pt R n d} (hz : Inv G z) : Inv G (comp1 φ z) := by
  obtain ⟨hz0, hzu⟩ := hz
  have h1 := GlobalTheory.DerivEndo.noConst_one hz0
  have hc : ∀ i, constantCoeff (comp1 φ z i) = 0 := fun i => by
    rw [comp1_apply_eq_ev_single, GlobalTheory.DerivEndo.cc_ev h1]
    exact hφ i
  refine ⟨hc, fun q => ?_⟩
  obtain ⟨u, hu⟩ := hzu q
  refine ⟨(dLin φ).mulVec u, fun a => ?_⟩
  have hB : ∀ g : PS R 2 d, ev ![z] (ev (n := 1) ![φ] (ev (n := 1) ![pt R d 0, 0] g)) =
      ev ![comp1 φ z, 0] g := by
    intro g
    rw [GlobalTheory.DerivEndo.ev_ev h1 (GlobalTheory.DerivEndo.noConst_one hφ)]
    have e : (fun j i => ev ![z] ((![φ] : Fin 1 → Pt R 1 d) j i)) = ![comp1 φ z] := by
      funext j i
      fin_cases j
      rfl
    rw [e, ev_single_ev_restrict_first_axis (comp1 φ z) hc]
  have K : ∀ m, ∑ l, ev ![z] (pderiv R ((0 : Fin 1), l) (φ a)) * invJ G z l m =
      ∑ b, invJ G (comp1 φ z) a b * C (dLin φ b m) := by
    intro m
    have hj := congrArg (ev ![z]) (GlobalTheory.DerivEndo.jac_endo G φ hφ hom a m)
    simp only [GlobalTheory.DerivEndo.ev_sum h1, GlobalTheory.DerivEndo.ev_mul h1, GlobalTheory.DerivEndo.ev_C, hB,
      ev_single_ev_restrict_first_axis z hz0] at hj
    exact hj
  rw [comp1_apply_eq_ev_single, invD_ev G h1]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, hu]
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, K]
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
end GlobalTheory.PlaceInt.MatJac
