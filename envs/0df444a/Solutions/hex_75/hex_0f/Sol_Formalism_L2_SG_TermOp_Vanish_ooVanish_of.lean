-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.Vanish.ooVanish_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:29:25.493379+00:00
-- url     : https://prove2.me/submissions/3c0e7434-2158-4280-9219-0288eaf2987d

import Mathlib
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
import Definitions.hex_d4.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpInhab
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Theorems.hex_1a.hex_3b.Thm_Formalism_L2_SG_TermOp_Vanish_psiInfU_norm
import Theorems.hex_08.hex_1a.Thm_Formalism_L2_SG_TermOp_Vanish_wu_N
import Theorems.hex_2f.hex_3e.Thm_Formalism_L2_SG_TermOp_Vanish_rankOneInnerOperator_smul_smul
import Theorems.hex_ce.hex_bc.Thm_Formalism_L2_SG_TermOp_Vanish_psiInfU_cont
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open scoped Classical ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.Vanish
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Full Formalism.L2.SG.HidaSetting
variable {D : D7} {X : HidaSetting D} {u u' : D.what₂.Word} {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
namespace Formalism.L2.SG.TermOp.Vanish
theorem _root_.solution (hA : AvgCore) (hU : GinfUnimod) (hN : NLamNinf) (hC : ChiTrivialC) (hG : PsiInfChar)
    (h1 : RClosedC) (h2 : RODiscreteC) (h3 : RCocompactC) (h4 : NonRelCharC)
    (Y : Full X) (t : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u')) (ht : ¬ t.relevant) :
    OOt t = 0 := by
  haveI := FiniteDimensional.complete ℂ (X.Vpi u)
  haveI := hU X.B.I
  by_cases hex : ∃ Ω, Formalism.L2.SG.HidaSetting.IsSFund X.B.I (ROinf t) Ω
  swap
  · simp only [OOt, OO, FundOf, dif_neg hex, Measure.restrict_empty, integral_zero_measure]
  have hΩ : IsSF (ROsub X (X.Fu u) (X.Fu u') t.lam t.lam' t.lin : Set X.B.I.Ginf) (FundOf t) := by
    unfold FundOf
    rw [dif_pos hex]
    exact hex.choose_spec
  have hΓR : ROsub X (X.Fu u) (X.Fu u') t.lam t.lam' t.lin ≤ Rsub hG t := by
    intro s hs
    have hs' : s ∈ ROset X (X.Fu u) (X.Fu u') t.lam t.lam' t.rep.1.2 := hs
    obtain ⟨x0, n, hx0, rfl, hn, hn'⟩ := hs'
    have hp : RatLink X t.rep.1.1 t.rep.1.2 := t.rep.2.1
    have hlink : RatLink X (t.rep.1.1⁻¹ * x0 * t.rep.1.1) (t.rep.1.2⁻¹ * n * t.rep.1.2) :=
      ratLink_mul X (ratLink_mul X (ratLink_inv X hp) hx0) hp
    have h2' := hN D X u' t.lam' _ _ hlink hn'
    have e : (t.rep.1.1⁻¹ * x0 * t.rep.1.1).1 = t.pt.1⁻¹ * x0.1 * t.pt.1 := rfl
    rw [e] at h2'
    show x0.1 ∈ X.NinfU u ∧ t.pt.1⁻¹ * x0.1 * t.pt.1 ∈ X.NinfU u'
    exact ⟨hN D X u t.lam x0 n hx0 hn, h2'⟩
  have hpsi : ∀ w : D.what₂.Word, ∀ y : X.B.I.Ginf, starRingEnd ℂ (X.psiInfU w y) * X.psiInfU w y = 1 := by
    intro w y
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, psiInfU_norm]
    simp
  simp only [OOt, OO]
  refine hA X.B.I.Ginf (Formalism.L2.SG.ProjRows.muInf X.B.I) (Rsub hG t) (ROsub X (X.Fu u) (X.Fu u') t.lam t.lam' t.lin)
    (X.Vpi u' →L[ℂ] X.Vpi u) (fun r => X.psiInfU u r * starRingEnd ℂ (X.psiInfU u' (t.pt.1⁻¹ * r * t.pt.1)))
    (fun x => rk1 (X.Wu u x) (X.Wu u' (t.pt.1⁻¹ * x))) (FundOf t) (h1 D X Y u u' t) hΓR (h2 D X Y u u' t)
    (h3 D X Y u u' t) ?_ ?_ ?_ ?_ ?_ hΩ
  · exact ((psiInfU_cont X u).mul (Complex.continuous_conj.comp ((psiInfU_cont X u').comp
      ((continuous_const.mul continuous_id).mul continuous_const)))).continuousOn
  · intro r hr r' hr'
    obtain ⟨hr1, hr2⟩ := hr
    obtain ⟨hr1', hr2'⟩ := hr'
    have e : t.pt.1⁻¹ * (r * r') * t.pt.1 = (t.pt.1⁻¹ * r * t.pt.1) * (t.pt.1⁻¹ * r' * t.pt.1) := by group
    beta_reduce
    rw [((hG D X u).2.1 r hr1 r' hr1').2, e, ((hG D X u').2.1 _ hr2 _ hr2').2, map_mul]
    ring
  · intro s hs
    have hψ := hC D X Y u u' t.lam t.lam' t.mem t.mem' t.rep s hs
    have ept : t.pt = t.rep.1.1 := rfl
    beta_reduce
    rw [ept, hψ, mul_comm]
    exact hpsi u' _
  · obtain ⟨r, hr, hne⟩ := h4 D X Y u u' t ht
    refine ⟨r, hr, fun h => hne ?_⟩
    have hn := hpsi u' (t.pt.1⁻¹ * r * t.pt.1)
    linear_combination (X.psiInfU u' (t.pt.1⁻¹ * r * t.pt.1)) * h - (X.psiInfU u r) * hn
  · intro r hr x
    obtain ⟨hr1, hr2⟩ := hr
    beta_reduce
    rw [wu_N X u hr1 x, show t.pt.1⁻¹ * (r * x) = (t.pt.1⁻¹ * r * t.pt.1) * (t.pt.1⁻¹ * x) by group,
      wu_N X u' hr2, rankOneInnerOperator_smul_smul]
end Formalism.L2.SG.TermOp.Vanish
